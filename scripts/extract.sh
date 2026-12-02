#!/usr/bin/env bash
# Extract `crates/con-ron-core` to Lean, through Charon and Aeneas, into
# `proof/ConRon/Generated/` (DESIGN.md §3.5, P2 / task #12).
#
#   scripts/extract.sh            regenerate the committed files in place
#   scripts/extract.sh --check    regenerate into `_tmp/` and diff; non-zero
#                                 on any difference.  This is the CI rule
#                                 "the committed generated code matches the
#                                 crate".
#
# Generated (overwritten, committed):
#   proof/ConRon/Generated/Types.lean
#   proof/ConRon/Generated/Funs.lean
#   proof/ConRon/Generated/TypesExternal_Template.lean
#   proof/ConRon/Generated/FunsExternal_Template.lean
#
# Hand-written (NEVER overwritten, committed): the models of DESIGN.md §3.2
#   proof/ConRon/Generated/TypesExternal.lean
#   proof/ConRon/Generated/FunsExternal.lean
# The script fails if a template declares an external (`@[rust_type "..."]` /
# `@[rust_fun "..."]`) that the corresponding hand-written file does not
# model -- that is the signal that the crate grew a new hole.
#
# Deterministic: two runs produce byte-identical output.  (The intermediate
# `.llbc` is *not* deterministic -- it records the absolute output path -- but
# the Lean it produces is, which is what is committed.)
#
# THE GREEN STAMP (task #177).  Charon + Aeneas take minutes and peak at
# ~32 GB, and a sync used to run them three times on the same bytes.  So the
# script first hashes ALL of its inputs (`inputs_digest` below: the crate
# directory, the workspace `Cargo.toml`/`Cargo.lock`, this script, every file
# of `proof/ConRon/Generated/`, the resolved `charon`/`aeneas`/`rustc`/`cargo`
# store paths, and the `RUST*`/`CARGO_*` environment) and, when
# `_tmp/extract-green/<hash>` exists, prints one line naming that stamp and
# exits 0 without running anything.  A stamp is written only after a green
# `--check` or a completed write, and only if the inputs did not move during
# the run.  The key has no absolute path in it, so one checkout's green run
# serves every worktree.  `EXTRACT_NO_STAMP=1` forces the real run (CI sets
# it: CI is the backstop that runs Aeneas on every push).
set -euo pipefail

root="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
crate_dir="$root/crates/con-ron-core"
crate="con_ron_core"
subdir="ConRon/Generated"
namespace="ConRon.Generated"
committed="$root/proof/$subdir"

gen_files=(Types.lean Funs.lean TypesExternal_Template.lean FunsExternal_Template.lean)
# hand-written file <- the template whose holes it must fill
hand_files=(TypesExternal.lean FunsExternal.lean)
template_of() {
  case "$1" in
    TypesExternal.lean) echo TypesExternal_Template.lean ;;
    FunsExternal.lean)  echo FunsExternal_Template.lean ;;
  esac
}

check=0
case "${1-}" in
  "") ;;
  --check) check=1 ;;
  *) echo "usage: $0 [--check]" >&2; exit 2 ;;
esac
[ "$#" -le 1 ] || { echo "usage: $0 [--check]" >&2; exit 2; }

# The inputs' digest (see the header).  `--no-gen` leaves out the four files
# this script writes, for comparing a write run's inputs before and after.
inputs_digest() {
  local nogen=0
  [ "${1-}" = --no-gen ] && nogen=1
  (
    cd "$root"
    echo "con-ron extract stamp v1"
    for t in charon aeneas rustc cargo; do
      printf 'tool %s %s\n' "$t" "$(readlink -f "$(command -v "$t" || echo missing)")"
    done
    env | { grep -E '^(RUST[A-Z_]*|CARGO_[A-Z_]*)=' || true; } | LC_ALL=C sort
    find crates/con-ron-core Cargo.toml Cargo.lock scripts/extract.sh "proof/$subdir" -type f -print0 \
      | LC_ALL=C sort -z \
      | if [ "$nogen" -eq 1 ]; then
          grep -zv -E "^proof/$subdir/($(IFS='|'; echo "${gen_files[*]}"))\$"
        else cat; fi \
      | xargs -0 sha256sum
  ) | sha256sum | cut -c1-64
}
stamps="$root/_tmp/extract-green"
mode=$([ "$check" -eq 1 ] && echo "extract --check" || echo "extract")
key0=$(inputs_digest)
key0_nogen=$(inputs_digest --no-gen)
if [ "${EXTRACT_NO_STAMP:-0}" != 1 ] && [ -f "$stamps/$key0" ]; then
  echo "$mode: OK, SKIPPED -- the inputs match the green stamp _tmp/extract-green/${key0:0:16} ($(head -1 "$stamps/$key0")); EXTRACT_NO_STAMP=1 forces a run"
  exit 0
fi
write_stamp() { # <key>: the inputs it names extracted green
  mkdir -p "$stamps"
  printf '%s, %s at %s, %s\n' "$mode" "$(basename "$root")" \
    "$(git -C "$root" rev-parse --short HEAD 2>/dev/null || echo '?')" "$(date -Is)" \
    > "$stamps/.$1.$$" && mv "$stamps/.$1.$$" "$stamps/$1"
  echo "$mode: stamped _tmp/extract-green/${1:0:16}"
}

# Scratch is keyed by the checkout: `_tmp` is usually a symlink shared by
# every agent worktree, and two concurrent extractions into one directory
# clobber each other's `.llbc` (seen 2026-09-13).
ckey=$(printf '%s' "$root" | sha256sum | cut -c1-12)
if [ "$check" -eq 1 ]; then work="$root/_tmp/extract-check-$ckey"; else work="$root/_tmp/extract-$ckey"; fi
rm -rf "$work"
mkdir -p "$work/llbc" "$work/lean"

# Charon + Aeneas peak at ~32 GB; several agents extracting at once pushed the
# shared 50 GB cgroup over its cap (peak 53.9 GB, 2026-09-23) and the kernel
# OOM-killed aeneas (exit 137).  So the extraction itself is serialised
# machine-wide through a lock in the shared `_tmp/` -- after the stamp check,
# so that a skipped run never waits.
exec 9> "$root/_tmp/.extract-check.lock"
if ! flock -n 9; then
  echo "extract: waiting for the machine-wide extract lock (_tmp/.extract-check.lock)"
  flock 9
fi

# 1. Rust -> LLBC.  `charon cargo` always recompiles (it drives rustc itself),
#    so no `cargo clean` is needed; the destination must be absolute -- a
#    relative one is resolved against the workspace root, not the crate.
#    `--opaque ...PINS_TEXT` (task #199): the embedded pin text is a hole on
#    purpose.  The theorems hold for whatever bytes the verified decoder
#    accepts, so the model does not carry the 574 KB literal; as a transparent
#    `&str` constant its `toStr` bound cost the proofs a native-decide axiom.
#    It comes out of the template as a bare `axiom`, and `FunsExternal.lean`
#    declares it `opaque` (rule 3b below).
pins_opaque="con_ron_core::kernel::pins_text::PINS_TEXT"
echo "extract: charon cargo --preset=aeneas --opaque $pins_opaque ($crate_dir)"
( cd "$crate_dir" && charon cargo --preset=aeneas --opaque "$pins_opaque" \
    --dest-file "$work/llbc/$crate.llbc" )
[ -f "$work/llbc/$crate.llbc" ] || {
  echo "error: charon produced no $crate.llbc in $work/llbc" >&2; exit 1; }

# 2. LLBC -> Lean.  `-subdir` is what makes the files import each other as
#    `ConRon.Generated.*` (it sets both the output path and the import
#    prefix); `-namespace` puts the definitions in `ConRon.Generated`, so a
#    generated function is `ConRon.Generated.<module>.<fn>`.  No `sed`
#    post-processing of the import lines is needed.  `-use-lean-modules
#    false`: Aeneas emits module-system files (`module`, `public import`,
#    `@[expose] public section`) by default since upstream #1230; a module
#    may import only modules, so that would drag the hand-written
#    `*External.lean` models and the whole proof into the module system.  A
#    plain file imports the module-system Aeneas library as before (task #112).
#    `OCAMLRUNPARAM=s=2M`: a 2 M-word minor heap (OCaml's default is 256 k).
#    Aeneas translates on one OCaml domain per core, and on OCaml 5.5 the
#    domains spent most of the run synchronising for stop-the-world minor
#    collections; the larger minor heap cuts the Aeneas run by 30-40 % with
#    byte-identical output (tasks #178 and #180).  A caller's own
#    OCAMLRUNPARAM is appended, so it can still override.  It is not part of
#    the green stamp's key: GC parameters do not change what Aeneas emits, and
#    this line is (the script is hashed).
echo "extract: OCAMLRUNPARAM=s=2M aeneas -backend lean -split-files -loops-to-rec -use-lean-modules false"
OCAMLRUNPARAM="s=2M${OCAMLRUNPARAM:+,$OCAMLRUNPARAM}" \
aeneas -backend lean -split-files -loops-to-rec -use-lean-modules false \
  -dest "$work/lean" -subdir "$subdir" -namespace "$namespace" \
  -no-progress-bar "$work/llbc/$crate.llbc"

out="$work/lean/$subdir"
for f in "${gen_files[@]}"; do
  [ -f "$out/$f" ] || { echo "error: aeneas produced no $f" >&2; exit 1; }
done

# 3a. Every hole a template declares must be modeled by hand.  The names are
#    the `@[rust_type "..."]` / `@[rust_fun "..."]` attribute arguments; an
#    attribute may be wrapped over two lines (hence the `tr`) and may sit
#    beside others (`@[reducible, rust_type "..."]`), hence no `@[` anchor.
externals() {
  tr '\n' ' ' < "$1" \
    | { grep -oP 'rust_(?:type|fun)\s+"[^"]*"' || true; } \
    | sed 's/.*"\(.*\)"$/\1/' | LC_ALL=C sort -u
}
# 3b. ...and the `@[rust_*]` attribute is NOT enough on its own (task #94).
#    Aeneas writes that attribute only for the externals it maps by *name
#    pattern* -- another crate's `Arc`, `core::str`.  A hole that is an opaque
#    item of THIS crate (`ron::node`, whose tagged `Expr` handle is outside
#    Aeneas's subset by construction) comes out of the template as a plain
#    `axiom NAME ...` with no attribute at all, so the rule above sees nothing
#    and passes vacuously -- which is exactly how a new hole would slip through
#    unmodeled.  So the second rule is by *declaration*: every `axiom` a
#    template declares must be a `def`/`abbrev`/`axiom`/`opaque` of the same
#    name in the hand-written file (`opaque`: task #199's `PINS_TEXT`).
declared_axioms() {
  { grep -oP '^axiom\s+\K[A-Za-z_][A-Za-z0-9_.\x27]*' "$1" || true; } | LC_ALL=C sort -u
}
defined_names() {
  { grep -oP '^(?:noncomputable\s+)?(?:def|abbrev|axiom|opaque)\s+\K[A-Za-z_][A-Za-z0-9_.\x27]*' "$1" \
    || true; } | LC_ALL=C sort -u
}
missing=0
for hand in "${hand_files[@]}"; do
  tmpl="$out/$(template_of "$hand")"
  if [ ! -f "$committed/$hand" ]; then
    echo "error: proof/$subdir/$hand is missing (hand-written, DESIGN.md §3.2)" >&2
    missing=1; continue
  fi
  modeled="$(externals "$committed/$hand")"
  while IFS= read -r name; do
    [ -n "$name" ] || continue
    if ! printf '%s\n' "$modeled" | grep -qxF -- "$name"; then
      echo "error: $hand does not model the external \"$name\"" >&2
      echo "       (declared by $(template_of "$hand"); fill the hole by hand)" >&2
      missing=1
    fi
  done < <(externals "$tmpl")
  defined="$(defined_names "$committed/$hand")"
  while IFS= read -r name; do
    [ -n "$name" ] || continue
    if ! printf '%s\n' "$defined" | grep -qxF -- "$name"; then
      echo "error: $hand does not define the hole \"$name\"" >&2
      echo "       (declared as an axiom by $(template_of "$hand"); fill it by hand)" >&2
      missing=1
    fi
  done < <(declared_axioms "$tmpl")
done
[ "$missing" -eq 0 ] || { echo "extract: FAIL (unmodeled externals)" >&2; exit 1; }
# The same count `scripts/holes.sh` prints off the *committed* templates; the
# inventory those holes appear in, with a model and a justification each, is
# OVERVIEW.md §8.1, and `scripts/holes.sh --check` is the gate over it.
echo "extract: externals OK ($(declared_axioms "$out/TypesExternal_Template.lean" | wc -l) type(s), $(declared_axioms "$out/FunsExternal_Template.lean" | wc -l) fn(s) modeled by hand; scripts/holes.sh lists them)"

# 4. Install, or diff.
if [ "$check" -eq 1 ]; then
  rc=0
  for f in "${gen_files[@]}"; do
    if ! diff -u "$committed/$f" "$out/$f" > "$work/$f.diff" 2>&1; then
      echo "extract --check: $subdir/$f differs from the crate:" >&2
      sed -n '1,40p' "$work/$f.diff" >&2
      rc=1
    fi
  done
  if [ "$rc" -ne 0 ]; then
    echo "extract --check: FAIL -- run scripts/extract.sh and commit the result" >&2
    exit 1
  fi
  echo "extract --check: OK (committed $subdir matches $crate_dir)"
  # Stamp only if nothing the verdict rests on moved while Aeneas ran.
  if [ "$(inputs_digest)" = "$key0" ]; then write_stamp "$key0"
  else echo "extract --check: inputs changed during the run; no stamp"; fi
else
  mkdir -p "$committed"
  for f in "${gen_files[@]}"; do
    cp "$out/$f" "$committed/$f"
  done
  echo "extract: wrote ${#gen_files[@]} files to proof/$subdir"
  # The written files are now what these inputs extract to: stamp the new tree,
  # unless an input other than the written files moved during the run.
  if [ "$(inputs_digest --no-gen)" = "$key0_nogen" ]; then write_stamp "$(inputs_digest)"
  else echo "extract: inputs changed during the run; no stamp"; fi
fi
