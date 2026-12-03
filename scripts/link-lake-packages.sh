#!/usr/bin/env bash
# Link `proof/.lake/packages` to the shared package set
# `_tmp/lake-packages-<tag>` (task #202; DESIGN.md §3.5).
#
# Every Lake dependency of `proof/` -- Aeneas (a git dependency since task
# #202), con-leche, Mathlib and Mathlib's own -- lives in that ONE directory,
# so every worktree reads one Mathlib checkout and one build of it instead of
# cloning and building its own.  <tag> is the version part of
# `proof/lean-toolchain` (`v4.36.0` for `leanprover/lean4:v4.36.0`): a sync
# that moves the toolchain (task #110) gets a new, empty directory beside the
# old one, which the other worktrees keep reading until they merge the move.
#
# The script only makes the directory and the link.  Lake fills the directory
# itself: the next `lake build` (or `lake exe cache get`) in `proof/` clones
# whatever `proof/lake-manifest.json` pins and is missing.  On a machine
# without Mathlib's oleans, run `lake exe cache get` in `proof/` first.
#
# A link to another toolchain's `_tmp/lake-packages-*`, or to the pre-#202
# `_tmp/aeneas-lean-*/.lake/packages`, is repointed; any other link (a sync's
# private copy, `scripts/bump-con-leche.sh`) and a real directory are left
# alone.  Idempotent.
#
# Usage: scripts/link-lake-packages.sh [--print-dest]
set -euo pipefail

root="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
toolchain="$(tr -d '[:space:]' < "$root/proof/lean-toolchain")"
tag="${toolchain##*:}"
dest="$root/_tmp/lake-packages-$tag"

case "${1-}" in
  "") ;;
  --print-dest) echo "$dest"; exit 0 ;;
  *) echo "usage: $0 [--print-dest]" >&2; exit 2 ;;
esac

mkdir -p "$dest"
link="$root/proof/.lake/packages"
want="../../_tmp/lake-packages-$tag"
if [ -L "$link" ] && [ "$(readlink "$link")" != "$want" ]; then
  case "$(readlink "$link")" in
    *_tmp/lake-packages-*|*_tmp/aeneas-lean*/.lake/packages)
      echo "lake-packages: proof/.lake/packages was -> $(readlink "$link"); repointing"
      rm "$link" ;;
  esac
fi
if [ ! -e "$link" ] && [ ! -L "$link" ]; then
  mkdir -p "$root/proof/.lake"
  ln -s "$want" "$link"
  echo "lake-packages: linked proof/.lake/packages -> $want"
fi
echo "lake-packages: proof/.lake/packages -> $(readlink "$link" || echo '(a directory)')"
