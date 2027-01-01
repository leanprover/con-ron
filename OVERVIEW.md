# con-ron: an overview

> **This document was written by an AI agent** (Claude, working with the
> maintainer); `README.md` is the human-written entry point.  It describes
> the checker and its proof as they are.  For the history behind any
> decision, the measurements, and the task log, see
> [`DESIGN.md`](./DESIGN.md).

con-ron is a Lean kernel checker written in Rust.  It is a close port of
[con-leche](https://github.com/leanprover/con-leche), the external Lean
checker whose consistency is proved in Lean, and it is proved, through
[Aeneas](https://github.com/AeneasVerif/aeneas), to accept only what
con-leche accepts.  A file that con-ron accepts therefore has con-leche's
guarantee: its environment has a model, and it proves no theorem of type
`False`.  With `--allow-axioms` the guarantee is a conditional one (§3.6).

The point is diversity.  con-leche's proof covers con-leche's Lean source,
not the Lean compiler, runtime and bignum library that execute it.  con-ron
executes the same algorithm on `rustc`, Rust's standard library and its own
bignum code.  A bug in either runtime would need a matching bug in the
other for both checkers to accept the same wrong proof.

The document is for readers who know Lean and Rust and roughly what a kernel
checker does.  Three names recur throughout:

* **(A) con-leche**, specifically its *pure* checker `checkDeclsPure`, over
  ordinary expression trees.  Its soundness theorems are the ones con-ron
  inherits.
* **(B) the twin**: a second checker, written in Lean in this repository
  ([`proof/ConRon/Arena/`](https://github.com/leanprover/con-ron/tree/master/proof/ConRon/Arena)),
  that follows con-leche's algorithm but works on con-ron's data
  representation.  It mirrors the Rust function for function.
* **(C) the Rust checker**
  ([`crates/con-ron-core/`](https://github.com/leanprover/con-ron/tree/master/crates/con-ron-core)),
  and the Lean model Aeneas extracts from it.

The proof has two halves: (B) refines (A) (**Theorem 1**), and (C) refines
(B) (**Theorem 2**).

## 1. What con-ron is

con-ron reads a Lean environment exported by `lean4export` in its NDJSON
format and checks every declaration in it.  It prints one verdict line and
exits with one of four codes (§2.2).

It is a *port*: every Rust item cites the con-leche declaration it ports,
or says why it has none (§10), and it checks what con-leche checks, the way
con-leche checks it.  What differs is the data representation and the
caching (§4, §5).  con-leche walks
expression trees; con-ron stores every expression once, in per-constructor
arrays, and refers to it by a 32-bit handle.

Before the file's own declarations, every run checks a small built-in
prelude: the inductive basis blocks con-leche pins (`Eq`, `Nat`, `Empty`,
`False`) and the toolchain's `Bool`.  The prelude text is
con-leche's own, embedded at build time
([`prelude_text.rs`](https://github.com/leanprover/con-ron/tree/master/crates/con-ron-core/src/frontend/prelude_text.rs)).

Every inductive block, mutual and nested ones included, goes through one
verified check, con-leche's *uniform route*: a positivity check that
looks through containers at their concrete instances, and recursors that are
generated in official's shape and compared with the stream's by definitional
equality (§6.3).

### 1.1 con-ron and con-leche: what differs

A con-leche user should expect the same command line, the same exit codes and
the same verdict lines, with these exceptions:

* **The scheduler is a simple one.**  `--schedule` runs the commands
  `--schedule-commands` prints, at most `--jobs` at a time, one thread each, and
  reports the first failing module as con-leche does.  It keeps no log and has no
  memory budget: `--schedule-log` and `--schedule-memory` are usage errors
  (exit 3); its lines carry no status part, and there is no heartbeat
  (§2.1).
* **`olean-compare`**, the tool that compares an `.olean` read with a lean4export
  stream record by record, has no `--home`, `--reads` or `--reach` modes (§11).
* **The input is parsed on one thread** (§6.2).  con-leche parses a
  lean4export file and loads `.olean` modules in parallel; con-ron's store has one
  writer.  On a 61.6 GB export that is about 440 s against con-leche's 36 s.
* **con-ron may decline where con-leche accepts**: at a resource limit, such as a
  full handle table, it stops with exit 2 (its `Native` error), which the
  theorems say nothing about (§3, §6.5).  It never accepts where con-leche
  rejects.
* **Some messages are worded differently.**  The exit codes and the verdict
  lines agree, but the detail of a message can differ.  Where more than one
  axiom is behind an operation the checker computes with (§6.4), the two can name
  different ones, because con-ron's walk reads the same constants in another order.
* **`--constant` runs are outside the theorems**, flat or compared (§2.1, §3.4),
  as are `--trusted` runs (§2.1), as in con-leche.

## 2. Running it

### 2.1 Command line

```
con-ron [OPTIONS] [--] FILE.ndjson
con-ron [OPTIONS] --compare [--] CHALLENGE.ndjson SOLUTION.ndjson
con-ron [OPTIONS] --olean --search-path=DIRS [--] MODULE...
con-ron [OPTIONS] --check-graph --search-path=DIRS [--] MODULE...
con-ron [OPTIONS] --olean --module --search-path=DIRS [--] MODULE
con-ron [OPTIONS] --olean --modular --search-path=DIRS [--] MODULE
con-ron [OPTIONS] --olean --schedule[-OPT=V] --search-path=DIRS [--] MODULE
con-ron [OPTIONS] --olean --compare [--trusted-search-path=DIRS]
        --search-path=DIRS [--] CHALLENGE SOLUTION
con-ron [OPTIONS] --check-graph --compare [--trusted-search-path=DIRS]
        --search-path=DIRS [--] CHALLENGE SOLUTION
con-ron [OPTIONS] --olean --module|--modular|--schedule[-OPT=V]
        --compare [--trusted-search-path=DIRS] --search-path=DIRS
        [--] CHALLENGE SOLUTION
```

([the help text](https://github.com/leanprover/con-ron/blob/master/crates/con-ron/src/bin/con-ron.rs#L49-L118)).
Run with no arguments, `con-ron` prints the first four, con-leche's short
synopsis; a usage error prints its
message and a pointer to `--help`, and exits 3.

* **`--verified`** is the default, and the only mode the theorems cover.
* **`--trusted`** runs the same checker with con-leche's certification-only
  checks switched off.  It is faster, and an accept in this mode is outside
  the theorems.
* **`--jobs=<n>`** sets the number of worker threads for the check phase
  (§6.4).  The default is one per hardware thread, at most 16.  Each worker
  reserves 3 GiB of stack address space (`LEAN_STACK_SIZE_KB` KiB where that
  is set, as for a Lean binary), which counts against `ulimit -v`.
  The verdict, and the declaration a rejection names, are the same at every
  `n`.
* **`--max-nat-size=N`** sets the largest `Nat` numeral, in bytes, that the
  checker takes in, computes, or takes for a constructor application where a
  recursor needs one; a larger one rejects its declaration.  `N` is a
  decimal numeral (`_` allowed between digits), and the default is 134 217 728
  (128 MiB), the official kernel's.  The theorems hold at every value.
* **`--allow-axioms`** accepts every well-formed axiom, whatever it states, and
  treats it as an opaque constant whose value the checker does not know; `sorryAx`
  is one of these axioms.  It is for a caller that checks which axioms are allowed
  itself, such as a comparator: con-ron does not in this mode.  The accept line then
  names the flag after the mode and says whether the input declares non-standard
  axioms, but not which: `accepted 14 declarations, with non-standard axioms
  (--verified --allow-axioms)`.  An axiom at a name the checker computes with, or
  takes as pinned, is refused as without the flag, and a run whose computed
  operations depend on an axiom of the input is declined (§6.4).  The flag goes
  with every mode; the modular ones do not make this last check.  In a comparison it
  is the solution that may use axioms: the challenge's own stay holes, which the
  solution must fill.  What an accept shows of a declaration then depends on the axioms
  behind it (§3.6).  Default: off (`--no-allow-axioms`).
* **`--loop-partial-evaluation`** (default) and **`--no-loop-partial-evaluation`**:
  specialise recursors that fire repeatedly at the same parameters, motives and
  minor premises, as con-leche does (§5).  This speeds up proofs by reflection.
  The verdict should be the same either way.  The theorems hold with it and
  without it.
* **`--progress[=PACE]`** prints a heartbeat on stderr.  `PACE` is `N` (a line
  every `N` declarations checked, or `.olean` modules loaded; bare `--progress`
  is every one), `P%` (a line per `P` percent of a phase), or `Ss` (at the first
  item done once `S` seconds have passed).  Every phase says when it starts
  (`reading`, the `read:` lines of an `--olean` read with the time and the
  resident set, `parse done`, `checking`), and a check line names its
  declaration only when every check gets one.
* **`--`** ends the options: every argument after it is a file, whatever it is
  called, and only a `--help` before it is help.  The input is a regular file,
  read forward; a FIFO or a directory is exit 3.
* **`--olean`** reads the input from `.olean` files instead of a lean4export
  stream (§6.2): the arguments are root modules, checked with every constant of
  their import closure.  The theorems cover this path (§3.2), on one premise
  about the files: the file operations answer as one unchanging snapshot of the
  file system.
* **`--search-path=DIR[:DIR...]`** names the directories holding `.olean` trees,
  as `LEAN_PATH` lists them.  Every module is looked up in every directory, and a
  module in two places, or a missing, stray or split part, is exit 3.
* **`--olean-version=VERSION`** reads every `.olean` file as Lean `VERSION` wrote
  it (`4.37.0`, `4.37.0-rc1`, `4.38.0-nightly-2026-12-03`), in place of the version
  its header names; it goes with `--olean` and `--check-graph`, and `--schedule`
  passes it to every worker.  A file whose format version is not the one `VERSION`
  writes is exit 3: format 2 before 4.37.0 and before nightly-2026-11-18, format 4
  before 4.38.0 and before nightly-2026-12-09, format 5 otherwise.  A value of another shape, or the flag without `--olean` or
  `--check-graph`, is a usage error.  The main theorems' argument lists carry no
  `--olean-version`, as con-leche's do, so a run with it is outside them.
* **`--constant=NAME`** restricts `--olean` to this constant and what it mentions,
  as lean4export's arguments after `--` do.  It may be given more than once.
  Without it every constant of the closure is checked, whatever its name; unsafe
  and partial constants stay out, as lean4export leaves them out.  A run with
  `--constant` is outside the theorems.
* **`--compare`** checks a CHALLENGE with its axioms justified by a SOLUTION:
  two lean4export files, or with `--olean` two modules (their closures).  The
  solution is checked as any input is; then the challenge is checked as any
  input is, except that its axioms other than the built-in ones, and its
  declarations whose value uses `sorry` (each read as the axiom of its
  statement), are accepted when the solution holds a constant of the same name
  and type, up to the names of its level parameters, and everything that type
  reads is the same constant in both.  Both inputs are read into one store, so
  "the same" is a handle comparison.  The accept line counts the challenge's
  records and the justified ones, and one line names each justified record; an
  axiom the solution does not justify is a rejection with the reason (exit 1),
  and the solution's own failure is reported as `the solution S: …`.  With
  `--olean`, a theorem whose file says its value uses `sorryAx` is a hole, the
  challenge's closure is read from the trusted path alone and the solution's
  from the trusted path first, then the search path; `--constant=NAME` names
  declarations of the challenge module itself.  A solution whose closure holds
  the challenge is rejected.
* **`--trusted-search-path=DIR[:DIR...]`** (with `--compare`): where the
  challenge and all it imports must be; without it the search path is trusted.
* **`--check-graph`** reads only the headers of the roots' import closure (every
  kind of import) and checks its import graph: acyclic, every import on the search
  path, a numbering of the modules decreasing along every edge.  The accept is
  `graph: acyclic: N modules, E import edges` on stdout; a cycle is named by its
  modules (exit 1), and so is a module on no directory of the search path (exit 1).
  With `--compare` the graph is the closure of CHALLENGE and SOLUTION, `import all
  SOLUTION` added to CHALLENGE's header, CHALLENGE's own closure first walked
  through the trusted path alone.
* **`--module`** checks one module's own declarations alone (con-leche's worker):
  the module's three `.olean` parts against each other, what Lean loads for it
  (the header fixpoint, Lean's rule for a name two loaded modules store), its own
  records, and then the records of the modules it loads that its own records read
  (the reach), which are its context; only its own records are checked, against
  that context.  The accept counts its own records.  With `--compare` (CHALLENGE
  SOLUTION) it is the compare worker: CHALLENGE's worker with `import all
  SOLUTION` added to its header; a declaration of CHALLENGE that a loaded module
  stores must be that constant (a hole, theorem or opaque constant by its type, a
  definition with its value, an inductive type as it is, up to the names of level
  parameters), and the accept lists those copies.  `--trusted-search-path` with
  `--module` alone: the closure read from the trusted path first.
* **`--modular`** checks every module of the root's closure as `--module` does, in
  this one process: the graph check, then each module's worker from fresh start
  values, the modules on up to `--jobs` threads (one thread each); a line per
  module (`module M: …`), then `accepted N modules`, or the count of modules not
  accepted and the first of them in the graph's order, whose exit code the run's
  is.  Every module redoes its own reach, so it costs more than the flat `--olean`
  run of the same closure: on `Init` at `--jobs=1`, 425 G instructions against the
  flat run's 179 G (2.4×), at a peak resident set of 239 MB against 304 MB.
* **`--schedule-commands`** starts nothing: it prints on stdout, one per line and
  shell-quoted, the commands that check the root's closure: the `--check-graph`
  run, then one `--olean --module` run per module (`--jobs=N` only if given;
  `--schedule-order=graph` for the graph's order, the default a fixed shuffle;
  `--worker-stack-size=SIZE` prefixes each worker line with `LEAN_STACK_SIZE_KB`).
  The modular guarantee needs every one of them to exit 0 on one unchanged
  snapshot of the files.
* **`--schedule`** runs those commands itself: the graph check in its own
  process, then the `--module` workers as child processes of the same binary,
  each at `--jobs=1`, at most `--jobs=N` at a time, in the start order.  Each
  finished worker is a line on stdout (`[k/n]  t=…s  FAILED <verdict>  M` for a
  failure); at the end, each failing module's verdict and the last line of its
  stderr, then `accepted N modules, one worker each`, or `K of N modules not
  accepted; the first in the graph's order: M (<verdict>)`, whose code the run's
  is (`timeout`, `stack` and a signal are 3).  `--schedule-timeout=S` kills a
  worker after `S` seconds (verdict `timeout`), and `--worker-stack-size=SIZE`
  sets each worker's `LEAN_STACK_SIZE_KB`, which con-ron reads as the stack of its
  checking threads.  It is the simple scheduler: con-leche's log
  (`--schedule-log`) and memory budget (`--schedule-memory`) are usage errors,
  exit 3 (§1.1).

**Running a modular check.**  Two ways, both covered by the main theorems
(`main_modular_one` and `main_modular`, §3), and with `--compare` by their
compared forms:

1. **In one process:**
   `con-ron --olean --modular --jobs=N --search-path=DIRS -- ROOT`.
2. **One process per module**, by con-ron's own `--schedule` (above), or by any
   runner:

   ```
   con-ron --olean --schedule-commands --search-path=DIRS -- ROOT > cmds.txt
   sh -c "$(head -n 1 cmds.txt)"         # the graph check: must exit 0
   tail -n +2 cmds.txt | xargs -P N -d '\n' -I{} sh -c '{}'
   ```

   (or `tail -n +2 cmds.txt | parallel -j N`).  The guarantee needs every
   command to exit 0 on one unchanged snapshot of the files: nothing may
   rebuild the `.olean`s between the graph check and the last worker.  On
   `Init` the recipe reports an acyclic graph of 668 modules, and every worker
   exits 0.

### 2.2 Exit codes

The codes are con-leche's
([the table](https://github.com/leanprover/con-ron/blob/master/crates/con-ron/src/driver.rs#L18-L23)):

| exit | verdict line | meaning |
|---|---|---|
| 0 | `accepted N declarations` | every declaration checked; `N` counts the file's own declaration records (`--compare`: `accepted N declarations, K axioms justified by the solution S (M declarations accepted)`, then one line per justified record; `--module`: the module's own records; `--modular`: `accepted N modules`; `--schedule`: `accepted N modules, one worker each`; `--check-graph`: `graph: acyclic: N modules, E import edges`; with `--allow-axioms`, `, with non-standard axioms` or `, without non-standard axioms` before the mode) |
| 1 | `rejected` | a declaration is invalid (one that uses a `sorryAx` which no earlier record declares included), or the export does not follow its format (the line says which file and line): a line is not JSON or not one of the format's records, it uses an index that no earlier line defines or one an earlier line defines, or a string in it is not Unicode text (bytes that are not UTF-8, or an escaped surrogate without its pair); or a string a `.olean` read needs is not UTF-8 (the line names the module) |
| 2 | `declined` | the input uses something the checker does not support, and says what: a non-standard axiom without `--allow-axioms`, for instance |
| 3 | error | bad usage (con-leche's scheduler log and memory settings included, §2.1), missing or unreadable input, a malformed `.olean` file, or an internal failure |

A `--modular` or `--schedule` run's code is that of the first module, in the
graph's order, whose worker did not answer 0; each module's own line says why.

Running out of memory is none of these: the process aborts, as Rust does on
a failed allocation.

Every name and raw string a message prints comes from the input, so it is
printed through one rendering, con-leche's
([`render` in `kernel/name.rs`](https://github.com/leanprover/con-ron/blob/master/crates/con-ron-core/src/kernel/name.rs#L633-L645)).
An identifier-shaped name component prints bare (`Nat.add_comm`, `α₁.ℕ`);
any other is wrapped in `«…»` (`x.«3»`, `«a.b»`), with `\` doubled and with
`»` and every control, format and separator character other than the ASCII
space written as `\u{XXXX}`.  A raw string field (a `safety` value, a
quotient kind, an unknown command-line option) prints the same way between
`"`…`"`, and a rendering longer than 512 characters ends in
`…[N more characters]`.  No input can move the cursor, recolour the terminal
or start a line of the output, such as a GitHub Actions `::error::` command.

### 2.3 Building

`flake.nix` pins Aeneas, which pins the Charon it needs, which pins the Rust
nightly it needs
([`flake.nix`](https://github.com/leanprover/con-ron/blob/master/flake.nix#L5-L29)).
Lean comes from `elan`, at con-leche's version (`proof/lean-toolchain`).

```
nix develop                        # cargo, charon, aeneas on PATH (or: direnv allow)
cargo build --release              # target/release/con-ron
scripts/link-lake-packages.sh      # proof/.lake/packages -> the shared _tmp/lake-packages-<tag>, once
cd proof && lake exe cache get     # fetches Aeneas, con-leche, Mathlib and Mathlib's oleans
lake build                         # builds the Aeneas library, the model, both theorems and the main theorems
```

The theorems live in three library targets, `ConRonBridge` (Theorem 1),
`ConRonRefine2` (Theorem 2) and `ConRonMainTheorem` (the main theorems and
their proofs, §11); all three are default targets, so the plain `lake build`
above checks them.

The global allocator is a build-time choice: mimalloc by default,
`--no-default-features` for the system `malloc`, and `--no-default-features
--features jemalloc` for jemalloc.  `con-ron --help` names the one a binary
was built with.

## 3. What is proved

The main theorems are in
[`proof/ConRon/MainTheorem.lean`](https://github.com/leanprover/con-ron/blob/master/proof/ConRon/MainTheorem.lean#L11-L109).
They are con-leche's main theorems
([`ConLeche/MainTheorem.lean`](https://github.com/leanprover/con-leche/blob/master/ConLeche/MainTheorem.lean)),
under the same names and in the same order, and each says word for word what
con-leche's says, about con-ron's binary.  The one change is the premise that
the binary ran: where con-leche writes `ModelIO.CanGive (Driver.runArgs args)
fs 0`, con-ron writes `ConRon.CanGive args fs 0`.  The ten depend on
con-leche's axioms `propext`, `Classical.choice` and `Quot.sound` and on
nothing else: no `sorry`, no `native_decide`.  A `#guard_msgs` check at the
end of the file keeps it that way.  The embedded pin text is an opaque
constant in the model (§8.1): the theorems hold whatever its content is.

**A lean4export file**
([`main_json_model`, `main_no_False`, `main_compare_json_model`](https://github.com/leanprover/con-ron/blob/master/proof/ConRon/MainTheorem.lean#L122-L150)):

```lean
theorem main_json_model (V : Type w) [SetTheory V] {file : String} {fs : FS}
    (h : ConRon.CanGive ["--", file] fs 0) :
    ∃ b r, fs.file file = some b ∧ parseChunks [b] = .ok r ∧
      ∃ model, IsModel V model (· ∈ constantsOf r.decls.toList)

theorem main_no_False (V : Type w) [ConLeche.SetTheory V] {file : String} {fs : FS}
    {b : ByteArray}
    (h : ConRon.CanGive ["--", file] fs 0) (hb : fs.file file = some b)
    (hF : jsonWithTheoremFalse [b]) : False

theorem main_compare_json_model (V : Type w) [ConLeche.SetTheory V] {c s : String} {fs : FS}
    (h : ConRon.CanGive ["--compare", "--", c, s] fs 0) :
    ∃ bC rC, fs.file c = some bC ∧ parseChunks [bC] = .ok rC ∧
      ∃ model, IsModel V model (· ∈ constantsOf rC.decls.toList)
```

In words: if con-ron exits 0 on a file, the file is there, it parses, and its constants
have a model in every set theory `V`: one set per constant and list of
universe levels, every constant a member of what its type denotes, every
definition what its value denotes, every recursor computing by its rules
(con-leche's `IsModel`).  So the file declares no theorem whose type is
`False`.  With `--compare`, the same holds of the challenge `c`, its holes
and axioms justified by the solution `s`.

**The `.olean` modes**
([`main_oleans` … `main_modular_one`](https://github.com/leanprover/con-ron/blob/master/proof/ConRon/MainTheorem.lean#L165-L234)):

```lean
theorem main_oleans (V : Type w) [SetTheory V] {dirs root : String} {r : Name} {fs : FS}
    (hr : Olean.parseModName root = some r)
    (h : ConRon.CanGive ["--olean", "--search-path=" ++ dirs, "--", root] fs 0) :
    (∀ m, Olean.InClosure (Driver.searchPathOf dirs) fs #[r] m →
      ∃ d, Olean.ViewOf (Driver.searchPathOf dirs) fs m d) ∧
    ∃ model, IsModel V model (Olean.closureConstants (Driver.searchPathOf dirs) fs #[r])

theorem main_compare_model (V : Type w) [SetTheory V] {T D c s : String} {C S : Name} {fs : FS}
    (hc : Olean.parseModName c = some C) (hs : Olean.parseModName s = some S)
    (h : ConRon.CanGive ["--olean", "--compare", "--trusted-search-path=" ++ T,
      "--search-path=" ++ D, "--", c, s] fs 0) :
    ∀ fs', FS.AgreeUnder (Driver.trustedOr (Driver.searchPathOf T) (Driver.searchPathOf D)) fs fs' →
      (∀ m, Olean.InClosure (Driver.trustedOr (Driver.searchPathOf T) (Driver.searchPathOf D)) fs'
        #[C] m → ∃ d, Olean.ViewOf
          (Driver.trustedOr (Driver.searchPathOf T) (Driver.searchPathOf D)) fs' m d) ∧
      ∃ model, IsModel V model (Olean.closureConstants
        (Driver.trustedOr (Driver.searchPathOf T) (Driver.searchPathOf D)) fs' #[C])

theorem main_modular (V : Type w) [SetTheory V] {dirs root : String} {r : Name} {fs : FS}
    (hr : Olean.parseModName root = some r)
    (h : ConRon.CanGive ["--check-graph", "--search-path=" ++ dirs, "--", root] fs 0)
    (hwork : ∀ m', Olean.HdrClosure (Driver.searchPathOf dirs) fs [r] m' → ∃ root',
      Olean.parseModName root' = some m' ∧
        ConRon.CanGive ["--olean", "--module", "--search-path=" ++ dirs, "--", root'] fs 0) :
    (∀ m, Olean.InClosure (Driver.searchPathOf dirs) fs #[r] m →
      ∃ d, Olean.ViewOf (Driver.searchPathOf dirs) fs m d) ∧
    (∀ m m' p, Olean.InClosure (Driver.searchPathOf dirs) fs #[r] m →
      Olean.Loads (Driver.searchPathOf dirs) fs m m' p →
      ∃ d, Olean.PartOf (Driver.searchPathOf dirs) fs m' p d) ∧
    ∃ model : Name → (Name → List Nat → V),
      (∀ m, Olean.InClosure (Driver.searchPathOf dirs) fs #[r] m →
        IsModel V (model m) (Olean.moduleConstants (Driver.searchPathOf dirs) fs m)) ∧
      (∀ m n m', Olean.InClosure (Driver.searchPathOf dirs) fs #[r] m →
        Olean.Sees (Driver.searchPathOf dirs) fs m n m' → model m n = model m' n)

theorem main_modular_one (V : Type w) [SetTheory V] {dirs root : String} {r : Name} {fs : FS}
    (hr : Olean.parseModName root = some r)
    (h : ConRon.CanGive ["--olean", "--modular", "--search-path=" ++ dirs, "--", root] fs 0) :
    -- the family of `main_modular`
```

`main_oleans`: every module of an accepted module's import closure decodes by
con-leche's specification of the format (its view, `ViewOf`; nothing about the
decoder that reads them), and the constants of those modules
(`closureConstants`) have a model.  A module whose files the specification
does not decode is not a module without constants: the run reads every
theorem's value of the closure, the ones no check reads included
(`records::read_other_values`), and fails where one does not decode.  `main_compare_model`: an
accepted comparison's challenge closure, read through the challenge's
directories, has a model on every snapshot that agrees with the run's there,
so the verdict depends on nothing else on the file system.  `main_modular` is
the modular check: if the graph check of the root exits 0, and so does an
`--olean --module` run at every module of the closure of the headers (the
commands `--schedule-commands` prints and `--schedule` runs), then every
module of the closure has its view, every part a module of it loads
(`Loads`) decodes (`PartOf`), every module of the closure has a model of its
own constants, and the models agree on what the modules see of each other.  `main_modular_one` says the same of
one `--olean --modular` process.

**The compared modular runs**
([`main_modular_compare`, `main_modular_compare_one`, `main_modular_compare_no_False`](https://github.com/leanprover/con-ron/blob/master/proof/ConRon/MainTheorem.lean#L244-L310))
give `main_modular`'s views, parts and family for the challenge's closure, read through the
challenge's directories, when every command `--schedule-commands --compare`
prints exits 0 (the compared graph check, a worker at every module but the
challenge, the compare worker at the challenge), or one `--olean --modular
--compare` process does; and they give that the challenge module then holds
no constant of type `False`.

**`ConRon.CanGive`**
([def](https://github.com/leanprover/con-ron/blob/master/proof/ConRon/MainTheorem/Model.lean#L419-L422)):

```lean
def CanGive (args : List String) (fs : ConLeche.FS) (c : UInt8) : Prop :=
  ∃ (argv : alloc.vec.Vec (alloc.vec.Vec Std.U32)) (o o' : Model.Tape) (c' : Std.U8),
    ArgvOf argv args ∧ driver.cli.run_args (Model.snapshotIo fs) o argv = ok (c', o') ∧
      c'.val = c.toNat
```

`c` is an exit code of con-ron on the argument list `args` and the files
`fs` when the Aeneas model of the binary's driver, `driver::cli::run_args`,
returns `c` on `args` (as code points, `ArgvOf`) at the model instance
`Model.snapshotIo fs` of the trait `CheckerIo` (con-leche's class
`CheckerIO` ported as a Rust trait, DESIGN.md §3.9), from some oracle `o`.
The model is con-ron's `ModelIO`: its file operations answer from `fs`; what
its escapes answer (the help, the hardware thread count, the scheduler, the
copies' error) and the worker map's claims are the oracle's, so the theorems
hold whatever they answer; it prints nothing.  That it answers as `fs` at
every state (`AnswersAs`), that its worker map keeps the pool's contract
(`PoolSound`) and that its code map, the threads of `--olean --modular`,
answers each module's own exit code (`CodesSound`) are theorems
(`snapshotIo_answersAs`, `snapshotIo_poolSound`, `snapshotIo_codesSound`):
the walks are proved at every instance with the three, `CanGiveConforming`.
The binary runs `run_args` at its own instance, `std_io::StdIo`; that a run
of it is one of the model's is §3.1.

**The composition.**  Each main theorem is proved in three steps:

1. **the driver walk** (`proof/ConRon/MainTheorem/*.lean`): an exit 0 of
   `run_args` at the theorem's argument list is taken apart, one lemma per
   driver function, down to the verified calls it made, in order: the
   argument parse bridged to con-leche's own helpers (`parseModName`,
   `searchPathOf`, `trustedOr`), the reads to the snapshot, every stage's
   `Ok`;
2. **the staged lemmas**
   ([`proof/ConRon/MainTheorem/Stages.lean`](https://github.com/leanprover/con-ron/blob/master/proof/ConRon/MainTheorem/Stages.lean#L29-L99),
   below and §3.2–§3.5): one premise per verified call, concluding that
   con-leche's pure checker accepts what the Rust checked; inside them
   **Theorem 2** (§7.4: the Rust refines the twin, stage by stage) and
   **Theorem 1** (§7.3: the twin refines con-leche's pure checker
   `checkDeclsPure`);
3. **con-leche**: `MainTheorem/Conclusions.lean` turns the pure accept into
   the conclusion in con-leche's words, with con-leche's own theorems
   (`model_exists`, `solution_model_exists`, `closure_sees_isModel`, …).

The theorems are **partial correctness**.  The Rust has one error kind
con-leche does not, `Native` (§6.5), raised at resource limits such as a full
handle table; it always ends the run with a nonzero code, so the theorems say
nothing about such a run.  con-ron may decline where con-leche accepts, but it
never accepts where con-leche rejects.

One part is proved total: the line scanner returns on every line, from any
position, on any buffer at least two bytes short of the address space (which
every Rust slice is), so on every line its answer is con-leche's
([`scan_line_fwd_total`](https://github.com/leanprover/con-ron/blob/master/proof/ConRon/Refine2/Frontend/Scan/Total.lean#L1120-L1124)
and [`scan_line_fwd_agrees`](https://github.com/leanprover/con-ron/blob/master/proof/ConRon/Refine2/Frontend/Scan/Total.lean#L1129-L1135)).

**The staged lemma of a lean4export file**
([`no_False_declaration`](https://github.com/leanprover/con-ron/blob/master/proof/ConRon/MainTheorem/Stages.lean#L677-L704)),
which `main_no_False` is proved from, with the implicit arguments left out:

```lean
theorem ConRon.MainTheorem.Stages.no_False_declaration (V : Type w) [ConLeche.SetTheory V]
    (hfalse : ConLeche.jsonWithTheoremFalse (absChunks chunks))
    (h1 : arena.pins.intern_reserved_pins emptyTier startState = ok (.Ok (), st1))
    (h2 : frontend.prelude.builtin_prelude_e emptyTier st1 = ok (.Ok pre, st2))
    (hreads : ReadsAs sinst src chunks.val)
    (h3 : frontend.export_c.parse_source sinst emptyTier st2 src = ok (.Ok r, st3, src'))
    (h4 : frontend.prepare.prepare_d DeclUsedConsts.Insts… emptyTier st3 pre r.decls ()
      = ok (.Ok prepared, st4))
    (hpins : kernel.pins_decode.decode pinText = ok (.Ok pins))
    (h5 : arena.checker.intern_all_pins emptyTier st4 pins cfg = ok (.Ok ipins, st5))
    (hcfg : cfg.allow_axioms = false)
    (h6 : (do
        let e ← arena.stream_index.stream_index_empty
        arena.stream_index.build_index emptyTier st5 e prepared.decls 0#usize) = ok (.Ok ix, st6))
    (h7 : arena.checker.freeze_tier st6.store ix = ok (tier, frozen))
    (h8 : ParallelAll prepared.decls.length (arena.checker.worker_state st6.pins)
      (jobStep tier .Verified ipins prepared.decls)) :
    False
```

Each premise says that one extracted Rust function, run on the state the
previous one left, returned `Ok`; the first starts from `startState`, the
value of `AState::empty()`, and every step is handed `emptyTier`, the value of
`PersTier::empty()`.  These are the calls of the verified driver's
[`check_main`](https://github.com/leanprover/con-ron/blob/master/crates/con-ron-core/src/driver/check_main.rs#L645-L726),
each marked `// ConRon.MainTheorem.Stages: hᵢ` there, and the walk
`check_main_zero` proves that an exit 0 made them.  `hreads` says that the
chunk source handed out `chunks`, each nonempty, then an empty one; the walk
proves it of the positional reads over the snapshot.  `hpins` holds at every
pin text, as con-leche's theorems hold at every pin list; the main theorems
apply it at the embedded `PINS_TEXT`, which is what the driver decodes (an
opaque constant of the model, §8.1).  `cfg` is the run's configuration
([`Config`](https://github.com/leanprover/con-ron/blob/master/crates/con-ron-core/src/arena/config.rs#L18-L34)):
the lemma holds at every maximum `Nat` size, with and without the partial
evaluation of loops, and for a run that allows no axioms
(`hcfg`).  `h6`, `h7` and `h8` are the check phase: the stream's index, the
frozen tier, and the worker map's accept, `ParallelAll`: lists of record
positions, one per worker, that together cover every record, each in
increasing order, each worker's fold of the verified `run_job` over its list
accepting.  `model_exists`
([here](https://github.com/leanprover/con-ron/blob/master/proof/ConRon/MainTheorem/Stages.lean#L628-L654))
takes the same premises without `hfalse` and concludes

```lean
    ∃ env, RustDenotes prepared.decls st6 env ∧ Nonempty (ConLeche.Model.EnvModel V env)
```

where
[`RustDenotes`](https://github.com/leanprover/con-ron/blob/master/proof/ConRon/MainTheorem/Stages.lean#L519-L523)
says that the records the Rust checked, read in a twin state related to the
Rust's final state, denote a con-leche stream, and that `env` is that stream's
environment.  The statement goes through the twin because the Rust store is
related to the twin's by a relation, not mapped by a function (§7.4).  The
prelude's bytes are not a premise: con-leche's `preparePrelude` puts the
prelude's declarations into the checked stream, so soundness holds whatever
the prelude parses to.

### 3.1 What a run of the binary must satisfy

`ConRon.CanGive args fs c` is an exit code of the extracted `driver::cli::run_args` at ONE
instance of the trait `CheckerIo`: the model
[`Model.snapshotIo fs`](https://github.com/leanprover/con-ron/blob/master/proof/ConRon/MainTheorem/Model.lean),
con-ron's counterpart of con-leche's `ModelIO`, run from some oracle.  Its file operations
answer from the snapshot `fs` and fail where `fs` has no answer or the path is not a
well-formed string; every escape that answers a value takes the oracle's answer, so any value
is possible; the worker map folds each job over the claims the oracle picks; the code map runs
every job; a notification does nothing.  That this model answers as `fs` at every state
(`AnswersAs`) and keeps the two maps' contracts (`PoolSound`, `CodesSound`) are theorems, the
premises the walks of the driver are proved from.

That a run of the binary is one of the model's is assumed, not proved, as con-leche assumes it
of its own binary in the module doc of
[`ConLeche/Frontend/CheckerIO.lean`](https://github.com/leanprover/con-leche/blob/master/ConLeche/Frontend/CheckerIO.lean);
this section is that doc's counterpart, and the module doc of `MainTheorem.lean` states it in
full.  The assumption is about the run: only the calls it performs.  The binary's instance is
[`std_io::StdIo`](https://github.com/leanprover/con-ron/blob/master/crates/con-ron/src/std_io.rs#L1-L12),
and its `main` is
[`bin/con-ron.rs`](https://github.com/leanprover/con-ron/blob/master/crates/con-ron/src/bin/con-ron.rs#L152-L189).

| what a run that exits 0 must satisfy | why the binary does |
|---|---|
| **(1) The file operations it performs answer as one snapshot `fs`**: does the path exist, is it a directory, its real path, its bytes, a byte range of it, its size — the snapshot's value where it has one, a failure where it has none | The operations are the standard library's calls over the files.  A path is opened once and read through that handle while it stays open (at most 256 are), every byte range up to where a read finds the end (not the size the metadata reports).  A size is checked against where the contents end (a `/proc` file reports 0).  A path with a code point that is not a character fails, and so does a real path that is not valid UTF-8.  What is assumed is that the files do not change during the run.  The Rust's spelling of a module's file is upstream's `modFile`: both append the module's names to the directory with a `/` (upstream's `joinName`), which is not yet proved here.  For the theorems about several processes (`main_modular`, `main_modular_compare`, `main_modular_compare_no_False`) the snapshot is one across all of them, as con-leche's scheduler assumes |
| **(2) The escapes and notifications write no file a check reads and do not end the process**: `print_help`, `hardware_jobs`, `run_schedule`, `keep_heap`, `keep_solution`, `worker_copies`, every output line and every heartbeat | They print, count threads, run the scheduler (whose workers only read), and keep what the run built until the exit.  The model takes every answer from the oracle, so every answer is covered.  `worker_copies` is the one `&self` escape that answers a value (it runs inside the code map, where the instance is shared): the model's answer is the oracle's function of the arguments, which the binary's, deterministic in them, is; and it can only turn an accept into a failure |
| **(3) The two maps' actual runs are an oracle's**: the worker map's workers each ran from the job's first state over the positions they claimed, in increasing order, every position claimed, `Ok` only when every step was (`ParallelAll`); the code map ran every module's step and answered their codes in order | `pool::parallel_all`'s control flow (§8.2's pool row); the code map runs at least one thread, each module's thread stores its code at the module's position, and a thread that dies is a failure |
| **`main` does what it says**: the arguments as code points, `run_args` on the checking thread at `StdIo`, the flush, and the exit with `run_args`'s code | `main` is plumbing.  An argument that is not UTF-8, a failed flush, or a panic on the checking thread is exit 3, never 0 |
| **(4) The translator, the compiler and the standard library** model and run the code as written | §8 |

The argument is con-leche's: the driver is the same code at both instances; at each file
operation the run performs the binary's answer is, by (1) and (2), the model's; at each escape
the binary's answer is some value, and an oracle gives it; at each map, by (3), an oracle's
claims give the binary's answer; so by induction along the run an exit 0 of the binary is one of
the model's, and the theorems hold of it.  Two things differ from con-leche: the
non-determinism is an oracle in the instance's state (Aeneas models a trait method as a
function), and the stream is read by positional reads where con-leche reads a handle forward.

A run with `--trusted` or `--constant` is outside the theorems, whose
argument lists have neither, and so it is in con-leche.  §3.6 has the theorems
about runs with `--allow-axioms`; none covers that flag with the modular modes, as in
con-leche.  `--olean --schedule`
has no main theorem of its own: it runs exactly the commands
`--schedule-commands` prints, and its accept means each of them exited 0,
which is `main_modular`'s premise.

### 3.2 The `.olean` path

`main_oleans` is proved from the `--olean` staged lemmas,
[`no_False_oleans`](https://github.com/leanprover/con-ron/blob/master/proof/ConRon/MainTheorem/Stages.lean#L841-L883)
and
[`model_exists_oleans`](https://github.com/leanprover/con-ron/blob/master/proof/ConRon/MainTheorem/Stages.lean#L892-L926),
on the same three axioms.  They take the calls of §3's staged lemma with the stream's two
replaced by the `.olean` reader's: `hroots`, the roots' names interned one by
one, and `h3`, the whole read of their import closure.  Soundness, with the
implicit arguments, the pass over the values no check reads (`hvc`, `hother`)
and the unchanged premises `h5`…`h7` left out:

```lean
theorem ConRon.MainTheorem.Stages.no_False_oleans (V : Type w) [ConLeche.SetTheory V]
    (hcl : ConLeche.Frontend.Olean.InClosure (absSearchPath dirs) F
      (names.map ConRon.Refine.absName).toArray m)
    (hv : ConLeche.Frontend.Olean.ViewOf (absSearchPath dirs) F m d)
    (hmem : c ∈ d.constants) (hk : c.kind = .thm v all)
    (hty : c.type = .const ConLeche.falseName [])
    (h1 : arena.pins.intern_reserved_pins emptyTier startState = ok (.Ok (), st1))
    (h2 : frontend.prelude.builtin_prelude_e emptyTier st1 = ok (.Ok pre, st2))
    (hroots : InternRoots emptyTier st2 names roots.val stR)
    (hsnap : SnapshotOf finst fsv F)
    (h3 : frontend.olean.records.read_oleans finst fsv emptyTier stR.store
      ⟨dirs, alloc.vec.Vec.new _, none⟩ roots none false false = ok (.Ok rd, store3))
    (h4 : frontend.prepare.prepare_d OleanRead.Insts… emptyTier { stR with store := store3 } pre
      rd.decls rd = ok (.Ok prepared, st4))
    …
    (h8 : ParallelAll prepared.decls.length (oleanWorkerInit st6.pins)
      (oleanJobStep finst fsv tier .Verified ipins prepared.decls rd.pins rd.values
        ⟨dirs, alloc.vec.Vec.new _, none⟩)) :
    False
```

The read is the flat one: the search path `dirs` with no fallback
(`⟨dirs, alloc.vec.Vec.new _, none⟩`, a `files::Roots` with no `--olean-version`), and neither `lenient` nor
`homes`, the two flags only a compared run sets.

In words: if, in the files `F`, a module of the roots' import closure holds a
theorem whose type is `False`, then the binary's calls cannot all succeed.
The closure and the module's contents are con-leche's specification of the
format (`InClosure`, `ViewOf`), not anything about the fast decoder that
reads them.  The reader leaves a theorem's value in its file: the record holds
a reference, and the theorem's job (`olean_job`) reads the value into its own
scratch tier and checks the theorem with it.  The jobs take only the reader's
pins and the values' modules (`rd.pins`, `rd.values`); the merged constants, read
last by the preparation, are freed before the check.  `model_exists_oleans` takes the
same premises without `hcl` … `hty` and concludes as `model_exists` does, at
`RustDenotesFilled`: the records' stream with each reference replaced by a value
(con-leche states no model theorem for `--olean`).

The one new trust premise is
[`hsnap : SnapshotOf finst fsv F`](https://github.com/leanprover/con-ron/blob/master/proof/ConRon/MainTheorem/Stages.lean#L210-L223):
every answer the file operations give (does the path exist, is it a
directory, its real path, its bytes, a byte range of it, its size) is the
answer of one snapshot `F` of the file system, at the paths the reader asks:
a module's file or directory below a search-path directory, or a search-path
directory itself.  A failed operation claims nothing, because it gives no
accept.  So the theorems assume that the files do not change during the run
and that the driver's operations over `std` (`olean_fs::StdFs`) read what is on
disk; the reader itself, from the search for a module's files to the records
it hands to the rest of the pipeline, is verified.  A run with `--constant`
is outside the theorems.

§8 lists everything else that must hold for the theorems to describe the
binary: the translator, the compiler, and the hand-written models of what
Aeneas cannot translate.

### 3.3 The compared run

`--compare -- C S` checks a challenge file `C` whose axioms, and whose
definitions, theorems and opaque constants with a `sorryAx` in their value,
are justified by a solution file `S`.  Both files are parsed into one store;
`S` is checked as any input; then each of `C`'s prepared records with a hole
becomes the axiom of its statement (`justify::side_records`), and the
challenge's jobs run with the solution (`justify::solution_of`, `run_job` at
`Some(&sol)`).  An axiom is accepted when `S` holds a constant of its name and
statement, up to a renaming of the level parameters, and everything its type
reads is the same constant in both files up to that renaming (con-leche's
`Solution.justifies`).  `main_compare_json_model` is proved from two staged lemmas,
[`model_exists_compare`](https://github.com/leanprover/con-ron/blob/master/proof/ConRon/MainTheorem/Stages.lean#L1296-L1344)
and
[`no_False_compare`](https://github.com/leanprover/con-ron/blob/master/proof/ConRon/MainTheorem/Stages.lean#L1370-L1419),
on the same three axioms.  Their premises are the calls of the verified
driver's `compare_json::compare_json`, one each, in its order (the module note
of §4b in `MainTheorem/Stages.lean` maps each to its call): §3's calls, with a second `parse_source` (`h3S`, the solution's file, into the
same store), the challenge's copy of the prelude (`hdup`), the solution's
preparation and check phase (`h4S`, `h6S`…`h8S`), then the challenge's
preparation from the state the solution's phase hands back (`h4`), the look for a
use of a `sorryAx` that the challenge does not declare, which is no hole
(`hsorry`), its side records (`hside`), the solution (`hsol`), the configuration
of a challenge, which installs no axiom of its input (`hinst`), and the
challenge's check phase at the solution (`h6`…`h8`, its step `jobStepSol …
(some sol)`).

The conclusions are about the challenge alone, as con-leche's
`main_compare_json_model`: `model_exists_compare` concludes

```lean
    ∃ env, RustDenotes recsC st10 env ∧ Nonempty (ConLeche.Model.EnvModel V env)
```

where `recsC` are the records the challenge's check phase checks (`C`'s
prepared records, each hole the axiom of its statement); `no_False_compare`
says that if `C`'s bytes declare a theorem of type `False`, the calls cannot
all succeed, whatever `S` is.  The solution's run is a premise like any other
call; nothing is concluded about `S`.

Theorem 1 states both accepts as con-leche's specification does
([`stagesC_accept`](https://github.com/leanprover/con-ron/blob/master/proof/ConRon/Bridge/Compare/Stages.lean#L155-L193)):
`checkDeclsPure` accepts the solution, and `checkChallengePure` the challenge with
it.  The two check phases are one theorem (§7.3), at no solution and at `S`.
con-leche's `solution_model_exists` gives the model.  The specification asks that
every constant reachable from what a justified type reads be shared, in no
particular order, so the order and the fuel of the twin's walk play no part: an
accepting walk leaves a closed set of shared names that covers what the type reads
([`justifyWhy_run`](https://github.com/leanprover/con-ron/blob/master/proof/ConRon/Bridge/Compare/Cone.lean#L270-L275)).

### 3.4 The compared `.olean` run

`--olean --compare -- C S` reads the challenge module `C`'s import closure at
the challenge's lookup (the trusted path when there is one) and the solution
`S`'s at the solution's, and checks them as §3.3 does, after reading each
theorem the challenge's file marks as a hole as the axiom of its statement
(`compare::hole_records`).  Its two theorems,
[`no_False_oleans_compare`](https://github.com/leanprover/con-ron/blob/master/proof/ConRon/MainTheorem/Stages.lean#L1677-L1759)
and
[`model_exists_oleans_compare`](https://github.com/leanprover/con-ron/blob/master/proof/ConRon/MainTheorem/Stages.lean#L1765-L1840),
take the premises of §3.2 with the one read replaced by the compared run's
calls (the names `C` and `S` interned, the challenge's read with its homes,
its preparation and holes, the solution's read, preparation and check phase,
the side records, the solution, the challenge's check phase at it), and
conclude about the challenge alone: no module of `C`'s closure, read by the
specification through the challenge's lookup, holds a theorem of type
`False`; and the challenge's checked records, each reference replaced by a
value, have an environment with a model.  Both reads are at `constants =
none`, so a run with `--constant` is outside the theorems; the driver's own
rejections (a foreign `--constant`, a solution whose closure holds the
challenge) end the run before the theorems' calls and claim nothing.

### 3.5 The modular runs

`--check-graph`, `--olean --module` and `--olean --modular` check a closure
module by module, as con-leche's modular theorem (`main_modular`,
`main_modular_one`) states it.  The graph check (`graph::check_graph`)
reads the headers of the roots' closure and checks the import graph acyclic;
each module's worker (`worker::check_module`, one process per module under
`--olean --module`, all of them in one process under `--olean --modular`,
each from fresh start values) reads what Lean loads for the module, its own
records and the context the reach takes from the loaded modules, and checks
the own records against the context.
[`model_modular`](https://github.com/leanprover/con-ron/blob/master/proof/ConRon/MainTheorem/Stages.lean#L2689-L2743)
takes one premise per call of the graph check and, for every module of the
headers' closure, one per call of its worker, all on one snapshot `F` of the
files (`SnapshotOf`), and concludes con-leche's family of models over the
files: every module of the closure of the root, by the specification
(`InClosure`), has its view and decodes at every part a module of it loads,
has a model of its constants (`moduleConstants`), and the
models agree on what the modules see of each other (`Sees`).  Its proof is
Theorem 2 per call, Theorem 1 of the graph (`graphStage_run`) and of each
worker (`workerStage_run`: the twin's accepted worker is con-leche's
`WorkerAccepted`), and con-leche's `closure_sees_isModel`.

`--olean --schedule` (`crate::modular::schedule` and `crate::schedule`,
unverified, as con-leche's scheduler is) adds nothing to prove: it runs the graph check, then exactly the worker
commands `--schedule-commands` prints, and its accept means every one of
them exited 0, which is what `model_modular`'s premises ask for.

The worker's Theorem 1 relates each of its phases to con-leche's: the home
(`homeHyp_holds`, con-leche's `LoadOf` and `checkViews`), the reads
(`workerReads_run`), the own records, the roots and the holes, the reach
(`ReachRunHyp`), the copies, and the check phase from `start`
(`pooledOleanAcceptsFrom_bridge`: a `PureRun` of the own records from the
context's environment).  The reach's flags are inferred after the worker's
freeze, on the frozen index (`inferFlags_run`), at the default maximum `Nat`
size as in con-leche (`flags_state`); con-leche states its reach
over any sound inference (`reachWith`, `FlagsOk`), and con-ron's is the
classical `soundFlags`, whose accept is what the twin's inference
establishes.

`--modular --compare` and `--module --compare` check a challenge `C` with
its solution `S` loaded whole (`import all S` added to `C`'s header):
[`model_modular_compare`](https://github.com/leanprover/con-ron/blob/master/proof/ConRon/MainTheorem/Stages.lean#L2749-L2856) and
[`no_False_modular_compare`](https://github.com/leanprover/con-ron/blob/master/proof/ConRon/MainTheorem/Stages.lean#L2863-L2947) take the compared
graph check's calls, a plain worker's at every module but `C` and the
compare worker's at `C` (with the compare worker's walk of `C`'s closure
through the trusted path, `compare_module::chal_walk`), and conclude
con-leche's `compare_sees_isModel` and `compare_no_False` about the
challenge's closure through its own directories.  The first is
`compare_sees_isModel_files`, upstream's proof with one premise in another
form: upstream asks for the run of the challenge's walk in con-leche's IO
model, con-ron's Theorem 1 of the graph check gives its facts, and the proof
uses the walk only to read a module's files through the trusted path as the
solution's lookup reads them.

### 3.6 Runs that allow axioms

An axiom of the input can be false, so an input accepted with `--allow-axioms`
need not have a model as a whole.  con-leche's theorems about such runs speak of
each declaration and the axioms it depends on, which are those that Lean's
`#print axioms` lists, and con-ron has the same statements about its own runs
([`MainTheorem.lean`](https://github.com/leanprover/con-ron/blob/master/proof/ConRon/MainTheorem.lean#L327-L375)):

```lean
theorem main_json_withAxioms (V : Type w) [SetTheory V] {file : String} {fs : FS}
    (h : ConRon.CanGive ["--allow-axioms", "--", file] fs 0) :
    ∃ b r, fs.file file = some b ∧ parseChunks [b] = .ok r ∧
      ∃ model, IsModelWithAxioms V model (· ∈ r.decls.toList)
```

`IsModelWithAxioms` says that a declaration holds in the model if the type of
every non-standard axiom it depends on is non-empty there.  Such an axiom is
assumed to have some value, and nothing else is assumed of it.  An input whose
non-standard axioms all have non-empty types has a model in the sense of
`main_json_model`, and of a declaration that uses `sorryAx` nothing is claimed.

* `main_oleans_withAxioms` is the same for the closure of an `.olean` run.
* `main_compare_json_solved` and `main_compare_solved` are about a comparison
  (`IsModelOfSolved`): the solution has a model as far as its axioms allow, and a
  declaration of the challenge holds if the axioms behind the holes it depends on
  have non-empty types in the solution's model.

The proofs use the walks and stages of the runs without the flag.  What is new is
the axioms' check after each check phase (§6.4), which is part of con-leche's
specification: an accept of it gives that `axiomBehind` finds no non-standard axiom
behind what the checker computes with
([`axiomRule_run`](https://github.com/leanprover/con-ron/blob/master/proof/ConRon/Bridge/Compare/AxiomRule.lean#L780-L787)).
No theorem covers `--allow-axioms` with the
modular modes, which do not make this check.

## 4. The expression representation

The checker's state is one value,
[`AState`](https://github.com/leanprover/con-ron/blob/master/crates/con-ron-core/src/arena/monad.rs#L298-L320):
the **arena** (the store of all terms), the per-call memo tables and the
per-declaration caches (§5), and the reserved-name pins (§6.1).  Checker
functions take it as `&mut AState`, together with the shared persistent tier
`&PersTier` (§4.4).

### 4.1 Handles

A term is named by a **handle**: one 32-bit word
([layout](https://github.com/leanprover/con-ron/blob/master/crates/con-ron-core/src/arena/handle.rs#L4-L30)).

```text
wide (expression app only)        narrow (every other node)
bit  31      tier                 bit  31      tier     (0 = persistent, 1 = scratch)
bit  30      1                    bit  30      0
bits 29…0    index                bits 29…26   constructor tag
                                  bits 25…0    index
```

The index is into that constructor's array in that tier.

There are four handle types, one per store
([`EIdx` … `LsIdx`](https://github.com/leanprover/con-ron/blob/master/crates/con-ron-core/src/arena/handle.rs#L186-L212)):
expressions, names, levels and level lists (a constant's universe
arguments).  The expression tags
follow con-leche's constructor order, from `bvar` = 0 to `proj` = 9
([the tags](https://github.com/leanprover/con-ron/blob/master/crates/con-ron-core/src/arena/handle.rs#L511-L559)).

Because the tier bit sits above the index, a persistent handle keeps its
bits when the scratch tier comes and goes.  An `app` index has 30 bits and
every other index 26, so the `app` array holds at most 2³⁰ nodes per tier
and every other constructor's 2²⁶ (apps are 85 % of an export's expression
nodes); past that, `intern` raises
`Native`, and the twin's intern raises its `native` at the same probe miss.  A handle is its own hash
([`hash64`](https://github.com/leanprover/con-ron/blob/master/crates/con-ron-core/src/arena/handle.rs#L397-L405)),
and two handles denote the same term only if they are equal (§4.2), so
comparing two terms is comparing two words.

### 4.2 Stores and hash-consing

Each store keeps, per tier, **one array per constructor**, each element a
fixed-size record of handles and scalars; an `app` node is two `u32`s
([`ETables`](https://github.com/leanprover/con-ron/blob/master/crates/con-ron-core/src/arena/store.rs#L1196-L1210)).
The stores nest: an expression refers to names, levels and level lists, a
level to names.  Reading a node back (`view`) decodes the tag and reads one
array element; there is no node enum in memory.

Beside each array is a **derived column**: per node, the word con-leche
caches on the same term, computed with con-leche's formula.  For an
expression this is `Expr.data`: the structural hash, the loose
bound-variable bound, the free-variable range and the has-level-parameter
bit.  So "does this term have loose bound variables?" is one array read.

Every node is added through **`intern`**, which **hash-conses**: it looks
the node's fields up in the tier's **cons table** (a hash map from fields to
handle, which stores only the handle and compares the fields against the row
the handle names) and returns the existing handle if there is one
([`EStore::intern`](https://github.com/leanprover/con-ron/blob/master/crates/con-ron-core/src/arena/store.rs#L3612-L3647)).
It probes the persistent table first, then the scratch table, and appends
only if both miss
([the `app` case](https://github.com/leanprover/con-ron/blob/master/crates/con-ron-core/src/arena/store.rs#L3897-L3944)).

Hash-consing is needed for soundness, not only for speed.  The checker
treats equal handles as equal terms and unequal name handles as unequal
names.  If two handles could denote the same term, the checker could take a
branch con-leche would not.  The twin proves the denotation injective on a
well-formed store
([`denoteE_inj`](https://github.com/leanprover/con-ron/blob/master/proof/ConRon/Arena/WFProofs.lean#L1125-L1126)).

Levels and names are interned the same way, but level *algorithms*
(`norm`, `leq`, `isEquiv`) run on ordinary `Level` trees read back from
the store, with the readback cached (§5).  Name equality is handle equality.

### 4.3 The two tiers

The arena has two **tiers**, each with its own arrays and cons tables:

* the **persistent tier** holds the parsed file, the prelude, the pins, and
  every term the environment keeps;
* the **scratch tier** holds what one declaration's check computes and then
  forgets.

The parse, the pin walk and the stream's index (§6.3) write the persistent tier
directly.  Each record's check then runs inside a **bracket** on a worker's own
store: `enter_record` empties the scratch tier and the memos, and
`leave_record` empties the scratch tier again and flushes the caches
([the bracket](https://github.com/leanprover/con-ron/blob/master/crates/con-ron-core/src/arena/core.rs#L16997-L17016)).
Nothing a check builds outlives it: what a declaration adds to the environment
is read off the record itself when the index is built, so no term ever has to
move from the scratch tier to the persistent one.  Dropping the tier leaves
persistent handles valid, because a persistent node never points into the
scratch tier.

### 4.4 Sharing the persistent tier between workers

The check phase runs on several threads (§6.4).  They share one persistent
tier and one stream index, read-only, and each owns a scratch tier.  Apart
from the pool's own bookkeeping (two atomic counters and the progress
observer's lock), the workers share nothing mutable.

In Rust, the sharing is a separate parameter, and it is also what makes a
store FROZEN.  After the index is built,
[`freeze_tier`](https://github.com/leanprover/con-ron/blob/master/crates/con-ron-core/src/arena/checker.rs#L66-L89)
moves the four stores' persistent tables and the index out into one
[`PersTier`](https://github.com/leanprover/con-ron/blob/master/crates/con-ron-core/src/arena/store.rs#L1227-L1279)
value whose `frozen` bit is set.  Every persistent read goes to the
`&PersTier` a function is handed when that tier is frozen, and to the store's
own tables otherwise; a worker's store is empty and FROZEN (its scratch tier
open), so every append it makes is a scratch append and none can reach the
shared tier, by construction, not by a guard.  After the check phase,
`thaw_tier` moves the tables back.  In the twin, the same sharing is a
`ReaderT PersTier` layer on the checker monad.

The environment has two tiers in the same way
([`IFEnv`](https://github.com/leanprover/con-ron/blob/master/crates/con-ron-core/src/arena/env.rs#L813-L845)).
A job's environment is an empty layer of its own over the frozen index: a
lookup reads the layer first (skipped while it is empty), then the index below
the record's position.  No job copies the environment.

### 4.5 What is still an `Expr` tree

One thing still uses con-leche's tree representation (`kernel::expr`, an
`Arc` per node): **the pinned data**, con-leche's own constants that the
checker compares stream records against (the basis blocks, the axiom pins,
the `Nat` operation pins).  They are interned into the persistent tier once,
at startup (§6.1), and no tree is built afterwards while checking.

## 5. Caching

Caches exist at two lifetimes, both keyed on handles.  Keying on a handle
alone is sound because an `fvar` node carries its own type, so a handle
determines its typing context.

**Per-call memos**
([`Memos`](https://github.com/leanprover/con-ron/blob/master/crates/con-ron-core/src/arena/monad.rs#L173-L237)).
Each term walk of con-leche's `ExprOps` (instantiate, abstract, lift,
instantiate level parameters, the bound computations) has its own table,
keyed by `(handle, cursor)`, except that the fold of an ι rule body's
induction hypotheses shares the lift's table, as the two walks never nest.
A walk's top-level entry clears its table, so
the value being substituted need not be in the key.  The walks also stop
early using the derived column
([the cutoffs](https://github.com/leanprover/con-ron/blob/master/crates/con-ron-core/src/arena/expr_ops.rs#L35-L49)):
instantiation returns a subterm unchanged once its loose-bound-variable
bound is low enough, level substitution once it has no level parameters.
Three more tables sit in the same record for their allocation only: the
declaration guards `allLevelParamsDefined` and `constsResolve`, and the
projection guard's window query `hasLooseBVarIn`, thread their memo as an
argument, as con-leche does, and the port parks it in the state
between calls, moving it out and emptying it at each entry
([`take_walk_memo`](https://github.com/leanprover/con-ron/blob/master/crates/con-ron-core/src/arena/core_state.rs#L744-L791)),
or dropping it outright past 2¹⁶ slots.

**Per-declaration caches**
([`Caches`](https://github.com/leanprover/con-ron/blob/master/crates/con-ron-core/src/arena/core_state.rs#L584-L652)).
These are con-leche's memo tables:

* `whnfCore`, `whnf`, `infer` and `inferIO`, each `EIdx ↦ EIdx`.
  The inference grades have separate tables, so an answer computed at one
  grade never serves another, and so do `whnfCore`'s two modes (the
  official kernel's cheap projections, which definitional equality runs,
  and the full mode, which `whnf` runs);
* `defeq` on the ordered pair, storing both `true` and `false` verdicts;
* level and level-list equivalence verdicts;
* a stored constant's type or value, a definition's value's body under
  its first `j` leading λs (what an unfolding applied to `j` arguments or
  more substitutes into, all `j` at once), and a recursor rule's body under
  its leading λs (what the ι step substitutes into), at a universe
  instantiation;
* the readbacks of names, levels and level lists (§4.2);
* the eager tower's own set of the six entry-point tables (`eager_memos`):
  an eager comparison swaps it into the six fields for its length and back
  out after it, so an eager entry never serves a plain query, nor the other
  way round, and the eager entries are kept for the declaration like the
  plain ones.

**The tables of the loops.**  A recursor that fires repeatedly on its own
induction hypotheses is a loop.  Inside `whnf`, con-leche specialises such a
recursor to its parameters, motives and minor premises, and con-ron does the same at
the same steps.  A rule of the specialised recursor fires as it stands the first time,
where the ι step that produced the induction hypothesis counts as a firing; the second
time it is normalised, once, and every later step uses the result.  A normalised
rule may be applied to further arguments when it fires, so an operation on literals
at its head is left alone: the rule's instance computes it, or unfolds it.  A major premise
that a recursor in the rule is stuck on is stored as it has been reduced.  An argument that the
rule does not evaluate becomes a *marker*, a constant that stands for the argument's term,
applied to its variables.  The term is normalised when the marker is first evaluated, once
for all rounds.  A λ-expression that a rule passes on, or that a loop is called with, gets a
marker if its body has something to reduce.  The record
`LoopState` in the per-declaration caches holds what this needs: the specialised
recursors, the rules that have fired and the normalised ones, the induction hypotheses
that ι steps have produced, each with its rule's constructor, the markers, and memos of
`whnf`'s loop that no other caller reads.  A specialised recursor or a marker is an
ordinary stored `fvar` node, of an index that no input can contain, as in
con-leche; whether a term mentions one is read off its derived column.  Every
answer that leaves `whnf` has these nodes replaced by the terms they stand for.
A miss in one of these tables can change what the checker computes, not only how
long it takes, so the theorems of §7 relate each of them to con-leche's exactly.

**When they are emptied.**  The per-declaration caches are flushed whole
whenever a bracket closes (§4.3), which ends every job, as con-leche's
`flushC` flushes its own.  A cache entry can name a scratch handle,
so it must go with the tier.  The memos are cleared when a bracket opens and
at every walk's entry.  No table evicts entries and none has a size cap,
as in con-leche: a table grows for the length of its declaration and goes
whole at the bracket.

The type checker runs in two **lanes**
([`LANE_*`](https://github.com/leanprover/con-ron/blob/master/crates/con-ron-core/src/arena/core.rs#L452-L467)),
one per grade of con-leche's knot (its io slot is the leaf lane): the full lane uses the caches above, and the IO lane runs `infer` and `inferIO` unmemoised and uses the
full lane for everything else.

**The hash map.**  The arena's tables use
[`ron::HashMap2`](https://github.com/leanprover/con-ron/blob/master/crates/con-ron-core/src/ron/hashmap2.rs#L1-L40),
an open-addressed map whose slots carry an epoch stamp, so clearing it is
O(1).  It is proved to implement a finite map in
[`Refine/HashMap2.lean`](https://github.com/leanprover/con-ron/tree/master/proof/ConRon/Refine/HashMap2.lean).  The cons tables are its key-free variant,
[`arena::cons_map`](https://github.com/leanprover/con-ron/tree/master/crates/con-ron-core/src/arena/cons_map.rs):
an 8-byte slot of stamp, 16-bit hash fragment and handle, the key read from
the row the handle names (task #148); it is proved by simulation, as
`HashMap2` on a view that puts the keys back
([`Refine/ConsMap.lean`](https://github.com/leanprover/con-ron/tree/master/proof/ConRon/Refine/ConsMap.lean)).

## 6. The checking pipeline

### 6.1 The stages

The driver's `check_main` calls the verified functions in order, on one
`AState`
([`check_main`](https://github.com/leanprover/con-ron/blob/master/crates/con-ron-core/src/driver/check_main.rs#L645-L726)).
They are the stages of the staged lemmas (§3): `h1`…`h5`, then the index and the jobs.

1. **`intern_reserved_pins`**
   ([`arena::pins`](https://github.com/leanprover/con-ron/blob/master/crates/con-ron-core/src/arena/pins.rs#L1-L60)):
   about eighty names the checker compares by handle (`Nat`, `Nat.succ`,
   the `Nat` operations, `Bool`, the literals' support names, the axiom names) are interned into the
   persistent tier once.  Afterwards each is one table read.
2. **`builtin_prelude_e`**: the built-in prelude (§1) is parsed into the
   store.  Each of its records must declare a constant that the checker knows
   ([`builtin_names`](https://github.com/leanprover/con-ron/blob/master/crates/con-ron-core/src/arena/install.rs#L565-L580)).
3. **`parse_source`**: the file is parsed, streaming (§6.2).
4. **`prepare_prelude`**
   ([`frontend::prepare`](https://github.com/leanprover/con-ron/blob/master/crates/con-ron-core/src/frontend/prepare.rs#L1-L50)):
   the prelude's declarations go first, using the file's own copy of each
   where it has one.  Then each pinned `Nat` operation's supporting
   definitions are moved ahead of it, if the file declares them later.  No
   record is dropped or changed; moving a record earlier can only turn an
   accept into a reject.
5. **`intern_all_pins`**
   ([`intern_all_pins`](https://github.com/leanprover/con-ron/blob/master/crates/con-ron-core/src/arena/checker.rs#L170-L210)):
   every **pin** is interned into the persistent tier.  A pin is data,
   fixed by con-leche, that the checker compares stream records against:
   the five basis blocks, the standard and trusted axiom statements, and the
   `Nat.div`/`Nat.mod` pin list.  The call also stores the run's
   configuration in the pin record, which every worker copies: the maximum `Nat`
   size (`--max-nat-size`), whether axioms are installed (`--allow-axioms`), and
   whether loops are partially evaluated.
   The pin list is embedded as text
   ([`PINS_TEXT`](https://github.com/leanprover/con-ron/blob/master/crates/con-ron-core/src/kernel/pins_text.rs#L46-L50),
   generated from con-leche by `scripts/gen-pins.sh`) and read by a verified
   decoder
   ([`decode`](https://github.com/leanprover/con-ron/blob/master/crates/con-ron-core/src/kernel/pins_decode.rs#L1416-L1436)).
6. **The check**: the stream's index, then every record's job (§6.3, §6.4).

### 6.2 Parsing

The parser is in the verified crate
([`frontend/`](https://github.com/leanprover/con-ron/blob/master/crates/con-ron-core/src/frontend/mod.rs#L19-L31)).
The driver reads the file in 4 MiB chunks, each a positional read at the
offset the last one ended, through the
[`FileChunks`](https://github.com/leanprover/con-ron/blob/master/crates/con-ron-core/src/frontend/checker_io.rs#L291-L328)
chunk source, and never holds the whole file.  Each line goes through the
line scanner ported from con-leche's `Scan/Scanner.lean`, the scanner
con-leche's binary runs: a line is a JSON text, read in one pass together
with the format's schema.  Records are interned straight into the
persistent tier, and a table from export index to handle keeps the export's
own sharing.  No expression tree is built.  A line that is not one of the
format's, or that uses an index no earlier line defines, makes the export
invalid, and the checker rejects it (exit 1).

The parser walks its input with loops, because a per-byte recursion would
overflow the stack.  Aeneas turns each loop back into a recursive function,
which mirrors con-leche's.  The `meta` header's value, which con-leche skips
with one recursive call per nesting level, is skipped by one loop over an
explicit stack of the open brackets, so no nesting depth overflows the stack.

**From `.olean` files** (`--olean`).  The reader is con-leche's
`Frontend/Olean/*`, one Rust module per file, in the same directory of the
verified crate, and covered by the theorems (§3.2).  Nothing in the files
is trusted: the files are read through one trait of file operations (`OleanFs`,
implemented over `std` in the driver), every object is located, bounds-checked and
read field by field, and each object of a module is read once, in two passes, by
con-leche's fast decoder.  The values are interned straight into the persistent tier,
as the stream's are, so a node two modules share is one node.  The closure is taken
at the private level, merged as Lean's own import merges it and emitted in
lean4export's order, through the stream parser's own record builder, so that
everything after the parse is the stream path's.  The read is sequential: the store
has one writer, and con-leche's parallel load is not ported.  A string the read needs
whose bytes are not UTF-8 is invalid input (exit 1), as in an export: a read that fails
is read once more with such strings read as a placeholder, and if that read succeeds,
a string is what failed it; any other failed read is malformed input (exit 3).

The reader reads `.olean` format versions 2, 4 and 5 and declines another (exit 2).  It
takes a module's constants from the `constants` array of its module data, as
con-leche's does, and does not read the prefix trees over the constant names that
Lean v4.37 and later store beside them.  The header's Lean version string says how
an inductive type is stored: format 2, and format 4 from a release or release
candidate below 4.38.0 or a nightly before 2026-12-03, store no feature flags; any
other version, one the reader cannot parse included, is read in the newest layout,
with the flags, which the block's check then validates as the stream's.  Format 2 has
no flags and format 5 always has them, whatever the version says.

A `Nat` of 2^63 or more is a big number.  Formats 2 and 4 store it as a GMP number;
the reader reads only files of a Lean built with GMP and declines others (exit 2).
Format 5 stores the number's 64-bit digits, least significant first, and the reader
reads only the normal form Lean computes with: a whole number of digits, the last one
not zero, a value of 2^63 or more.  A number in another form is malformed input (exit
3); this includes most numbers of the nightlies of 2026-12-09 and 2026-12-10, which
store 32-bit digits.

### 6.3 The index, then the jobs

There is no install phase.  After the parse, the stream's **index** is built
once, from the records alone
([`build_index`](https://github.com/leanprover/con-ron/blob/master/crates/con-ron-core/src/arena/stream_index.rs#L171-L209)):
what each record adds to the environment is a function of the record
([`decl_constants`](https://github.com/leanprover/con-ron/blob/master/crates/con-ron-core/src/arena/install.rs#L368-L405)
and `decl_tables`, con-leche's `Kernel/Install.lean`: a definition's constant, a
block's formers, constructors, recursors with the record's K flag and their
rules' firing mode, and its projection tables, read off its records with no
inference and no reduction — a pinned basis block like any other block, a
quotient record as the pin at the names it declares).  A name's first entry wins, so a later record
with a taken name sees it and fails "duplicate declaration" at its own position.

Every record's check is then a **job** at the index's view of its position
([`record_job`](https://github.com/leanprover/con-ron/blob/master/crates/con-ron-core/src/arena/stream_index.rs#L267-L286)):
an empty environment layer of its own over the frozen index, with everything from
the record on hidden, in its own bracket (§4.3).  A job is the whole of what the
record asks: a definition's header, value and certificates, a theorem's
statement and proof, an axiom's pin, a pinned block's comparison with its pin, an
inductive block's checked install.  What depends on a family's sort (the ι case
split, the η rescue, a projection's guard at a `Prop` structure) is computed where
it is used, from the former's stored type.  The first failing job in fold order is
the verdict.  On an `--olean` run a theorem's value stays in its file until its job,
which reads it into the worker's scratch tier
([`olean_job`](https://github.com/leanprover/con-ron/blob/master/crates/con-ron-core/src/driver/check_main.rs#L182-L236)).

The checked install is con-leche's uniform route
(`arena/inductives/`, `check_decl`'s `.indDecl` arm): the recogniser reads
the block's members, constructors and recursors (`block_shape`); the formers
and the constructors are checked as constants; an unverified pre-pass reads
the classes the stream's recursors eliminate off their types
(`class_read`), and each class is checked as a major premise; one positivity
walk (`positivity`) runs over every constructor with the members as holes,
reducing with the kernel's own `whnf` and looking through a container at its
concrete instance; the recursor family is then generated in official's shape
from that walk's table (`gen_rec`), and the stream's recursors are compared
with the generated ones up to definitional equality, types binder by binder
and rules one by one, at the generated recursors without their rules (so no ι
step of the block's own recursors takes part), which are pushed for the
comparison and popped (`stream_recs`), each recursor's K flag compared with the
recomputed condition; what the block adds is what `decl_constants` reads off its
records.  A block the recogniser does not read is declined.

con-leche proves that every job passing is an accept of its checker
(`checkDecls_of_jobs`), and that its checker accepts what its specification does
(`checkDecls_iff`).

### 6.4 The worker pool

After the index is built, the driver freezes the persistent tier (§4.4) and runs
the jobs on a pool of threads
([`check_phase`](https://github.com/leanprover/con-ron/blob/master/crates/con-ron-core/src/driver/check_main.rs#L369-L416),
[`pool.rs`](https://github.com/leanprover/con-ron/blob/master/crates/con-ron/src/pool.rs#L35-L48)).
A worker has its own `AState`
([`worker_state`](https://github.com/leanprover/con-ron/blob/master/crates/con-ron-core/src/arena/checker.rs#L125-L139)):
an empty store that reads the shared tier, its own memos and caches, and a
copy of the pin record.  It borrows the frozen tier, which holds the index.
Workers claim one job at a time from a shared counter and run `run_job` on each,
so a worker's jobs come in increasing order.  Results are merged by job index and
read in fold order, so the verdict and the first failure reported do not depend on
timing.  `--jobs=1` is the same jobs on one worker; there is no other path.

The pool is one generic combinator,
[`parallel_all`](https://github.com/leanprover/con-ron/blob/master/crates/con-ron/src/pool.rs#L233-L294),
which knows nothing about checking: the driver hands it `worker_state` as
each worker's initial state and `run_job` on the `k`-th job as the
step.  It is unverified, but everything a worker runs is verified: its
start state is the extracted `worker_state`, and each step is the extracted
`run_job` (on an `--olean` run, `olean_job`: the extracted value read and the
extracted `record_check`, in the extracted bracket).
If the OS refuses a worker thread, the pool runs on the workers it has (on
the calling thread if none); the verdict does not depend on the count.

**After the jobs, where axioms are allowed.**  The checker computes with some
constants instead of unfolding them, such as `Nat.div` on literals, because the
certificates checked at their definitions say what they are.  With
`--allow-axioms` an axiom of the input could be behind such a definition or
certificate, and the computation would rest on it.  So such a run ends with one
walk over the records
([`axiom_rule`](https://github.com/leanprover/con-ron/blob/master/crates/con-ron-core/src/arena/axiom_rule.rs#L702-L727)):
from what the checker reads for every constant it knows, through everything
those constants mention.  A non-standard axiom on the way declines the run, and
the message names the operation and the axiom.

### 6.5 Errors

The Rust error type
([`CheckError`](https://github.com/leanprover/con-ron/blob/master/crates/con-ron-core/src/kernel/core_types.rs#L86-L91))
has con-leche's three kinds (`NotImplemented`, `Invalid`, `Internal`) and a
fourth, **`Native`**, for failures con-leche cannot have: a full handle
array.  (The `Nat` operations have no such limit: a result too large for
memory fails like any other allocation.)  The twin has the same fourth kind,
and Theorem 2 says that wherever the Rust raises any of the four, the twin
raises the same kind at the same point.  There is one exception: a numeral
in the export too large for the Rust scanner's `u64` (`IndexOverflow`, a
`Native`), because the twin runs con-leche's own scanner, which reads a `Nat`;
the frontend's error relation names that error value explicitly
([`ScanOverflowErr`](https://github.com/leanprover/con-ron/blob/master/proof/ConRon/Refine2/Frontend/Shape.lean#L387-L389)).
The twin's `native`, like a decline, claims nothing about con-leche.
A record that declines and uses a `sorryAx` no earlier record declares is reported
as a rejection, as it uses an unknown constant
([`check_failure`](https://github.com/leanprover/con-ron/blob/master/crates/con-ron-core/src/driver/check_main.rs#L535-L557)).  The
driver reports `Native` as a decline, exit 2
([`exit_code`](https://github.com/leanprover/con-ron/blob/master/crates/con-ron-core/src/driver/check_main.rs#L122-L129)).

## 7. How the proof is built

The two theorems compose three layers, each refining the next one down:

```
(C) the Aeneas model of the Rust ──Theorem 2 (Refine2/**)──▶ (B) the twin (Arena/**)
(B) the twin                     ──Theorem 1 (Bridge/**)───▶ (A) con-leche's pure checker
```

The twin is what makes the split work.  Theorem 1 relates two different
representations (handles and trees), but between two Lean programs.
Theorem 2 relates a Lean program to extracted Rust, but at the same
representation, so its relation says only "the same data in two encodings".

### 7.1 From Rust to Lean

Charon compiles the verified crate, and Aeneas translates it to Lean
([`scripts/extract.sh`](https://github.com/leanprover/con-ron/tree/master/scripts/extract.sh)):
one definition per function, in a `Result` monad with `ok`, `fail` (a panic)
and `div` (non-termination); `&mut` arguments become state passed in and
returned; recursion becomes `partial_fixpoint`.  The output is committed in
[`proof/ConRon/Generated/`](https://github.com/leanprover/con-ron/tree/master/proof/ConRon/Generated),
and a gate fails if it is not what the crate extracts to today.

Aeneas handles a subset of Rust, and the verified crate stays inside it: no
closures, no `?`, no `derive`, no `std::collections`, no `unsafe`,
higher-order arguments as one-method traits, and loops (which Aeneas turns
into recursive functions) where an iteration count grows with the input.
[`scripts/lint-rust-style.sh`](https://github.com/leanprover/con-ron/tree/master/scripts/lint-rust-style.sh)
enforces the mechanical rules; DESIGN.md §3.4 lists all of them.  Release
builds keep `overflow-checks` on
([`Cargo.toml`](https://github.com/leanprover/con-ron/blob/master/Cargo.toml#L22-L23)),
so an overflow the model calls `fail` is a panic in the binary, not a
silent wrap.  `AENEAS_FINDINGS.md` records what the port learned about the
translator.

### 7.2 The twin

The twin
([`proof/ConRon/Arena/`](https://github.com/leanprover/con-ron/tree/master/proof/ConRon/Arena))
is an executable Lean checker with the same stores, handles, caches and
functions as the Rust, down to the order of operations.  Each Rust item
with a twin names it in a `Lean twin:` doc line, and a gate checks those
lines (§10).  Its monad is `ReaderT PersTier (StateT AState (Except CheckError))`;
it uses no `IO` and no `partial`, and fuel is an explicit `Nat`.

Two definitions connect it to con-leche:

* **Denotation.**
  [`denoteE`](https://github.com/leanprover/con-ron/blob/master/proof/ConRon/Arena/Denote.lean#L185-L208)
  reads a handle back into con-leche's `Expr`, and returns `none` on a
  dangling handle.
* **Well-formedness.**
  [`StoreWF`](https://github.com/leanprover/con-ron/blob/master/proof/ConRon/Arena/WF.lean#L1-L39)
  says the store is acyclic (by a rank that exists only in the proof), each
  cons table is exactly the inverse of its array, the derived column is
  exact, no scratch entry duplicates a persistent one, and persistent nodes
  have persistent children.  From it follow the injectivity of `denoteE`
  and extension,
  [`Ext st st'`](https://github.com/leanprover/con-ron/blob/master/proof/ConRon/Arena/Denote.lean#L274-L278):
  every handle that denoted a term still denotes the same term later.

### 7.3 Theorem 1: the twin refines con-leche

[`proof/ConRon/Bridge/`](https://github.com/leanprover/con-ron/tree/master/proof/ConRon/Bridge)
proves that every twin function computes, on denotations, what the
corresponding con-leche function computes.  The per-declaration statement
is
[`Arena.checkDecl_bridge`](https://github.com/leanprover/con-ron/blob/master/proof/ConRon/Bridge/Checker/Fold.lean#L121-L128),
and
[`Arena.pooledAccepts_bridge`](https://github.com/leanprover/con-ron/blob/master/proof/ConRon/Bridge/Checker/Pool.lean#L164-L181)
lifts it to the check phase the driver runs: the index built from the records
denotes con-leche's index of the denoted stream, and every job accepting, with a
solution or without one, is an accepting run of con-leche's specification over
that stream (`CheckRun`).  The proof is an induction
in the order of the records: a job runs at the frozen index's view of its position,
which is the environment of the records before it, and the jobs before it (each
worker's claims are increasing) give a run to there.  That environment is
well formed by con-leche's model-free `checkRecord_envWF`
(`ConLeche/Semantics/DeclWF.lean`), so Theorem 1 takes no set theory: `[SetTheory V]`
enters only at step 3 below, where con-leche's soundness builds the model.  Theorem 1 owns every invariant of the twin's state,
`StoreWF` included.

The store primitives and the type checker are specified by Hoare triples
of Lean's `Std.WP`, in one fixed form, proved with `vcgen` (task #111); the
`@[spec]` lemmas of
[`Bridge/Specs.lean`](https://github.com/leanprover/con-ron/blob/master/proof/ConRon/Bridge/Specs.lean#L1-L31)
cover one primitive each:

```lean
⦃fun s => s = s₀⦄ f args ⦃fun r s' => Post s₀ r s'; ⊤⦄
```

The precondition only fixes the start state, and the exception
postcondition `⊤` means partial correctness: nothing is claimed when the
twin fails.  Many higher-level
statements are instead plain implications over a successful run, like the
graded ones below.

**Spec grades.**  A twin function's statement has one of two grades
([`Bridge/Inductives/Run.lean`](https://github.com/leanprover/con-ron/blob/master/proof/ConRon/Bridge/Inductives/Run.lean#L60-L76),
[`Rel.lean`](https://github.com/leanprover/con-ron/blob/master/proof/ConRon/Bridge/Inductives/Rel.lean#L63-L80)):

* **pure grade** (`PSpec`), for functions that do not call the type
  checker: invariant `StateOK` (the store is well-formed), frame `PStep`
  (the store only extended, caches and pins untouched), and the statement
  may not mention the caches;
* **core grade** (`CSpec`), for functions that call the type checker:
  invariant `CheckOK` (also: every cache entry is a true con-leche answer), frame `CoreStep`, and the type checker's own specification as
  a hypothesis.

A pure step lifts to a core step (`PStep.toCore`), so a core-grade function
may call a pure-grade one; not the other way.

An example at the pure grade
([`StructParts.lean`](https://github.com/leanprover/con-ron/blob/master/proof/ConRon/Bridge/Inductives/StructParts.lean#L128-L174)).
The twin's `structPsAt` interns a list of `bvar` nodes; the theorem says the
list denotes con-leche's:

```lean
theorem structPsAt_spec (o nP : Nat) :
    PSpec PT (Arena.structPsAt o nP) (REL (ConLeche.structPsAt o nP)) := by
  intro s₀ s' r hok _ hrun
  obtain ⟨hstep, hd⟩ := structPsAt_go_run o nP nP 0 hok hrun
  refine ⟨hstep, ?_⟩
  simpa only [ConLeche.structPsAt, Nat.zero_add] using hd
```

The work is in `structPsAt_go_run`, just above it: an induction on the
number of nodes left, composing `internBVarE`'s spec with `PStep.trans`.

The type checker itself is proved in two steps, because it is the one part whose
con-leche counterpart has caches of its own.  First, the twin runs **in step with
con-leche's cached type checker**
([`knot_rel`](https://github.com/leanprover/con-ron/blob/master/proof/ConRon/Bridge/Core/Induction.lean#L153-L156)):
the two make the same calls in the same order, and their memo tables hold the
same entries, handles against terms
([`InStep`](https://github.com/leanprover/con-ron/blob/master/proof/ConRon/Bridge/InStep.lean#L1-L28)).
The proof follows the two programs side by side with a tactic, `sim`
([`Core/Sim/Tactic.lean`](https://github.com/leanprover/con-ron/blob/master/proof/ConRon/Bridge/Core/Sim/Tactic.lean#L1-L19)),
which takes one bind of both at a time.  Second, con-leche's own theorem about its
cached type checker (`ssimC`) says that its answers are the pure checker's.
Together they give one statement, indexed by the twin's fuel and the eager flag,
about the pure knot of `whnfCore`, `whnf`, `infer`, `inferIO`, `defeq` and the
eager tower's `defeqE`,
[`KnotSpec`](https://github.com/leanprover/con-ron/blob/master/proof/ConRon/Bridge/Core/Knot.lean#L113-L130),
in [`knot_spec`](https://github.com/leanprover/con-ron/blob/master/proof/ConRon/Bridge/Core/Induction.lean#L289-L309).
The induction is on the twin's fuel alone: con-leche's knot is a least fixed point
with no fuel.  The rest of Theorem 1 reads only this statement.

### 7.4 Theorem 2: the Rust refines the twin

[`proof/ConRon/Refine2/`](https://github.com/leanprover/con-ron/tree/master/proof/ConRon/Refine2)
proves that each extracted Rust function, run from a state related to the
twin's, is matched by the twin function.  The proof is **lockstep**: both
sides perform the same operations in the same order, and the relation
carries representation facts only.  Every invariant belongs to Theorem 1.
A lemma that will not go through points at a divergence between the twin
and the Rust, which is fixed by making the two programs agree, not by
adding an invariant.

**The relation.**
[`AStateRel₀`](https://github.com/leanprover/con-ron/blob/master/proof/ConRon/Refine2/AbsState.lean#L478-L492)
relates the Rust `AState` to the twin's field by field (store, memos,
caches, pins): the same data, abstracted by functions such as `absEIdx` and,
for hash maps, by the map they represent.
[`AStateInv`](https://github.com/leanprover/con-ron/blob/master/proof/ConRon/Refine2/AbsState.lean#L501-L506)
holds the Rust-only invariants, such as each hash map's own well-formedness.

**The statement.**  A state-threading Rust function is specified by
[`Sim₀`](https://github.com/leanprover/con-ron/blob/master/proof/ConRon/Refine2/Shape.lean#L205-L209):
if the Rust returns `Ok r` in state `st'`, the twin returns `A r` in a state
related to `st'`; if the Rust returns a mirrored error, the twin throws the
same kind (`Native` included: the twin raises its `native` at the same point,
task #98-NATIVE).
[`SimRel₀`](https://github.com/leanprover/con-ron/blob/master/proof/ConRon/Refine2/Checker/Shape.lean#L146-L150)
is the same with a relation `R r v` in place of the function `A`.

**The judgements.**  Inside proofs, statements take a form in which both
programs are visible in the goal
([`Tactic/Lockstep.lean`](https://github.com/leanprover/con-ron/blob/master/proof/ConRon/Refine2/Tactic/Lockstep.lean#L1-L30)).
The form depends on the shape of the Rust function:

| judgement | Rust shape |
|---|---|
| [`LS`](https://github.com/leanprover/con-ron/blob/master/proof/ConRon/Refine2/Tactic/Lockstep.lean#L164-L168) | returns a result and a new state |
| [`LSR`](https://github.com/leanprover/con-ron/blob/master/proof/ConRon/Refine2/Tactic/Lockstep.lean#L170-L174) | reads the state, may fail |
| `LSV`, `LSW` | reads and cannot fail; writes and cannot fail |
| `LSP` | a Rust-only step with no twin counterpart (a copy, a `u64` decrement) |
| [`LSM`, `LSRM`](https://github.com/leanprover/con-ron/blob/master/proof/ConRon/Refine2/Tactic/Lockstep.lean#L633-L645) | a memoised walk that returns its memo beside the result |

`LS.toSim₀` converts back to the statement form.

**The `lockstep` tactic**
([`lockstep`](https://github.com/leanprover/con-ron/blob/master/proof/ConRon/Refine2/Tactic/Lockstep.lean#L2687-L2688))
steps the two programs together, one bind at a time.  At each Rust bind it
looks up a lemma for the callee, applies it, and continues with the related
results as hypotheses.  It splits a Rust `if` or `match`, and uses the facts
this gives to decide the twin's.  Side goals go to `simp`, `omega` and
`scalar_tac`; it never calls `grind`.  Every alternative it tries runs without
error recovery, so a term that fails to elaborate makes the alternative fail
instead of closing the goal with `sorry`.  When it stops, the goal sits at the
first bind where the two programs differ, or where a lemma is missing.

**The lemma discipline.**  A lemma is found by its Rust callee: tagging it
[`@[lockstep]`](https://github.com/leanprover/con-ron/blob/master/proof/ConRon/Refine2/Tactic/Attr.lean#L86-L94)
files it under the head constant of the Rust computation in its conclusion,
which must be one of the judgements above.  A local hypothesis in the same
form, such as an induction hypothesis, is found the same way, and is tried
before any lemma.  When several lemmas cover one callee, the first that
applies wins: higher priority first (`@[lockstep high]`), then registration
order; `attribute [-lockstep] foo` removes one.  Lemmas for
handle primitives (copies, handle equality) live in one place,
[`Tactic/Prims.lean`](https://github.com/leanprover/con-ron/tree/master/proof/ConRon/Refine2/Tactic/Prims.lean).
Proofs extend the tactic only through these attributes (and
`@[lockstep_simp]`, `@[lockstep_inline]`, `@[lockstep_congr_simp]` for twin
equations used only to match a lemma's twin against the goal's, and the
side-goal tactic's `macro_rules`), not by editing its core.

**Representation premises.**  Charon erases the proofs inside con-leche's
subtypes.  A con-leche name component is a `String`, whose characters carry
a proof that they are valid code points; the Rust stores it as a `Vec<u32>`,
which admits values the twin's type cannot represent.  Where a lemma needs
the erased fact, it takes it as a premise:
[`NameWF`](https://github.com/leanprover/con-ron/blob/master/proof/ConRon/Refine/Abs.lean#L489-L494)
holds of exactly the names the port's smart constructors can build from valid
code points, and `LevelWF` and `PropWhenWF` lift it to levels and to the
zero-ness datum.  The store invariant carries the same fact for every stored
string.  An example of a lemma with such a premise
([`Refine2/Core/LS/PrimsA1.lean`](https://github.com/leanprover/con-ron/blob/master/proof/ConRon/Refine2/Core/LS/PrimsA1.lean#L1171-L1175)):

```lean
@[lockstep] theorem level_param_ls (n : kernel.name.Name) (hn : ConRon.Refine.NameWF n) :
    LSP (kernel.level.param n)
      (fun u => ConRon.Refine.LevelWF u ∧
        TwinEq (.param (ConRon.Refine.absName n)) (ConRon.Refine.absLevel u)) :=
  fun _ h => ⟨ConRon.Refine.Level.param_wf' h hn, (ConRon.Refine.Level.param_refines h).symm⟩
```

The whole proof is: the two refinement lemmas of `level.param`, one for the
premise it preserves and one for the value.

### 7.5 Induction recipes

A walk over a DAG has no structural order, so both sides take fuel, and
their lemmas go by induction.  Two recipes cover most of Theorem 2.

**Fuel induction.**  State an `_aux` lemma over `n` with `fuel.val = n`,
induct on `n`, unfold both sides at `0` and at `m + 1`, and run `lockstep`;
it finds the induction hypothesis in the context.  Then register the general
form with `@[lockstep]`
([`instantiate1_go`](https://github.com/leanprover/con-ron/blob/master/proof/ConRon/Refine2/ExprOps/Mut.lean#L290-L319)):

```lean
theorem instantiate1_go_aux (n : Nat) :
    ∀ {pers : arena.store.PersTier} {st : arena.monad.AState} {lst : AState}
      (v : arena.handle.EIdx) (fuel : Std.U64) (h : arena.handle.EIdx) (d : Std.U64),
      fuel.val = n → AStateRel₀ pers st lst → AStateInv pers st →
      LS pers (fun a b => b = absEIdx a) (arena.expr_ops.instantiate1_go pers st v fuel h d) lst
        (instantiate1Go (absEIdx v) n (absEIdx h) (absU d)) := by
  induction n with
  | zero =>
    intro pers st lst v fuel h d hn hrel hinv
    rw [arena.expr_ops.instantiate1_go, instantiate1Go_zero]
    lockstep
  | succ m ih =>
    intro pers st lst v fuel h d hn hrel hinv
    rw [arena.expr_ops.instantiate1_go, instantiate1Go_succ]
    lockstep
```

**Cursor induction.**  Where the twin recurses on a `List` and the Rust
walks a `Vec` with an index `i`, induct on `args.length - i`, and relate the
twin's list to the suffix from `i`
([`inst_spine_from`](https://github.com/leanprover/con-ron/blob/master/proof/ConRon/Refine2/ExprOps/Mut.lean#L682-L702)):

```lean
theorem inst_spine_from_aux (n : Nat) :
    ∀ {pers : arena.store.PersTier} {st : arena.monad.AState} {lst : AState}
      (fuel : Std.U64) (args : alloc.vec.Vec arena.handle.EIdx) (i : Std.Usize) (t : Std.U64) (e : arena.handle.EIdx),
      args.val.length - i.val = n → AStateRel₀ pers st lst → AStateInv pers st →
      LS pers (fun a b => b = absEIdx a) (arena.expr_ops.inst_spine_from pers st fuel args i t e) lst
        (instSpine (absU fuel) (absEIdxListFrom args i) (absU t) (absEIdx e)) := by
  induction n with
  | zero =>
    intro pers st lst fuel args i t e hn hrel hinv
    rw [arena.expr_ops.inst_spine_from, listFrom_nil args i (by omega), instSpine]
    lockstep
  | succ k ih =>
    intro pers st lst fuel args i t e hn hrel hinv
    rw [arena.expr_ops.inst_spine_from, listFrom_cons args i (by omega), instSpine]
    lockstep
```

Theorem 1 uses the same cursor recipe (`structPsAt_go_run`, §7.3).

**The type checker.**  The six mutually recursive functions of con-leche's
type checker are tied by fuel on both sides.  Theorem 2 states them as one
relation per fuel, `KnotRel f`, and proves it for every `f` in
[`knot_rel`](https://github.com/leanprover/con-ron/blob/master/proof/ConRon/Refine2/Core/Induction.lean#L1106-L1106):
fuel `0` directly, fuel `f + 1` from the six function bodies at fuel `f`.

### 7.6 The composition

[`MainTheorem/Stages.lean`](https://github.com/leanprover/con-ron/blob/master/proof/ConRon/MainTheorem/Stages.lean#L29-L99)
contains no new mathematics, only glue:

1. **Theorem 2, stage by stage**: each of `h1`…`h5` becomes a twin run from
   the twin's own start state, related at every step.  The sixth stage
   (`h6`…`h8`, assembled by `poolAccepts_intro`) goes through
   [`pool_accepts_refines`](https://github.com/leanprover/con-ron/blob/master/proof/ConRon/Refine2/Checker/Phased.lean#L291-L300).
2. **Theorem 1** (`Bridge/Stages.lean`): the twin runs feed
   `Arena.pooledAccepts_bridge`, so con-leche's specification accepts the denoted
   stream (`checkDeclsPure`), at `streamEnv` of it.  Theorem 1 also supplies the one twin-side fact
   the headline relation needs: `StoreWF` of the final twin store.
3. **con-leche**: its checker accepts what the specification accepts
   (`checkDecls_iff`), so `checkDecls_sound` gives a model of the environment, in
   which no constant has the type `False`.

### 7.7 The leaf tier

The Rust types that do not depend on the arena are proved directly against
their mathematical meaning, in
[`proof/ConRon/Refine/`](https://github.com/leanprover/con-ron/tree/master/proof/ConRon/Refine):
the bignum `ron::Nat`, the two hash maps, names, levels, `PropWhen`, the
`Expr` values of the pinned data, and the pin decoder.  Theorem 2 uses these
lemmas wherever the arena calls such code.

## 8. Trust

What must hold for the theorems to describe the binary.  A script keeps
§8.1 in step with the code; §8.2 is the rest.

### 8.1 What the proof does not see: the holes

The theorems are about the verified crate *as Aeneas translates it*.  Where
Aeneas meets an item it cannot translate, it declares an axiom and asks for
a hand-written model
([`TypesExternal.lean`](https://github.com/leanprover/con-ron/blob/master/proof/ConRon/Generated/TypesExternal.lean#L41-L42),
[`FunsExternal.lean`](https://github.com/leanprover/con-ron/blob/master/proof/ConRon/Generated/FunsExternal.lean#L25-L72)).
Each model is a claim about the Rust that no proof checks.  These **holes**
are listed below: one type and five functions, all from the standard
library.  `scripts/extract.sh --check` fails if the crate grows a hole with
no model, and `scripts/holes.sh --check` fails if this table and the holes
differ.

<!-- holes: begin — scripts/holes.sh --check keeps this table and the templates in step; the first cell holds the Lean names of the holes, in backticks -->

| hole | the Rust | the model | why the model is faithful |
|---|---|---|---|
| [`alloc.sync.Arc`](https://github.com/leanprover/con-ron/blob/master/proof/ConRon/Generated/TypesExternal.lean#L41-L42) | `Arc<T>`, named once as [`ron::ptr::P<T>`](https://github.com/leanprover/con-ron/blob/master/crates/con-ron-core/src/ron/ptr.rs#L1-L8) | `T`: a pointer *is* its contents | The port never mutates through an `Arc` (the lint forbids `get_mut`, `make_mut`, `Weak` and interior mutability), so sharing is invisible to the value |
| [`alloc.sync.Arc.new`](https://github.com/leanprover/con-ron/blob/master/proof/ConRon/Generated/FunsExternal.lean#L25-L26), `alloc.sync.Arc.Insts.CoreCloneClone.clone`, `alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref` | `Arc::new`, `Arc::clone`, `Deref::deref` | `ok x`: the identity | Allocation, a count bump and a dereference return the same contents; the model has no notion of the count |
| [`alloc.sync.Arc.ptr_eq`](https://github.com/leanprover/con-ron/blob/master/proof/ConRon/Generated/FunsExternal.lean#L36-L38) | `Arc::ptr_eq` | `ok false`: the model always takes the slow path | An under-approximation: every place the Rust takes the fast path (the memo tables' pointer-verified buckets, `beq`'s pointer fast path) has a lemma that the fast path's result is the slow path's |
| [`core.str.Str.as_bytes`](https://github.com/leanprover/con-ron/blob/master/proof/ConRon/Generated/FunsExternal.lean#L71-L72) | `str::as_bytes`, at its one call site on `PINS_TEXT` | `ok s`: the identity | Aeneas already models a `&str` as its bytes |
| [`kernel.pins_text.PINS_TEXT`](https://github.com/leanprover/con-ron/blob/master/proof/ConRon/Generated/FunsExternal.lean#L85-L90) | the embedded pin text, [`kernel::pins_text::PINS_TEXT`](https://github.com/leanprover/con-ron/blob/master/crates/con-ron-core/src/kernel/pins_text.rs#L46-L46), opaque on purpose (`scripts/extract.sh` passes Charon `--opaque`) | `ok PINS_TEXT_value`, an `opaque` string the proof cannot look into | Nothing about the text is assumed, so any text is faithful: the theorems hold for whatever bytes the verified decoder accepts, and the binary embeds one such text. The constant always exists, hence `ok` |

<!-- holes: end -->

`Arc` is used only by tree values: the pinned data (§4.5) and the names and levels the checker reads back.  The arena's nodes are handles.

### 8.2 The rest of the trust surface

| trusted | what stands in for it |
|---|---|
| **con-leche's own assumptions**: a set theory `V`, con-leche's soundness proof at the pinned revision, Lean's kernel checking the proofs, and the axioms `propext`, `Classical.choice`, `Quot.sound` | con-leche's own documentation |
| **Aeneas and Charon**: the Lean model is what the Rust means | Nothing; a translator bug is a hole.  The crate stays inside the documented subset (§7.1), and `AENEAS_FINDINGS.md` records what the port found, all of it worked around in the Rust |
| **`rustc`, the Rust standard library and the allocator** | Nothing.  This is the trade the project makes: these instead of Lean's compiler, runtime and GMP.  The mimalloc wrapper in `con-ron-dump` is the only `unsafe` code in the workspace; an allocator can change memory use and time, not a verdict |
| **`overflow-checks = true`** in the [release profile](https://github.com/leanprover/con-ron/blob/master/Cargo.toml#L22-L23) | The model is the checked-arithmetic one.  A build without it would wrap where the model fails |
| **The binary's instance and `main`**, [`std_io.rs`](https://github.com/leanprover/con-ron/blob/master/crates/con-ron/src/std_io.rs#L1-L12) and [`bin/con-ron.rs`](https://github.com/leanprover/con-ron/blob/master/crates/con-ron/src/bin/con-ron.rs#L152-L189) | §3.1: that a run that exits 0 is one of the model's (`Model.snapshotIo`), an assumption about the calls the run performs, not about the instance at every call.  The model's own premises (`AnswersAs`, `PoolSound`, `CodesSound`) are theorems.  The driver itself, from the argument parse to the exit code, is the extracted `driver::cli::run_args`, and every mode but the scheduler's is proved; the scheduler (`modular::schedule`, `schedule.rs`) is outside the theorems, as con-leche's is, and adds nothing to them (§3.5) |
| **The worker pool**, [`pool.rs`](https://github.com/leanprover/con-ron/blob/master/crates/con-ron/src/pool.rs#L50-L102) | One generic combinator, `parallel_all(n, workers, init, step, after)`, that knows nothing about checking.  Its contract is an argument about its control flow, not a proof: if it returns `Ok`, every index in `0..n` was claimed by some worker, and each worker built its state with `init` once and folded `step` over its claims in claim order, every step `Ok`.  That is `PoolSound`, and at the driver's steps the staged lemmas' `h8`; the proof reads it as [`ParallelAll`](https://github.com/leanprover/con-ron/blob/master/proof/ConRon/Refine2/Checker/Jobs.lean#L157-L161) and turns it into one accepting fold per worker.  The contract also promises that each worker's claims strictly increase: the code hands out claims off one monotone counter, and the pool's test asserts it.  Theorem 1 needs this: it inducts in fold order, and a job's start state is reached through the jobs its worker ran before it, whose own checks are known correct only at positions already proved.  The contract does not promise that an index is claimed only once (the code does that too); the proof does not need it.  Results are merged by index, and an accept means every slot is `Ok`.  Nothing is claimed about which worker ran which index: the staged lemmas relate each worker's walk to the twin separately.  Tests check the partition property generically, and that the check phase agrees with the one-worker walk and reports the first failure, at every worker count |
| **The file operations**, `olean_fs::StdFs` and `olean_fs::RunFiles` | That the answers of the operations a run performs are one snapshot's (§3.1 (1)).  The files' contents are not trusted |
| **`Native` errors: partial correctness** | Theorem 2 relates a Rust `Native` to the twin's `native` at the same point, and a twin `native` claims nothing about con-leche, so soundness is unaffected and completeness is not proved.  The arena's sites are the 2²⁷-entry arrays' capacity tests, mirrored by the twin; the one the twin does not mirror is the scanner's `u64` overflow on an oversized numeral (§6.5).  The pin decoder's `Native` is outside Theorem 2: the staged lemmas assume the embedded pins decode |

Nothing else: no `native_decide`, no `sorry`, and no axiom beyond the three
in §3.

## 9. Performance

<!-- perf-table:begin -->
Measured with `perf stat -e instructions:u,cycles:u`.  Instruction counts
are the measure of record, because they do not depend on machine load; wall
time and peak memory are secondary.  con-ron is its `cargo build --release`
binary (mimalloc, its default allocator) and con-leche its `lake build`
binary, both run with `--verified`; nanoda is its `cargo build --release`
binary (the system allocator) in its default serial configuration.  The
inputs are `lean4export` exports (made with Lean 4.35.0-rc3) of Lean's
`Init` (57 919 declarations) and of Mathlib (703 103).  The table is one
snapshot, taken on 2026-10-05: con-ron at `37ca84fe`, con-leche at its pin
`67f04630`, nanoda at `4c544ed4`.  `Init` wall time is the range of 3 runs
on a shared machine (one-minute load average 9.3–15.8 at the starts of the
runs); Mathlib was run once per checker, so it has no wall-time column.

| | `Init` instructions | `Init` wall, peak RSS | Mathlib instructions | Mathlib peak RSS |
|---|---:|---|---:|---:|
| **con-ron**, one worker | 211.50 G | 21.8–22.0 s, 0.56–0.64 GB | 3 848 G | 7.26 GB |
| **con-ron**, eight workers | 212.97 G | 5.4–5.6 s, 0.82–0.88 GB | 3 861 G | 7.55 GB |
| con-leche, one worker | 488.94 G | 48.2–48.3 s, 0.42 GB | 8 853 G | 7.31 GB |
| nanoda, one worker | 225.76 G | 23.4–23.9 s, 0.36 GB | aborted: memory cap (27 GiB) | 27.67 GB |

Single-threaded, con-ron executes 43.3 % of con-leche's instructions on
`Init` and 43.5 % on Mathlib, and 93.7 % and no figure (nanoda on Mathlib:
aborted: memory cap (27 GiB)) of nanoda's.  Eight workers change con-ron's
instruction count by +0.7 % on `Init` and +0.3 % on Mathlib (medians of the
runs throughout).  CLAUDE.md's memory budget is 3× con-leche's peak RSS on
the same export: every con-ron peak is within it (largest peak 0.88 GB
against 1.25 GB on `Init`, 7.55 GB against 21.94 GB on Mathlib).
`scripts/bench-baselines.sh` runs the measurements and
`scripts/perf-table.py` writes this section from its raw files (both:
`scripts/bench-baselines.sh --build --render --task <id>`);
`scripts/corpus.sh` builds the exports; the raw numbers are in DESIGN.md's
task #114 section.
<!-- perf-table:end -->

## 10. Keeping the port honest

**Provenance.**  Every item of the verified crate carries a doc line naming
the con-leche source it ports, `/// con-leche: <path>:<a>-<b> <declaration>`,
or `/// con-leche: none — <reason>`
([an example](https://github.com/leanprover/con-ron/blob/master/crates/con-ron-core/src/arena/handle.rs#L511-L514)).
`scripts/provenance.py check` verifies that each citation still names that
declaration at those lines of the pinned con-leche.  Arena items also carry
a `Lean twin:` line, which `scripts/twin-lines.py check` verifies against
`proof/ConRon/**`.

**The con-leche pin.**  con-leche is a `lake` dependency of `proof/`, pinned
by `rev` in `proof/lakefile.toml`.  To move the pin: edit the `rev`, run
`lake update con-leche` in `proof/`, then `scripts/provenance.py update`.
That moves citations whose text only moved, and marks those whose text
changed with a `CHANGED` line, which `check` rejects until the item is
re-ported.  DESIGN.md §7 has the procedure.

**Differential testing.**  `scripts/diff-e2e.sh` runs the binary on
con-leche's own test fixtures (918 runs) and compares each exit code with
con-leche's recorded one, in both modes and at several worker counts, and
ends with con-leche's display gate (three fixtures whose names and `safety`
field carry control sequences, run with `--progress=1`: no raw control, bidi
or zero-width character and no line starting with `::` may reach the
output).  This covers what the proof does not: the driver and the pool.  CI
runs it (`.github/workflows/ci.yml`).  `scripts/diff-olean.sh` runs con-leche's
`.olean` table (`tests/olean.sh`, 801 cases, of which 22 test what con-ron does not
have, on fixtures compiled by its
`tests/olean/build.sh` under `_tmp/`) against the binary, and CI runs that too;
with `--compare` it also compares the reader's records with lean4export's, on
`Init` and on one constant's cone, which needs an exporter and is not in CI.

**The gates.**  `scripts/gates.sh` runs before every commit
([the steps](https://github.com/leanprover/con-ron/blob/master/scripts/gates.sh#L6-L45)).
It stops at the first failure of: `cargo build` (warnings denied) and
`cargo test`; the style lint and the dead-code check (`scripts/dead-rust.py`,
no public Rust item without a caller); the provenance check and the twin-line check; this
document's link check (`scripts/overview-links.sh`) and holes table
(`scripts/holes.sh --check`); the checks that the embedded pin text, the
Rust prelude text and the twin's prelude bytes are con-leche's
(`gen-pins.sh`, `gen-prelude.sh`, `gen-prelude-lean.sh`, each `--check`);
`scripts/extract.sh --check`; and `lake build` of the default targets, which
include `ConRonBridge`, `ConRonRefine2` and `ConRonMainTheorem`, failing on any
warning from `proof/`'s own sources.

**Upstream patches.**  The Aeneas Lean library is a git dependency on a fork,
[`nomeata/aeneas`, branch `con-ron`](https://github.com/nomeata/aeneas/tree/con-ron):
the Aeneas commit the flake pins plus two commits that move its toolchain
and Mathlib to con-leche's and keep absolute source paths out of the extracted
`.olean`s (so one Lake cache serves every checkout; upstream as
AeneasVerif/aeneas#1617).  The Aeneas translator, Charon and con-leche are
used unpatched.

## 11. Module map

Rust modules mirror con-leche's files, and function names are con-leche's in
snake case.  Twin files mirror the Rust modules.

**Rust** (`crates/`)

| where | what |
|---|---|
| [`con-ron-core/src/arena/`](https://github.com/leanprover/con-ron/blob/master/crates/con-ron-core/src/arena/mod.rs#L1-L22) | the checker: `handle`, `store` (§4), `monad` (`AState`, the memos), `core_state` (the caches), `expr_ops`, `loop_spec` (specialised recursors, §5), `core` (the type checker), `decl_check`, `check_decl` (one declaration's check), `inductives/` (the uniform inductive route: `block_shape`, `class_read`, `field_tele`, `positivity`, `gen_rec`, `rec_check`, `stream_recs`, `block_install`, …), `install` (what a declaration adds), `stream_index` (the index and a record's job), `justify` (a comparison's holes), `axiom_rule` (the axioms behind what the checker computes with, §6.4), `checker` (the check phase's sequential pieces), `config` (the run's configuration), `pins` |
| [`con-ron-core/src/frontend/`](https://github.com/leanprover/con-ron/blob/master/crates/con-ron-core/src/frontend/mod.rs#L19-L31) | the parser: scanner, record assembly, ground hoist, prelude |
| `con-ron-core/src/driver/` | the driver over the trait `CheckerIo` (`frontend/checker_io.rs`, con-leche's class `CheckerIO`): `cli` (the argument parse, `run_args`), `check_main`, `compare_json`, `compare`, `compare_module`, `graph`, `worker`, `modular` — every mode of the binary |
| [`con-ron-core/src/kernel/`](https://github.com/leanprover/con-ron/blob/master/crates/con-ron-core/src/lib.rs#L33-L54) | representation-free types (`Name`, `Level`, `PropWhen`, `CheckError`, `CheckMode`), the pinned data as `Expr` values, `pins_text` and `pins_decode` |
| `con-ron-core/src/ron/` | replacements for the Lean runtime: `nat` (bignum), `hashmap`, `hashmap2`, `ptr` (`Arc`) |
| `con-ron/src/` | unverified: the binary's `main`, its instance `std_io::StdIo` (the file operations of `olean_fs`, the worker map over `pool`, the rendering of every line with `driver` and `render`), the scheduler (`modular`, `schedule`), and `olean-compare` |
| `con-ron-dump/` | unverified: the `con-ron-pins/2` writer and its test-only reader, the global allocator |

**Lean** (`proof/ConRon/`)

| where | library | what |
|---|---|---|
| `Generated/` | `ConRon` (default) | the committed Aeneas model and the hand-written hole models |
| `Refine/` | `ConRon` (default) | the leaf tier (§7.7) |
| `Arena/` | `ConRonArena` (default) | the twin (B), with `Denote.lean`, `WF.lean`, `WFProofs.lean` |
| `Bridge/` | `ConRonBridge` | Theorem 1 |
| `Refine2/` | `ConRonRefine2` | Theorem 2; `Tactic/` holds `lockstep` |
| `MainTheorem.lean` | `ConRonMainTheorem` (default) | the ten main theorems (§3) |
| `MainTheorem/` | `ConRonMainTheorem` (default) | their proofs: the driver walks, the staged lemmas (`Stages.lean`), the conclusions in con-leche's words |

`vendor/aeneas/` is Aeneas as a submodule, for its documentation (the Lean
library is a git dependency of `proof/`, §10); `scripts/` holds the gates and tools of §10.
