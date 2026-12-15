# Working on con-ron

Read `DESIGN.md` first: it holds the design decisions, the plan, the
iteration protocol and the task log.  Keep it current; append a task
section for every task you land.

* Environment: `direnv` + `flake.nix` provide `cargo`/`rustc` (Charon's
  pinned nightly), `charon`, `aeneas`.  Lean comes from the system `elan`.
* **`README.md` is human-written.**  Agents may move a link anchor or update a number in it
  (the link gate's `--follow`/`--update`); never add, remove or reword its prose, even when it
  is stale — draft the wording in your report for the maintainer instead.  A brief never lists
  README.md as a file to edit.
* con-leche is the source of truth for what to port: one Rust module per
  Lean file, functions in the same order, each with a doc comment naming
  its source line.  It is a plain `lake` dependency of `proof/` (task #91;
  a vendored `git subtree` for tasks #74–#90, a submodule before that) —
  pinned by `rev` in `proof/lakefile.toml`, resolved from
  `proof/lake-manifest.json`.  `scripts/provenance.py dir` prints its
  checked-out package directory (ordinarily
  `proof/.lake/packages/con-leche`, but never hard-code that: the packages
  directory is a link to the shared `_tmp/lake-packages-<tag>`, made by
  `scripts/link-lake-packages.sh`, and `dir` is what every script uses to
  find it).  `<tag>` is the toolchain tag of `proof/lean-toolchain` (e.g.
  `_tmp/lake-packages-v4.37.0`), so a sync that moves the toolchain resolves
  the new package set beside the old.  It needs `lake update
  con-leche` in `proof/` (once `lakefile.toml` is in place) before anything
  can read it.  The Aeneas Lean library is a git dependency too (task
  #202): the maintainer's fork `nomeata/aeneas`, branch `con-ron`, pinned
  by `rev` (= the flake's Aeneas commit plus three Lean-only commits), so
  con-ron is an ordinary Lake package other projects can `require`.
  `vendor/aeneas` holds the Aeneas docs (`documentation/*.md`,
  `documentation/skills/*`), and is still a submodule.
* Rust style rules for Aeneas are in `DESIGN.md` §3.4 and enforced by
  `scripts/lint-rust-style.sh` and `scripts/provenance.py check`
  (DESIGN.md §3.7).
* **Gate latency: build the MODULE in the inner loop, the gates at the end.**
  `scripts/gates.sh` is the *landing* gate, not the edit loop.  An agent
  filling in a `sorry` has changed one module: `lake build
  ConRon.Refine2.Specs` (or whichever) is what tells it whether the proof
  went through, and it costs seconds where the full gates cost minutes —
  `extract-check` alone is 100–300 s, and a merge that moves
  `Generated/Funs.lean` re-elaborates it (~130 s) and everything above it.
  Run the module build after every edit, the whole-target build
  (`lake build ConRonBridge` or `lake build ConRonRefine2` for one tier;
  plain `lake build` builds every library of the chain, task #98-TIDY) when
  a file is finished, and `scripts/gates.sh` once before reporting.  Never
  run the gates to check a single proof.
* **`scripts/gates.sh` is the one command every task must run before
  committing**: `cargo build`, `cargo test`, the style lint, the provenance
  check, the
  OVERVIEW link gate, the pin check, `scripts/extract.sh --check`
  and `cd proof && lake build` (all default targets: both theorems and the
  capstone; **failing on any warning from `proof/`'s own sources**, task
  #102 — fix the warning, do not silence it without a reason in DESIGN), in
  that order, one OK/FAIL line each,
  stopping at the first failure.  On a many-core machine con-leche's first
  build can exhaust memory; cap the parallelism with `LAKE_JOBS=N
  scripts/gates.sh`.
* The Lean model of the crate is *committed*, under `proof/ConRon/Generated/`;
  regenerate it with `scripts/extract.sh` whenever `crates/con-ron-core`
  changes, and commit the result in the same commit.
* `lake build` and `ulimit -v` do not mix: Lean reserves address space per
  thread, and under `ulimit -v 60000000` the build aborts with "failed to
  create thread" on the Mathlib-side modules even at `LEAN_NUM_THREADS=1`.
  Run Lean builds with no `ulimit -v` (or 200 GB), `LEAN_NUM_THREADS=1`
  when a module aborts, `LAKE_JOBS=4`; the `ulimit` rule below is for
  CHECKER runs, not for `lake`.
* Large artifacts (exports, scratch builds) go to `_tmp/` (gitignored).
  Run every checker under `timeout` and **always** under `ulimit -v`: a
  runaway checker must die rather than take the machine down.  The budget for
  a con-ron run is at most 3× what con-leche needs on the same input
  (measured: `Init` 0.5 GB, `Init+Std+Lean` 1.3 GB, Mathlib 8.6 GB); if
  con-ron exceeds it, that is a bug to investigate and fix before running
  anything larger — never raise the limit instead.
* **Measuring**: the measure of record is
  `perf stat -e instructions:u,cycles:u`, which does not depend on what else
  the machine is doing.  Wall time is secondary and only meaningful from
  several runs of a benchmark small enough to repeat (`Init`, the fixtures) —
  never from one run of a large one.  Report the spread when you report wall
  time.
* **A new worktree starts with no `proof/.lake/build`**, and never copies
  another tree's: the shared Lake cache below restores what it has, and a
  cold build of the rest is minutes.  A copied build
  made Lake rebuild `Generated/Types` and miss the cache for everything above
  it (task #97-P3-Ind round 7; the cause was Aeneas writing absolute source
  paths into the `Generated/*.olean`s, task #103, patched by #104).
* **The shared Lake artifact cache** (task #97-CACHE).  Lake 5 keeps a
  content-addressed local cache keyed by each module's *input hash* — source
  bytes, import artifact hashes, toolchain, options, module name — with **no
  absolute path in the key**, so one cache serves every worktree, every
  branch, and survives a worktree being deleted.  `flake.nix` points
  `LAKE_CACHE_DIR` at `$CON_RON_ROOT/_tmp/lake-cache`, which is the shared
  `_tmp/`, so all worktrees already read the same cache; Lake's own default
  (`$ELAN_HOME/toolchains/<tc>/lake/cache`) is a separate bind mount in the
  sandbox and would *copy* instead of hard-link, so do not use it.
  * **Reading is automatic and free**: a fresh worktree restores every
    module the cache has, hard-linked into `proof/.lake/build` (0 bytes of
    disk), in seconds.  An empty cache changes nothing.
  * **Writing: `scripts/gates.sh` seeds it** (task #177) after every green
    `lake-build`, in its `lake-seed` step (`LAKE_SEED=0` skips it; CI sets
    that).  Seeding is one build, run from a tree that already has the
    artifacts: `LAKE_ARTIFACT_CACHE=true LAKE_RESTORE_ARTIFACTS=true lake
    build <targets>` — it re-elaborates nothing when the tree is up to date,
    it just hard-links what is already there into the cache, in seconds.  So
    every gated tree's modules are there for the next checkout with the same
    bytes: a lane merge, the merge queue, the main tree after a landing.  By
    hand, the same command seeds a module you built without the gates.
  * **A hit needs the whole import closure to match**, so for a sync split
    into Lean lanes, **the Rust and its extraction land on the bump branch
    BEFORE the lanes fork** (DESIGN §7, step 2): then every lane and the
    merged tree share `Generated/Funs.lean`, which sits under ~90 % of the
    build, and a lane merge restores instead of re-elaborating.  Two lanes
    that each changed the Rust (#172) miss everything above `Funs`.
  * `lake cache get`/`put` are for *remote* services (Reservoir/S3) and are
    irrelevant here.  `lake cache clean` (or `rm -rf _tmp/lake-cache`) is
    the only GC there is: the cache pins every artifact ever written to it,
    so it grows across bumps and wants an occasional sweep.
  * **Caveat for the shared `_tmp/lake-packages-<tag>`**: a writable-cache build
    also caches the *dependency* packages in the target's import closure,
    which chmods their build files to `r--r--r--` and rewrites their
    `.hash` files.  That is Lake's normal behaviour and is harmless, but it
    is a write to shared state, and the gates' seed now makes it from every
    worktree, deliberately (task #177).  In practice it had already
    happened: the shared con-leche oleans were `r--r--r--` and every
    dependency package was in `_tmp/lake-cache` before the gates seeded.  A
    sync's lanes read the bump's private package copy anyway.  Do not turn
    `LAKE_ARTIFACT_CACHE` on in the environment (every inner-loop build
    would write); the gates' step is the one writer besides `land`.
* **Shared state between agent worktrees.** `_tmp/` is one directory shared
  through a symlink by every worktree: never rebuild, clean or re-copy
  `_tmp/lake-packages-<tag>` (the Aeneas library, Mathlib, con-leche) from a worktree
  — if `proof/.lake/packages` is missing, run `scripts/link-lake-packages.sh`
  (it links it to `_tmp/lake-packages-<tag>`) and nothing else; `extract.sh` and
  `gates.sh` key their scratch and log directories by checkout for the same
  reason.  Since task #91 this extends to con-leche: its lake package
  directory lives under that same shared `_tmp/lake-packages-<tag>`,
  so `lake update con-leche` in one worktree's `proof/` moves the checkout
  every other worktree reads (the same holds for `lake update aeneas`).  Never edit it directly from an agent.  **A
  con-leche bump (a sync) is `scripts/bump-con-leche.sh`** (task #108,
  DESIGN.md §7): `start <rev> --task '#N'` makes the worktree with its own
  reflink copy of the packages, moves the pin in the working tree only,
  classifies the provenance findings and prints the work order; `measure`,
  `pin` (the pin files, committed LAST) and
  `land --report <file>` (the `--no-ff` merge, cache seed, drop, then
  `scripts/sync-shared-con-leche.sh`, the only sanctioned move of the shared
  checkout) follow.  Never `lake update con-leche` against the shared
  directory.
* **`proof/` elaborates under Lean's default options** (task #201): its
  `lakefile.toml` has no `[leanOptions]`, so `lake env lean <file>` and
  `lake build <module>` elaborate a file alike.  Do not set
  `backward.do.legacy` or `backward.isDefEq.respectTransparency` again,
  globally or per file: the twin must elaborate as con-leche does.  A
  `simp only [f]` whose `f` is a `rfl` equation leaves an `if`'s or a
  `decide`'s instance stating the old condition, which `rw`, `split` and
  `decide_eq_true_eq` then reject at instance transparency: unfold with
  `dsimp +instances only [f]` instead (DESIGN `### Task #201`).
* **Never run `lake -d proof …` from the worktree root.**  The root has no
  `lean-toolchain` matching `proof/`'s, so elan picks a different Lean (4.34
  on 2026-09-23) and the build rewrites shared con-leche `.olean`s under
  `_tmp/lake-packages-<tag>` with an incompatible header, breaking every other
  agent's build until restored from `_tmp/lake-cache`.  Always `cd proof`
  (or `env -C proof lake build …`).
* **An agent's `cd` does not persist between tool calls.**  `cd <main tree>
  && python3 …` in one call edits the MAIN TREE, and the next call's
  `git commit` then runs back in the worktree — so the edit lands on the
  integration branch and the commit message ends up on something else.
  That is how `a0a0c6a9` arrived on `arena` from a running agent (task
  #97-P3-Core round 3, diagnosed by the agent itself).  Never reach out of
  the worktree: do every edit with a path relative to the worktree, and if
  a file genuinely belongs to another checkout, say so in the report
  instead of editing it.
* **Lane agents SUBMIT; the merge queue lands** (task #97-MQ, maintainer's
  instruction 2026-09-23; replaces "agents land their own branches").  One
  long-running *queue agent* owns every merge into the integration branch
  (`arena` during the campaign), so merges are sequenced and no lane re-merges
  and re-gates because another lane landed first.
  * **Lane agent**, when the round is done: merge `arena` into your branch
    once, run `scripts/gates.sh` there, then `scripts/submit.sh <your
    worktree path> "<one-line note>"` and report to the coordinator (landed
    = "submitted at <commit>").  Do not run `land.sh`, do not re-merge if
    `arena` moves, and do not commit to that branch again — the queue merges
    the submitted commit and deletes the branch.  If the queue bounces it,
    fix, commit, re-submit.
  * **Queue agent**: takes `_tmp/merge-queue` in order, merges each commit
    into its own worktree `_tmp/wt-mq` (a branch following `arena`), runs
    `scripts/gates.sh --only <steps>` for the steps the merge's delta can
    touch (see DESIGN `### Task #97-MQ` for the path→step table), merges
    each lane into `mq` with `git merge --no-ff` and the lane's report as the
    message (task #160), fast-forwards the main tree to `mq`
    (`git -C <main> merge --ff-only mq`), and drops the
    lane's worktree with `scripts/drop-worktree.sh`.  It resolves MECHANICAL
    conflicts only (DESIGN.md appends, import lists, generated axioms/census
    output, overview-links anchors); anything that needs a proof changed is
    bounced to the lane with the error.  It may batch several queued
    branches under one gate run and back one out if the batch goes red.
  * `scripts/land.sh` stays for the queue agent's own use and for when no
    queue is running.
  * A follow-up slice's DESIGN text goes directly under the lane's own
    `### Task …` heading (as `#### Slice N`), never appended at the end of
    DESIGN.md — end-of-file appends from concurrent lanes land under the
    wrong heading (found by the merge queue twice).
* **Theorem 1 verification conditions are closed by `vcgen` and `grind`
  inside `SymM`** (DESIGN `### Task #123`).  A walk proof in
  `proof/ConRon/Bridge/**` is `sym only [bridge_grind, local facts…] =>
  vcgen [f, callee specs as terms…] <;> finish`: one `SymM` context per
  theorem, no custom closer, nothing between `vcgen` and `finish`, and no
  positional addressing (`case vcN`, `rename_i`, positional `next =>`).  The
  mathematics is in `@[bridge_grind]` lemmas — the shared vocabulary in
  `Bridge/Grind.lean`, a walk's own lemmas next to it.  A lemma is
  `grind`-shaped when every variable occurs in a pattern, a callee's answer
  is ONE premise, facts are equations over named projections (no `∃` or
  disjunction in a premise or a callee's post), no `∃` in a postcondition
  (witnesses are denotations, i.e. functions of handles: state them as
  equations over the denotation functions), no `fun` reaches `grind`
  (answers are named predicates such as `MapRel`), each con-leche function a
  walk compares against has one unconditional equation over tags and
  projections, and a multi-pattern that would pair unrelated terms carries a
  `where guard` (a `grind_pattern` constraint on the plain lemma is preferred
  over restating it).  Raise `finish`'s limits (`gen`, `ematch`, `branches`; `splits` is ignored since v4.37.0) only
  locally, with the reason in a comment.  A genuine `vcgen`/`grind`/`Sym`
  limitation gets a minimal standalone reproducer in
  `_tmp/corpus/vcgen-grind/`, not a silent workaround.
* **`Refine2/Tactic/Lockstep.lean` is shared core.**  Lanes extend the
  `lockstep` tactic through its extension points — `@[lockstep]`/
  `@[lockstep_inline]` lemmas and the side-goal tier's `macro_rules` — and do
  not edit existing alternatives.  If a change to the core is unavoidable,
  make it a separate small commit and name it in the report, so the queue can
  land it ahead of dependent work.  Handle-level `@[lockstep]` prims
  (`*_eq2_spec`, `*_dup2*`, and similar) live only in
  `Refine2/Tactic/Prims.lean`.  Before adding one, grep for it there; if it
  is missing, add it there as a separate small commit (found by the merge
  queue: `dup2_*` and `eidx_eq2_spec` each broke a merge).
* **Landing a branch (merge discipline).**  The *agent* merges master into
  its branch and runs the gates there; the landing is then a **`--no-ff`
  merge** of that branch into master (maintainer, 2026-11-17, task #160 —
  never a fast-forward, never a rebase): `scripts/land.sh <worktree>
  <report-file>`, whose merge commit message is the task's FINAL REPORT
  (subject `Task #N: merge <branch> — <summary>`, then what changed, the
  gates, the measurements, what was left, and the trailer).  So master's
  first-parent history is one merge commit per task, each carrying its
  report.  `land.sh` refuses unless master is already merged into the branch,
  so the landing merge adds nothing ungated; if master moved in between, the
  agent merges master again and re-runs the gates — unless what moved on
  master since the last gated state is clearly irrelevant (documentation
  only, a script the gates do not run), in which case skip the gates, or the
  gates the change cannot touch, to keep development velocity.  The gates
  are not run a second time on master after the landing merge.  Landing then
  finishes with
  `scripts/drop-worktree.sh <its worktree path>` — which removes exactly
  that worktree, its branch and its per-checkout scratch under `_tmp/`, and
  refuses a branch that is not merged.  Nothing sweeps
  worktrees automatically (an agent may be working in one).  Task scratch
  under `_tmp/` is deleted once its numbers are in DESIGN.md; the corpus and
  `_tmp/lake-packages-<tag>` stay.

  **A landing is three steps, not two: merge, drop the worktree, STOP THE
  AGENT.**  A finished agent is still a live subagent holding its context;
  nothing sweeps them, and in every view except an explicit listing a finished
  agent looks exactly like a working one, so the step is invisible when it is
  skipped and they pile up.  `scripts/drop-worktree.sh` prints the agent id to
  stop as its last line — do it then, not in a later sweep.  The same goes for
  the scratch: the script deletes every `_tmp/*-<key>` (the naming rule of
  all per-checkout scratch, task #108), and skipping it once cost 13 GB of
  orphans on a shared machine.
* Commit often; the maintainer pushes and opens PRs.
* **Co-author trailers.**  A commit an agent writes ends with that agent's
  own `Co-Authored-By:` line (its own model name, as its harness gives it).
  A commit a script makes on its own (`bump-con-leche.sh`'s update and pin
  commits, and the like) is mechanical and carries no trailer: never
  hard-code one into a script.
