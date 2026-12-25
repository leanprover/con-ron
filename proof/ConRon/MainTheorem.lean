import ConRon.MainTheorem.Driver
import ConRon.MainTheorem.Model
import ConRon.MainTheorem.CompareJson
import ConRon.MainTheorem.Oleans
import ConRon.MainTheorem.Modular
import ConRon.MainTheorem.Conclusions
import ConRon.MainTheorem.CompareOleans
import ConRon.MainTheorem.CompareModular
import ConRon.MainTheorem.AxiomRuns

/-!
# `ConRon.MainTheorem` — the main theorems about the binary (task #171, DESIGN.md §3.9)

The twin of `ConLeche/MainTheorem.lean`: the same theorem names, in the same order, with the
same statements word for word, and after them those of con-leche's four theorems about runs that
allow axioms, but con-leche's run premise `ModelIO.CanGive (Driver.runArgs
args) fs 0` is con-ron's `ConRon.CanGive args fs 0` (`MainTheorem/Model.lean`): the extracted
driver `driver::cli::run_args` exits 0 on the argument list `args` at the MODEL instance of the
trait `CheckerIo`, `Model.snapshotIo fs`, from some oracle.  The model is con-ron's `ModelIO`:
its file operations answer from the snapshot `fs` (a failure where `fs` has no answer, and at a
path that is not a well-formed string); every escape that answers a value (the help's and the
scheduler's exit codes, the hardware thread count, the copies' error) takes its answer from the
oracle, so any value of its type is possible; the worker map folds each job over the claims the
oracle picks; the code map runs every job; the notifications do nothing.  That the model
answers as `fs` and keeps the two maps' contracts are theorems about it
(`Model.snapshotIo_answersAs`, `snapshotIo_poolSound`, `snapshotIo_codesSound`), which the walks
use through the instance-generic `CanGiveConforming` (`CanGive.conforming`).

**What is proved, and what is trusted** (con-leche's `ConLeche/Frontend/CheckerIO.lean`, its
module doc, says the same of its binary; OVERVIEW §3.1 is this paragraph's table).  The
theorems say: every run of the model that exits 0 implies the statement.  The binary's `main`
(`crates/con-ron/src/bin/con-ron.rs`) is the argument list's code points (an argument that is
not UTF-8 is exit 3), the checking thread, the same generic `run_args` at the binary's instance
`StdIo` (`crates/con-ron/src/std_io.rs`), the flush and the exit with the code `run_args`
returned; those lines are read, not proved.  The code is computed by the extracted driver and
returned outside every escape.  A run of the binary that exits 0 is one of the model's runs,
with that code, if

1. every file operation the run PERFORMS answered as one snapshot `fs` of the files: the same
   value where the model has one, and a failure where the model fails (`StdIo` fails at a path
   with a code point that is not a character, at a real path that is not valid UTF-8, at a size
   its file's contents do not end at, and at a path whose file was replaced between two
   openings of it; it reads every byte range through the run's one handle of the file, up to
   where a read finds the end).  Those checks catch a path replaced by another file, not a file
   rewritten in place: that the files do not change during the run is assumed, as con-leche
   assumes it, not enforced;
   and the Rust's spelling of a module's file (`files::mod_file_of`) is upstream's (`modFile`):
   both append the module's names to the directory with a `/` (upstream's `joinName`, con-leche
   task #649), which is not proved here, so the model also fails where they would differ;
2. the escapes and notifications do not change what the file operations see (none writes a file
   a check reads: they print, read the clock, count threads, keep what the run built, and start
   the scheduler, whose workers only read) and do not end the process with exit code 0;
3. the two maps' actual runs are some oracle's: the worker map (`pool::parallel_all`) runs each
   worker from the job's first state over the positions it claims, in increasing order, every
   position claimed, and answers `Ok` only when every step did, which is an argument about its
   control flow; the code map runs every module's step and answers their codes in order; and
4. Rust, its standard library and Aeneas run and model the code as written.

The argument is then con-leche's: the extracted code is the same at both instances; at every file
operation the run performs, the binary's answer is, by (1) and (2), the model's; at every escape
the binary's answer is SOME value of its type, and the model has an oracle that gives it (the
oracle is chosen after the run, answer by answer); at each map, by (3), an oracle's claims give
the binary's answer.  So, by induction along the run, a run of the binary that reaches the exit
with 0 is one of the model's runs, and what is proved of all of those holds of it.  Calls the run
does not perform constrain nothing.

What differs from con-leche: an ORACLE in the instance's state where con-leche has a
non-determinism monad (Aeneas models a trait method as a function, so "any outcome" is "the
oracle's", the oracle existentially chosen); and POSITIONAL reads (`read_range`) where con-leche
opens a handle and reads it forward (the model's `ModelIO.read` slices the file from the
handle's position; con-ron's slice is at the offset the reader passes, the reader's own
position).  One `&self` escape answers a value, `worker_copies`, inside the code map where the
instance is shared: in the model its answer is the oracle's function of its arguments, so it
claims that two calls with the same arguments at one state agree, which the binary's
(deterministic in its arguments) does; and it can only turn an accept into a failure.

**Several processes.**  `main_modular`, `main_modular_compare` and
`main_modular_compare_no_False` are about several runs of the binary: they assume (1) to (4) of
every run, with one snapshot for all of them, as con-leche's do.

**The proofs.**  Each theorem is a walk of the extracted driver and a conclusion.  The walk
(`MainTheorem/Driver.lean`, `CompareJson.lean`, `Oleans.lean`, `Modular.lean`,
`CompareOleans.lean`, `CompareModular.lean`, over the argument parses of `Args.lean`,
`ModArgs.lean` and `CmpArgs.lean`) inverts `run_args` at the theorem's argument list, one
lemma per driver function, down to the calls of the verified stages, and hands them to the
staged lemmas of `MainTheorem/Stages.lean`: one premise per call, Theorem 2 (the Rust refines the
twin), then Theorem 1 (the twin refines con-leche's pure checker).  `MainTheorem/Conclusions.lean`
turns the staged conclusions into con-leche's words with con-leche's own soundness theorems:

| theorem | the walk | the conclusion |
|---|---|---|
| `main_json_model`, `main_no_False` | `json_stages_of_canGive` | `json_model_of_stages`, `json_no_False_of_stages` |
| `main_compare_json_model` | `compare_json_stages_of_canGive` | `compare_json_model_of_stages` |
| `main_oleans` | `run_args_oleans`, `OleanStages.twin` | `stagesO_isModel` |
| `main_compare_model` | `run_args_cmp`, `CmpOleanStages.twin` | `stagesOC_isModel` |
| `main_modular`, `main_modular_one` | `modular_of_canGive`, `modular_one_of_canGive` | `Stages.model_modular_of` |
| `main_modular_compare`, `main_modular_compare_one`, `main_modular_compare_no_False` | `modular_cmp_facts_of_canGive`, `modular_cmp_one_of_canGive` | `cmp_family`, `cmp_no_False` |
| `main_json_withAxioms` | `json_stages_of_canGive` | `stages_isModelWithAxioms` |
| `main_compare_json_solved` | `compare_json_stages_of_canGive` | `stagesC_isModelOfSolved` |
| `main_oleans_withAxioms` | `run_args_oleans`, `OleanStages.twin` | `stagesO_isModelWithAxioms` |
| `main_compare_solved` | `run_args_cmp`, `CmpOleanStages.twin` | `stagesOC_isModelOfSolved` |

A run with `--allow-axioms` has the walk and the stages of the run without it (the flag is a parameter,
`allow`), and after each check phase the axioms' check (`hrule`).

The proofs use the axioms `propext`, `Classical.choice` and `Quot.sound`, and no other (the
census at the end of this file).  The embedded pin text `PINS_TEXT` is an opaque constant of the
model (task #199): the theorems hold whatever text the binary embeds.
-/

open ConLeche (IsModel constantsOf jsonWithTheoremFalse FS)
open ConLeche.Frontend (parseChunks)

namespace ConRon.MainTheorem

universe w

open ConLeche ConLeche.Frontend in
/-- con-leche: ConLeche/MainTheorem.lean:47-51 main_json_model —
**An accepted file's records have a model**: an exit 0 of `-- <file>` read the file as
records that have a model in every set theory. -/
theorem main_json_model (V : Type w) [SetTheory V] {file : String} {fs : FS}
    (h : ConRon.CanGive ["--", file] fs 0) :
    ∃ b r, fs.file file = some b ∧ parseChunks [b] = .ok r ∧
      ∃ model, IsModel V model (· ∈ constantsOf r.decls.toList) :=
  have ⟨b, hb, ⟨h1, h2, hreads, h3, h4, hpins, h5, hcfg, h6, h7, h8, _, hcat⟩⟩ :=
    ConRon.json_stages_of_canGive (allow := false) h.conforming
  have ⟨r, hp, hm⟩ := json_model_of_stages V h1 h2 hreads hcat h3 h4 hpins h5 hcfg h6 h7 h8
  ⟨b, r, hb, hp, hm⟩

open ConLeche ConLeche.Frontend in
/-- con-leche: ConLeche/MainTheorem.lean:56-59 main_no_False —
**No accepted file declares a theorem of type `False`**: no exit 0 of `-- <file>` reads a
`jsonWithTheoremFalse` file. -/
theorem main_no_False (V : Type w) [SetTheory V] {file : String} {fs : FS} {b : ByteArray}
    (h : ConRon.CanGive ["--", file] fs 0) (hb : fs.file file = some b)
    (hF : jsonWithTheoremFalse [b]) : False :=
  have ⟨b', hb', ⟨h1, h2, hreads, h3, h4, hpins, h5, hcfg, h6, h7, h8, _, hcat⟩⟩ :=
    ConRon.json_stages_of_canGive (allow := false) h.conforming
  have hbb : b' = b := Option.some.inj (hb'.symm.trans hb)
  json_no_False_of_stages V (hbb ▸ hcat) hF h1 h2 hreads h3 h4 hpins h5 hcfg h6 h7 h8

open ConLeche ConLeche.Frontend in
/-- con-leche: ConLeche/MainTheorem.lean:64-68 main_compare_json_model —
**An accepted comparison's challenge file has a model**: an exit 0 of `--compare -- <c> <s>`
read the file `c` as records that have a model in every set theory. -/
theorem main_compare_json_model (V : Type w) [SetTheory V] {c s : String} {fs : FS}
    (h : ConRon.CanGive ["--compare", "--", c, s] fs 0) :
    ∃ bC rC, fs.file c = some bC ∧ parseChunks [bC] = .ok rC ∧
      ∃ model, IsModel V model (· ∈ constantsOf rC.decls.toList) := by
  obtain ⟨bC, bS, hbC, -, h⟩ := ConRon.compare_json_stages_of_canGive (allow := false) h.conforming
  cases h with
  | intro h1 h2 hreadsC hreadsS hcat _ h3 h3S hdup h4S hpins h5 hcfg h6S h7S h8S hruleS h4 hsorry hside
      hsol hinst h6 h7 h8 _ =>
    obtain rfl := axiom_rule_off (hcfg ▸ hruleS)
    obtain ⟨rC, hp, hm⟩ := compare_json_model_of_stages V h1 h2 hreadsC hreadsS hcat h3 h3S hdup h4S
      hpins h5 hcfg h6S h7S h8S h4 hsorry hside hsol hinst h6 h7 h8
    exact ⟨bC, rC, hbC, hp, hm⟩

open ConLeche ConLeche.Frontend in
/-- con-leche: ConLeche/MainTheorem.lean:79-85 main_oleans —
**An accepted module's closure has a model**: every exit 0 of `--olean --search-path=<dirs>
-- <root>` read every module `root` imports, itself included, as the specification reads it (its
view), and has a model of the constants of those modules. -/
theorem main_oleans (V : Type w) [SetTheory V] {dirs root : String} {r : Name} {fs : FS}
    (hr : Olean.parseModName root = some r)
    (h : ConRon.CanGive ["--olean", "--search-path=" ++ dirs, "--", root] fs 0) :
    (∀ m, Olean.InClosure (Driver.searchPathOf dirs) fs #[r] m →
      ∃ d, Olean.ViewOf (Driver.searchPathOf dirs) fs m d) ∧
    ∃ model, IsModel V model (Olean.closureConstants (Driver.searchPathOf dirs) fs #[r]) :=
  oleans_of_canGive V hr h.conforming

open ConLeche ConLeche.Frontend in
/-- con-leche: ConLeche/MainTheorem.lean:93-103 main_compare_model —
**An accepted comparison's challenge closure has a model**: every exit 0 of `--olean
--compare --trusted-search-path=<T> --search-path=<D> -- <c> <s>` has every module of the
challenge's closure with its view and a model of the constants of those modules, read through the
challenge's directories, on every snapshot that agrees with the run's below them: the closure's
files are below the challenge's directories. -/
theorem main_compare_model (V : Type w) [SetTheory V] {T D c s : String} {C S : Name} {fs : FS}
    (hc : Olean.parseModName c = some C) (hs : Olean.parseModName s = some S)
    (h : ConRon.CanGive ["--olean", "--compare", "--trusted-search-path=" ++ T,
      "--search-path=" ++ D, "--", c, s] fs 0) :
    ∀ fs', FS.AgreeUnder (Driver.trustedOr (Driver.searchPathOf T) (Driver.searchPathOf D)) fs fs' →
      (∀ m, Olean.InClosure (Driver.trustedOr (Driver.searchPathOf T) (Driver.searchPathOf D)) fs'
        #[C] m → ∃ d, Olean.ViewOf
          (Driver.trustedOr (Driver.searchPathOf T) (Driver.searchPathOf D)) fs' m d) ∧
      ∃ model, IsModel V model (Olean.closureConstants
        (Driver.trustedOr (Driver.searchPathOf T) (Driver.searchPathOf D)) fs' #[C]) :=
  compare_of_canGive V hc hs h.conforming

open ConLeche ConLeche.Frontend in
/-- con-leche: ConLeche/MainTheorem.lean:119-136 main_modular —
**An accepted modular check has a family of models**: on a snapshot where `--check-graph
--search-path=<dirs> -- <root>` exits 0 and every module of the headers' closure of `root` has
an exit 0 of `--olean --module`, every module of the closure has its view, every part a module of
it loads decodes, every module of the closure has a model of its constants, and the models agree
on what the modules see of each other. -/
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
        Olean.Sees (Driver.searchPathOf dirs) fs m n m' → model m n = model m' n) :=
  modular_of_canGive V hr h.conforming
    fun m hm => (hwork m hm).imp fun _ h => ⟨h.1, h.2.conforming⟩

open ConLeche ConLeche.Frontend in
/-- con-leche: ConLeche/MainTheorem.lean:141-155 main_modular_one —
**The same, in one process**: every exit 0 of `--olean --modular --search-path=<dirs>
-- <root>` has the family of models of `main_modular`. -/
theorem main_modular_one (V : Type w) [SetTheory V] {dirs root : String} {r : Name} {fs : FS}
    (hr : Olean.parseModName root = some r)
    (h : ConRon.CanGive ["--olean", "--modular", "--search-path=" ++ dirs, "--", root] fs 0) :
    (∀ m, Olean.InClosure (Driver.searchPathOf dirs) fs #[r] m →
      ∃ d, Olean.ViewOf (Driver.searchPathOf dirs) fs m d) ∧
    (∀ m m' p, Olean.InClosure (Driver.searchPathOf dirs) fs #[r] m →
      Olean.Loads (Driver.searchPathOf dirs) fs m m' p →
      ∃ d, Olean.PartOf (Driver.searchPathOf dirs) fs m' p d) ∧
    ∃ model : Name → (Name → List Nat → V),
      (∀ m, Olean.InClosure (Driver.searchPathOf dirs) fs #[r] m →
        IsModel V (model m) (Olean.moduleConstants (Driver.searchPathOf dirs) fs m)) ∧
      (∀ m n m', Olean.InClosure (Driver.searchPathOf dirs) fs #[r] m →
        Olean.Sees (Driver.searchPathOf dirs) fs m n m' → model m n = model m' n) :=
  modular_one_of_canGive V hr h.conforming

open ConLeche ConLeche.Frontend in
/-- con-leche: ConLeche/MainTheorem.lean:163-184 main_modular_compare —
**An accepted modular comparison's challenge closure has a family of models**: on a
snapshot where every command `--schedule-commands --compare` prints for the challenge `C` and
its solution `S` exits 0 (the graph check, a worker at every module of the headers' closure of
`C` and `S` but `C`, the compare worker at `C`), on every snapshot that agrees with it below the
challenge's directories, the family of `main_modular` for the closure of `C`. -/
theorem main_modular_compare (V : Type w) [SetTheory V] {T D c s : String} {C S : Name}
    {fs : FS} (hc : Olean.parseModName c = some C) (hs : Olean.parseModName s = some S)
    (hgraph : ConRon.CanGive ["--check-graph", "--compare",
      "--trusted-search-path=" ++ T, "--search-path=" ++ D, "--", c, s] fs 0)
    (hwork : ∀ m, Olean.HdrClosure
        (⟨C, S, Driver.searchPathOf T, Driver.searchPathOf D, none, none⟩ : Driver.CmpReq).solRoots fs
        [C, S] m → m ≠ C →
      ∃ root', Olean.parseModName root' = some m ∧ ConRon.CanGive
        ["--olean", "--module", "--trusted-search-path=" ++ T, "--search-path=" ++ D, "--",
          root'] fs 0)
    (hcmp : ConRon.CanGive ["--olean", "--module", "--compare",
      "--trusted-search-path=" ++ T, "--search-path=" ++ D, "--", c, s] fs 0) :
    let sp := Driver.trustedOr (Driver.searchPathOf T) (Driver.searchPathOf D)
    ∀ fs', FS.AgreeUnder sp fs fs' →
      (∀ m, Olean.InClosure sp fs' #[C] m → ∃ d, Olean.ViewOf sp fs' m d) ∧
      (∀ m m' p, Olean.InClosure sp fs' #[C] m → Olean.Loads sp fs' m m' p →
        ∃ d, Olean.PartOf sp fs' m' p d) ∧
      ∃ model : Name → (Name → List Nat → V),
        (∀ m, Olean.InClosure sp fs' #[C] m → IsModel V (model m) (Olean.moduleConstants sp fs' m)) ∧
        (∀ m n m', Olean.InClosure sp fs' #[C] m → Olean.Sees sp fs' m n m' →
          model m n = model m' n) :=
  have ⟨_, _, good, hC, edges, inj, hhdr, acc, hwalk⟩ :=
    modular_cmp_facts_of_canGive hc hs hgraph.conforming
      (fun m hm hne => (hwork m hm hne).imp fun _ h => ⟨h.1, h.2.conforming⟩) hcmp.conforming
  cmp_family V (Olean.parseModName_safe hc) good hC edges inj hhdr acc hwalk

open ConLeche ConLeche.Frontend in
/-- con-leche: ConLeche/MainTheorem.lean:189-202 main_modular_compare_one —
**The same, in one process**: every exit 0 of `--olean --modular --compare` has the family
of `main_modular_compare`. -/
theorem main_modular_compare_one (V : Type w) [SetTheory V] {T D c s : String} {C S : Name}
    {fs : FS} (hc : Olean.parseModName c = some C) (hs : Olean.parseModName s = some S)
    (h : ConRon.CanGive ["--olean", "--modular", "--compare",
      "--trusted-search-path=" ++ T, "--search-path=" ++ D, "--", c, s] fs 0) :
    let sp := Driver.trustedOr (Driver.searchPathOf T) (Driver.searchPathOf D)
    ∀ fs', FS.AgreeUnder sp fs fs' →
      (∀ m, Olean.InClosure sp fs' #[C] m → ∃ d, Olean.ViewOf sp fs' m d) ∧
      (∀ m m' p, Olean.InClosure sp fs' #[C] m → Olean.Loads sp fs' m m' p →
        ∃ d, Olean.PartOf sp fs' m' p d) ∧
      ∃ model : Name → (Name → List Nat → V),
        (∀ m, Olean.InClosure sp fs' #[C] m → IsModel V (model m) (Olean.moduleConstants sp fs' m)) ∧
        (∀ m n m', Olean.InClosure sp fs' #[C] m → Olean.Sees sp fs' m n m' →
          model m n = model m' n) :=
  modular_cmp_one_of_canGive V hc hs h.conforming

open ConLeche ConLeche.Frontend in
/-- con-leche: ConLeche/MainTheorem.lean:209-225 main_modular_compare_no_False —
**No accepted modular comparison's challenge module holds a constant of type `False`**: no
snapshot where every command of `main_modular_compare` exits 0 has a constant of type `False` in
the challenge module `C`, read through the challenge's directories.  This covers what `C` sees
through its solution too, which the family of `main_modular_compare` does not. -/
theorem main_modular_compare_no_False (V : Type w) [SetTheory V] {T D c s : String}
    {C S : Name} {fs : FS} {ci : ConstantInfo}
    (hc : Olean.parseModName c = some C) (hs : Olean.parseModName s = some S)
    (hgraph : ConRon.CanGive ["--check-graph", "--compare",
      "--trusted-search-path=" ++ T, "--search-path=" ++ D, "--", c, s] fs 0)
    (hwork : ∀ m, Olean.HdrClosure
        (⟨C, S, Driver.searchPathOf T, Driver.searchPathOf D, none, none⟩ : Driver.CmpReq).solRoots fs
        [C, S] m → m ≠ C →
      ∃ root', Olean.parseModName root' = some m ∧ ConRon.CanGive
        ["--olean", "--module", "--trusted-search-path=" ++ T, "--search-path=" ++ D, "--",
          root'] fs 0)
    (hcmp : ConRon.CanGive ["--olean", "--module", "--compare",
      "--trusted-search-path=" ++ T, "--search-path=" ++ D, "--", c, s] fs 0)
    (hci : Olean.InModulePart (Driver.trustedOr (Driver.searchPathOf T) (Driver.searchPathOf D))
      fs C .private ci)
    (hty : ci.type = .const falseName []) : False :=
  have ⟨_, _, good, hC, edges, inj, hhdr, acc, _⟩ :=
    modular_cmp_facts_of_canGive hc hs hgraph.conforming
      (fun m hm hne => (hwork m hm hne).imp fun _ h => ⟨h.1, h.2.conforming⟩) hcmp.conforming
  cmp_no_False good hC edges inj hhdr acc V (.root (by simp)) hci hty

/-! ## Runs that allow axioms (`--allow-axioms`)

con-leche states its theorems about such runs beside its main theorems (`Model/IsModelJson.lean` and its
siblings); these are the same statements about con-ron's runs.  No theorem covers `--allow-axioms` with
the modular modes, there or here. -/

open ConLeche ConLeche.Frontend in
/-- con-leche: ConLeche/Model/IsModelJson.lean:63 json_isModelWithAxioms — **An accepted file, axioms
allowed, has a model as far as its axioms allow**: an exit 0 of `--allow-axioms -- <file>` read the file
as records with a model, in every set theory, in which every declaration holds whose non-standard axioms
all have non-empty types. -/
theorem main_json_withAxioms (V : Type w) [SetTheory V] {file : String} {fs : FS}
    (h : ConRon.CanGive ["--allow-axioms", "--", file] fs 0) :
    ∃ b r, fs.file file = some b ∧ parseChunks [b] = .ok r ∧
      ∃ model, IsModelWithAxioms V model (· ∈ r.decls.toList) :=
  json_withAxioms_of_canGive V h.conforming

open ConLeche ConLeche.Frontend in
/-- con-leche: ConLeche/Model/IsModelOlean.lean:118 oleans_isModelWithAxioms — **An accepted module's
closure, axioms allowed, has a model as far as its axioms allow**: every exit 0 of `--allow-axioms --olean
--search-path=<dirs> -- <root>` has every module of the closure with its view, and a model of every
constant of those views all of whose non-standard axioms have non-empty types in it. -/
theorem main_oleans_withAxioms (V : Type w) [SetTheory V] {dirs root : String} {r : Name} {fs : FS}
    (hr : Olean.parseModName root = some r)
    (h : ConRon.CanGive ["--allow-axioms", "--olean", "--search-path=" ++ dirs, "--", root] fs 0) :
    (∀ m, Olean.InClosure (Driver.searchPathOf dirs) fs #[r] m →
      ∃ d, Olean.ViewOf (Driver.searchPathOf dirs) fs m d) ∧
    ∃ model, EntriesModelWithAxioms V model
      (Olean.ClosureEntry (Driver.searchPathOf dirs) fs #[r]) :=
  oleans_withAxioms_of_canGive V hr h.conforming

open ConLeche ConLeche.Frontend in
/-- con-leche: ConLeche/Model/IsModelCompare.lean:72 compare_json_isModelOfSolved — **An accepted
comparison, axioms allowed**: an exit 0 of `--allow-axioms --compare -- <c> <s>` read both files; the
solution has a model as far as its axioms allow, and the challenge one as far as the axioms behind its
holes do. -/
theorem main_compare_json_solved (V : Type w) [SetTheory V] {c s : String} {fs : FS}
    (h : ConRon.CanGive ["--allow-axioms", "--compare", "--", c, s] fs 0) :
    ∃ bC rC bS rS, fs.file c = some bC ∧ parseChunks [bC] = .ok rC ∧
      fs.file s = some bS ∧ parseChunks [bS] = .ok rS ∧
      ∃ modelS model, IsModelWithAxioms V modelS (· ∈ rS.decls.toList) ∧
        IsModelOfSolved V modelS model (· ∈ rS.decls.toList) (· ∈ rC.decls.toList) :=
  compare_json_solved_of_canGive V h.conforming

open ConLeche ConLeche.Frontend in
/-- con-leche: ConLeche/Model/IsModelCompareOlean.lean:227 compare_oleans_isModelOfSolved — **An accepted
`.olean` comparison, axioms allowed**: every module of both closures has its view, the solution's constants
have a model as far as their axioms allow, and the challenge's as far as the axioms behind their holes do.
The challenge is read through its own directories, the solution through these and the search path. -/
theorem main_compare_solved (V : Type w) [SetTheory V] {T D c s : String} {C S : Name} {fs : FS}
    (hc : Olean.parseModName c = some C) (hs : Olean.parseModName s = some S)
    (h : ConRon.CanGive ["--allow-axioms", "--olean", "--compare", "--trusted-search-path=" ++ T,
      "--search-path=" ++ D, "--", c, s] fs 0) :
    let r : Driver.CmpReq := ⟨C, S, Driver.searchPathOf T, Driver.searchPathOf D, none, none⟩
    (∀ m, Olean.InClosure r.chalRoots fs #[C] m → ∃ d, Olean.ViewOf r.chalRoots fs m d) ∧
    (∀ m, Olean.InClosure r.solRoots fs #[S] m → ∃ d, Olean.ViewOf r.solRoots fs m d) ∧
    ∃ modelS model, EntriesModelWithAxioms V modelS (Olean.ClosureEntry r.solRoots fs #[S]) ∧
      EntriesModelOfSolved V modelS model (Olean.ClosureEntry r.solRoots fs #[S])
        (Olean.ClosureEntry r.chalRoots fs #[C]) :=
  compare_solved_of_canGive V hc hs h.conforming

end ConRon.MainTheorem

/-! ## The census: con-leche's three axioms -/

/-- info: 'ConRon.MainTheorem.main_json_model' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ConRon.MainTheorem.main_json_model

/-- info: 'ConRon.MainTheorem.main_no_False' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ConRon.MainTheorem.main_no_False

/-- info: 'ConRon.MainTheorem.main_compare_json_model' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ConRon.MainTheorem.main_compare_json_model

/-- info: 'ConRon.MainTheorem.main_oleans' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ConRon.MainTheorem.main_oleans

/-- info: 'ConRon.MainTheorem.main_compare_model' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ConRon.MainTheorem.main_compare_model

/-- info: 'ConRon.MainTheorem.main_modular' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ConRon.MainTheorem.main_modular

/-- info: 'ConRon.MainTheorem.main_modular_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ConRon.MainTheorem.main_modular_one

/-- info: 'ConRon.MainTheorem.main_modular_compare' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ConRon.MainTheorem.main_modular_compare

/-- info: 'ConRon.MainTheorem.main_modular_compare_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ConRon.MainTheorem.main_modular_compare_one

/-- info: 'ConRon.MainTheorem.main_modular_compare_no_False' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ConRon.MainTheorem.main_modular_compare_no_False

/-- info: 'ConRon.MainTheorem.main_json_withAxioms' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ConRon.MainTheorem.main_json_withAxioms

/-- info: 'ConRon.MainTheorem.main_oleans_withAxioms' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ConRon.MainTheorem.main_oleans_withAxioms

/-- info: 'ConRon.MainTheorem.main_compare_json_solved' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ConRon.MainTheorem.main_compare_json_solved

/-- info: 'ConRon.MainTheorem.main_compare_solved' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ConRon.MainTheorem.main_compare_solved
