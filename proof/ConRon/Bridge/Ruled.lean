/-
# `ConRon.Bridge.Ruled` — a run that allows axioms, as con-leche's theorems take it

con-leche's theorems about runs with `--allow-axioms` are about a pure run in which nothing the checker
computes with rests on an axiom: `Model.RuledRun`, and `Model.Solution.RuledChallenge` for a challenge
run with a solution.  The twin's runs are both: the first half is Theorem 1 of the check phase, the
second that of the axioms' check (`NoAxiomBehind`, `Compare/AxiomRule.lean`).
-/
module

public import ConRon.Bridge.Compare.AxiomRule
public import ConRon.Bridge.Compare.Model
public import ConLeche.Model.GoodPart
public import ConLeche.Model.Solution.WithAxioms

public section

namespace ConRon.Bridge

set_option autoImplicit false

open ConLeche

variable {lim : Nat}

/-- con-leche: ConLeche/Model/GoodPart.lean RuledRun.of_checkDecls — the pure fold's accept, with the
axioms' check passed, is one. -/
theorem ruledRun_of {pins : List NatOpPinSet} {ds : List Declaration} {E : Env}
    (hpure : ConLeche.checkDeclsPure (.verified lim) (ConLeche.pureOps (.verified lim)) true pins ds = .ok E)
    (hax : NoAxiomBehind pins ds) : ConLeche.Model.RuledRun pins ds E :=
  have run := PureRun.of_foldlM (pins := pins) _ hpure
  ⟨run, hax _ (fun _ h => h) fun d hd d' hd' n h h' =>
    .inr (run.steps.declared_once d hd d' hd' n h h')⟩

/-- con-leche: ConLeche/Model/Solution/WithAxioms.lean RuledChallenge.of_declsRun — a mixed run, with the
axioms' check passed, is one. -/
theorem ruledChallenge_of {pins : List NatOpPinSet} {J : ConLeche.Cached.Solution}
    {rs : List Declaration} {E : Env} (hrun : Compare.MixedRun pins J rs Env.empty E)
    (hax : NoAxiomBehind pins rs) : ConLeche.Model.Solution.RuledChallenge pins J rs E := by
  have run := hrun.solved
  have once := run.withoutSorry.pureRun.steps.declared_once
  refine ⟨run, hax _ (fun _ h => (List.mem_filter.mp h).1) fun d hd d' hd' n h h' => ?_⟩
  cases hs : ConLeche.Cached.declaresSorry d' with
  | true =>
    left
    cases d' with
    | axiomDecl cv =>
      simpa [ConLeche.Cached.declaresSorry, ConLeche.Cached.nonStdAxiom,
        ConLeche.Cached.nonStdAxiomName] using
        .inr (by simpa [ConLeche.Cached.declaresSorry] using hs)
    | _ => exact nomatch hs
  | false =>
    exact .inr (once d hd d' (List.mem_filter.mpr
      ⟨hd', by simp [ConLeche.Model.Solution.stores, hs]⟩) n h h')

end ConRon.Bridge
