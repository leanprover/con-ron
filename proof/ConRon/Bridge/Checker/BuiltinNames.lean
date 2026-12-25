/-
# `ConRon.Bridge.Checker.BuiltinNames` — the constants the checker knows

`Arena/Install.lean`'s `builtinNames` denotes con-leche's: the certified operations, the constants
the checker takes at their usual statements only, and the basis types it takes as pinned.  Read by
the prelude's check (`Bridge/Frontend/Prepare.lean`) and by the axioms' check
(`Bridge/Checker/AxiomRule.lean`).
-/
module

public import ConRon.Bridge.Checker.NatOpNames
public import ConRon.Bridge.Frontend.Shared
public import ConRon.Arena.Install
public import ConLeche.Kernel.Install
import ConRon.Bridge.Specs

public section

namespace ConRon.Bridge

set_option autoImplicit false

open ConLeche ConRon.Arena ConRon.Bridge.Frontend

/-- con-leche: none — one more name at the end of a denoting list. -/
theorem denoteNL_snoc {st : EStore} {a : List NIdx} {x : List ConLeche.Name} {n : NIdx}
    {nm : ConLeche.Name} (h : denoteNL st a x) (hn : denoteN st.ns n = some nm) :
    denoteNL st (a ++ [n]) (x ++ [nm]) :=
  denoteNL_append (show denoteNL st [n] [nm] from ⟨hn, trivial⟩) h

/-- con-leche: ConLeche/Kernel/Install.lean:145-151 certifiedNames — the operations. -/
theorem certifiedOps_run {s s' : AState} {ns : List NIdx} (hp : PinsOK s)
    (h : certifiedOps s = .ok (ns, s')) :
    s' = s ∧ denoteNL s.store ns (ConLeche.natOpNames ++ ConLeche.natDivModNames ++
      ConLeche.byteOpNames ++ ConLeche.ofListGateNames ++ ConLeche.reduceOpNames) := by
  unfold certifiedOps at h
  obtain ⟨a, s₁, h1, kh1⟩ := AM.bind_ok h
  obtain ⟨rfl, d1⟩ := natOpNames_run hp h1
  obtain ⟨b, s₂, h2, kh2⟩ := AM.bind_ok kh1
  obtain ⟨rfl, d2⟩ := natDivModNames_run hp h2
  obtain ⟨c, s₃, h3, kh3⟩ := AM.bind_ok kh2
  obtain ⟨rfl, d3⟩ := byteOpNames_run hp h3
  obtain ⟨d, s₄, h4, kh4⟩ := AM.bind_ok kh3
  obtain ⟨rfl, d4⟩ := ofListGateNames_run hp h4
  obtain ⟨f, s₅, h5, kh5⟩ := AM.bind_ok kh4
  obtain ⟨rfl, d5⟩ := reduceOpNames_run hp h5
  obtain ⟨rfl, rfl⟩ := AM.pure_ok kh5
  exact ⟨rfl, denoteNL_append d5 (denoteNL_append d4 (denoteNL_append d3 (denoteNL_append d2 d1)))⟩

/-- con-leche: ConLeche/Kernel/Install.lean:145-151 certifiedNames — the quotients, onto `out`. -/
theorem certifiedQuots_run {s s' : AState} {out ns : List NIdx} {x : List ConLeche.Name}
    (hok : StateOK s) (hoff : s.store.scratchOn = false) (hp : PinsOK s)
    (hout : denoteNL s.store out x) (h : certifiedQuots out s = .ok (ns, s')) :
    ParseStep s s' ∧ denoteNL s'.store ns (x ++ [ConLeche.quotName] ++ [ConLeche.quotMkName] ++
      [ConLeche.quotLiftName] ++ [ConLeche.quotIndName] ++ [ConLeche.quotSoundName]) := by
  unfold certifiedQuots at h
  obtain ⟨a, s₁, h1, kh1⟩ := AM.bind_ok h
  obtain ⟨rfl, d1⟩ := pinAt_run (x := ConLeche.quotName) hp rfl h1
  obtain ⟨b, s₂, h2, kh2⟩ := AM.bind_ok kh1
  obtain ⟨rfl, d2⟩ := pinAt_run (x := ConLeche.quotMkName) hp rfl h2
  obtain ⟨c, s₃, h3, kh3⟩ := AM.bind_ok kh2
  obtain ⟨e3, d3⟩ := internName_sstep hok h3
  have e3' := (e3.toIStep hoff).toParse hoff
  obtain ⟨d, s₄, h4, kh4⟩ := AM.bind_ok kh3
  obtain ⟨e4, d4⟩ := internName_sstep e3.ok h4
  have e4' := (e4.toIStep (by rw [e3'.scratch]; exact hoff)).toParse (by rw [e3'.scratch]; exact hoff)
  have e := e3'.trans e4'
  obtain ⟨f, s₅, h5, kh5⟩ := AM.bind_ok kh4
  obtain ⟨rfl, d5⟩ := pinAt_run (x := ConLeche.quotSoundName) (hp.mono e.ext e.pins) rfl h5
  obtain ⟨rfl, rfl⟩ := AM.pure_ok kh5
  exact ⟨e, denoteNL_snoc (denoteNL_snoc (denoteNL_snoc (denoteNL_snoc (denoteNL_snoc
    (denoteNL_ext e.ext _ _ hout) (denoteN_ext d1 e.ext)) (denoteN_ext d2 e.ext))
    (denoteN_ext d3 e4'.ext)) d4) d5⟩

/-- con-leche: ConLeche/Kernel/Install.lean:153-155 builtinNames — **the twin's list denotes
con-leche's**, on a state with no scratch tier open. -/
theorem builtinNames_run {s s' : AState} {ns : List NIdx} (hok : StateOK s)
    (hoff : s.store.scratchOn = false) (hp : PinsOK s)
    (h : Arena.builtinNames s = .ok (ns, s')) :
    ParseStep s s' ∧ denoteNL s'.store ns ConLeche.builtinNames := by
  unfold Arena.builtinNames at h
  obtain ⟨cs, s₁, h1, kh1⟩ := AM.bind_ok h
  unfold Arena.certifiedNames at h1
  obtain ⟨ops, t₀, g0, qg0⟩ := AM.bind_ok h1
  obtain ⟨rfl, d0⟩ := certifiedOps_run hp g0
  obtain ⟨a, t₁, g1, qg1⟩ := AM.bind_ok qg0
  obtain ⟨rfl, d1⟩ := pinAt_run (x := ConLeche.stringName) hp rfl g1
  obtain ⟨b, t₂, g2, qg2⟩ := AM.bind_ok qg1
  obtain ⟨rfl, d2⟩ := pinAt_run (x := ConLeche.propextName) hp rfl g2
  obtain ⟨c, t₃, g3, qg3⟩ := AM.bind_ok qg2
  obtain ⟨rfl, d3⟩ := pinAt_run (x := ConLeche.choiceName) hp rfl g3
  obtain ⟨d, t₄, g4, qg4⟩ := AM.bind_ok qg3
  obtain ⟨rfl, d4⟩ := pinAt_run (x := ConLeche.trustCompilerName) hp rfl g4
  obtain ⟨f, t₅, g5, qg5⟩ := AM.bind_ok qg4
  obtain ⟨rfl, d5⟩ := pinAt_run (x := ConLeche.ofReduceNatName) hp rfl g5
  obtain ⟨g, t₆, g6, qg6⟩ := AM.bind_ok qg5
  obtain ⟨rfl, d6⟩ := pinAt_run (x := ConLeche.ofReduceBoolName) hp rfl g6
  obtain ⟨e, dc⟩ := certifiedQuots_run hok hoff hp (denoteNL_snoc (denoteNL_snoc (denoteNL_snoc
    (denoteNL_snoc (denoteNL_snoc (denoteNL_snoc d0 d1) d2) d3) d4) d5) d6) qg6
  have hp' := hp.mono e.ext e.pins
  obtain ⟨rs, s₂, h2, kh2⟩ := AM.bind_ok kh1
  simp only [Arena.reservedBasisNames] at h2
  obtain ⟨rfl, dr⟩ := AM.of_run (P := fun t => t = s₁)
    (Q := fun r t => t = s₁ ∧ denoteNL s₁.store r reservedBasisNameValues)
    rfl h2 (pinReserved_spec s₁ hp')
  obtain ⟨bo, s₃, h3, kh3⟩ := AM.bind_ok kh2
  obtain ⟨rfl, db⟩ := pinAt_run (x := ConLeche.boolName) hp' rfl h3
  obtain ⟨rfl, rfl⟩ := AM.pure_ok kh3
  refine ⟨e, ?_⟩
  have := denoteNL_snoc (denoteNL_append dr dc) db
  rw [reservedBasisNameValues_eq] at this
  simpa only [ConLeche.builtinNames, ConLeche.certifiedNames, List.append_assoc, List.cons_append,
    List.nil_append] using this

end ConRon.Bridge
