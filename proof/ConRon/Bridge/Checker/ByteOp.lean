/-
# `ConRon.Bridge.Checker.ByteOp` — the certified byte array operations' gate

lean4#16917 certifies `ByteArray.size`, `ByteArray.getAsNat!` and `UInt8.ofNat` at their
definitions (`Arena.checkByteOp`, con-leche's `checkByteOp`): the support constants their
recurrences read stored with the pinned types (`byteOpGuard`), the operation's own type
pinned (`byteOpStoredOk`), both read in the environment WITH the definition (`env2`); the
projections the recurrences read the expected ones in the environment WITHOUT it
(`byteOpTowerOk`); and the recurrences (`byteOpEquations`, three variables), the operation's
self-references replaced by its stored value, holding by definitional equality there.

The gate's shape is `checkStructuralNatPin`'s (`Bridge/Checker/DeclVal.lean`): the twin
pushes the definition, reads, and pops (`IFEnv.sameView_popTemp`).  The reads at the pushed
index have only `IFEnvOK env2 (fe.push ci)`, so the core family's guards
(`Bridge/Checker/ByteOpCore.lean`) carry the core invariant at `env`/`fe` and read the
pushed index through `IFEnvOK`.  The gate only ever declines or passes: con-leche's answer
is `Unit`, and the index it hands back is the value check's (`IFEnv.SameView`).
-/
module

public import ConRon.Bridge.Checker.DeclVal
public import ConRon.Bridge.Checker.ByteOpCore
import ConRon.Bridge.Checker.Basis
import ConRon.Bridge.Specs
import ConRon.Bridge.GrindAttr

public section

open ConLeche ConRon.Arena

namespace ConRon.Bridge

set_option autoImplicit false

/-! ## The pure side -/

/-- con-leche: ConLeche/Kernel/CoreDefs.lean:1007-1029 byteOpEquations — every side of every
equation is scoped at depth 3 (`fvar 0` at `UInt8`, `fvar 1` at `List UInt8`, `fvar 2` at
`Nat`). -/
theorem byteOpEquations_wscoped (nm : ConLeche.Name) :
    ∀ q ∈ ConLeche.byteOpEquations 0 nm,
      Expr.WScoped 3 q.1 ∧ Expr.WScoped 3 q.2 := by
  intro q hq
  rw [Core.byteOpEquations_eq] at hq
  repeat' split at hq
  all_goals
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    repeat' rcases hq with rfl | hq
  all_goals first
    | simp [Expr.WScoped, Core.byteX, Core.byteL, Core.byteI, ConLeche.byteArrayOfList,
        ConLeche.byteListCons, ConLeche.byteListNil, ConLeche.byteNat]
    | exact absurd hq (by simp)

/-- con-leche: ConLeche/Kernel/Checker.lean:114-130 checkByteOp — the substituted
recurrences are well scoped at the depth the certifier runs them at (`isDefEq … 3`), the
stored value being closed (`EnvWF env2`'s `defnInfo` clause). -/
theorem byteOpEqs_wscoped {env2 : Env} {nm : ConLeche.Name}
    {cv' : ConstantVal} {v' : Expr} {hint' : ReducibilityHint}
    (henv : EnvWF env2)
    (hf : env2.find? nm = some (.defnInfo cv' v' hint')) :
    ∀ q ∈ (ConLeche.byteOpEquations 0 nm).map
      (fun eq => (Expr.substConst0 nm v' eq.1, Expr.substConst0 nm v' eq.2)),
      Expr.WScoped 3 q.1 ∧ Expr.WScoped 3 q.2 := by
  intro q hq
  have hc := henv.consts _ (List.mem_of_find?_eq_some hf)
  obtain ⟨hf1, -, -, -⟩ := hc.2.2.2.2.1 cv' v' hint' rfl
  have hv3 : Expr.WScoped 3 v' := ConLeche.Expr.WScoped.of_not_hasFvar hf1
  simp only [List.mem_map] at hq
  obtain ⟨eq, heq, rfl⟩ := hq
  obtain ⟨h1, h2⟩ := byteOpEquations_wscoped nm eq heq
  exact ⟨substConst0_wscoped hv3 _ h1, substConst0_wscoped hv3 _ h2⟩

/-- con-leche: ConLeche/Kernel/Checker.lean:114-130 checkByteOp — the taken branch: the three
guards, the stored definition and its certified recurrences. -/
theorem checkByteOp_pure {env env2 : Env} {nm : ConLeche.Name}
    {cv' : ConstantVal} {v' : Expr} {hint' : ReducibilityHint}
    (hG : (ConLeche.byteOpGuard env2 nm && ConLeche.byteOpStoredOk env2 nm) = true)
    (hT : ConLeche.byteOpTowerOk env nm = true)
    (hf : env2.find? nm = some (.defnInfo cv' v' hint'))
    (hc : ConLeche.certifyEqs ((ConLeche.pureOps .verified).isDefEq env) 3
      ((ConLeche.byteOpEquations 0 nm).map fun eq =>
        (Expr.substConst0 nm v' eq.1, Expr.substConst0 nm v' eq.2)) = .ok true) :
    ConLeche.checkByteOp (ConLeche.pureOps .verified) env env2 nm = .ok () := by
  simp only [ConLeche.checkByteOp, hG, hT, Bool.and_self, hf, hc, bind, Except.bind, ite_true]
  rfl

/-! ## The twin's pieces -/

/-- con-leche: ConLeche/Kernel/Checker.lean:114-130 checkByteOp — the environment decline
never succeeds. -/
theorem byteOpEnvFail_never (c : NIdx) : AM.Never (byteOpEnvFail c) := by
  intro s a s' h
  simp only [Arena.byteOpEnvFail] at h
  obtain ⟨sz, s1, _, r1⟩ := AM.bind_ok h
  obtain ⟨gt, s2, _, r2⟩ := AM.bind_ok r1
  rcases AM.ite_ok r2 with ⟨_, r3⟩ | ⟨_, r3⟩
  · exact AM.Never.fail _ _ _ _ r3
  · rcases AM.ite_ok r3 with ⟨_, r4⟩ | ⟨_, r4⟩
    · exact AM.Never.fail _ _ _ _ r4
    · exact AM.Never.fail _ _ _ _ r4

/-- con-leche: ConLeche/Kernel/Checker.lean:114-130 checkByteOp — the reads at `env2`, the
environment WITH the definition (`Arena.checkByteOpAtFe2`): the guard, the operation's pinned
type, then the stored value, which is closed (`EnvWF env2`).  No core call; the core
invariant is carried at `env`/`fe`. -/
theorem checkByteOpAtFe2_bridge {env env2 : Env} {fe fe2 : IFEnv} {cn : NIdx}
    {nm : ConLeche.Name} {v : EIdx} {s s' : AState}
    (hck : CheckOK false env fe s) (hok2 : StepOK env2 fe2 s)
    (hn : denoteN s.store.ns cn = some nm)
    (hrun : checkByteOpAtFe2 fe2 cn s = .ok (some v, s')) :
    CheckOK false env fe s' ∧ Ext s.store s'.store ∧ s'.pins = s.pins ∧
      (ConLeche.byteOpGuard env2 nm && ConLeche.byteOpStoredOk env2 nm) = true ∧
      ∃ cv' v' hint', env2.find? nm = some (.defnInfo cv' v' hint') ∧
        denoteE s'.store v = some v' := by
  simp only [Arena.checkByteOpAtFe2] at hrun
  obtain ⟨b1, s1, g1, r1⟩ := AM.bind_ok hrun
  obtain ⟨hck1, hx1, hp1, rfl⟩ := AM.of_run (P := fun t => t = s) rfl g1
    (Core.byteOpGuard_spec s cn nm hck hok2.ienv hn)
  rcases AM.ite_ok r1 with ⟨_, r2⟩ | ⟨hg, r2⟩
  · obtain ⟨h, -⟩ := AM.pure_ok r2; exact absurd h (by simp)
  obtain ⟨b2, s2, g2, r3⟩ := AM.bind_ok r2
  obtain ⟨hck2, hx2, hp2, rfl⟩ := AM.of_run (P := fun t => t = s1) rfl g2
    (Core.byteOpStoredOk_spec s1 cn nm hck1 (hok2.ienv.mono hx1) (denoteN_ext hn hx1))
  rcases AM.ite_ok r3 with ⟨_, r4⟩ | ⟨hs, r4⟩
  · obtain ⟨h, -⟩ := AM.pure_ok r4; exact absurd h (by simp)
  have hgP : (ConLeche.byteOpGuard env2 nm && ConLeche.byteOpStoredOk env2 nm) = true := by
    rw [show ConLeche.byteOpGuard env2 nm = true by simpa using hg,
      show ConLeche.byteOpStoredOk env2 nm = true by simpa using hs]
    rfl
  have hx12 : Ext s.store s2.store := hx1.trans hx2
  have hie2 : IFEnvOK env2 fe2 s2 := hok2.ienv.mono hx12
  have hn2 : denoteN s2.store.ns cn = some nm := denoteN_ext hn hx12
  simp only [Arena.defnValue] at r4
  cases hfind : fe2.find? cn with
  | none =>
    rw [hfind] at r4
    exact absurd r4 (AM.Never.fail _ _ _ _)
  | some ci =>
    rw [hfind] at r4
    match ci, hfind, r4 with
    | .defnInfo cvI value' hint', hfind, r4 =>
      obtain ⟨nm0, c, hn0, hci, hfindP⟩ := hie2.hit cn _ hfind
      rw [hn2] at hn0
      obtain rfl := Option.some.inj hn0
      simp only [Frontend.denoteCI] at hci
      cases hcv : Frontend.denoteCV s2.store cvI with
      | none => rw [hcv] at hci; simp at hci
      | some cv' =>
      cases hvv : denoteE s2.store value' with
      | none => rw [hcv, hvv] at hci; simp at hci
      | some v' =>
      rw [hcv, hvv] at hci
      simp only [Option.some.injEq] at hci
      subst hci
      obtain ⟨hv, rfl⟩ := AM.pure_ok r4
      cases hv
      exact ⟨hck2, hx12, by rw [hp2, hp1], hgP, cv', v', hint', hfindP, hvv⟩
    | .axiomInfo _, _, r4 => exact absurd r4 (AM.Never.fail _ _ _ _)
    | .thmInfo _, _, r4 => exact absurd r4 (AM.Never.fail _ _ _ _)
    | .indInfo _ _, _, r4 => exact absurd r4 (AM.Never.fail _ _ _ _)
    | .ctorInfo _ _ _ _, _, r4 => exact absurd r4 (AM.Never.fail _ _ _ _)
    | .recInfo _ _ _ _ _, _, r4 => exact absurd r4 (AM.Never.fail _ _ _ _)

/-- con-leche: ConLeche/Kernel/Checker.lean:114-130 checkByteOp — the recurrences, substituted
with the stored value, certified at `fe` at depth 3 (`Arena.checkByteOpEqs`): an accepting run
is con-leche's certification. -/
theorem checkByteOpEqs_bridge {env env2 : Env} {fe : IFEnv} {cn : NIdx} {nm : ConLeche.Name}
    {v : EIdx} {cv' : ConstantVal} {v' : Expr} {hint' : ReducibilityHint} {s s' : AState}
    (hk : CoreSpec Arena.checkFuel) (hck : CheckOK false env fe s) (henv : EnvWF env)
    (henv2 : EnvWF env2) (hfind : env2.find? nm = some (.defnInfo cv' v' hint'))
    (hn : denoteN s.store.ns cn = some nm) (hv : denoteE s.store v = some v')
    (hrun : checkByteOpEqs .verified fe cn v s = .ok ((), s')) :
    CoreStep env fe s s' ∧
      ConLeche.certifyEqs ((ConLeche.pureOps .verified).isDefEq env) 3
        ((ConLeche.byteOpEquations 0 nm).map fun eq =>
          (Expr.substConst0 nm v' eq.1, Expr.substConst0 nm v' eq.2)) = .ok true := by
  simp only [Arena.checkByteOpEqs] at hrun
  obtain ⟨eqs, s1, g1, r1⟩ := AM.bind_ok hrun
  obtain ⟨hck1, hx1, hp1, hdeq⟩ := AM.of_run (P := fun t => t = s) rfl g1
    (Core.byteOpEquations_spec s 0 cn nm hck hn)
  obtain ⟨ps, s2, g2, r2⟩ := AM.bind_ok r1
  obtain ⟨hst2, hx2, hc2, hp2, hdps⟩ :=
    substConst0Pairs_run hck1.state hck1.pins (denoteN_ext hn hx1) (denote_ext hv hx1) hdeq g2
  have hck2 : CheckOK false env fe s2 := hck1.mono hst2 hx2 hc2 hp2
  obtain ⟨okb, s3, g3, r3⟩ := AM.bind_ok r2
  obtain ⟨hstepC, hcertOf⟩ := certifyEqs_bridge hk hck2 henv hdps (byteOpEqs_wscoped henv2 hfind) g3
  rcases AM.ite_ok r3 with ⟨hy, r4⟩ | ⟨_, r4⟩
  · obtain ⟨-, rfl⟩ := AM.pure_ok r4
    exact ⟨⟨hstepC.ok, (hx1.trans hx2).trans hstepC.ext, by rw [hstepC.pins, hp2, hp1]⟩,
      hcertOf hy⟩
  · obtain ⟨sz, t1, _, k1⟩ := AM.bind_ok r4
    obtain ⟨gt, t2, _, k2⟩ := AM.bind_ok k1
    rcases AM.ite_ok k2 with ⟨_, k3⟩ | ⟨_, k3⟩
    · exact absurd k3 (AM.Never.fail _ _ _ _)
    · rcases AM.ite_ok k3 with ⟨_, k4⟩ | ⟨_, k4⟩
      · exact absurd k4 (AM.Never.fail _ _ _ _)
      · exact absurd k4 (AM.Never.fail _ _ _ _)

/-! ## The gate, assembled -/

/-- con-leche: ConLeche/Kernel/Checker.lean:114-130 checkByteOp — **the certified byte array
operations' gate** (`Arena.checkByteOp`): the reads at `fe.push ci` (con-leche's `env2`,
`checkByteOpAtFe2_bridge`), then at the popped index, which answers as `fe`
(`IFEnv.sameView_popTemp`), the tower test (`Core.byteOpTowerOk_spec`) and the certification
of the recurrences with the operation's self-references replaced by its stored value
(`checkByteOpEqs_bridge`).  A decline (`byteOpEnvFail`, the recurrences' failure) never
succeeds, so an accepting run is con-leche's accepting run. -/
theorem checkByteOp_bridge {env env2 : Env} {fe fe' : IFEnv}
    {ci : IConstantInfo} {cn : NIdx} {nm : ConLeche.Name} {s s' : AState}
    (hk : CoreSpec Arena.checkFuel) (hck : CheckOK false env fe s) (henv : EnvWF env)
    (hok2 : StepOK env2 (fe.push ci) s) (hcn : ci.name = cn)
    (hn : denoteN s.store.ns cn = some nm)
    (hrun : checkByteOp .verified fe ci cn s = .ok (fe', s')) :
    CoreStep env fe s s' ∧ IFEnv.SameView fe' fe ∧
      ConLeche.checkByteOp (ConLeche.pureOps .verified) env env2 nm = .ok () := by
  subst hcn
  have hsv := IFEnv.sameView_popTemp fe ci
  simp only [Arena.checkByteOp] at hrun
  obtain ⟨atFe2, s1, g1, r1⟩ := AM.bind_ok hrun
  cases atFe2 with
  | none =>
    obtain ⟨u, s2, g2, -⟩ := AM.bind_ok r1
    exact absurd g2 (byteOpEnvFail_never _ _ _ _)
  | some v =>
  obtain ⟨hck1, hx1, hp1, hgP, cv', v', hint', hfindP, hv1⟩ :=
    checkByteOpAtFe2_bridge hck hok2 hn g1
  have hckP : CheckOK false env
      (((fe.push ci).popTemp ci.name fe.idx[ci.name]?).setFlags fe.natLit fe.strLit) s1 :=
    hck1.congr_find hsv.find hsv.tbls hsv.base (hsv.flags hck.ienv.flags)
  have hn1 : denoteN s1.store.ns ci.name = some nm := denoteN_ext hn hx1
  dsimp only at r1
  obtain ⟨bt, s3, g3, r3⟩ := AM.bind_ok r1
  obtain ⟨hckT, hxT, hpT, rfl⟩ := AM.of_run (P := fun t => t = s1) rfl g3
    (Core.byteOpTowerOk_spec s1 ci.name nm hckP hn1)
  rcases AM.ite_ok r3 with ⟨_, r4⟩ | ⟨hT, r4⟩
  · obtain ⟨u, s4, g4, -⟩ := AM.bind_ok r4
    exact absurd g4 (byteOpEnvFail_never _ _ _ _)
  obtain ⟨u, s4, g4, r5⟩ := AM.bind_ok r4
  obtain ⟨rfl, rfl⟩ := AM.pure_ok r5
  have hTP : ConLeche.byteOpTowerOk env nm = true := by simpa using hT
  obtain ⟨hstepE, hcert⟩ := checkByteOpEqs_bridge hk hckT henv hok2.envWF hfindP
    (denoteN_ext hn1 hxT) (denote_ext hv1 hxT) g4
  have hstepE' := hstepE.congr_find (fun n => (hsv.find n).symm) hsv.tbls.symm hsv.base.symm
    hck.ienv.flags
  refine ⟨⟨hstepE'.ok, (hx1.trans hxT).trans hstepE'.ext, by rw [hstepE'.pins, hpT, hp1]⟩,
    hsv, ?_⟩
  exact checkByteOp_pure hgP hTP hfindP hcert

section Census

#print axioms byteOpEquations_wscoped
#print axioms byteOpEqs_wscoped
#print axioms checkByteOp_pure
#print axioms byteOpEnvFail_never
#print axioms checkByteOpAtFe2_bridge
#print axioms checkByteOpEqs_bridge
#print axioms checkByteOp_bridge

end Census

end ConRon.Bridge
