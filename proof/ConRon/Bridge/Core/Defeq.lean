/-
# `ConRon.Bridge.Core.Defeq` — the comparison's body, and the knot from its leaves
-/
module

public import ConRon.Bridge.Core.DefeqLazy
public import ConRon.Bridge.Core.Infer
public import ConRon.Bridge.Core.WhnfCoreLoop
import ConRon.Bridge.Specs
import ConLeche.Verify.PropRead

public section

namespace ConRon.Bridge.Core

set_option autoImplicit false

open ConLeche ConRon.Arena ConRon.Bridge

variable {env : Env} {fe : IFEnv} {s : AState} {cs : Cached.CState} {r : CoreFnsA}
  {rc : Cached.CoreFnsC} {mode : CheckMode}

@[sim] theorem ioNeutral_sim (hs : CRel env fe s cs) {a : EIdx} {a' : Expr}
    (ha : DenE s.store a a') : Sim env fe EqV s cs (Arena.ioNeutral a) (pure a'.ioNeutral) := by
  unfold Arena.ioNeutral Expr.ioNeutral; sim

@[sim] theorem etaCert_sim (K : KnotRel env fe r rc) (hs : CRel env fe s cs) (d : Nat)
    {t b c : EIdx} {t' b' c' : Expr} (ht : DenE s.store t t') (hb : DenE s.store b b')
    (hc : DenE s.store c c') :
    Sim env fe EqV s cs (Arena.etaCert mode r fe d t b c) (Cached.etaCertI mode rc d t' b' c') := by
  unfold Arena.etaCert Cached.etaCertI; sim
  rw [bind_pure]; sim

@[sim] theorem propIrrel_sim (K : KnotRel env fe r rc) (hs : CRel env fe s cs) (d : Nat)
    {a b : EIdx} {a' b' : Expr} (ha : DenE s.store a a') (hb : DenE s.store b b') :
    Sim env fe EqV s cs (Arena.propIrrel r fe d a b)
      (Cached.propIrrelI (mkFEnv env) rc d a' b') := by
  unfold Arena.propIrrel Cached.propIrrelI; sim

/-- con-leche: none — the four stuck fallbacks before proof irrelevance (recursor η,
structure η, the unit-like comparison), not proved in this spike. -/
abbrev StuckRel (mode : CheckMode) (env : Env) (fe : IFEnv) (r : CoreFnsA)
    (rc : Cached.CoreFnsC) : Prop :=
  ∀ {s cs a b a' b'} (d : Nat), CRel env fe s cs → DenE s.store a a' → DenE s.store b b' →
    Sim env fe EqV s cs (Arena.stuckIrrel mode r fe d a b)
      (Cached.stuckIrrelI mode (mkFEnv env) rc d a' b')

@[sim] theorem defeqStuck_sim (hI : StuckRel mode env fe r rc) (K : KnotRel env fe r rc)
    (hs : CRel env fe s cs) (d : Nat)
    {a b : EIdx} {a' b' : Expr} (ha : DenE s.store a a') (hb : DenE s.store b b') :
    Sim env fe EqV s cs (Arena.defeqStuck mode r fe d a b)
      (Cached.defeqStuckI mode (mkFEnv env) rc d a' b') := by
  unfold Arena.defeqStuck Cached.defeqStuckI; sim

@[sim] theorem defeqProjPair_sim (hS : StrRel env fe) (hP : ProjRel mode env fe)
    (K : KnotRel env fe r rc) (hs : CRel env fe s cs) (d : Nat)
    {a b : EIdx} {a' b' : Expr} (ha : DenE s.store a a') (hb : DenE s.store b b') :
    Sim env fe EqV s cs (Arena.defeqProjPair mode r fe d a b)
      (Cached.defeqProjPairI mode (mkFEnv env) rc d a' b') := by
  have hl := @lazyDeltaProjReduction_sim env fe r rc mode @hS hP K
  unfold Arena.defeqProjPair Cached.defeqProjPairI; sim

@[sim] theorem defeqLazy_sim (hS : StrRel env fe) (hP : ProjRel mode env fe)
    (hN : NatRel env fe r rc) (hI : StuckRel mode env fe r rc)
    (K : KnotRel env fe r rc) (hs : CRel env fe s cs) (eager : Bool) (d : Nat)
    {a b : EIdx} {a' b' : Expr} (ha : DenE s.store a a') (hb : DenE s.store b b') :
    Sim env fe EqV s cs (Arena.defeqLazy mode eager r fe d a b)
      (Cached.defeqLazyI mode (mkFEnv env) eager rc d a' b') := by
  have hl := @lazyDeltaReduction_sim env fe r rc mode @hS @hN K
  unfold Arena.defeqLazy Cached.defeqLazyI; sim

@[sim_simp] theorem numArgs_length (e : Expr) : e.numArgs = e.getAppArgs.length :=
  Expr.numArgs_eq_length e

/-- con-leche: none — the two tests of a constructor's family, one after the other as the
twin runs them. -/
theorem family_test {α : Type} (T : ConLeche.Name) (n m : Nat) (x : Option α) :
    (if (T != natName && n == m) = true then x else none) =
      if (T == natName) = true then none else if (n == m) = true then x else none := by
  cases h : T == natName <;> simp [bne, h]

@[sim] theorem ctorTargetFor_sim (hs : CRel env fe s cs) (eager : Bool)
    {a b : EIdx} {a' b' : Expr} (ha : DenE s.store a a') (hb : DenE s.store b b') :
    Sim env fe (OptRel DenN) s cs (Arena.ctorTargetFor fe eager a b)
      (pure (Cached.ctorTargetForC (mkFEnv env) eager a' b')) := by
  unfold Arena.ctorTargetFor Cached.ctorTargetForC Arena.ctorTarget Cached.ctorTargetC
  simp only [family_test]; sim

@[sim] theorem ctorHeadAgainst_sim (hs : CRel env fe s cs) {n : NIdx} {n' : ConLeche.Name}
    (hn : DenN s.store n n') {a : EIdx} {a' : Expr} (ha : DenE s.store a a') :
    Sim env fe (OptRel EqV) s cs (Arena.ctorHeadAgainst fe n a)
      (pure (Cached.ctorHeadAgainstC (mkFEnv env) n' a')) := by
  unfold Arena.ctorHeadAgainst Cached.ctorHeadAgainstC; sim

theorem defeqBody_sim (hS : StrRel env fe) (hP : ProjRel mode env fe)
    (hN : NatRel env fe r rc) (hI : StuckRel mode env fe r rc)
    (K : KnotRel env fe r rc) (hs : CRel env fe s cs) (eager : Bool) (d : Nat)
    {a b : EIdx} {a' b' : Expr} (ha : DenE s.store a a') (hb : DenE s.store b b') :
    Sim env fe EqV s cs (Arena.defeqBody mode eager r fe d a b)
      (Cached.defeqBodyI mode (mkFEnv env) eager rc d a' b') := by
  unfold Arena.defeqBody Cached.defeqBodyI; sim

/-! ## The knot, from what the spike leaves -/

/-- con-leche: none — **what the spike leaves**: leaves of the arms, over any two related
records. -/
structure Leaves (mode : CheckMode) (env : Env) (fe : IFEnv) : Prop where
  nat : ∀ {r rc}, KnotRel env fe r rc → NatRel env fe r rc
  proj : ProjRel mode env fe
  infer : InferLeaves env fe
  str : StrRel env fe
  stuck : ∀ {r rc}, KnotRel env fe r rc → StuckRel mode env fe r rc

theorem Leaves.body (L : Leaves mode env fe) : BodyRel mode env fe where
  nat := L.nat
  proj := L.proj
  infer := fun d K hs he => inferBody_sim L.infer K.atFull hs d he
  inferIO := fun d K hs he => inferBodyIO_sim L.infer K.atIO hs d he
  defeq := fun eager d K hs ha hb =>
    defeqBody_sim L.str L.proj (L.nat K) (L.stuck K) K hs eager d ha hb

/-- con-leche: ConLeche/Cached/CoreC.lean:2596-2709 the knot — the twin's knot at every fuel
against con-leche's least fixed point. -/
theorem knot_sim (hR : RulesOK env) (L : Leaves mode env fe) (f : Nat) (eager : Bool) :
    KnotRel env fe (coreKnot mode eager fe id f) (Cached.cachedFns mode (mkFEnv env) eager) :=
  knot_rel hR L.body f eager

end ConRon.Bridge.Core
