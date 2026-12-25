/-
# `ConRon.Bridge.Core.Defeq` — definitional equality: the stuck comparison and the body
-/
module

public import ConRon.Bridge.Core.DefeqStuck
import ConRon.Bridge.Specs
import ConLeche.Verify.PropRead

public section

namespace ConRon.Bridge.Core

set_option autoImplicit false

open ConLeche ConRon.Arena ConRon.Bridge

variable {env : Env} {fe : IFEnv} {s : AState} {cs : Cached.CState} {r : CoreFnsA}
  {rc : Cached.CoreFnsC} {mode : CheckMode}

@[sim] theorem defeqStuck_sim (hR : RulesOK env) (K : KnotRel env fe r rc)
    (hs : CRel env fe s cs) (d : Nat)
    {a b : EIdx} {a' b' : Expr} (ha : DenE s.store a a') (hb : DenE s.store b b') :
    Sim env fe EqV s cs (Arena.defeqStuck mode r fe d a b)
      (Cached.defeqStuckI mode (mkFEnv env) rc d a' b') := by
  unfold Arena.defeqStuck Cached.defeqStuckI; sim

@[sim] theorem defeqProjPair_sim (K : KnotRel env fe r rc) (hs : CRel env fe s cs) (d : Nat)
    {a b : EIdx} {a' b' : Expr} (ha : DenE s.store a a') (hb : DenE s.store b b') :
    Sim env fe EqV s cs (Arena.defeqProjPair mode r fe d a b)
      (Cached.defeqProjPairI mode (mkFEnv env) rc d a' b') := by
  have hl := @lazyDeltaProjReduction_sim env fe r rc mode K
  unfold Arena.defeqProjPair Cached.defeqProjPairI; sim

@[sim] theorem defeqLazy_sim (hR : RulesOK env)
    (K : KnotRel env fe r rc) (hs : CRel env fe s cs) (eager : Bool) (d : Nat)
    {a b : EIdx} {a' b' : Expr} (ha : DenE s.store a a') (hb : DenE s.store b b') :
    Sim env fe EqV s cs (Arena.defeqLazy mode eager r fe d a b)
      (Cached.defeqLazyI mode (mkFEnv env) eager rc d a' b') := by
  have hl := @lazyDeltaReduction_sim env fe r rc mode K
  unfold Arena.defeqLazy Cached.defeqLazyI; sim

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

theorem defeqBody_sim (hR : RulesOK env)
    (K : KnotRel env fe r rc) (hs : CRel env fe s cs) (eager : Bool) (d : Nat)
    {a b : EIdx} {a' b' : Expr} (ha : DenE s.store a a') (hb : DenE s.store b b') :
    Sim env fe EqV s cs (Arena.defeqBody mode eager r fe d a b)
      (Cached.defeqBodyI mode (mkFEnv env) eager rc d a' b') := by
  unfold Arena.defeqBody Cached.defeqBodyI; sim

end ConRon.Bridge.Core
