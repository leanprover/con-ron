/-
# `ConRon.Bridge.Core.Whnf` — the reduction loop: `whnfCore`, literal acceleration, δ
-/
module

public import ConRon.Bridge.Core.Unfold
public import ConRon.Bridge.Core.Nat
import ConRon.Bridge.Core.Memo

public section

namespace ConRon.Bridge.Core

set_option autoImplicit false

open ConLeche ConRon.Arena ConRon.Bridge

variable {env : Env} {fe : IFEnv} {s : AState} {cs : Cached.CState} {r : CoreFnsA}
  {rc : Cached.CoreFnsC}

@[sim_simp] theorem whnfStuckTag_eq (i : EIdx) : whnfStuckTag i =
    if i.tag == ETag.sort then true else if i.tag == ETag.fvar then true
    else if i.tag == ETag.lam then true else if i.tag == ETag.forallE then true
    else if i.tag == ETag.lit then true else false := by rfl

/-- con-leche: ConLeche/Cached/CoreC.lean:1735-1748 whnfLoopI — the reduction loop. -/
theorem whnfLoop_sim (K : KnotRel env fe r rc) (d : Nat) :
    ∀ n {s cs i e}, CRel env fe s cs → DenE s.store i e →
      Sim env fe DenE s cs (Arena.whnfLoop r fe d n i)
        (Cached.whnfLoopI (mkFEnv env) rc .full d e) := by
  intro n
  induction n with
  | zero => intro s cs i e _ _; exact Sim.fail
  | succ n ih =>
    intro s cs i e hs hi
    rw [Cached.whnfLoopI.eq_def, Arena.whnfLoop, Arena.whnfStep]
    sim

/-! ## The memos of the knot -/

/-- con-leche: ConLeche/Cached/CoreC.lean:1768-1776 whnfTopI — `whnf` past its memo: with the
loops off, the plain loop. -/
theorem whnfTop_sim (K : KnotRel env fe r rc) (d n : Nat)
    (hs : CRel env fe s cs) {i : EIdx} {e : Expr} (hi : DenE s.store i e) :
    Sim env fe DenE s cs (Arena.whnfLoop r fe d n i) (Cached.whnfTopI (mkFEnv env) rc d e) := by
  have h : Cached.whnfTopI (mkFEnv env) rc d e cs =
      Cached.whnfLoopI (mkFEnv env) rc .full d e cs := by
    unfold Cached.whnfTopI
    show (if (Cached.isOpen e || !cs.loops.enabled) = true then _ else _ : Cached.CheckCM Expr) cs = _
    rw [hs.loops, show (Cached.isOpen e || !false) = true by simp, ite_eq_left rfl]; rfl
  intro r s' hr
  rw [h]
  exact whnfLoop_sim K d n hs hi r s' hr

end ConRon.Bridge.Core
