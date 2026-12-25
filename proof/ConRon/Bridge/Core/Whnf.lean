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

end ConRon.Bridge.Core
