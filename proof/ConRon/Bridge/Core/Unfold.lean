/-
# `ConRon.Bridge.Core.Unfold` — `unfoldDefinition`

Against con-leche's cached `unfoldDefinitionI`, with no hypothesis but the state
relation.
-/
module

public import ConRon.Bridge.Core.Sim.Steps

public section

namespace ConRon.Bridge.Core

set_option autoImplicit false

open ConLeche ConRon.Arena ConRon.Bridge

variable {env : Env} {fe : IFEnv} {s : AState} {cs : Cached.CState}

/-- con-leche: ConLeche/Cached/CoreC.lean:45-58 unfoldDefinitionI — **the δ step**. -/
@[sim] theorem unfoldDefinition_sim (hs : CRel env fe s cs) {i : EIdx} {e : Expr}
    (hi : DenE s.store i e) :
    Sim env fe (OptRel DenE) s cs (Arena.unfoldDefinition fe i)
      (Cached.unfoldDefinitionI (mkFEnv env) e) := by
  rw [Arena.unfoldDefinition, Cached.unfoldDefinitionI]
  sim


end ConRon.Bridge.Core
