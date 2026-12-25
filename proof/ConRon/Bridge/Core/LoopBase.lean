/-
# `ConRon.Bridge.Core.LoopBase` — the loops' tables and terms: the elementary steps

What `Arena/LoopSpec.lean` reads and writes, against con-leche's `Cached/LoopSpec.lean` and
`Cached/StateC.lean`: open terms, ranges of an argument vector, the constant of a specialised
recursor, the lookups and the inserts of each table.
-/
module

public import ConRon.Bridge.Core.Memos
import ConRon.Bridge.Core.Memo
import ConRon.Bridge.ExprOps.Subst
import ConRon.Bridge.ExprOps.Spine
import ConRon.Bridge.ExprOps.Ranges
import ConRon.Bridge.Specs
import ConLeche.Verify.Cached.DiscC3

public section

namespace ConRon.Bridge.Core

set_option autoImplicit false

open ConLeche ConRon.Arena ConRon.Bridge

variable {env : Env} {fe : IFEnv} {s : AState} {cs : Cached.CState}

/-! ## A read of con-leche's state alone -/

/-- con-leche: none — con-leche reads its state where the twin calls a reader. -/
theorem Sim.conGet {γ δ : Type} {dw : EStore → γ → δ → Prop} {m : AM γ}
    {g : Cached.CState → Cached.CheckCM δ} (h : Sim env fe dw s cs m (g cs)) :
    Sim env fe dw s cs m (MonadState.get >>= g) := h

/-! ## The derived word -/

theorem isOpen_rd (hs : CRel env fe s cs) {i : EIdx} {e : Expr} (h : DenE s.store i e) :
    Rd s (Arena.isOpen i) (fun b => b = Cached.isOpen e) := by
  intro r s' hr
  cases hr
  refine ⟨rfl, ?_⟩
  rw [EStore.derived_exact hs.state.wf h]
  exact (Cached.isOpen_eq_raw e).symm

theorem mentionsSpec_rd (hs : CRel env fe s cs) {i : EIdx} {e : Expr} (h : DenE s.store i e) :
    Rd s (Arena.mentionsSpec i) (fun b => b = Cached.mentionsSpec e) := by
  intro r s' hr
  cases hr
  refine ⟨rfl, ?_⟩
  rw [EStore.derived_exact hs.state.wf h]
  rfl

attribute [sim] isOpen_rd mentionsSpec_rd

end ConRon.Bridge.Core
