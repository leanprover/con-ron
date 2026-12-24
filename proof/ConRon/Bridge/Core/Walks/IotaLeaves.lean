/-
# `ConRon.Bridge.Core.Walks.IotaLeaves` — the state-only readers under `iotaRec`

The readers the stuck-major rescue and the ι step consult, each an equation
with con-leche's function.  The walks that call the knot are
`Walks/IotaMajor.lean` and `Walks/Iota.lean`.

Every proof but `ctorView_spec` (an explicit triple, as the ι step it feeds) is `sym only [bridge_grind, …] => vcgen [f, callee specs…] <;>
finish`.  What makes them `grind`-shaped: each con-leche function as ONE
equation over tags and projections (`litToCtorIfNat_eq`, `formerResSort_eq`,
`ctorFamily_eq`), a twin's nested `match` one constructor deep
(`litToCtorIfNat_split`), and the callees with `∀`-shaped posts restated as
named answers (`leafGuard_specA`, `projAnsAt`, `FamAns`).
-/
module

import ConRon.Bridge.Core.Walks.ProjLit
public import ConRon.Bridge.ExprOps.Guards
import ConRon.Bridge.ExprOps.Ranges
import ConRon.Bridge.Core.Walks.Nat
import ConRon.Bridge.Core.Walks.Proj
import ConRon.Bridge.Core.Walks.Cached
import ConRon.Bridge.Core.Walks.StrLit
import ConRon.Bridge.ExprOps.Spine
import ConRon.Bridge.Core.Walks.Spine
import ConRon.Bridge.Core.Memo
import ConRon.Bridge.Specs
public import ConRon.Bridge.Grind
import ConRon.Bridge.GrindAttr
public import ConRon.Arena.Core

public section

namespace ConRon.Bridge.Core

set_option autoImplicit false
set_option experimental.vcgen true
set_option maxHeartbeats 1000000

open ConLeche ConRon.Arena ConRon.Bridge Std.WP
open scoped Lean.Order

variable {knot : KnotInv} {env : Env} {fe : IFEnv}

/-! ## 1. State-only readers -/

/-! ## 2. The family's sort, read off its stored type -/

/-- con-leche: none — the denotation of an OPTIONAL level handle (`denoteEO`'s
shape). -/
@[expose] def denoteLO (st : EStore) : Option LIdx → Option (Option Level)
  | none => some none
  | some j => (denoteL st.ls j).map some

/-- con-leche: none — `denoteLO` at `none`. -/
@[bridge_grind =] theorem denoteLO_none (st : EStore) : denoteLO st none = some none := rfl

/-- con-leche: none — `denoteLO` at a handle. -/
@[bridge_grind =] theorem denoteLO_some (st : EStore) (j : LIdx) :
    denoteLO st (some j) = (denoteL st.ls j).map some := rfl

/-- con-leche: ConLeche/Kernel/CoreDefs.lean:59-65 formerResSort — the function
as ONE equation over the result's tag and sort projection. -/
theorem formerResSort_eq (ty : Expr) : ConLeche.formerResSort ty =
    if exprTag ty.piResult = ETag.sort then some (exprSort ty.piResult) else none := by
  simp only [ConLeche.formerResSort]
  cases ty.piResult <;> simp [exprTag, exprSort, ETag.sort, ETag.bvar, ETag.fvar,
    ETag.const, ETag.app, ETag.lam, ETag.forallE, ETag.letE, ETag.lit, ETag.proj]

/-- con-leche: ConLeche/Kernel/CoreDefs.lean:59-65 formerResSort — **THEOREM 1
for `formerResSort`**: the sort the stored type ends in. -/
theorem formerResSort_spec (s₀ : AState) (ty : EIdx) (tyP : Expr)
    (hok : CheckOK knot env fe s₀) (hty : denoteE s₀.store ty = some tyP) :
    ⦃fun s => s = s₀⦄ ConRon.Arena.formerResSort ty
    ⦃fun r s' => s' = s₀ ∧ r.isSome = (ConLeche.formerResSort tyP).isSome ∧
        denoteLO s₀.store r = some (ConLeche.formerResSort tyP); ⊤⦄ := by
  sym only [bridge_grind, formerResSort_eq] =>
    vcgen [ConRon.Arena.formerResSort, ExprOps.piResult_spec] <;> finish

/-- con-leche: ConLeche/Kernel/CoreDefs.lean:59-65 formerResSort — `formerResSort_spec`
at the bare state invariant (the install's frame, which holds no index). -/
theorem formerResSort_specS (s₀ : AState) (ty : EIdx) (tyP : Expr)
    (hok : StateOK s₀) (hty : denoteE s₀.store ty = some tyP) :
    ⦃fun s => s = s₀⦄ ConRon.Arena.formerResSort ty
    ⦃fun r s' => s' = s₀ ∧ r.isSome = (ConLeche.formerResSort tyP).isSome ∧
        denoteLO s₀.store r = some (ConLeche.formerResSort tyP); ⊤⦄ := by
  sym only [bridge_grind, formerResSort_eq] =>
    vcgen [ConRon.Arena.formerResSort, ExprOps.piResult_spec] <;> finish

/-- con-leche: ConLeche/Kernel/CoreDefs.lean:67-69 formerDefHeaded — the function
as ONE equation over the result's tag. -/
theorem formerDefHeaded_eq (cv : ConstantVal) :
    ConLeche.formerDefHeaded cv = !(ConLeche.formerResSort cv.type).isSome := by
  simp only [ConLeche.formerDefHeaded]
  cases ConLeche.formerResSort cv.type <;> rfl

/-- con-leche: ConLeche/Kernel/CoreDefs.lean:67-69 formerDefHeaded — **THEOREM 1
for `formerDefHeaded`**. -/
theorem formerDefHeaded_spec (s₀ : AState) (cv : IConstantVal) (cvP : ConstantVal)
    (hok : CheckOK knot env fe s₀) (hcv : Frontend.denoteCV s₀.store cv = some cvP) :
    ⦃fun s => s = s₀⦄ ConRon.Arena.formerDefHeaded cv
    ⦃fun r s' => s' = s₀ ∧ r = ConLeche.formerDefHeaded cvP; ⊤⦄ := by
  sym only [bridge_grind, formerDefHeaded_eq] =>
    vcgen [ConRon.Arena.formerDefHeaded,
      formerResSort_spec (knot := knot) (env := env) (fe := fe) (tyP := cvP.type)] <;> finish

/-- con-leche: none — `readLevelM` at the tier's invariant. -/
theorem readLevelM_specC (s₀ : AState) (h : LIdx) (hok : CheckOK knot env fe s₀) :
    ⦃fun s => s = s₀⦄ readLevelM h
    ⦃fun u s' => CheckOK knot env fe s' ∧ s'.store = s₀.store ∧ s'.pins = s₀.pins ∧
        denoteL s₀.store.ls h = some u; ⊤⦄ :=
  triple_mono (readLevelM_spec s₀ h hok.caches.readL)
    (fun _ _ ⟨hst, hm, hp, hc, hd, hL⟩ => ⟨CheckOK.ofReadL hok hst hm hp hc hL, hst, hp, hd⟩)

/-- con-leche: ConLeche/Kernel/ExprOps.lean looseBVarsBounded —
`ExprOps/Ranges.lean`'s `looseBVarsBoundedFast_spec` at the tier's invariant
(`CheckOK.mono`). -/
theorem looseBVarsBoundedFast_specC (fuel k : Nat) (s₀ : AState) (e : EIdx)
    (hok : CheckOK knot env fe s₀) (hden : (denoteE s₀.store e).isSome = true) :
    ⦃fun s => s = s₀⦄ looseBVarsBoundedFast fuel k e
    ⦃fun r s' => CheckOK knot env fe s' ∧ s'.store = s₀.store ∧ s'.pins = s₀.pins ∧
        RelV (Expr.looseBVarsBounded k) s₀.store e r; ⊤⦄ :=
  triple_mono (ExprOps.looseBVarsBoundedFast_spec fuel k s₀ e hok.state hden)
    (fun _ _ ⟨hst, hc, hp, hr⟩ =>
      ⟨hok.mono (by rw [stateOK_eq, hst]; exact hok.state.wf)
        (by rw [hst]; exact Ext.refl _) hc hp, hst, hp, hr⟩)

end ConRon.Bridge.Core
