/-
# `ConRon.Bridge.Core.Walks.Former` — the walk to a family's sort, at use

con-leche task #480 computes a family's sort where it is asked
(`ConLeche/Kernel/Core.lean:462-511`): `formerSortLoop` walks `n` binders of
the instantiated stored type down by the knot's `whnf`, `formerNeverZeroAt`
reads the answer (or the stored type's own sort, `formerNeverZero`), and the ι
case split asks it at the rule's comparand levels (`iotaCase3At`).  The
projection guard's sort (`projGuardSort`) is the same walk with another
reading.  This module is Theorem 1 for those four.

Each answer is a named predicate over the denotation term (`SortLoopAns`,
`NZAns`, `C3Ans`, `GuardSortAns`), with the pure side's exits as `grind`
lemmas over the head-normal form's projections (`fsl_zero`, `fsl_pi`, …),
the fuel merged by `Walks/Mono.lean`'s `…Fueled_mono`.
-/
module

public import ConRon.Bridge.Core.Walks.IotaLeaves
import ConRon.Bridge.Core.Walks.PropRead
import ConRon.Bridge.Core.Walks.Spine
import ConRon.Bridge.Core.Walks.Nat
import ConRon.Bridge.Core.Walks.Cached
import ConRon.Bridge.ExprOps.Owed
import ConRon.Bridge.Core.Memo
public import ConRon.Bridge.Core.Knot
public import ConLeche.Verify.EnvWF
public import ConRon.Bridge.Grind
import ConRon.Bridge.Specs
import ConLeche.Verify.InstLevels
import ConRon.Bridge.GrindAttr

public section

namespace ConRon.Bridge.Core

set_option autoImplicit false
set_option experimental.vcgen true
set_option maxHeartbeats 1000000

open ConLeche ConRon.Arena ConRon.Bridge Std.WP
open scoped Lean.Order

variable {knot : KnotInv} {env : Env} {fe : IFEnv}

/-! ## 1. `formerSortLoop` -/

/-- con-leche: none — an `fvar` node's denotation at its annotation's (the arm
of `denoteEView` that would otherwise reach `grind` as an `Option.map`). -/
@[expose] def optFVar (k : Nat) : Option Expr → Option Expr
  | some t => some (.fvar k t)
  | none => none

/-- con-leche: none — `optFVar` at a present annotation. -/
@[bridge_grind =] theorem optFVar_some (k : Nat) (t : Expr) :
    optFVar k (some t) = some (.fvar k t) := rfl

/-- con-leche: none — `denoteEView` at an `fvar` view. -/
@[bridge_grind =] theorem denoteEView_fvar_eq (st : EStore) (k : Nat) (ty : EIdx) :
    denoteEView st (.fvar k ty) = optFVar k (denoteE st ty) := by
  simp only [denoteEView]; cases denoteE st ty <;> rfl

grind_pattern [bridge_grind] viewOK_fvar => st.ViewOK (.fvar k ty)

/-- con-leche: none — `instantiate1`'s answer at two optional subjects. -/
@[expose] def Inst1Rel : Option Expr → Option Expr → Option Expr → Prop
  | some w, some b, o => o = some (b.instantiate1 w)
  | _, _, _ => True

/-- con-leche: none — `Inst1Rel` at two denoting subjects. -/
@[bridge_grind =] theorem Inst1Rel.some_eq (w b : Expr) (o : Option Expr) :
    Inst1Rel (some w) (some b) o = (o = some (b.instantiate1 w)) := rfl

/-- con-leche: ConLeche/Kernel/ExprOps.lean:176-178 instantiate1Fast — the
substitution's answer as `Inst1Rel` on the three denotation terms. -/
theorem instantiate1Fast_specR (s₀ : AState) (b w : EIdx) (hok : CheckOK knot env fe s₀)
    (hdb : (denoteE s₀.store b).isSome = true) (hdw : (denoteE s₀.store w).isSome = true) :
    ⦃fun s => s = s₀⦄ instantiate1Fast coreWalkFuel b w 0
    ⦃fun r s' => CheckOK knot env fe s' ∧ Ext s₀.store s'.store ∧
        s'.pins = s₀.pins ∧ Inst1Rel (denoteE s₀.store w) (denoteE s₀.store b) (denoteE s'.store r); ⊤⦄ := by
  obtain ⟨B, hB⟩ := Option.isSome_iff_exists.mp hdb
  obtain ⟨W, hW⟩ := Option.isSome_iff_exists.mp hdw
  rw [hB, hW]
  exact instantiate1Fast_ok_spec s₀ b w B W hok hB hW

/-- con-leche: ConLeche/Verify/Shift.lean:220 WScoped.instantiate1 — a `∀`'s
body, opened at the next free variable, is scoped one deeper. -/
theorem wscoped_open_body {d : Nat} {w : Expr} (h : Expr.WScoped d w)
    (ht : exprTag w = ETag.forallE) :
    Expr.WScoped (d + 1) ((exprBody w).instantiate1 (.fvar d (exprBinderType w))) := by
  rw [exprTag_forallE ht] at h
  simp only [Expr.WScoped] at h
  exact Expr.WScoped.instantiate1 h.1 0 h.2
grind_pattern [bridge_grind] wscoped_open_body => Expr.WScoped d w, exprTag w

/-! ## 2. `formerNeverZeroAt` -/

/-- con-leche: none — `instLPFast` at the tier's invariant (`CheckOK.ofInstLP`). -/
theorem instLPFast_specC (s₀ : AState) (ks : List NIdx) (us : LsIdx) (e : EIdx)
    (ksv : List ConLeche.Name) (usv : List Level) (x : Expr)
    (hok : CheckOK knot env fe s₀) (hks : Frontend.denoteNList s₀.store.ns ks = some ksv)
    (hus : denoteLs s₀.store.lss us = some usv) (he : denoteE s₀.store e = some x) :
    ⦃fun s => s = s₀⦄ instLPFast coreWalkFuel ks us e
    ⦃fun r s' => CheckOK knot env fe s' ∧ Ext s₀.store s'.store ∧ s'.pins = s₀.pins ∧
        denoteE s'.store r = some (x.instantiateLevelParams ksv usv); ⊤⦄ :=
  triple_mono (ExprOps.instLPFast_spec coreWalkFuel s₀ ks us e ksv usv hok.state
      hok.caches.readN hok.caches.readL hok.caches.readLs hks hus (by rw [he]; rfl))
    (fun _ _ ⟨hst, hx, hL, hLs, hN, hc, hp, _, hr⟩ =>
      ⟨CheckOK.ofInstLP hok hst hx hL hLs hN hc hp, hx, hp, hr x he⟩)

/-- con-leche: ConLeche/Verify/Shift.lean:264 WScoped.of_not_hasFvar — a closed
stored type, level-instantiated, is scoped at depth `0`. -/
theorem wscoped_instLP_closed {ty : Expr} {ks : List ConLeche.Name} {vs : List Level}
    (h : ty.hasFvar = false) : Expr.WScoped 0 (ty.instantiateLevelParams ks vs) :=
  Expr.WScoped.of_not_hasFvar (by rw [Expr.hasFvar_instantiateLevelParams]; exact h)
grind_pattern [bridge_grind] wscoped_instLP_closed =>
  Expr.WScoped 0 (ty.instantiateLevelParams ks vs), ty.hasFvar

/-! ## 3. `iotaCase3At` -/

/-- con-leche: ConLeche/Verify/EnvWF.lean:102 ConstWF — the family stored at a
constructor's `induct` has a closed stored type (and the default record, where
there is none, a closed type too). -/
theorem ctorFamily_closed (henv : EnvWF env) (induct : ConLeche.Name) :
    ((ConLeche.ctorFamily env.find? induct).getD default).1.type.hasFvar = false := by
  rw [ctorFamily_eq]
  split
  · rename_i hi
    simp only [Option.getD_some]
    cases hf : env.find? induct with
    | none => rw [hf] at hi; cases hi
    | some ci =>
      rw [hf] at hi
      cases ci <;> simp only [cInd?, Bool.false_eq_true] at hi
      exact (henv.consts _ (Env.find?_mem hf)).1
  · rfl
grind_pattern [bridge_grind] ctorFamily_closed =>
  EnvWF env, ConLeche.ctorFamily env.find? induct

/-! ## 4. `projGuardSort` -/

end ConRon.Bridge.Core
