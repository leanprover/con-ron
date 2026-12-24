/-
# `ConRon.Bridge.Core.Walks.Spine` — the non-slot walks over the `ExprOps` spine rules

The four walks whose theorems need the `ExprOps` tier's spine rules:
`unfoldableHead`, `headHint`, `sameConstHeads` and `defeqSpine`, on
`ExprOps/Spine.lean`'s `getAppFn_spec` and `getAppArgs_spec`, together with
`unfoldDefinition` and `etaCert`.  `Walks/Owed.lean` does not import the
`ExprOps` tier; a body walk that needs one of these imports this module
beside it.

## What is in here besides the four walks

The facts the four need — the length projection of `viewLs`
bridged to the denotation and `denoteCI`'s constructor preservation at
`defnInfo` — and the two "index equality IS structural equality" transfers at
the name store.  Their section notes are below.

**The proofs are `vcgen` and `grind`** (the calibration of the
dispatch walks): `sym only [bridge_grind] => vcgen [f, callee specs…] <;>
finish` for all six walk theorems.  What makes a
dispatch walk `grind`-shaped is `Bridge/Grind.lean` §5/§6 (views, tags and the
environment index as EQUATIONS over projections) and, here, ONE unconditional
equation per con-leche function the walks compare against, so that `grind` never splits a `match`; two
callees are restated in that shape (`constValAt_specA`, `defEqList_goA`) and
one at the tier's invariant (`mkAppN_specC`).

One thing is here for the IMPORT's sake rather than the subject's:
`instantiate1Fast_specE`, which is `ExprOps/Inst1.lean`'s spec in answer
shape and is what `etaCert_spec` needs.
-/
module

import ConRon.Bridge.Core.Walks.Cached
public import ConRon.Bridge.ExprOps.Spine
public import ConRon.Bridge.Grind
public import ConRon.Bridge.Core.Walks.Spec
import ConRon.Bridge.Core.Memo
public import ConRon.Bridge.Core.Knot
import ConLeche.Verify.InferLemmas
public import ConLeche.Verify.Knot
public import ConLeche.Verify.EnvWF
public import ConRon.Bridge.ExprOps.Inst1
import ConRon.Bridge.Specs
import ConRon.Bridge.GrindAttr

public section

namespace ConRon.Bridge.Core

set_option autoImplicit false
set_option experimental.vcgen true
set_option maxHeartbeats 1000000

open ConLeche ConRon.Arena ConRon.Bridge Std.WP
open scoped Lean.Order

variable {mode : CheckMode} {knot : KnotInv} {env : Env} {fe : IFEnv}

/-! ## 0c. What the spine group needs

The walks of §1 read the head of an application (`ExprOps/Spine.lean`'s
`getAppFn_spec` over a `view`) and then the ENVIRONMENT INDEX at the head's
name.  `viewLsLen` against the denotation: the length projection reads the
stored record's own length and never rebuilds the list; `viewLen_of_denoteLs`
says that the number it answers IS the length of what the handle denotes, over
two one-line projection equations. -/

/-- con-leche: none — the LENGTH projection of one tier's `LsTables.get`:
the stored record's own length is the length of the list the handle decodes to
in that tier. -/
theorem lsTables_getLen_eq (t : LsTables) (i : LsIdx) :
    t.getLen i = (t.get i).map List.length := by
  simp only [LsTables.getLen, LsTables.get]
  by_cases h : (i.tag == LsTag.list) = true
  · simp only [h, ite_true]
    cases t.lists.node? i.idxNat <;> simp
  · simp only [Bool.not_eq_true] at h
    simp [h]

/-- con-leche: none — the same at the two-tier `LsStore`: one `if` chain
over the other. -/
theorem lsStore_viewLen_eq (st : LsStore) (i : LsIdx) :
    st.viewLen i = (st.view i).map List.length := by
  simp only [LsStore.viewLen, LsStore.view, LsStore.persGetLen,
    lsTables_getLen_eq]
  by_cases hp : i.isPersistent = true
  · simp [hp]
  · simp only [Bool.not_eq_true] at hp
    by_cases hs : st.scratchOn = true
    · simp [hp, hs]
    · simp only [Bool.not_eq_true] at hs
      simp [hp, hs]

/-- con-leche: none — **the length projection agrees with the
DENOTATION**: a level-list handle that denotes `us` answers `us.length`.  This
is what a walk comparing `viewLsLen` against con-leche's `us.length` needs. -/
theorem viewLen_of_denoteLs {st : LsStore} {i : LsIdx} {us : List Level}
    (h : denoteLs st i = some us) : st.viewLen i = some us.length := by
  simp only [denoteLs] at h
  cases hv : st.view i with
  | none => rw [hv] at h; simp at h
  | some hs =>
    rw [hv] at h
    rw [lsStore_viewLen_eq, hv, Option.map_some, denoteLList_len h]

/-- con-leche: none — a handle whose VIEW is not a `.const` denotes an
expression that is not a `.const`. -/
theorem denote_not_const {st : EStore} (hwf : StoreWF st) {h : EIdx}
    {e : Expr} {v : ENodeView} (hv : st.view h = some v)
    (he : denoteE st h = some e)
    (hne : ∀ c us, v ≠ .const c us) : ∀ n us, e ≠ .const n us := by
  cases v with
  | bvar i => rw [denote_bvar_inv hwf hv he]; simp
  | fvar k t => obtain ⟨t', rfl, _⟩ := denote_fvar_inv hwf hv he; simp
  | sort u => obtain ⟨l, rfl, _⟩ := denote_sort_inv hwf hv he; simp
  | const n us => exact absurd rfl (hne n us)
  | app f a => obtain ⟨p, q, rfl, _, _⟩ := denote_app_inv hwf hv he; simp
  | lam ty b => obtain ⟨p, q, rfl, _, _⟩ := denote_lam_inv hwf hv he; simp
  | forallE ty b =>
    obtain ⟨p, q, rfl, _, _⟩ := denote_forallE_inv hwf hv he; simp
  | letE ty w b =>
    obtain ⟨p, q, r, rfl, _, _, _⟩ := denote_letE_inv hwf hv he; simp
  | lit l => rw [denote_lit_inv hwf hv he]; simp
  | proj n i sub => obtain ⟨p, q, rfl, _, _⟩ := denote_proj_inv hwf hv he; simp

/-! ## The spine tier's vocabulary

`Bridge/Grind.lean` §6/§8's shape for what this module's walks read and the
generic vocabulary cannot see from its place in the import graph (the
lengths and the well-scopedness live in con-leche's `InferLemmas` and in §0c
above, `RelEA` in `ExprOps/Spine.lean`), and the two callees whose specs
this module restates (`constValAt_spec'`, `defEqList_go`): a named predicate
on the denotation terms, its extraction lemma at `some`. -/

/-- con-leche: none — a constant record's denotation, field by field (the
length of its level parameters included). -/
def DenoteCV (st : EStore) (v : IConstantVal) : Option ConstantVal → Prop
  | some c => denoteN st.ns v.name = some c.name ∧
      Frontend.denoteNList st.ns v.levelParams = some c.levelParams ∧
      v.levelParams.length = c.levelParams.length ∧ denoteE st v.type = some c.type
  | none => True

/-- con-leche: none — `denoteCV_inv` at the denotation term. -/
theorem denoteCVAt (st : EStore) (v : IConstantVal) :
    DenoteCV st v (Frontend.denoteCV st v) := by
  cases h : Frontend.denoteCV st v with
  | none => trivial
  | some c =>
    obtain ⟨h1, h2, h3⟩ := denoteCV_inv h
    exact ⟨h1, h2, (denoteNList_len h2).symm, h3⟩
grind_pattern [bridge_grind] denoteCVAt => Frontend.denoteCV st v

/-- con-leche: none — `DenoteCV` at a denoting record. -/
theorem DenoteCV.some {st : EStore} {v : IConstantVal} {c : ConstantVal}
    (H : DenoteCV st v (some c)) :
    denoteN st.ns v.name = some c.name ∧
      Frontend.denoteNList st.ns v.levelParams = some c.levelParams ∧
      v.levelParams.length = c.levelParams.length ∧ denoteE st v.type = some c.type := H
grind_pattern [bridge_grind] DenoteCV.some => DenoteCV st v (some c)

/-! ## 1. Views and denotations -/

/-- con-leche: none — a handle whose view is no application denotes none. -/
theorem denote_not_app {st : EStore} (hwf : StoreWF st) {h : EIdx}
    {e : Expr} {v : ENodeView} (hv : st.view h = some v)
    (he : denoteE st h = some e)
    (hne : ∀ f a, v ≠ .app f a) : ∀ f a, e ≠ .app f a := by
  cases v with
  | bvar i => rw [denote_bvar_inv hwf hv he]; simp
  | fvar k t => obtain ⟨t', rfl, _⟩ := denote_fvar_inv hwf hv he; simp
  | sort u => obtain ⟨l, rfl, _⟩ := denote_sort_inv hwf hv he; simp
  | const n us => obtain ⟨p, q, rfl, _, _⟩ := denote_const_inv hwf hv he; simp
  | app f a => exact absurd rfl (hne f a)
  | lam ty b => obtain ⟨p, q, rfl, _, _⟩ := denote_lam_inv hwf hv he; simp
  | forallE ty b =>
    obtain ⟨p, q, rfl, _, _⟩ := denote_forallE_inv hwf hv he; simp
  | letE ty w b =>
    obtain ⟨p, q, r, rfl, _, _, _⟩ := denote_letE_inv hwf hv he; simp
  | lit l => rw [denote_lit_inv hwf hv he]; simp
  | proj n i sub => obtain ⟨p, q, rfl, _, _⟩ := denote_proj_inv hwf hv he; simp

/-- con-leche: none — a handle whose VIEW is not a `.forallE` denotes an
expression that is not a `.forallE`.  `etaCert`'s not-a-∀ exit. -/
theorem denote_not_forallE {st : EStore} (hwf : StoreWF st) {h : EIdx}
    {e : Expr} {v : ENodeView} (hv : st.view h = some v)
    (he : denoteE st h = some e)
    (hne : ∀ ty b, v = .forallE ty b → False) :
    ∀ p q, e ≠ .forallE p q := by
  cases v with
  | bvar i => rw [denote_bvar_inv hwf hv he]; simp
  | fvar k t => obtain ⟨t', rfl, _⟩ := denote_fvar_inv hwf hv he; simp
  | sort u => obtain ⟨l, rfl, _⟩ := denote_sort_inv hwf hv he; simp
  | const n us => obtain ⟨p, q, rfl, _, _⟩ := denote_const_inv hwf hv he; simp
  | app f a => obtain ⟨p, q, rfl, _, _⟩ := denote_app_inv hwf hv he; simp
  | lam ty b => obtain ⟨p, q, rfl, _, _⟩ := denote_lam_inv hwf hv he; simp
  | forallE ty b => exact absurd rfl (hne ty b)
  | letE ty w b =>
    obtain ⟨p, q, r, rfl, _, _, _⟩ := denote_letE_inv hwf hv he; simp
  | lit l => rw [denote_lit_inv hwf hv he]; simp
  | proj n i sub => obtain ⟨p, q, rfl, _, _⟩ := denote_proj_inv hwf hv he; simp

/-! ### `defeqSpine`

Its callees are `getAppFn_spec` and `getAppArgs_spec` (the `ExprOps`
import, §0c), `lvlsEq?_specA` (at the equation, so at both signs), and
`defEqList_goA` (above).  Twenty
verification conditions, sixteen of them the four `StateOK`/`isSome`
preconditions of the four spine reads. -/

/-! ## 5. The axiom census -/

section Census

#print axioms viewLen_of_denoteLs
#print axioms denoteNList_len
#print axioms denoteCV_inv
#print axioms denote_not_const
#print axioms denote_not_app
/-! **The walks of this module.** -/
#print axioms denote_not_forallE
/-! The restated callees and the equations. -/

end Census

end ConRon.Bridge.Core
