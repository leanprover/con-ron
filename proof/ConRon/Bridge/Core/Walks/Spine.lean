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
equation per con-leche function the walks compare against
(`sameConstHeads_eq`, `unfoldableHead_eq`, `unfoldDefinition_eq`,
`headHint_eq`, `spineDefEq_eq`), so that `grind` never splits a `match`; two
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
name.  Two facts are stated here:

1. **`viewLsLen` against the denotation.**  The length projection reads the
   stored record's own length and never rebuilds the list;
   `viewLen_of_denoteLs` says that the number it answers IS the length of
   what the handle denotes, over two one-line projection equations.
2. **`denoteCI` keeps a constant's CONSTRUCTOR** at `defnInfo`
   (`denoteCI_defnInfo_inv`), and a handle whose tag is not `const` denotes
   no constant (`denote_not_const`). -/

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

/-- con-leche: none — the denotation of a stored DEFINITION is a
definition, with the same reducibility hint and a denoting value. -/
theorem denoteCI_defnInfo_inv {st : EStore} {v : IConstantVal} {e : EIdx}
    {hint : ReducibilityHint} {c : ConstantInfo}
    (h : Frontend.denoteCI st (.defnInfo v e hint) = some c) :
    ∃ cv x, Frontend.denoteCV st v = some cv ∧ denoteE st e = some x ∧
      c = .defnInfo cv x hint := by
  simp only [Frontend.denoteCI] at h
  cases hv : Frontend.denoteCV st v with
  | none => rw [hv] at h; simp at h
  | some cv =>
    cases he : denoteE st e with
    | none => rw [hv, he] at h; simp at h
    | some x =>
      rw [hv, he] at h
      exact ⟨cv, x, rfl, rfl, (Option.some.inj h).symm⟩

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

/-- con-leche: none — a level-list handle's length reads (`viewLen`, and the
length of its view) agree with its denotation. -/
def LsLenAt (st : LsStore) (i : LsIdx) : Option (List Level) → Prop
  | some us => st.viewLen i = some us.length ∧ (st.view i).map List.length = some us.length
  | none => True

/-- con-leche: none — `viewLen_of_denoteLs` at the denotation term. -/
theorem lsLenAt (st : LsStore) (i : LsIdx) : LsLenAt st i (denoteLs st i) := by
  cases h : denoteLs st i with
  | none => trivial
  | some us =>
    have h1 := viewLen_of_denoteLs h
    exact ⟨h1, lsStore_viewLen_eq st i ▸ h1⟩
grind_pattern [bridge_grind] lsLenAt => denoteLs st i

/-- con-leche: none — `LsLenAt` at a denoting handle. -/
theorem LsLenAt.some {st : LsStore} {i : LsIdx} {us : List Level} (H : LsLenAt st i (some us)) :
    st.viewLen i = some us.length ∧ (st.view i).map List.length = some us.length := H
grind_pattern [bridge_grind] LsLenAt.some => LsLenAt st i (some us)

/-- con-leche: none — every element of a list is well-scoped at `d`. -/
@[expose] def AllWS (d : Nat) (xs : List Expr) : Prop := ∀ x ∈ xs, Expr.WScoped d x

/-- con-leche: none — a well-scoped term's spine arguments are. -/
theorem allWS_getAppArgs {d : Nat} {x : Expr} (h : Expr.WScoped d x) : AllWS d x.getAppArgs :=
  h.getAppArgs
grind_pattern [bridge_grind] allWS_getAppArgs => Expr.WScoped d x, Expr.getAppArgs x

/-- con-leche: none — an optional list denotes and is well-scoped (a callee's
precondition on a handle list, as one atom). -/
@[expose] def OptAllWS (d : Nat) : Option (List Expr) → Prop
  | some xs => AllWS d xs
  | none => False

/-- con-leche: none — `OptAllWS` at a denoting list. -/
@[bridge_grind =] theorem OptAllWS.some_eq (d : Nat) (xs : List Expr) :
    OptAllWS d (some xs) = AllWS d xs := rfl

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

/-- con-leche: none — a `RelEA` answer is a `MapRel2` fact. -/
theorem RelEA.mapRel {F : Expr → List Expr → Expr} {st st' : EStore} {c : EIdx}
    {args : List EIdx} {r : EIdx} (h : ExprOps.RelEA F st c args st' r) :
    MapRel2 F (denoteE st c) (Frontend.denoteEList st args) (denoteE st' r) := by
  cases hc : denoteE st c with
  | none => trivial
  | some e =>
  cases ha : Frontend.denoteEList st args with
  | none => trivial
  | some es => exact h e es hc ha
grind_pattern [bridge_grind] RelEA.mapRel => ExprOps.RelEA F st c args st' r

/-- con-leche: none — an optional term, if present, is well-scoped. -/
def OptWScoped (d : Nat) : Option Expr → Prop
  | some y => Expr.WScoped d y
  | none => True

/-- con-leche: none — `OptWScoped` at a present term. -/
theorem OptWScoped.some {d : Nat} {y : Expr} (H : OptWScoped d (some y)) :
    Expr.WScoped d y := H
grind_pattern [bridge_grind] OptWScoped.some => OptWScoped d (some y)

/-- con-leche: ConLeche/Kernel/CoreDefs.lean:115-125 unfoldDefinition — the
unfolding of a well-scoped term is well-scoped (`unfoldDefinition_WScoped`,
whose hypothesis is `EnvWF`), at the con-leche call term. -/
theorem optWScoped_unfold (henv : ConLeche.EnvWF env) {d : Nat} {x : Expr}
    (hw : Expr.WScoped d x) : OptWScoped d (ConLeche.unfoldDefinition env x) := by
  cases h : ConLeche.unfoldDefinition env x with
  | none => trivial
  | some y => exact ConLeche.unfoldDefinition_WScoped henv h hw
grind_pattern [bridge_grind] optWScoped_unfold =>
  ConLeche.unfoldDefinition env x, Expr.WScoped d x

/-- con-leche: none — `constValAt`'s answer at the denotations of the name and
the levels: the definition's value, instantiated. -/
def ConstValPost (env : Env) (st : EStore) (r : EIdx) :
    Option ConLeche.Name → Option (List Level) → Prop
  | some nm, some ls => denoteE st r = some ((cDefnValue (env.find? nm)).instantiateLevelParams
      (cDefnVal (env.find? nm)).levelParams ls)
  | _, _ => True

/-- con-leche: none — `ConstValPost` at denoting subjects. -/
theorem ConstValPost.some {st : EStore} {r : EIdx} {nm : ConLeche.Name} {ls : List Level}
    (H : ConstValPost env st r (some nm) (some ls)) :
    denoteE st r = some ((cDefnValue (env.find? nm)).instantiateLevelParams
      (cDefnVal (env.find? nm)).levelParams ls) := H
grind_pattern [bridge_grind] ConstValPost.some => ConstValPost env st r (some nm) (some ls)

/-! ## 1. The three with an unfueled pure side

con-leche's comparand is a plain function of the environment, so the
conclusion is an equation and there is no fuel existential anywhere in the
statement.  These are the cheapest walks of the tier; the constructor
shortcut's readers are their siblings in `Bridge/Core/Walks/Guards.lean`. -/

/-- con-leche: ConLeche/Kernel/CoreDefs.lean:134-140 unfoldableHead — the
function as ONE equation over tags and projections: the head is a
constant, the environment has a definition at its name, the level counts
agree. -/
@[bridge_grind =] theorem unfoldableHead_eq (x : Expr) : ConLeche.unfoldableHead env x =
    (exprTag x.getAppFn == ETag.const && cDefn? (env.find? (exprConstName x.getAppFn)) &&
      (exprConstLevels x.getAppFn).length ==
        (cDefnVal (env.find? (exprConstName x.getAppFn))).levelParams.length) := by
  simp only [ConLeche.unfoldableHead]
  generalize x.getAppFn = g
  cases g <;> try rfl
  rename_i n us
  simp only [exprConstName, exprConstLevels, exprTag]
  generalize env.find? n = o
  cases o with
  | none => rfl
  | some ci => cases ci <;> rfl

/-- con-leche: ConLeche/Kernel/CoreDefs.lean:115-125 unfoldDefinition — the
function as ONE equation: the unfolding exactly when the head is unfoldable
(`unfoldableHead_eq` rewrites the condition). -/
@[bridge_grind =] theorem unfoldDefinition_eq (x : Expr) : ConLeche.unfoldDefinition env x =
    if ConLeche.unfoldableHead env x = true then
      some (Expr.mkAppN ((cDefnValue (env.find? (exprConstName x.getAppFn))).instantiateLevelParams
        (cDefnVal (env.find? (exprConstName x.getAppFn))).levelParams (exprConstLevels x.getAppFn))
        x.getAppArgs)
    else none := by
  split <;> rename_i hg <;> simp only [ConLeche.unfoldDefinition] <;>
    simp only [ConLeche.unfoldableHead] at hg
  · split
    · rename_i n us hfn
      simp only [hfn] at hg ⊢
      split at hg
      · rename_i cv value hint hf
        simp only [hf, exprConstName, exprConstLevels, cDefnValue, cDefnVal, beq_iff_eq] at hg ⊢
        simp only [hg, ite_true]
      · exact absurd hg (by simp)
    · rename_i hfn
      split at hg
      · rename_i n us h; exact absurd h (hfn n us)
      · exact absurd hg (by simp)
  · split
    · rename_i n us hfn
      simp only [hfn] at hg ⊢
      split
      · rename_i cv value hint hf
        simp only [hf, beq_iff_eq] at hg
        simp only [hg, ite_false]
      · rfl
    · rfl

/-- con-leche: ConLeche/Kernel/CoreDefs.lean:145-151 headHint — the function
as ONE equation: the hint at the head constant's name, `opaque` elsewhere. -/
@[bridge_grind =] theorem headHint_eq (x : Expr) : ConLeche.headHint env x =
    if exprTag x.getAppFn == ETag.const then cDefnHint (env.find? (exprConstName x.getAppFn))
    else .opaque := by
  simp only [ConLeche.headHint]
  generalize x.getAppFn = g
  cases g <;> rfl

/-- con-leche: ConLeche/Kernel/CoreDefs.lean:183-192 sameConstHeads —
**THEOREM 1 for `sameConstHeads`**: the lazy-delta same-head short-circuit.
It is DESIGN §8.3's *"index inequality IS
structural inequality"* at the NAME store: `beq_of_denoteN` turns the
arena's `==` on `NIdx` into con-leche's `==` on `Name`, in both directions
(`denoteN`'s functionality one way, `denoteN_inj` the other).  Nine
verification conditions, the most of the three, because the walk peels two
subjects. -/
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

/-- con-leche: none — DESIGN §8.3's "index inequality IS structural
inequality" at the NAME store, as a `Bool` equation: `denoteN`'s
functionality one way, `denoteN_inj` the other. -/
theorem beq_of_denoteN {st : NStore} (hwf : NStoreWF st) {n₁ n₂ : NIdx}
    {nm₁ nm₂ : ConLeche.Name} (h1 : denoteN st n₁ = some nm₁)
    (h2 : denoteN st n₂ = some nm₂) : (n₁ == n₂) = (nm₁ == nm₂) := by
  by_cases h : n₁ = n₂
  · subst h
    rw [h1] at h2
    obtain rfl := Option.some.inj h2
    simp
  · have hne : nm₁ ≠ nm₂ := fun hc => h (denoteN_inj hwf h1 (hc ▸ h2))
    have e1 : (n₁ == n₂) = false := by simp only [beq_eq_false_iff_ne]; exact h
    have e2 : (nm₁ == nm₂) = false := by
      simp only [beq_eq_false_iff_ne]; exact hne
    rw [e1, e2]

/-- con-leche: ConLeche/Kernel/CoreDefs.lean:157-162 sameConstHeads — **the
function as ONE unconditional equation over tags and projections**: both
applications, both heads constants, the same name.  `grind`
rewrites the comparand with it and never splits the nested `match`. -/
@[bridge_grind =] theorem sameConstHeads_eq (x y : Expr) :
    ConLeche.sameConstHeads x y =
      (exprTag x == ETag.app && exprTag y == ETag.app &&
        exprTag (exprFn x).getAppFn == ETag.const &&
        exprTag (exprFn y).getAppFn == ETag.const &&
        exprConstName (exprFn x).getAppFn == exprConstName (exprFn y).getAppFn) := by
  cases x <;> cases y <;> try rfl
  rename_i f₁ a₁ f₂ a₂
  simp only [ConLeche.sameConstHeads, exprFn]
  generalize f₁.getAppFn = g₁
  generalize f₂.getAppFn = g₂
  cases g₁ <;> cases g₂ <;> rfl

/-! ### `defeqSpine`

Its callees are `getAppFn_spec` and `getAppArgs_spec` (the `ExprOps`
import, §0c), `lvlsEq?_specA` (at the equation, so at both signs), and
`defEqList_goA` (above).  Twenty
verification conditions, sixteen of them the four `StateOK`/`isSome`
preconditions of the four spine reads. -/

/-- con-leche: none — a handle list's denotation, reversed (`defeqSpine`
compares the reversed spines). -/
@[bridge_grind =] theorem denoteEList_reverse_eq (st : EStore) (l : List EIdx) :
    Frontend.denoteEList st l.reverse = (Frontend.denoteEList st l).map List.reverse := by
  induction l with
  | nil => rfl
  | cons a as ih =>
    rw [List.reverse_cons, denoteEList_append_eq, ih, denoteEList_cons_eq]
    cases ha : denoteE st a <;> cases hs : Frontend.denoteEList st as <;>
      simp [opt2, Frontend.denoteEList, ha, hs]

/-- con-leche: none — every element of a reversed list is well-scoped iff every
element of the list is. -/
@[bridge_grind =] theorem allWS_reverse_eq (d : Nat) (xs : List Expr) :
    AllWS d xs.reverse = AllWS d xs := by
  simp only [AllWS, List.mem_reverse]

/-! ## 5. The axiom census -/

section Census

#print axioms viewLen_of_denoteLs
#print axioms denoteNList_len
#print axioms denoteCI_defnInfo_inv
#print axioms denoteCV_inv
#print axioms denote_not_const
#print axioms denote_not_app
#print axioms beq_of_denoteN
/-! **The walks of this module.** -/
#print axioms denote_not_forallE
/-! The restated callees and the equations. -/
#print axioms unfoldDefinition_eq
#print axioms sameConstHeads_eq

end Census

end ConRon.Bridge.Core
