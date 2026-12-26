/-
# `ConRon.Bridge.Den` — handles and terms, as relations

Every relation has the shape `dv st a b` (store, twin's datum, con-leche's), so that one class
(`RelMono`) transports all of them past a step that grows the store.  What the memo tables' relation
(`Bridge/InStep.lean`) is stated with is here; the rest is in `Core/Sim/Den.lean`.
-/
module

public import ConRon.Bridge.Rel

public section

namespace ConRon.Bridge

set_option autoImplicit false

open ConLeche ConRon.Arena

/-- con-leche: none — a handle denotes a term, as a relation. -/
@[expose] def DenE (st : EStore) (h : EIdx) (e : Expr) : Prop := denoteE st h = some e

theorem DenE.fun {st : EStore} : ∀ a e e', DenE st a e → DenE st a e' → e = e' :=
  fun _ _ _ h h' => Option.some.inj (h.symm.trans h')

theorem DenE.inj {st : EStore} (hwf : StoreWF st) :
    ∀ a a' e, DenE st a e → DenE st a' e → a = a' :=
  fun _ _ _ h h' => denoteE_inj hwf h h'

namespace Core

/-- con-leche: none — the relation survives the growth of the store. -/
class RelMono {α β : Type} (dv : EStore → α → β → Prop) : Prop where
  mono : ∀ {st st' : EStore} {a : α} {b : β}, Ext st st' → dv st a b → dv st' a b

/-- con-leche: none — an answer that names no handle. -/
@[expose] def EqV {α : Type} : EStore → α → α → Prop := fun _ => Eq
theorem EqV.iff {st : EStore} {a b : Bool} (h : EqV st a b) : a = true ↔ b = true := by
  cases h; exact Iff.rfl
/-- con-leche: none — a name handle denotes a name. -/
@[expose] def DenN (st : EStore) (h : NIdx) (n : ConLeche.Name) : Prop := denoteN st.ns h = some n
/-- con-leche: none — a level handle denotes a level. -/
@[expose] def DenL (st : EStore) (h : LIdx) (u : Level) : Prop := denoteL st.ls h = some u
/-- con-leche: none — a level-list handle denotes a list of levels. -/
@[expose] def DenLs (st : EStore) (h : LsIdx) (us : List Level) : Prop :=
  denoteLs st.lss h = some us

/-- con-leche: none — two lists, element for element. -/
inductive ListRel {α β : Type} (dv : EStore → α → β → Prop) (st : EStore) :
    List α → List β → Prop
  | nil : ListRel dv st [] []
  | cons {a : α} {b : β} {as : List α} {bs : List β} :
      dv st a b → ListRel dv st as bs → ListRel dv st (a :: as) (b :: bs)

/-- con-leche: none — an optional datum. -/
inductive OptRel {α β : Type} (dv : EStore → α → β → Prop) (st : EStore) :
    Option α → Option β → Prop
  | none : OptRel dv st none none
  | some {a : α} {b : β} : dv st a b → OptRel dv st (some a) (some b)

/-- con-leche: none — an array, by its list. -/
@[expose] def ArrRel {α β : Type} (dv : EStore → α → β → Prop) (st : EStore) (a : Array α)
    (b : Array β) : Prop := ListRel dv st a.toList b.toList

/-- con-leche: none — a rule's firing mode. -/
inductive DenFire (st : EStore) : IRecRuleFire → RecRuleFire → Prop
  | plain : DenFire st .plain .plain
  | nested {ls : List LIdx} {ls' : List Level} {ps : List EIdx} {ps' : List Expr} :
      ListRel DenL st ls ls' → ListRel DenE st ps ps' → DenFire st (.nested ls ps) (.nested ls' ps')
  | levels {ls : List LIdx} {ls' : List Level} : ListRel DenL st ls ls' →
      DenFire st (.levels ls) (.levels ls')

/-- con-leche: none — a recursor rule. -/
structure DenRule (st : EStore) (r : IRecRule) (r' : RecRule) : Prop where
  ctor : DenN st r.ctor r'.ctor
  nfields : r.nfields = r'.nfields
  fire : DenFire st r.fire r'.fire
  rhs : DenE st r.rhs r'.rhs

/-! ## Transport -/

section Mono
variable {α β : Type} {dv : EStore → α → β → Prop}

instance : RelMono (@EqV α) := ⟨fun _ h => h⟩
instance : RelMono DenE := ⟨fun hx h => hx.expr _ _ h⟩
instance : RelMono DenN := ⟨fun hx h => denoteN_ext h hx⟩
instance : RelMono DenL := ⟨fun hx h => denoteL_ext h hx⟩
instance : RelMono DenLs := ⟨fun hx h => denoteLs_ext h hx⟩

theorem ListRel.imp {dw : EStore → α → β → Prop} {st st' : EStore} (h : ∀ a b, dv st a b → dw st' a b) :
    ∀ {as : List α} {bs : List β}, ListRel dv st as bs → ListRel dw st' as bs
  | _, _, .nil => .nil
  | _, _, .cons h1 h2 => .cons (h _ _ h1) (h2.imp h)

instance [RelMono dv] : RelMono (ListRel dv) := ⟨fun hx h => h.imp fun _ _ => RelMono.mono hx⟩
instance [RelMono dv] : RelMono (ArrRel dv) := ⟨fun hx h => h.imp fun _ _ => RelMono.mono hx⟩
instance [RelMono dv] : RelMono (OptRel dv) :=
  ⟨fun hx h => by cases h with | none => exact .none | some h => exact .some (RelMono.mono hx h)⟩
instance : RelMono DenFire := ⟨fun hx h => by
  cases h with
  | plain => exact .plain
  | nested h1 h2 => exact .nested (RelMono.mono hx h1) (RelMono.mono hx h2)
  | levels h => exact .levels (RelMono.mono hx h)⟩
instance : RelMono DenRule :=
  ⟨fun hx h => ⟨RelMono.mono hx h.ctor, h.nfields, RelMono.mono hx h.fire, RelMono.mono hx h.rhs⟩⟩

/-- con-leche: none — a term and a number. -/
@[expose] def DenEK (st : EStore) (k : EIdx × Nat) (k' : Expr × Nat) : Prop :=
  DenE st k.1 k'.1 ∧ k.2 = k'.2
/-- con-leche: none — a number, a name and a number. -/
@[expose] def DenKNK (st : EStore) (k : Nat × NIdx × Nat) (k' : Nat × ConLeche.Name × Nat) : Prop :=
  k.1 = k'.1 ∧ DenN st k.2.1 k'.2.1 ∧ k.2.2 = k'.2.2
/-- con-leche: none — a number and a name. -/
@[expose] def DenKN (st : EStore) (k : Nat × NIdx) (k' : Nat × ConLeche.Name) : Prop :=
  k.1 = k'.1 ∧ DenN st k.2 k'.2
/-- con-leche: none — a name, levels and a number. -/
@[expose] def DenNLsK (st : EStore) (k : NIdx × LsIdx × Nat) (k' : ConLeche.Name × List Level × Nat) :
    Prop := DenN st k.1 k'.1 ∧ DenLs st k.2.1 k'.2.1 ∧ k.2.2 = k'.2.2
/-- con-leche: none — a projection: a structure and a field. -/
@[expose] def DenProj (st : EStore) (k : NIdx × Nat) (k' : ConLeche.Name × Nat) : Prop :=
  DenN st k.1 k'.1 ∧ k.2 = k'.2

instance : RelMono DenEK := ⟨fun hx h => ⟨hx.expr _ _ h.1, h.2⟩⟩
instance : RelMono DenKNK := ⟨fun hx h => ⟨h.1, denoteN_ext h.2.1 hx, h.2.2⟩⟩
instance : RelMono DenKN := ⟨fun hx h => ⟨h.1, denoteN_ext h.2 hx⟩⟩
instance : RelMono DenNLsK := ⟨fun hx h => ⟨denoteN_ext h.1 hx, denoteLs_ext h.2.1 hx, h.2.2⟩⟩
instance : RelMono DenProj := ⟨fun hx h => ⟨denoteN_ext h.1 hx, h.2⟩⟩

end Mono

end Core

end ConRon.Bridge
