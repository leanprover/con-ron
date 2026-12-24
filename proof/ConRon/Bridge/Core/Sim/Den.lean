/-
# `ConRon.Bridge.Core.Sim.Den` — the relations between handles and terms

Every relation has the shape `dv st a b` (store, twin's datum, con-leche's), so
that one class (`RelMono`) transports all of them past a step that grows the
store, and so that a lookup or a list can be `cases`d on both sides at once.
-/
module

public import ConRon.Bridge.Core.Sim.State
public import ConRon.Bridge.Core.Sim.Attr
public import ConRon.Arena.Core
public import ConLeche.Cached.CoreC
public import ConRon.Bridge.Grind
import ConRon.Bridge.Specs
import ConRon.Bridge.Core.Walks.Cached

public section

namespace ConRon.Bridge.Core

set_option autoImplicit false

open ConLeche ConRon.Arena ConRon.Bridge

/-- con-leche: none — the relation survives the growth of the store. -/
class RelMono {α β : Type} (dv : EStore → α → β → Prop) : Prop where
  mono : ∀ {st st' : EStore} {a : α} {b : β}, Ext st st' → dv st a b → dv st' a b

/-- con-leche: none — the relation the answers of a branching step are related by. -/
class SimRel (α β : Type) (dv : outParam (EStore → α → β → Prop))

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

/-- con-leche: none — a stored constant's common data. -/
structure DenCV (st : EStore) (c : IConstantVal) (c' : ConstantVal) : Prop where
  name : DenN st c.name c'.name
  lps : ListRel DenN st c.levelParams c'.levelParams
  type : DenE st c.type c'.type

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

/-- con-leche: none — an inductive's capabilities. -/
structure DenCaps (st : EStore) (c : IIndCaps) (c' : IndCaps) : Prop where
  eta : c.eta = c'.eta
  all : ListRel DenN st c.all c'.all
  nparams : c.nparams = c'.nparams
  nIdx : c.nIdx = c'.nIdx
  ctors : ListRel DenN st c.ctors c'.ctors
  neverZero : c.neverZero = c'.neverZero
  flags : c.flags = c'.flags

/-- con-leche: none — a stored constant. -/
inductive DenCI (st : EStore) : IConstantInfo → ConstantInfo → Prop
  | axiomInfo {v v'} : DenCV st v v' → DenCI st (.axiomInfo v) (.axiomInfo v')
  | defnInfo {v v' e e'} {h : ReducibilityHint} : DenCV st v v' → DenE st e e' →
      DenCI st (.defnInfo v e h) (.defnInfo v' e' h)
  | thmInfo {v v'} : DenCV st v v' → DenCI st (.thmInfo v) (.thmInfo v')
  | indInfo {v v' c c'} : DenCV st v v' → DenCaps st c c' → DenCI st (.indInfo v c) (.indInfo v' c')
  | ctorInfo {v v'} {nP nF : Nat} {T T'} : DenCV st v v' → DenN st T T' →
      DenCI st (.ctorInfo v nP nF T) (.ctorInfo v' nP nF T')
  | recInfo {v v'} {mI rP : Nat} {k : Bool} {rs rs'} : DenCV st v v' → ListRel DenRule st rs rs' →
      DenCI st (.recInfo v mI rP k rs) (.recInfo v' mI rP k rs')

/-- con-leche: none — a projection table: the fields the core reads by name. -/
structure DenTbl (st : EStore) (t : IProjTable) (t' : ProjTable) : Prop where
  ctor : DenN st t.ctor t'.ctor
  numParams : t.numParams = t'.numParams
  numFields : t.numFields = t'.numFields
  all : Frontend.denoteProjTable st t = some t'
  shape : IProjTableOK t

/-- con-leche: ConLeche/Cached/CoreC.lean:204-207 MajorView — a classified major
premise; its record is the environment's. -/
inductive DenMaj (env : Env) (st : EStore) : Arena.MajorView → Cached.MajorView → Prop
  | ctor {e e' cj cj' usj usj' cvj cvj'} {nP nF : Nat} {T T'} : DenE st e e' → DenN st cj cj' →
      DenLs st usj usj' → DenCV st cvj cvj' → DenN st T T' →
      env.find? cj' = some (.ctorInfo cvj' nP nF T') →
      DenMaj env st (.ctor e cj usj cvj nP nF T) (.ctor e' cj' usj' cvj' nP nF T')
  | stuck {e e'} : DenE st e e' → DenMaj env st (.stuck e) (.stuck e')

/-- con-leche: none — a node read off the store, against the term. -/
inductive ViewRel (st : EStore) : ENodeView → Expr → Prop
  | bvar {i : Nat} : ViewRel st (.bvar i) (.bvar i)
  | fvar {k : Nat} {t t'} : DenE st t t' → ViewRel st (.fvar k t) (.fvar k t')
  | sort {u u'} : DenL st u u' → ViewRel st (.sort u) (.sort u')
  | const {n n' us us'} : DenN st n n' → DenLs st us us' → ViewRel st (.const n us) (.const n' us')
  | app {f f' a a'} : DenE st f f' → DenE st a a' → ViewRel st (.app f a) (.app f' a')
  | lam {t t' b b'} : DenE st t t' → DenE st b b' → ViewRel st (.lam t b) (.lam t' b')
  | forallE {t t' b b'} : DenE st t t' → DenE st b b' → ViewRel st (.forallE t b) (.forallE t' b')
  | letE {t t' v v' b b'} : DenE st t t' → DenE st v v' → DenE st b b' →
      ViewRel st (.letE t v b) (.letE t' v' b')
  | lit {l : Literal} : ViewRel st (.lit l) (.lit l)
  | proj {n n'} {i : Nat} {e e'} : DenN st n n' → DenE st e e' → ViewRel st (.proj n i e) (.proj n' i e')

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
instance : RelMono DenCV :=
  ⟨fun hx h => ⟨RelMono.mono hx h.name, RelMono.mono hx h.lps, RelMono.mono hx h.type⟩⟩
instance : RelMono DenFire := ⟨fun hx h => by
  cases h with
  | plain => exact .plain
  | nested h1 h2 => exact .nested (RelMono.mono hx h1) (RelMono.mono hx h2)
  | levels h => exact .levels (RelMono.mono hx h)⟩
instance : RelMono DenRule :=
  ⟨fun hx h => ⟨RelMono.mono hx h.ctor, h.nfields, RelMono.mono hx h.fire, RelMono.mono hx h.rhs⟩⟩
instance : RelMono DenCaps := ⟨fun hx h => ⟨h.eta, RelMono.mono hx h.all, h.nparams, h.nIdx,
  RelMono.mono hx h.ctors, h.neverZero, h.flags⟩⟩
instance : RelMono DenTbl :=
  ⟨fun hx h => ⟨RelMono.mono hx h.ctor, h.numParams, h.numFields, denoteProjTable_ext h.all hx, h.shape⟩⟩
instance : RelMono DenCI := ⟨fun hx h => by
  cases h with
  | axiomInfo h => exact .axiomInfo (RelMono.mono hx h)
  | defnInfo h h2 => exact .defnInfo (RelMono.mono hx h) (RelMono.mono hx h2)
  | thmInfo h => exact .thmInfo (RelMono.mono hx h)
  | indInfo h h2 => exact .indInfo (RelMono.mono hx h) (RelMono.mono hx h2)
  | ctorInfo h h2 => exact .ctorInfo (RelMono.mono hx h) (RelMono.mono hx h2)
  | recInfo h h2 => exact .recInfo (RelMono.mono hx h) (RelMono.mono hx h2)⟩

instance {env : Env} : RelMono (DenMaj env) where
  mono hx h := by
    cases h with
    | ctor h1 h2 h3 h4 h5 h6 =>
      exact .ctor (RelMono.mono hx h1) (RelMono.mono hx h2) (RelMono.mono hx h3)
        (RelMono.mono hx h4) (RelMono.mono hx h5) h6
    | stuck h => exact .stuck (RelMono.mono hx h)

end Mono

instance {α : Type} : SimRel α α EqV := ⟨⟩
instance : SimRel EIdx Expr DenE := ⟨⟩
instance : SimRel NIdx ConLeche.Name DenN := ⟨⟩
instance : SimRel LIdx Level DenL := ⟨⟩
instance : SimRel LsIdx (List Level) DenLs := ⟨⟩
instance {α β : Type} {dv} [SimRel α β dv] : SimRel (Option α) (Option β) (OptRel dv) := ⟨⟩
instance {α β : Type} {dv} [SimRel α β dv] : SimRel (List α) (List β) (ListRel dv) := ⟨⟩

/-! ## Lists -/

section Lists
variable {α β : Type} {dv : EStore → α → β → Prop} {st : EStore}

theorem ListRel.length {as : List α} {bs : List β} (h : ListRel dv st as bs) :
    as.length = bs.length := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]

theorem ArrRel.size {as : Array α} {bs : Array β} (h : ArrRel dv st as bs) : as.size = bs.size := by
  simpa using ListRel.length h

@[simrel] theorem ListRel.append {as as' : List α} {bs bs' : List β} (h : ListRel dv st as bs)
    (h' : ListRel dv st as' bs') : ListRel dv st (as ++ as') (bs ++ bs') := by
  induction h with
  | nil => exact h'
  | cons h1 _ ih => exact .cons h1 ih

@[simrel] theorem ListRel.reverse {as : List α} {bs : List β} (h : ListRel dv st as bs) :
    ListRel dv st as.reverse bs.reverse := by
  induction h with
  | nil => exact .nil
  | cons h1 _ ih => rw [List.reverse_cons, List.reverse_cons]; exact ih.append (.cons h1 .nil)

@[simrel] theorem ListRel.take {as : List α} {bs : List β} (h : ListRel dv st as bs) (n : Nat) :
    ListRel dv st (as.take n) (bs.take n) := by
  induction h generalizing n with
  | nil => simpa using .nil
  | cons h1 _ ih => cases n with
    | zero => exact .nil
    | succ n => exact .cons h1 (ih n)

@[simrel] theorem ListRel.drop {as : List α} {bs : List β} (h : ListRel dv st as bs) (n : Nat) :
    ListRel dv st (as.drop n) (bs.drop n) := by
  induction h generalizing n with
  | nil => simpa using .nil
  | cons h1 h2 ih => cases n with
    | zero => exact .cons h1 h2
    | succ n => exact ih n

theorem ListRel.get {as : List α} {bs : List β} (h : ListRel dv st as bs) {i : Nat}
    (hi : i < as.length) (a : α) (b : β) : dv st (as.getD i a) (bs.getD i b) := by
  induction h generalizing i with
  | nil => simp at hi
  | cons h1 _ ih => cases i with
    | zero => simpa using h1
    | succ i => simpa using ih (by simpa using hi)

@[simrel] theorem ListRel.getD {as : List α} {bs : List β} (h : ListRel dv st as bs) {a : α} {b : β}
    (hab : dv st a b) (i : Nat) : dv st (as.getD i a) (bs.getD i b) := by
  induction h generalizing i with
  | nil => simpa using hab
  | cons h1 _ ih => cases i with
    | zero => simpa using h1
    | succ i => simpa using ih i

attribute [simrel] DenMaj.stuck DenMaj.ctor ListRel.nil ListRel.cons OptRel.none OptRel.some

end Lists

/-! ## The denotation functions, as these relations -/

theorem denEs_iff {st : EStore} : ∀ {hs : List EIdx} {es : List Expr},
    ListRel DenE st hs es ↔ Frontend.denoteEList st hs = some es
  | [], es => by
    refine ⟨fun h => by cases h; rfl, fun h => ?_⟩
    simp only [Frontend.denoteEList, Option.some.injEq] at h
    subst h; exact .nil
  | h :: hs, es => by
    refine ⟨fun hr => ?_, fun hr => ?_⟩
    · cases hr with
      | cons h1 h2 => simp only [Frontend.denoteEList, show denoteE st h = _ from h1, denEs_iff.mp h2]
    · obtain ⟨x, xs, h1, h2, rfl⟩ := denoteEList_cons_inv hr
      exact .cons h1 (denEs_iff.mpr h2)

theorem denNs_iff {st : EStore} : ∀ {hs : List NIdx} {es : List ConLeche.Name},
    ListRel DenN st hs es ↔ Frontend.denoteNList st.ns hs = some es
  | [], es => by
    refine ⟨fun h => by cases h; rfl, fun h => ?_⟩
    simp only [Frontend.denoteNList, Option.some.injEq] at h
    subst h; exact .nil
  | h :: hs, es => by
    refine ⟨fun hr => ?_, fun hr => ?_⟩
    · cases hr with
      | cons h1 h2 =>
        simp only [Frontend.denoteNList, show denoteN st.ns h = _ from h1, denNs_iff.mp h2]
    · obtain ⟨x, xs, h1, h2, rfl⟩ := denoteNList_cons_inv hr
      exact .cons h1 (denNs_iff.mpr h2)

theorem denLL_iff {st : EStore} : ∀ {hs : List LIdx} {es : List Level},
    ListRel DenL st hs es ↔ denoteLList st.ls hs = some es
  | [], es => by
    refine ⟨fun h => by cases h; rfl, fun h => ?_⟩
    simp only [denoteLList, Option.some.injEq] at h
    subst h; exact .nil
  | h :: hs, es => by
    refine ⟨fun hr => ?_, fun hr => ?_⟩
    · cases hr with
      | cons h1 h2 => simp only [denoteLList, show denoteL st.ls h = _ from h1, denLL_iff.mp h2, opt2]
    · obtain ⟨x, xs, h1, h2, rfl⟩ := denoteLList_cons_inv hr
      exact .cons h1 (denLL_iff.mpr h2)

theorem denCV_iff {st : EStore} {c : IConstantVal} {c' : ConstantVal} :
    DenCV st c c' ↔ Frontend.denoteCV st c = some c' := by
  constructor
  · rintro ⟨h1, h2, h3⟩
    simp only [Frontend.denoteCV, show denoteN _ _ = _ from h1, denNs_iff.mp h2,
      show denoteE _ _ = _ from h3]
  · intro h
    obtain ⟨h1, h2, h3⟩ := Core.denoteCV_inv h
    exact ⟨h1, denNs_iff.mpr h2, h3⟩

theorem DenRule.of_denote {st : EStore} {r : IRecRule} {r' : RecRule}
    (h : Frontend.denoteRule st r = some r') : DenRule st r r' := by
  simp only [Frontend.denoteRule] at h
  split at h
  · rename_i c f e h1 h2 h3
    cases h
    refine ⟨h1, rfl, ?_, h3⟩
    generalize r.fire = g at h2
    cases g with
    | plain => cases h2; exact .plain
    | nested ls ps =>
      simp only [Frontend.denoteFire] at h2
      split at h2
      · rename_i h4 h5; cases h2; exact .nested (denLL_iff.mpr h4) (denEs_iff.mpr h5)
      · cases h2
    | levels ls =>
      simp only [Frontend.denoteFire, Option.map_eq_some_iff] at h2
      obtain ⟨_, h4, rfl⟩ := h2
      exact .levels (denLL_iff.mpr h4)
  · cases h

theorem DenRules.of_denote {st : EStore} : ∀ {rs : List IRecRule} {rs' : List RecRule},
    Frontend.denoteRules st rs = some rs' → ListRel DenRule st rs rs'
  | [], _, h => by
    simp only [Frontend.denoteRules, Option.some.injEq] at h; subst h; exact .nil
  | r :: rs, _, h => by
    simp only [Frontend.denoteRules] at h
    split at h
    · rename_i h1 h2; cases h; exact .cons (.of_denote h1) (DenRules.of_denote h2)
    · cases h

theorem DenCaps.of_denote {st : EStore} {c : IIndCaps} {c' : IndCaps}
    (h : Frontend.denoteCaps st c = some c') : DenCaps st c c' := by
  simp only [Frontend.denoteCaps] at h
  split at h
  · rename_i h1 h2; cases h
    exact ⟨rfl, denNs_iff.mpr h1, rfl, rfl, denNs_iff.mpr h2, rfl, rfl⟩
  · cases h

theorem DenCI.of_denote {st : EStore} {c : IConstantInfo} {c' : ConstantInfo}
    (h : Frontend.denoteCI st c = some c') : DenCI st c c' := by
  cases c <;> simp only [Frontend.denoteCI] at h
  case axiomInfo => obtain ⟨_, h1, rfl⟩ := Option.map_eq_some_iff.mp h; exact .axiomInfo (denCV_iff.mpr h1)
  case thmInfo => obtain ⟨_, h1, rfl⟩ := Option.map_eq_some_iff.mp h; exact .thmInfo (denCV_iff.mpr h1)
  all_goals
    split at h
    · rename_i h1 h2
      cases h
      first
        | exact .defnInfo (denCV_iff.mpr h1) h2
        | exact .indInfo (denCV_iff.mpr h1) (.of_denote h2)
        | exact .ctorInfo (denCV_iff.mpr h1) h2
        | exact .recInfo (denCV_iff.mpr h1) (DenRules.of_denote h2)
    · cases h

theorem DenTbl.of_denote {st : EStore} {t : IProjTable} {t' : ProjTable}
    (hok : IProjTableOK t) (h : Frontend.denoteProjTable st t = some t') : DenTbl st t t' := by
  have h0 := h
  simp only [Frontend.denoteProjTable] at h
  split at h
  · rename_i h1 h2 h3
    split at h
    · cases h; exact ⟨h3, rfl, rfl, h0, hok⟩
    · cases h
  · cases h

@[simrel] theorem DenCI.toCV {st : EStore} {c : IConstantInfo} {c' : ConstantInfo}
    (h : DenCI st c c') : DenCV st c.toConstantVal c'.toConstantVal := by
  cases h <;> assumption

/-- con-leche: none — the stored body of a field in range. -/
@[simrel] theorem DenTbl.body {st : EStore} {t : IProjTable} {t' : ProjTable} (h : DenTbl st t t')
    {i : Nat} (hi : i < t'.numFields) : DenE st (t.entry i).body (t'.entry i).body := by
  have h1 := denoteProjTable_entry h.all (i := i) (by rw [h.shape.bodies, h.numFields]; exact hi)
  exact (denoteProjEntry_inv h1).2.2.2.1

/-! ## The index -/

variable {env : Env} {fe : IFEnv} {s : AState} {cs : Cached.CState}

/-- con-leche: none — the two lookups at a stored name. -/
@[simrel] theorem find?_rel (hs : CRel env fe s cs) {n : NIdx} {nm : ConLeche.Name}
    (h : DenN s.store n nm) : OptRel DenCI s.store (fe.find? n) (env.find? nm) := by
  cases hf : fe.find? n with
  | none => rw [IFEnvOK.miss hs.state hs.ienv h hf]; exact .none
  | some ci =>
    obtain ⟨nm', c, h1, h2, h3⟩ := hs.ienv.hit _ _ hf
    obtain rfl := Option.some.inj (h1.symm.trans h)
    rw [h3]; exact .some (.of_denote h2)

/-- con-leche: none — the two lookups of a projection table. -/
@[simrel] theorem findTable?_rel (hs : CRel env fe s cs) {n : NIdx} {nm : ConLeche.Name}
    (h : DenN s.store n nm) : OptRel DenTbl s.store (fe.findTable? n) (env.findTable? nm) := by
  cases hf : fe.findTable? n with
  | none =>
    cases he : env.findTable? nm with
    | none => exact .none
    | some t =>
      obtain ⟨n', t', h1, h2, _⟩ := hs.ienv.tblCover _ _ he
      obtain ⟨rk, hrk⟩ := hs.state.wf
      obtain rfl := denoteN_inj hrk.nsWF h h1
      rw [hf] at h2; cases h2
  | some t =>
    obtain ⟨nm', t', h1, h2, h3, h4⟩ := hs.ienv.tblHit _ _ hf
    obtain rfl := Option.some.inj (h1.symm.trans h)
    rw [h3]; exact .some (.of_denote h4 h2)

/-- con-leche: none — name handles are equal exactly where the names are. -/
theorem DenN.eq_iff (hs : CRel env fe s cs) {a b : NIdx} {x y : ConLeche.Name}
    (ha : DenN s.store a x) (hb : DenN s.store b y) : a = b ↔ x = y := by
  constructor
  · rintro rfl; exact Option.some.inj (ha.symm.trans hb)
  · rintro rfl; obtain ⟨rk, hrk⟩ := hs.state.wf; exact denoteN_inj hrk.nsWF ha hb

theorem DenN.beq_eq (hs : CRel env fe s cs) {a b : NIdx} {x y : ConLeche.Name}
    (ha : DenN s.store a x) (hb : DenN s.store b y) : (a == b) = (x == y) := by
  rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]; exact DenN.eq_iff hs ha hb

theorem _root_.ConRon.Bridge.DenE.eq_iff (hs : CRel env fe s cs) {a b : EIdx} {x y : Expr}
    (ha : DenE s.store a x) (hb : DenE s.store b y) : a = b ↔ x = y :=
  ⟨by rintro rfl; exact DenE.fun _ _ _ ha hb, by rintro rfl; exact DenE.inj hs.state.wf _ _ _ ha hb⟩

/-- con-leche: none — name lists too. -/
theorem DenNs.eq_iff (hs : CRel env fe s cs) {as bs : List NIdx} {xs ys : List ConLeche.Name}
    (ha : ListRel DenN s.store as xs) (hb : ListRel DenN s.store bs ys) : as = bs ↔ xs = ys := by
  induction ha generalizing bs ys with
  | nil => cases hb <;> simp
  | cons h1 _ ih => cases hb with
    | nil => simp
    | cons h2 h3 => simp only [List.cons.injEq, DenN.eq_iff hs h1 h2, ih h3]

/-- con-leche: none — the tag of a handle, from the term it denotes. -/
theorem _root_.ConRon.Bridge.DenE.tag (hs : CRel env fe s cs) {h : EIdx} {e : Expr} (hd : DenE s.store h e) :
    h.tag = exprTag e := tag_of_denote hs.state.wf hd

/-- con-leche: none — the node of a handle that denotes `e`. -/
theorem ViewRel.of_view (hs : CRel env fe s cs) {h : EIdx} {e : Expr} {v : ENodeView}
    (hd : DenE s.store h e) (hv : s.store.view h = some v) : ViewRel s.store v e := by
  have hwf := hs.state.wf
  cases v with
  | bvar i => rw [denote_bvar_inv hwf hv hd]; exact .bvar
  | fvar k t => obtain ⟨_, rfl, h⟩ := denote_fvar_inv hwf hv hd; exact .fvar h
  | sort u => obtain ⟨_, rfl, h⟩ := denote_sort_inv hwf hv hd; exact .sort h
  | const n us => obtain ⟨_, _, rfl, h1, h2⟩ := denote_const_inv hwf hv hd; exact .const h1 h2
  | app f a => obtain ⟨_, _, rfl, h1, h2⟩ := denote_app_inv hwf hv hd; exact .app h1 h2
  | lam t b => obtain ⟨_, _, rfl, h1, h2⟩ := denote_lam_inv hwf hv hd; exact .lam h1 h2
  | forallE t b => obtain ⟨_, _, rfl, h1, h2⟩ := denote_forallE_inv hwf hv hd; exact .forallE h1 h2
  | letE t w b =>
    obtain ⟨_, _, _, rfl, h1, h2, h3⟩ := denote_letE_inv hwf hv hd; exact .letE h1 h2 h3
  | lit l => rw [denote_lit_inv hwf hv hd]; exact .lit
  | proj n i e => obtain ⟨_, _, rfl, h1, h2⟩ := denote_proj_inv hwf hv hd; exact .proj h1 h2

end ConRon.Bridge.Core
