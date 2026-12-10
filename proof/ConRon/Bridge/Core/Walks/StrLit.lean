/-
# `ConRon.Bridge.Core.Walks.StrLit` — the literal names' shape guards

A declaration at a literal's name must have the shape the literal's meaning reads
(`litShapeOk`, the Checker tier), and the old string-literal rule reads `Char`,
`Char.ofNat` and `String.ofList` (`ofListOn`).  This module is the spec of the
state-only shape walks, each an EQUATION with the con-leche function of the same name
(`ConLeche/Kernel/CoreDefs.lean:329-600`): `stringTyOk`, `charTyOk`, `byteArrayTyOk`,
`uint8TyOk` (one test, `Type`), the `List` trio and `arrayTyOk` (`listTyOk`'s test),
`arrayMkTyOk`, and the level-free ones the twin decides by one interned comparison
(`lpFreeTyIs`, `defnLpFreeTyIs`): `isValidUTF8TyOk`, `stringOfByteArrayTyOk`,
`byteArrayMkTyOk`, `uint8OfNatTyOk`, `charOfNatOk`, `stringOfListOk`.  The twin interns
the expected shape's pieces and compares handles, con-leche matches the stored type, and
DESIGN §8.3's *index equality is structural equality* (`beq_of_denoteE`,
`beq_of_denoteLs`, `beq_handle_eq`) makes the two the same test.
-/
module

public import ConRon.Bridge.Core.Walks.Nat
import ConRon.Bridge.Core.Walks.Spine
import ConRon.Bridge.Core.Walks.Cached
import ConRon.Bridge.Core.Memo
import ConRon.Bridge.Specs
import ConRon.Bridge.SpecsL
import ConRon.Bridge.GrindAttr

public section

namespace ConRon.Bridge.Core

set_option autoImplicit false
set_option experimental.vcgen true
set_option maxHeartbeats 1000000

open ConLeche ConRon.Arena ConRon.Bridge Std.WP
open scoped Lean.Order

variable {eager : Bool} {env : Env} {fe : IFEnv}

/-! ## 1. A stored constant's common data -/

/-! ## The string walks' vocabulary

The interning of a level at the tier's invariant (its readbacks and `ViewOK`
preconditions are `Bridge/Grind.lean` §7's), the record fields the shape
guards read, and `OptCI` as `grind` reads it. -/

/-! `Bridge/Grind.lean` §6's handle inverses and the tags' values, registered
locally (they fire on every denotation; these walks compare handles against
pins and interned lists, and tags as literals). -/
local grind_pattern [bridge_grind] nameIdx => denoteN st.ns n
local grind_pattern [bridge_grind] NameIdx.some => NameIdx st n (some nm)
local grind_pattern [bridge_grind] lsIdxAt => denoteLs st.lss n
local grind_pattern [bridge_grind] LsIdxAt.some => LsIdxAt st n (some ls)
local grind_pattern [bridge_grind] eIdxAt => denoteE st n
local grind_pattern [bridge_grind] EIdxAt.some => EIdxAt st n (some e)
attribute [local bridge_grind =] ETag.bvar ETag.fvar ETag.sort ETag.const ETag.app ETag.lam
  ETag.forallE ETag.letE ETag.lit ETag.proj exprTag

/-- con-leche: none — `internLNode` at the tier's invariant. -/
theorem internLNode_okS (s₀ : AState) (w : LNodeView)
    (hok : CheckOK eager env fe s₀) (hv : s₀.store.ls.ViewOK w) :
    ⦃fun s => s = s₀⦄ internLNode w
    ⦃fun h s' => CheckOK eager env fe s' ∧ Ext s₀.store s'.store ∧
        s'.pins = s₀.pins ∧ s'.store.ls.view h = some w ∧
        denoteL s'.store.ls h = denoteLView s'.store.ls w; ⊤⦄ :=
  triple_mono (internLNode_spec s₀ w hok.state.wf hv)
    (fun _ _ ⟨hwf', hx', _, _, _, _, hc', hp', hv', hd⟩ =>
      ⟨hok.mono ⟨hwf'⟩ hx' hc' hp', hx', hp', hv', hd⟩)

/-- con-leche: none — `toConstantVal`'s two fields the shape guards read, at
an optional stored constant's denotation. -/
def CVFields (st₀ st : EStore) (cv : IConstantVal) : Option ConstantInfo → Prop
  | some c => Frontend.denoteNList st₀.ns cv.levelParams = some c.toConstantVal.levelParams ∧
      denoteE st cv.type = some c.toConstantVal.type
  | none => True

/-- con-leche: none — `CVFields` at a denoting constant. -/
theorem CVFields.some {st₀ st : EStore} {cv : IConstantVal} {c : ConstantInfo}
    (H : CVFields st₀ st cv (some c)) :
    Frontend.denoteNList st₀.ns cv.levelParams = some c.toConstantVal.levelParams ∧
      denoteE st cv.type = some c.toConstantVal.type := H
grind_pattern [bridge_grind] CVFields.some => CVFields st₀ st cv (some c)

/-- con-leche: none — `OptCI` at a miss. -/
@[bridge_grind =] theorem OptCI.none_eq (st : EStore) (oc' : Option ConstantInfo) :
    OptCI st none oc' = (oc' = none) := rfl

/-- con-leche: none — `OptCI` at a hit, as an equation over the denotation
term: the environment's answer IS the stored record's denotation, present. -/
@[bridge_grind =] theorem OptCI.some_eq (st : EStore) (ci : IConstantInfo)
    (oc' : Option ConstantInfo) :
    OptCI st (some ci) oc' =
      (oc' = Frontend.denoteCI st ci ∧ oc' = some (oc'.getD default)) := by
  apply propext
  constructor
  · rintro ⟨c, hc, rfl⟩; exact ⟨hc.symm, rfl⟩
  · rintro ⟨h1, h2⟩
    exact ⟨_, (h1.symm.trans h2), h2⟩

grind_pattern [bridge_grind] optCI_find => OptCI s.store (fe.find? n) (env.find? nm),
  CheckOK eager env fe s

/-- con-leche: ConLeche/Kernel/Env.lean:502-504 ConstantInfo.toConstantVal —
**Theorem 1 for `toConstantVal`**, at the two fields the shape guards read
(the level parameters and the type), keyed by the stored constant's
denotation. -/
theorem cvFieldsAt (st : EStore) (ci : IConstantInfo) :
    CVFields st st ci.toConstantVal (Frontend.denoteCI st ci) := by
  cases hc : Frontend.denoteCI st ci with
  | none => trivial
  | some c =>
    obtain ⟨_, hlp, hty⟩ := denoteCV_inv (denoteCI_toConstantVal hc)
    exact ⟨hlp, hty⟩
grind_pattern [bridge_grind] cvFieldsAt => Frontend.denoteCI st ci, ci.toConstantVal

/-! ## 3. The two `Type`-valued shapes: `String` and `Char` -/

/-- con-leche: ConLeche/Kernel/CoreDefs.lean:301-307 stringTyOk — **THEOREM 1
for `stringTyOk`**. -/
theorem stringTyOk_spec (s₀ : AState) (oc : Option IConstantInfo)
    (oc' : Option ConstantInfo) (hok : CheckOK eager env fe s₀)
    (hrel : OptCI s₀.store oc oc') :
    ⦃fun s => s = s₀⦄ ConRon.Arena.stringTyOk oc
    ⦃fun b s' => CheckOK eager env fe s' ∧ Ext s₀.store s'.store ∧
        s'.pins = s₀.pins ∧ b = ConLeche.stringTyOk oc'; ⊤⦄ := by
  sym only [bridge_grind, ConLeche.stringTyOk] =>
    vcgen [ConRon.Arena.stringTyOk, ConRon.Arena.sortOne] <;> finish

/-- con-leche: ConLeche/Kernel/CoreDefs.lean:309-315 charTyOk — **THEOREM 1
for `charTyOk`**. -/
theorem charTyOk_spec (s₀ : AState) (oc : Option IConstantInfo)
    (oc' : Option ConstantInfo) (hok : CheckOK eager env fe s₀)
    (hrel : OptCI s₀.store oc oc') :
    ⦃fun s => s = s₀⦄ ConRon.Arena.charTyOk oc
    ⦃fun b s' => CheckOK eager env fe s' ∧ Ext s₀.store s'.store ∧
        s'.pins = s₀.pins ∧ b = ConLeche.charTyOk oc'; ⊤⦄ := by
  sym only [bridge_grind, ConLeche.charTyOk] =>
    vcgen [ConRon.Arena.charTyOk, ConRon.Arena.stringTyOk, ConRon.Arena.sortOne] <;> finish

/-! ## 4. The `List` shapes -/

/-- con-leche: none — a one-element name-handle list denotes a one-element
name list, and a list of any other length denotes one of that length. -/
theorem denoteNList_single {st : NStore} {p : NIdx} {xs : List ConLeche.Name}
    (h : Frontend.denoteNList st [p] = some xs) :
    ∃ P, xs = [P] ∧ denoteN st p = some P := by
  simp only [Frontend.denoteNList] at h
  cases hp : denoteN st p with
  | none => simp [hp] at h
  | some P => simp [hp] at h; exact ⟨P, h.symm, rfl⟩

/-- con-leche: none — the same, contrapositively. -/
theorem denoteNList_not_single {st : NStore} {hs : List NIdx}
    {xs : List ConLeche.Name} (h : Frontend.denoteNList st hs = some xs)
    (hn : ∀ p, hs ≠ [p]) : ∀ P, xs ≠ [P] := by
  intro P hP; subst hP
  have hl := denoteNList_len h
  match hs, hl with
  | [p], _ => exact hn p rfl

/-! ### The pure side's shapes

Each guard below matches a NESTED pattern on the stored type, where the twin
views one node at a time and compares each child against an interned
comparand.  These lemmas restate con-leche's guards in the twin's order —
one child at a time, a Boolean test per child — so that each twin exit meets
its pure counterpart in one `simp`. -/

/-- con-leche: none — `Type p`, the sort the `List` shapes are built on. -/
abbrev typeAt (P : ConLeche.Name) : Expr := .sort (.succ (.param P))

/-- con-leche: ConLeche/Kernel/CoreDefs.lean:317-328 listTyOk — at a
one-parameter constant whose type is a `∀`, the two sides against `Type p`. -/
theorem listTyOk_forallE {c : ConstantInfo} {P : ConLeche.Name}
    {D B : Expr} (hl : c.toConstantVal.levelParams = [P])
    (ht : c.toConstantVal.type = .forallE D B) :
    ConLeche.listTyOk (some c) = (D == typeAt P && B == typeAt P) := by
  simp only [ConLeche.listTyOk, hl, ht]
  cases D <;> cases B <;> (rw [Bool.eq_iff_iff]; simp [typeAt])

/-- con-leche: ConLeche/Kernel/CoreDefs.lean:317-328 listTyOk — the type is
not a `∀`. -/
theorem listTyOk_not_forallE {c : ConstantInfo} {P : ConLeche.Name}
    (hl : c.toConstantVal.levelParams = [P])
    (ht : ∀ D B, c.toConstantVal.type ≠ .forallE D B) :
    ConLeche.listTyOk (some c) = false := by
  simp only [ConLeche.listTyOk, hl]
  split
  · rename_i u1 u2 heq; exact absurd heq (ht _ _)
  · rfl

/-- con-leche: ConLeche/Kernel/CoreDefs.lean:317-343 — the three `List`
guards at a constant that does not have exactly one level parameter. -/
theorem listTyOks_not_single {c : ConstantInfo}
    (hl : ∀ P, c.toConstantVal.levelParams ≠ [P]) :
    ConLeche.listTyOk (some c) = false ∧ ConLeche.listNilTyOk (some c) = false ∧
      ConLeche.listConsTyOk (some c) = false := by
  refine ⟨?_, ?_, ?_⟩
  all_goals
    simp only [ConLeche.listTyOk, ConLeche.listNilTyOk, ConLeche.listConsTyOk]
    try split
    all_goals first
      | rfl
      | (rename_i p heq; exact absurd heq (hl p))

/-- con-leche: none — `listNilTyOk`'s codomain test, `List.{p} (bvar 0)`. -/
def listNilCod (P : ConLeche.Name) : Expr → Bool
  | .app (.const l1 us1) (.bvar 0) => l1 == ConLeche.listName && us1 == [.param P]
  | _ => false

/-- con-leche: ConLeche/Kernel/CoreDefs.lean:330-341 listNilTyOk — in the
twin's order: the domain against `Type p`, then the codomain. -/
theorem listNilTyOk_forallE {c : ConstantInfo} {P : ConLeche.Name}
    {D B : Expr} (hl : c.toConstantVal.levelParams = [P])
    (ht : c.toConstantVal.type = .forallE D B) :
    ConLeche.listNilTyOk (some c) = (D == typeAt P && listNilCod P B) := by
  simp only [ConLeche.listNilTyOk, hl, ht]
  cases D <;> (try (rw [Bool.eq_iff_iff]; simp [typeAt]; done))
  cases B <;> (try (rw [Bool.eq_iff_iff]; simp [typeAt, listNilCod]; done))
  rename_i F A
  cases F <;> cases A <;> (try (rw [Bool.eq_iff_iff]; simp [typeAt, listNilCod]; done))
  rename_i k
  cases k <;> (rw [Bool.eq_iff_iff]; simp [typeAt, listNilCod, and_assoc])

/-- con-leche: ConLeche/Kernel/CoreDefs.lean:330-360 — the `List.nil` and
`List.cons` guards at a one-parameter constant whose type is not a `∀`. -/
theorem listNilConsTyOk_not_forallE {c : ConstantInfo} {P : ConLeche.Name}
    (hl : c.toConstantVal.levelParams = [P])
    (ht : ∀ D B, c.toConstantVal.type ≠ .forallE D B) :
    ConLeche.listNilTyOk (some c) = false ∧
      ConLeche.listConsTyOk (some c) = false := by
  refine ⟨?_, ?_⟩
  · simp only [ConLeche.listNilTyOk, hl]
    split
    · rename_i heq; exact absurd heq (ht _ _)
    · rfl
  · simp only [ConLeche.listConsTyOk, hl]
    split
    · rename_i heq; exact absurd heq (ht _ _)
    · rfl

/-! ### Interning the comparands -/

/-- con-leche: none — `internLNode (.param p)`'s precondition. -/
theorem lviewOK_param {st : EStore} {p : NIdx} {P : ConLeche.Name}
    (h : denoteN st.ns p = some P) : st.ls.ViewOK (.param p) :=
  ⟨fun c hc => by simp [LNodeView.lchildren] at hc,
   fun c hc => by
     simp [LNodeView.nchildren] at hc; subst hc
     exact nview_isSome_of_denote h⟩

/-- con-leche: none — `internLNode (.succ u)`'s precondition. -/
theorem lviewOK_succ {st : EStore} {u : LIdx} {w : LNodeView}
    (h : st.ls.view u = some w) : st.ls.ViewOK (.succ u) :=
  ⟨fun c hc => by
     simp [LNodeView.lchildren] at hc; subst hc; rw [h]; rfl,
   fun c hc => by simp [LNodeView.nchildren] at hc⟩

/-- con-leche: none — the interned `Type p` of the `List` shapes: a
`param`, a `succ` and a `sort` node over a name handle denoting `P`. -/
theorem denote_typeAt {s₂ s₁ s₀ : AState} {p : NIdx} {r₂ r₁ : LIdx}
    {r₀ : EIdx} {P : ConLeche.Name} (hp : denoteN s₂.store.ns p = some P)
    (h₂ : denoteL s₂.store.ls r₂ = denoteLView s₂.store.ls (.param p))
    (h₁ : denoteL s₁.store.ls r₁ = denoteLView s₁.store.ls (.succ r₂))
    (h₀ : denoteE s₀.store r₀ = denoteEView s₀.store (.sort r₁))
    (x₂₁ : Ext s₂.store s₁.store) (x₁₀ : Ext s₁.store s₀.store) :
    denoteE s₀.store r₀ = some (typeAt P) := by
  have hpl : denoteL s₂.store.ls r₂ = some (.param P) := by
    rw [h₂]; simp only [denoteLView]
    rw [show denoteN s₂.store.ls.ns p = some P from hp]; rfl
  have hsp : denoteL s₁.store.ls r₁ = some (.succ (.param P)) := by
    rw [h₁]; simp [denoteLView, denoteL_ext hpl x₂₁]
  rw [h₀]; simp [denoteEView, denoteL_ext hsp x₁₀, typeAt]

/-! ### The interned comparands' denotations, one node at a time -/

/-- con-leche: none — an interned `bvar k`. -/
theorem denote_view_bvar {st : EStore} {h : EIdx} {k : Nat}
    (hd : denoteE st h = denoteEView st (.bvar k)) :
    denoteE st h = some (.bvar k) := by rw [hd]; rfl

/-- con-leche: none — an interned constant. -/
theorem denote_view_const {st : EStore} {h : EIdx} {n : NIdx} {us : LsIdx}
    {N : ConLeche.Name} {US : List Level}
    (hd : denoteE st h = denoteEView st (.const n us))
    (hn : denoteN st.ns n = some N) (hus : denoteLs st.lss us = some US) :
    denoteE st h = some (.const N US) := by
  rw [hd]; simp [denoteEView, opt2, hn, hus]

/-- con-leche: none — an interned application. -/
theorem denote_view_app {st : EStore} {h f a : EIdx} {F A : Expr}
    (hd : denoteE st h = denoteEView st (.app f a))
    (hf : denoteE st f = some F) (ha : denoteE st a = some A) :
    denoteE st h = some (.app F A) := by
  rw [hd]; simp [denoteEView, opt2, hf, ha]

/-- con-leche: none — an interned `param`. -/
theorem denoteL_view_param {st : EStore} {h : LIdx} {p : NIdx}
    {P : ConLeche.Name}
    (hd : denoteL st.ls h = denoteLView st.ls (.param p))
    (hp : denoteN st.ns p = some P) : denoteL st.ls h = some (.param P) := by
  rw [hd]; simp only [denoteLView]
  rw [show denoteN st.ls.ns p = some P from hp]; rfl

/-- con-leche: none — an interned one-element level list. -/
theorem denoteLs_view_single {st : EStore} {h : LsIdx} {u : LIdx}
    {U : Level} (hd : denoteLs st.lss h = denoteLsView st.lss [u])
    (hu : denoteL st.ls u = some U) : denoteLs st.lss h = some [U] := by
  rw [hd]
  simp [denoteLsView, denoteLList, opt2,
    show denoteL st.lss.ls u = some U from hu]

/-! ### Staged interning (the shapes are proved stage by stage) -/

/-- con-leche: none — **a `pure` exit** at a pinned state. -/
theorem triple_pureS {α : Type} {s₀ : AState} {v : α}
    {Q : α → AState → Prop} (h : Q v s₀) :
    ⦃fun s => s = s₀⦄ (pure v : AM α) ⦃fun r s => Q r s; ⊤⦄ := by
  vcgen
  subst_vars; exact h

/-- con-leche: none — `internLsNode` at the tier's invariant. -/
theorem internLsNode_okS (s₀ : AState) (w : LsNodeView)
    (hok : CheckOK eager env fe s₀) (hv : s₀.store.lss.ViewOK w) :
    ⦃fun s => s = s₀⦄ internLsNode w
    ⦃fun h s' => CheckOK eager env fe s' ∧ Ext s₀.store s'.store ∧
        s'.pins = s₀.pins ∧ s'.store.lss.view h = some w ∧
        denoteLs s'.store.lss h = denoteLsView s'.store.lss w; ⊤⦄ :=
  triple_mono (internLsNode_spec s₀ w hok.state.wf hv)
    (fun _ _ ⟨hwf', hx', _, _, _, _, hc', hp', hv', hd⟩ =>
      ⟨hok.mono ⟨hwf'⟩ hx' hc' hp', hx', hp', hv', hd⟩)

/-- con-leche: none — `internE` at the tier's invariant. -/
theorem internE_okS (s₀ : AState) (w : ENodeView)
    (hok : CheckOK eager env fe s₀) (hv : s₀.store.ViewOK w) :
    ⦃fun s => s = s₀⦄ internE w
    ⦃fun h s' => CheckOK eager env fe s' ∧ Ext s₀.store s'.store ∧
        s'.pins = s₀.pins ∧ s'.store.view h = some w ∧
        denoteE s'.store h = denoteEView s'.store w; ⊤⦄ :=
  triple_mono (internE_spec s₀ w hok.state.wf hv)
    (fun _ _ ⟨hwf', hx', _, _, _, hc', hp', hv', hd⟩ =>
      ⟨hok.mono ⟨hwf'⟩ hx' hc' hp', hx', hp', hv', hd⟩)

/-- con-leche: none — a pinned name, off the table. -/
theorem pinAt_okS (s₀ : AState) (i : Nat) (hok : CheckOK eager env fe s₀) :
    ⦃fun s => s = s₀⦄ pinAt i
    ⦃fun n s' => s' = s₀ ∧ ∀ x, pinNames[i]? = some x →
        denoteN s₀.store.ns n = some x; ⊤⦄ :=
  pinAt_spec s₀ i hok.pins

/-- con-leche: ConLeche/Kernel/CoreDefs.lean:317-328 listTyOk — **THEOREM 1
for `listTyOk`**. -/
theorem listTyOk_spec (s₀ : AState) (oc : Option IConstantInfo)
    (oc' : Option ConstantInfo) (hok : CheckOK eager env fe s₀)
    (hrel : OptCI s₀.store oc oc') :
    ⦃fun s => s = s₀⦄ ConRon.Arena.listTyOk oc
    ⦃fun b s' => CheckOK eager env fe s' ∧ Ext s₀.store s'.store ∧
        s'.pins = s₀.pins ∧ b = ConLeche.listTyOk oc'; ⊤⦄ := by
  cases oc with
  | none =>
    sym only [bridge_grind, ConLeche.listTyOk] =>
      vcgen [ConRon.Arena.listTyOk] <;> finish
  | some ci =>
    obtain ⟨c, hci, rfl⟩ := hrel
    simp only [ConRon.Arena.listTyOk]
    have hlp := denoteCV_lps (denoteCI_toConstantVal hci)
    have hty := denoteCV_type (denoteCI_toConstantVal hci)
    generalize ci.toConstantVal = cv at hlp hty ⊢
    split
    -- the match on the level-parameter list, by its arms' names
    case h_2 hnotsingle =>
      exact triple_pureS ⟨hok, (Ext.refl _), rfl,
        (listTyOks_not_single (denoteNList_not_single hlp hnotsingle)).1.symm⟩
    case' h_1 p hsingle => skip
    rw [hsingle] at hlp
    obtain ⟨P, hP, hdp⟩ := denoteNList_single hlp
    refine triple_seq (internLNode_okS s₀ (.param p) hok
      (lviewOK_param (denoteN_ext hdp (Ext.refl _)))) ?_
    rintro pl s2 ⟨hok2, hx2, hp2, hv2, hd2⟩
    refine triple_seq (internLNode_okS s2 (.succ pl) hok2 (lviewOK_succ hv2)) ?_
    rintro sp s3 ⟨hok3, hx3, hp3, hv3, hd3⟩
    refine triple_seq (internE_okS s3 (.sort sp) hok3
      (viewOK_sort (by rw [hv3]; rfl))) ?_
    rintro so s4 ⟨hok4, hx4, hp4, _, hd4⟩
    have hpl : denoteL s2.store.ls pl = some (.param P) :=
      denoteL_view_param hd2 (denoteN_ext hdp ((Ext.refl _).trans hx2))
    have hso : denoteE s4.store so = some (typeAt P) :=
      denote_typeAt (denoteN_ext hdp ((Ext.refl _).trans hx2)) hd2 hd3 hd4 hx3 hx4
    have hx14 : Ext s₀.store s4.store := hx2.trans (hx3.trans hx4)
    have hx04 : Ext s₀.store s4.store := (Ext.refl _).trans hx14
    have hp04 : s4.pins = s₀.pins := hp4.trans (hp3.trans (hp2.trans rfl))
    have hty4 := denote_ext hty hx14
    have hwf4 := hok4.state.wf
    obtain ⟨v, hv⟩ := denoteE_view hty4
    refine tag_view_bind_triple hv ?_
      (fun hne => by cases v <;> first | rfl | exact absurd rfl hne)
    cases v
    case forallE d b =>
      obtain ⟨D, B, hT, hD, hB⟩ := denote_forallE_inv hwf4 hv hty4
      dsimp only
      refine triple_pureS ⟨hok4, hx04, hp04, ?_⟩
      rw [beq_of_denoteE hwf4 hD hso, beq_of_denoteE hwf4 hB hso,
        listTyOk_forallE hP hT]
    all_goals
      dsimp only
      exact triple_pureS ⟨hok4, hx04, hp04, (listTyOk_not_forallE hP
        (denote_not_forallE hwf4 hv hty4 (fun _ _ h => nomatch h))).symm⟩
/-- con-leche: none — `listNilCod` at a codomain that is not
`List.{_} (bvar 0)`. -/
theorem listNilCod_of_not {P : ConLeche.Name} {B : Expr}
    (h : ∀ L US, B ≠ .app (.const L US) (.bvar 0)) : listNilCod P B = false := by
  unfold listNilCod
  split
  · rename_i l1 us1; exact absurd rfl (h l1 us1)
  · rfl

/-- con-leche: none — a handle whose view is not `bvar 0` does not denote
`bvar 0`. -/
theorem denote_ne_bvar0 {st : EStore} (hwf : StoreWF st) {h : EIdx}
    {e : Expr} {v : ENodeView} (hv : st.view h = some v)
    (he : denoteE st h = some e) (hne : v = .bvar 0 → False) :
    e ≠ .bvar 0 := by
  rintro rfl
  rw [denoteE_view_eq hwf hv] at he
  cases v <;> simp [denoteEView, Option.map_eq_some_iff, opt2_eq_some_iff] at he
  · subst he; exact hne rfl

/-- con-leche: none — the level-list store's well-formedness, off the
whole store's. -/
theorem StoreWF.lssWF' {st : EStore} (h : StoreWF st) : LsStoreWF st.lss := by
  obtain ⟨rk, hrk⟩ := h; exact hrk.lss

/-- con-leche: ConLeche/Kernel/CoreDefs.lean:330-341 listNilTyOk — **THEOREM
1 for `listNilTyOk`**. -/
theorem listNilTyOk_spec (s₀ : AState) (oc : Option IConstantInfo)
    (oc' : Option ConstantInfo) (hok : CheckOK eager env fe s₀)
    (hrel : OptCI s₀.store oc oc') :
    ⦃fun s => s = s₀⦄ ConRon.Arena.listNilTyOk oc
    ⦃fun b s' => CheckOK eager env fe s' ∧ Ext s₀.store s'.store ∧
        s'.pins = s₀.pins ∧ b = ConLeche.listNilTyOk oc'; ⊤⦄ := by
  cases oc with
  | none =>
    sym only [bridge_grind, ConLeche.listNilTyOk] =>
      vcgen [ConRon.Arena.listNilTyOk] <;> finish
  | some ci =>
    obtain ⟨c, hci, rfl⟩ := hrel
    simp only [ConRon.Arena.listNilTyOk]
    have hlp := denoteCV_lps (denoteCI_toConstantVal hci)
    have hty := denoteCV_type (denoteCI_toConstantVal hci)
    generalize ci.toConstantVal = cv at hlp hty ⊢
    split
    -- the match on the level-parameter list, by its arms' names
    case h_2 hnotsingle =>
      exact triple_pureS ⟨hok, (Ext.refl _), rfl,
        (listTyOks_not_single (denoteNList_not_single hlp hnotsingle)).2.1.symm⟩
    case' h_1 p hsingle => skip
    rw [hsingle] at hlp
    obtain ⟨P, hP, hdp⟩ := denoteNList_single hlp
    refine triple_seq (internLNode_okS s₀ (.param p) hok
      (lviewOK_param (denoteN_ext hdp (Ext.refl _)))) ?_
    rintro pl s2 ⟨hok2, hx2, hp2, hv2, hd2⟩
    refine triple_seq (internLNode_okS s2 (.succ pl) hok2 (lviewOK_succ hv2)) ?_
    rintro sp s3 ⟨hok3, hx3, hp3, hv3, hd3⟩
    refine triple_seq (internE_okS s3 (.sort sp) hok3
      (viewOK_sort (by rw [hv3]; rfl))) ?_
    rintro so s4 ⟨hok4, hx4, hp4, _, hd4⟩
    have hpl : denoteL s2.store.ls pl = some (.param P) :=
      denoteL_view_param hd2 (denoteN_ext hdp ((Ext.refl _).trans hx2))
    have hso : denoteE s4.store so = some (typeAt P) :=
      denote_typeAt (denoteN_ext hdp ((Ext.refl _).trans hx2)) hd2 hd3 hd4 hx3 hx4
    have hx14 : Ext s₀.store s4.store := hx2.trans (hx3.trans hx4)
    refine triple_seq (internLsNode_okS s4 [pl] hok4 (by
      intro c hc
      simp only [List.mem_singleton] at hc; subst hc
      exact lview_isSome_of_denote (denoteL_ext hpl (hx3.trans hx4)))) ?_
    rintro ps s5 ⟨hok5, hx5, hp5, _, hd5⟩
    have hps : denoteLs s5.store.lss ps = some [.param P] :=
      denoteLs_view_single hd5 (denoteL_ext hpl ((hx3.trans hx4).trans hx5))
    simp only [ConRon.Arena.pinList]
    refine triple_seq (pinAt_okS s5 _ hok5) ?_
    rintro li s6 ⟨hs6, hli⟩
    subst s6
    have hli' : denoteN s5.store.ns li = some ConLeche.listName := hli _ rfl
    have hx15 : Ext s₀.store s5.store := hx14.trans hx5
    have hx05 : Ext s₀.store s5.store := (Ext.refl _).trans hx15
    have hp05 : s5.pins = s₀.pins :=
      hp5.trans (hp4.trans (hp3.trans (hp2.trans rfl)))
    have hso5 := denote_ext hso hx5
    have hty5 := denote_ext hty hx15
    have hwf5 := hok5.state.wf
    have hfalse : ∀ (b : Bool), b = ConLeche.listNilTyOk (some c) →
        ⦃fun s => s = s5⦄ (pure b : AM Bool)
        ⦃fun r s' => CheckOK eager env fe s' ∧ Ext s₀.store s'.store ∧
          s'.pins = s₀.pins ∧ r = ConLeche.listNilTyOk (some c); ⊤⦄ :=
      fun b hb => triple_pureS ⟨hok5, hx05, hp05, hb⟩
    obtain ⟨v, hv⟩ := denoteE_view hty5
    refine tag_view_bind_triple hv ?_
      (fun hne => by cases v <;> first | rfl | exact absurd rfl hne)
    cases v
    case forallE d b =>
      obtain ⟨D, B, hT, hD, hB⟩ := denote_forallE_inv hwf5 hv hty5
      rw [listNilTyOk_forallE hP hT] at hfalse ⊢
      dsimp only
      rw [bne, beq_of_denoteE hwf5 hD hso5]
      by_cases hDe : (D == typeAt P) = true
      · rw [hDe]
        simp only [Bool.not_true, Bool.false_eq_true, ite_false, Bool.true_and]
        simp only [hDe, Bool.true_and] at hfalse
        obtain ⟨vb, hvb⟩ := denoteE_view hB
        refine tag_view_bind_triple hvb ?_
          (fun hne => by cases vb <;> first | rfl | exact absurd rfl hne)
        cases vb
        case app f a =>
          obtain ⟨F, A, rfl, hF, hA⟩ := denote_app_inv hwf5 hvb hB
          dsimp only
          obtain ⟨vf, hvf⟩ := denoteE_view hF
          refine tag_view_bind_triple hvf ?_
            (fun hne => by cases vf <;> first | rfl | exact absurd rfl hne)
          cases vf
          case const l1 us1 =>
            obtain ⟨L, US, rfl, hL, hUS⟩ := denote_const_inv hwf5 hvf hF
            dsimp only
            obtain ⟨va, hva⟩ := denoteE_view hA
            refine tag_view_bind_triple hva ?_
              (fun hne => by cases va <;> first | rfl | exact absurd rfl hne)
            cases va
            case bvar k =>
              obtain rfl := denote_bvar_inv hwf5 hva hA
              cases k with
              | zero =>
                try dsimp only
                refine hfalse _ ?_
                rw [beq_handle_eq hwf5 hL hli',
                  beq_of_denoteLs (StoreWF.lssWF' hwf5) hUS hps]
                simp [listNilCod]
              | succ k =>
                try dsimp only
                exact hfalse _ (by simp [listNilCod])
            all_goals
              dsimp only
              refine hfalse _ (listNilCod_of_not (fun L' US' h => ?_)).symm
              injection h with h1 h2
              exact denote_ne_bvar0 hwf5 hva hA (fun h => nomatch h) h2
          all_goals
            dsimp only
            refine hfalse _ (listNilCod_of_not (fun L' US' h => ?_)).symm
            injection h with h1 h2
            exact denote_not_const hwf5 hvf hF (fun _ _ h => nomatch h) _ _ h1
        all_goals
          dsimp only
          refine hfalse _ (listNilCod_of_not (fun L' US' h => ?_)).symm
          exact denote_not_app hwf5 hvb hB (fun _ _ h => nomatch h) _ _ h
      · have hDf : (D == typeAt P) = false := by simpa using hDe
        rw [hDf]
        simp only [Bool.not_false, ite_true]
        exact triple_pureS ⟨hok5, hx05, hp05, by simp⟩
    all_goals
      dsimp only
      exact hfalse _ (listNilConsTyOk_not_forallE hP
        (denote_not_forallE hwf5 hv hty5 (fun _ _ h => nomatch h))).1.symm
/-- con-leche: none — `List.{p} (bvar k)`, the `List.cons` shape's two
applications. -/
abbrev listApp (P : ConLeche.Name) (k : Nat) : Expr :=
  .app (.const ConLeche.listName [.param P]) (.bvar k)

/-- con-leche: none — `listConsTyOk`'s innermost `∀`, in the twin's order. -/
def listConsR2 (P : ConLeche.Name) : Expr → Bool
  | .forallE D3 C3 => D3 == listApp P 1 && C3 == listApp P 2
  | _ => false

/-- con-leche: none — `listConsTyOk`'s middle `∀`, in the twin's order. -/
def listConsR (P : ConLeche.Name) : Expr → Bool
  | .forallE D2 R2 => D2 == .bvar 0 && listConsR2 P R2
  | _ => false

/-- con-leche: ConLeche/Kernel/CoreDefs.lean:343-360 listConsTyOk — in the
twin's order: each binder's domain against its interned comparand, one `∀`
at a time. -/
theorem listConsTyOk_forallE {c : ConstantInfo} {P : ConLeche.Name}
    {D R : Expr} (hl : c.toConstantVal.levelParams = [P])
    (ht : c.toConstantVal.type = .forallE D R) :
    ConLeche.listConsTyOk (some c) = (D == typeAt P && listConsR P R) := by
  simp only [ConLeche.listConsTyOk, hl, ht]
  cases D <;> (try (rw [Bool.eq_iff_iff]; simp [typeAt]; done))
  cases R <;> (try (rw [Bool.eq_iff_iff]; simp [typeAt, listConsR]; done))
  rename_i D2 R2
  cases D2 <;> (try (rw [Bool.eq_iff_iff]; simp [typeAt, listConsR]; done))
  rename_i k
  cases k <;> (try (rw [Bool.eq_iff_iff]; simp [typeAt, listConsR]; done))
  cases R2 <;> (try (rw [Bool.eq_iff_iff]; simp [typeAt, listConsR, listConsR2]; done))
  rename_i D3 C3
  cases D3 <;> (try (rw [Bool.eq_iff_iff]; simp [typeAt, listConsR, listConsR2]; done))
  rename_i F3 A3
  cases F3 <;> (try (rw [Bool.eq_iff_iff]; simp [typeAt, listConsR, listConsR2]; done))
  cases A3 <;> (try (rw [Bool.eq_iff_iff]; simp [typeAt, listConsR, listConsR2]; done))
  rename_i k3
  cases C3 <;> (try (rw [Bool.eq_iff_iff]; simp [typeAt, listConsR, listConsR2]; done))
  rename_i F4 A4
  cases F4 <;> (try (rw [Bool.eq_iff_iff]; simp [typeAt, listConsR, listConsR2]; done))
  cases A4 <;> (try (rw [Bool.eq_iff_iff]; simp [typeAt, listConsR, listConsR2]; done))
  all_goals (rw [Bool.eq_iff_iff]; simp [typeAt, listConsR, listConsR2]; try grind)

/-- con-leche: none — `listConsR` at a codomain that is not a `∀`. -/
theorem listConsR_of_not {P : ConLeche.Name} {R : Expr}
    (h : ∀ D B, R ≠ .forallE D B) : listConsR P R = false := by
  unfold listConsR; split
  · rename_i D B; exact absurd rfl (h D B)
  · rfl

/-- con-leche: none — `listConsR2` at a codomain that is not a `∀`. -/
theorem listConsR2_of_not {P : ConLeche.Name} {R : Expr}
    (h : ∀ D B, R ≠ .forallE D B) : listConsR2 P R = false := by
  unfold listConsR2; split
  · rename_i D B; exact absurd rfl (h D B)
  · rfl

/-- con-leche: ConLeche/Kernel/CoreDefs.lean:343-360 listConsTyOk — **THEOREM
1 for `listConsTyOk`**. -/
theorem listConsTyOk_spec (s₀ : AState) (oc : Option IConstantInfo)
    (oc' : Option ConstantInfo) (hok : CheckOK eager env fe s₀)
    (hrel : OptCI s₀.store oc oc') :
    ⦃fun s => s = s₀⦄ ConRon.Arena.listConsTyOk oc
    ⦃fun b s' => CheckOK eager env fe s' ∧ Ext s₀.store s'.store ∧
        s'.pins = s₀.pins ∧ b = ConLeche.listConsTyOk oc'; ⊤⦄ := by
  cases oc with
  | none =>
    sym only [bridge_grind, ConLeche.listConsTyOk] =>
      vcgen [ConRon.Arena.listConsTyOk] <;> finish
  | some ci =>
    obtain ⟨c, hci, rfl⟩ := hrel
    simp only [ConRon.Arena.listConsTyOk]
    have hlp := denoteCV_lps (denoteCI_toConstantVal hci)
    have hty := denoteCV_type (denoteCI_toConstantVal hci)
    generalize ci.toConstantVal = cv at hlp hty ⊢
    split
    -- the match on the level-parameter list, by its arms' names
    case h_2 hnotsingle =>
      exact triple_pureS ⟨hok, (Ext.refl _), rfl,
        (listTyOks_not_single (denoteNList_not_single hlp hnotsingle)).2.2.symm⟩
    case' h_1 p hsingle => skip
    rw [hsingle] at hlp
    obtain ⟨P, hP, hdp⟩ := denoteNList_single hlp
    refine triple_seq (internLNode_okS s₀ (.param p) hok
      (lviewOK_param (denoteN_ext hdp (Ext.refl _)))) ?_
    rintro pl s2 ⟨hok2, hx2, hp2, hv2, hd2⟩
    refine triple_seq (internLNode_okS s2 (.succ pl) hok2 (lviewOK_succ hv2)) ?_
    rintro sp s3 ⟨hok3, hx3, hp3, hv3, hd3⟩
    refine triple_seq (internE_okS s3 (.sort sp) hok3
      (viewOK_sort (by rw [hv3]; rfl))) ?_
    rintro so s4 ⟨hok4, hx4, hp4, _, hd4⟩
    have hpl : denoteL s2.store.ls pl = some (.param P) :=
      denoteL_view_param hd2 (denoteN_ext hdp ((Ext.refl _).trans hx2))
    have hso : denoteE s4.store so = some (typeAt P) :=
      denote_typeAt (denoteN_ext hdp ((Ext.refl _).trans hx2)) hd2 hd3 hd4 hx3 hx4
    refine triple_seq (internLsNode_okS s4 [pl] hok4 (by
      intro c hc
      simp only [List.mem_singleton] at hc; subst hc
      exact lview_isSome_of_denote (denoteL_ext hpl (hx3.trans hx4)))) ?_
    rintro ps s5 ⟨hok5, hx5, hp5, hvps, hd5⟩
    have hps : denoteLs s5.store.lss ps = some [.param P] :=
      denoteLs_view_single hd5 (denoteL_ext hpl ((hx3.trans hx4).trans hx5))
    simp only [ConRon.Arena.pinList]
    refine triple_seq (pinAt_okS s5 _ hok5) ?_
    rintro li s6 ⟨hs6, hli⟩
    subst s6
    have hli' : denoteN s5.store.ns li = some ConLeche.listName := hli _ rfl
    refine triple_seq (internE_okS s5 (.bvar 0) hok5 viewOK_bvar) ?_
    rintro b0 s6 ⟨hok6, hx6, hp6, _, hd6⟩
    refine triple_seq (internE_okS s6 (.bvar 1) hok6 viewOK_bvar) ?_
    rintro b1 s7 ⟨hok7, hx7, hp7, _, hd7⟩
    refine triple_seq (internE_okS s7 (.bvar 2) hok7 viewOK_bvar) ?_
    rintro b2 s8 ⟨hok8, hx8, hp8, _, hd8⟩
    have hx58 := hx6.trans (hx7.trans hx8)
    refine triple_seq (internE_okS s8 (.const li ps) hok8
      (viewOK_const (nview_isSome_of_denote (denoteN_ext hli' hx58))
        (lsview_isSome_of_denote (denoteLs_ext hps hx58)))) ?_
    rintro l1 s9 ⟨hok9, hx9, hp9, _, hd9⟩
    have hl1 : denoteE s9.store l1 = some (.const ConLeche.listName [.param P]) :=
      denote_view_const hd9 (denoteN_ext hli' (hx58.trans hx9))
        (denoteLs_ext hps (hx58.trans hx9))
    have hb1 : denoteE s9.store b1 = some (.bvar 1) :=
      denote_ext (denote_view_bvar hd7) (hx8.trans hx9)
    have hb2 : denoteE s9.store b2 = some (.bvar 2) :=
      denote_ext (denote_view_bvar hd8) hx9
    refine triple_seq (internE_okS s9 (.app l1 b1) hok9
      (viewOK_app (by rw [hl1]; rfl) (by rw [hb1]; rfl))) ?_
    rintro dom3 s10 ⟨hok10, hx10, hp10, _, hd10⟩
    have hdom3 : denoteE s10.store dom3 = some (listApp P 1) :=
      denote_view_app hd10 (denote_ext hl1 hx10) (denote_ext hb1 hx10)
    refine triple_seq (internE_okS s10 (.app l1 b2) hok10
      (viewOK_app (by rw [denote_ext hl1 hx10]; rfl)
        (by rw [denote_ext hb2 hx10]; rfl))) ?_
    rintro cod3 s11 ⟨hok11, hx11, hp11, _, hd11⟩
    have hcod3 : denoteE s11.store cod3 = some (listApp P 2) :=
      denote_view_app hd11 (denote_ext hl1 (hx10.trans hx11))
        (denote_ext hb2 (hx10.trans hx11))
    have hx511 : Ext s5.store s11.store :=
      hx58.trans (hx9.trans (hx10.trans hx11))
    have hx111 : Ext s₀.store s11.store :=
      hx2.trans (hx3.trans (hx4.trans (hx5.trans hx511)))
    have hx011 : Ext s₀.store s11.store := (Ext.refl _).trans hx111
    have hp011 : s11.pins = s₀.pins := by
      rw [hp11, hp10, hp9, hp8, hp7, hp6, hp5, hp4, hp3, hp2]
    have hwf := hok11.state.wf
    have hso' := denote_ext hso (hx5.trans hx511)
    have hb0 : denoteE s11.store b0 = some (.bvar 0) :=
      denote_ext (denote_view_bvar hd6) (hx7.trans (hx8.trans (hx9.trans
        (hx10.trans hx11))))
    have hdom3' := denote_ext hdom3 hx11
    have hty' := denote_ext hty hx111
    have hret : ∀ (b : Bool), b = ConLeche.listConsTyOk (some c) →
        ⦃fun s => s = s11⦄ (pure b : AM Bool)
        ⦃fun r s' => CheckOK eager env fe s' ∧ Ext s₀.store s'.store ∧
          s'.pins = s₀.pins ∧ r = ConLeche.listConsTyOk (some c); ⊤⦄ :=
      fun b hb => triple_pureS ⟨hok11, hx011, hp011, hb⟩
    obtain ⟨v, hv⟩ := denoteE_view hty'
    refine tag_view_bind_triple hv ?_
      (fun hne => by cases v <;> first | rfl | exact absurd rfl hne)
    cases v
    case forallE d1 r1 =>
      obtain ⟨D, R, hT, hD, hR⟩ := denote_forallE_inv hwf hv hty'
      have hpure := listConsTyOk_forallE hP hT
      dsimp only
      rw [bne, beq_of_denoteE hwf hD hso']
      by_cases hDe : (D == typeAt P) = true
      · rw [hDe]
        simp only [Bool.not_true, Bool.false_eq_true, ite_false]
        rw [hDe, Bool.true_and] at hpure
        obtain ⟨vr, hvr⟩ := denoteE_view hR
        refine tag_view_bind_triple hvr ?_
          (fun hne => by cases vr <;> first | rfl | exact absurd rfl hne)
        cases vr
        case forallE d2 r2 =>
          obtain ⟨D2, R2, rfl, hD2, hR2⟩ := denote_forallE_inv hwf hvr hR
          dsimp only
          rw [bne, beq_of_denoteE hwf hD2 hb0]
          by_cases hD2e : (D2 == .bvar 0) = true
          · rw [hD2e]
            simp only [Bool.not_true, Bool.false_eq_true, ite_false]
            have hpure2 : ConLeche.listConsTyOk (some c) = listConsR2 P R2 := by
              rw [hpure]; simp [listConsR, hD2e]
            obtain ⟨vr2, hvr2⟩ := denoteE_view hR2
            refine tag_view_bind_triple hvr2 ?_
              (fun hne => by cases vr2 <;> first | rfl | exact absurd rfl hne)
            cases vr2
            case forallE d3 c3 =>
              obtain ⟨D3, C3, rfl, hD3, hC3⟩ := denote_forallE_inv hwf hvr2 hR2
              dsimp only
              refine hret _ ?_
              rw [hpure2, beq_of_denoteE hwf hD3 hdom3',
                beq_of_denoteE hwf hC3 hcod3]
              rfl
            all_goals
              dsimp only
              exact hret _ (by
                rw [hpure2, listConsR2_of_not (denote_not_forallE hwf hvr2 hR2
                  (fun _ _ h => nomatch h))])
          · have hf : (D2 == .bvar 0) = false := by simpa using hD2e
            rw [hf]
            simp only [Bool.not_false, ite_true]
            exact hret _ (by rw [hpure]; simp [listConsR, hf])
        all_goals
          dsimp only
          exact hret _ (by
            rw [hpure, listConsR_of_not (denote_not_forallE hwf hvr hR
              (fun _ _ h => nomatch h))])
      · have hf : (D == typeAt P) = false := by simpa using hDe
        rw [hf]
        simp only [Bool.not_false, ite_true]
        exact hret _ (by rw [hpure, hf]; rfl)
    all_goals
      dsimp only
      exact hret _ (listNilConsTyOk_not_forallE hP
        (denote_not_forallE hwf hv hty' (fun _ _ h => nomatch h))).2.symm
/-! ## 5. The level-free shapes, by one comparison

The twin interns a level-free pinned type and compares the stored one with it
(`lpFreeTyIs`, `defnLpFreeTyIs`); con-leche states each as a test of the stored
level parameters and type, which is the same comparison (`lpFreeOn`,
`defnLpFreeOn`), up to restating its pattern matches as equalities. -/

/-- con-leche: ConLeche/Kernel/CoreDefs.lean:381-397 — the shape test of a
level-free pinned name: no level parameters, and the type `T`. -/
@[expose] def lpFreeOn : Option ConstantInfo → Expr → Bool
  | some c, T => c.toConstantVal.levelParams.isEmpty && c.toConstantVal.type == T
  | none, _ => false

/-- con-leche: ConLeche/Kernel/CoreDefs.lean:452-464 — `lpFreeOn` of a stored
definition; any other kind is `false`. -/
@[expose] def defnLpFreeOn : Option ConstantInfo → Expr → Bool
  | some (.defnInfo cv _ _), T => cv.levelParams.isEmpty && cv.type == T
  | _, _ => false

/-- con-leche: ConLeche/Kernel/CoreDefs.lean:381-397 — **`lpFreeTyIs` is
`lpFreeOn`** at the denotations, the type's handle interned past the
constant's lookup. -/
theorem lpFreeTyIs_rel {st₀ st : EStore} {oc : Option IConstantInfo}
    {oc' : Option ConstantInfo} {t : EIdx} (hwf : StoreWF st)
    (hx : Ext st₀ st) (hrel : OptCI st₀ oc oc') (ht : (denoteE st t).isSome = true) :
    ConRon.Arena.lpFreeTyIs oc t = lpFreeOn oc' ((denoteE st t).getD default) := by
  obtain ⟨T, hT⟩ := Option.isSome_iff_exists.mp ht
  rw [hT, Option.getD_some]
  cases oc with
  | none => cases hrel; rfl
  | some ci =>
    obtain ⟨c, hci, rfl⟩ := hrel
    have hlp := denoteCV_lps (denoteCI_toConstantVal hci)
    have hty := denoteCV_type (denoteCI_toConstantVal hci)
    simp only [ConRon.Arena.lpFreeTyIs, lpFreeOn]
    rw [isEmpty_of_denoteNList hlp, beq_of_denoteE hwf (denote_ext hty hx) hT]
grind_pattern [bridge_grind] lpFreeTyIs_rel =>
  ConRon.Arena.lpFreeTyIs oc t, OptCI st₀ oc oc', denoteE st t

/-- con-leche: ConLeche/Kernel/CoreDefs.lean:452-464 — **`defnLpFreeTyIs` is
`defnLpFreeOn`** at the denotations. -/
theorem defnLpFreeTyIs_rel {st₀ st : EStore} {oc : Option IConstantInfo}
    {oc' : Option ConstantInfo} {t : EIdx} (hwf : StoreWF st)
    (hx : Ext st₀ st) (hrel : OptCI st₀ oc oc') (ht : (denoteE st t).isSome = true) :
    ConRon.Arena.defnLpFreeTyIs oc t = defnLpFreeOn oc' ((denoteE st t).getD default) := by
  obtain ⟨T, hT⟩ := Option.isSome_iff_exists.mp ht
  rw [hT, Option.getD_some]
  cases oc with
  | none => cases hrel; rfl
  | some ci =>
    obtain ⟨c, hci, rfl⟩ := hrel
    cases ci with
    | defnInfo v e h =>
      simp only [Frontend.denoteCI] at hci
      split at hci
      · next cv x hcv _ =>
        cases hci
        simp only [ConRon.Arena.defnLpFreeTyIs, defnLpFreeOn]
        rw [isEmpty_of_denoteNList (denoteCV_lps hcv),
          beq_of_denoteE hwf (denote_ext (denoteCV_type hcv) hx) hT]
      · cases hci
    | _ =>
      simp only [Frontend.denoteCI, Option.map_eq_some_iff] at hci
      first
        | (obtain ⟨_, _, rfl⟩ := hci; rfl)
        | (split at hci
           · cases hci; rfl
           · cases hci)
grind_pattern [bridge_grind] defnLpFreeTyIs_rel =>
  ConRon.Arena.defnLpFreeTyIs oc t, OptCI st₀ oc oc', denoteE st t

/-- con-leche: ConLeche/Kernel/CoreDefs.lean:381-387 isValidUTF8TyOk — as `lpFreeOn`. -/
theorem isValidUTF8TyOk_eq (oc : Option ConstantInfo) :
    ConLeche.isValidUTF8TyOk oc =
      lpFreeOn oc (.forallE (.const ConLeche.byteArrayName []) (.sort .zero)) := by
  cases oc <;> rfl

/-- con-leche: ConLeche/Kernel/CoreDefs.lean:381-387 isValidUTF8TyOk — **THEOREM 1 for
`isValidUTF8TyOk`**. -/
theorem isValidUTF8TyOk_spec (s₀ : AState) (oc : Option IConstantInfo)
    (oc' : Option ConstantInfo) (hok : CheckOK eager env fe s₀)
    (hrel : OptCI s₀.store oc oc') :
    ⦃fun s => s = s₀⦄ ConRon.Arena.isValidUTF8TyOk oc
    ⦃fun b s' => CheckOK eager env fe s' ∧ Ext s₀.store s'.store ∧
        s'.pins = s₀.pins ∧ b = ConLeche.isValidUTF8TyOk oc'; ⊤⦄ := by
  sym only [bridge_grind, isValidUTF8TyOk_eq, Option.getD_some] =>
    vcgen [ConRon.Arena.isValidUTF8TyOk, ConRon.Arena.pinByteArray, ConRon.Arena.zeroLevel,
      pinAt_specE, constE_specA (eager := eager) (env := env) (fe := fe),
      internE_specC (eager := eager) (env := env) (fe := fe)] <;> finish

/-- con-leche: ConLeche/Kernel/CoreDefs.lean:389-397 stringOfByteArrayTyOk — as `lpFreeOn`. -/
theorem stringOfByteArrayTyOk_eq (oc : Option ConstantInfo) :
    ConLeche.stringOfByteArrayTyOk oc =
      lpFreeOn oc (.forallE (.const ConLeche.byteArrayName [])
        (.forallE (.app (.const ConLeche.byteArrayIsValidUTF8Name []) (.bvar 0))
          (.const ConLeche.stringName []))) := by
  cases oc <;> rfl

/-- con-leche: ConLeche/Kernel/CoreDefs.lean:389-397 stringOfByteArrayTyOk — **THEOREM 1
for `stringOfByteArrayTyOk`**. -/
theorem stringOfByteArrayTyOk_spec (s₀ : AState) (oc : Option IConstantInfo)
    (oc' : Option ConstantInfo) (hok : CheckOK eager env fe s₀)
    (hrel : OptCI s₀.store oc oc') :
    ⦃fun s => s = s₀⦄ ConRon.Arena.stringOfByteArrayTyOk oc
    ⦃fun b s' => CheckOK eager env fe s' ∧ Ext s₀.store s'.store ∧
        s'.pins = s₀.pins ∧ b = ConLeche.stringOfByteArrayTyOk oc'; ⊤⦄ := by
  sym only [bridge_grind, stringOfByteArrayTyOk_eq, Option.getD_some] =>
    vcgen [ConRon.Arena.stringOfByteArrayTyOk, ConRon.Arena.pinByteArray,
      ConRon.Arena.pinByteArrayIsValidUtf8, ConRon.Arena.pinString,
      pinAt_specE, constE_specA (eager := eager) (env := env) (fe := fe),
      internE_specC (eager := eager) (env := env) (fe := fe)] <;>
    -- `gen := 16`, `ematch := 10`: the comparand's nodes' denotations carried along the
    -- interns' extension chain to the last store
    finish (gen := 16) (ematch := 10)

/-- con-leche: ConLeche/Kernel/CoreDefs.lean:539-551 — `ByteArray : Type` and
`UInt8 : Type` are `String : Type`'s test. -/
theorem byteArrayTyOk_eq_stringTyOk : ConLeche.byteArrayTyOk = ConLeche.stringTyOk := by
  funext oc; cases oc <;> rfl

/-- con-leche: ConLeche/Kernel/CoreDefs.lean:546-551 uint8TyOk — `stringTyOk`'s test. -/
theorem uint8TyOk_eq_stringTyOk : ConLeche.uint8TyOk = ConLeche.stringTyOk := by
  funext oc; cases oc <;> rfl

/-- con-leche: ConLeche/Kernel/CoreDefs.lean:539-544 byteArrayTyOk — **THEOREM 1 for
`byteArrayTyOk`**. -/
theorem byteArrayTyOk_spec (s₀ : AState) (oc : Option IConstantInfo)
    (oc' : Option ConstantInfo) (hok : CheckOK eager env fe s₀)
    (hrel : OptCI s₀.store oc oc') :
    ⦃fun s => s = s₀⦄ ConRon.Arena.byteArrayTyOk oc
    ⦃fun b s' => CheckOK eager env fe s' ∧ Ext s₀.store s'.store ∧
        s'.pins = s₀.pins ∧ b = ConLeche.byteArrayTyOk oc'; ⊤⦄ := by
  rw [byteArrayTyOk_eq_stringTyOk]
  exact stringTyOk_spec s₀ oc oc' hok hrel

/-- con-leche: ConLeche/Kernel/CoreDefs.lean:546-551 uint8TyOk — **THEOREM 1 for
`uint8TyOk`**. -/
theorem uint8TyOk_spec (s₀ : AState) (oc : Option IConstantInfo)
    (oc' : Option ConstantInfo) (hok : CheckOK eager env fe s₀)
    (hrel : OptCI s₀.store oc oc') :
    ⦃fun s => s = s₀⦄ ConRon.Arena.uint8TyOk oc
    ⦃fun b s' => CheckOK eager env fe s' ∧ Ext s₀.store s'.store ∧
        s'.pins = s₀.pins ∧ b = ConLeche.uint8TyOk oc'; ⊤⦄ := by
  rw [uint8TyOk_eq_stringTyOk]
  exact stringTyOk_spec s₀ oc oc' hok hrel

/-- con-leche: ConLeche/Kernel/CoreDefs.lean:553-564 arrayTyOk — `List`'s test. -/
theorem arrayTyOk_eq_listTyOk : ConLeche.arrayTyOk = ConLeche.listTyOk := by
  funext oc; cases oc <;> rfl

/-- con-leche: ConLeche/Kernel/CoreDefs.lean:553-564 arrayTyOk — **THEOREM 1 for
`arrayTyOk`**. -/
theorem arrayTyOk_spec (s₀ : AState) (oc : Option IConstantInfo)
    (oc' : Option ConstantInfo) (hok : CheckOK eager env fe s₀)
    (hrel : OptCI s₀.store oc oc') :
    ⦃fun s => s = s₀⦄ ConRon.Arena.arrayTyOk oc
    ⦃fun b s' => CheckOK eager env fe s' ∧ Ext s₀.store s'.store ∧
        s'.pins = s₀.pins ∧ b = ConLeche.arrayTyOk oc'; ⊤⦄ := by
  rw [arrayTyOk_eq_listTyOk]
  exact listTyOk_spec s₀ oc oc' hok hrel

/-- con-leche: ConLeche/Kernel/CoreDefs.lean:581-590 byteArrayMkTyOk — its pattern match
as `lpFreeOn` at the one type it accepts. -/
theorem byteArrayMkTyOk_eq (oc : Option ConstantInfo) :
    ConLeche.byteArrayMkTyOk oc =
      lpFreeOn oc (.forallE (.app (.const ConLeche.arrayName [.zero]) (.const ConLeche.uint8Name []))
        (.const ConLeche.byteArrayName [])) := by
  cases oc with
  | none => rfl
  | some c =>
    simp only [ConLeche.byteArrayMkTyOk, lpFreeOn]
    congr 1
    split
    · next heq => rw [heq, Bool.eq_iff_iff]; simp [and_assoc]
    · next h =>
      symm; rw [beq_eq_false_iff_ne]; intro he; exact h _ _ _ _ he

/-- con-leche: ConLeche/Kernel/CoreDefs.lean:581-590 byteArrayMkTyOk — **THEOREM 1 for
`byteArrayMkTyOk`**. -/
theorem byteArrayMkTyOk_spec (s₀ : AState) (oc : Option IConstantInfo)
    (oc' : Option ConstantInfo) (hok : CheckOK eager env fe s₀)
    (hrel : OptCI s₀.store oc oc') :
    ⦃fun s => s = s₀⦄ ConRon.Arena.byteArrayMkTyOk oc
    ⦃fun b s' => CheckOK eager env fe s' ∧ Ext s₀.store s'.store ∧
        s'.pins = s₀.pins ∧ b = ConLeche.byteArrayMkTyOk oc'; ⊤⦄ := by
  sym only [bridge_grind, denoteLsView_eq, ConRon.Arena.denoteLList, ← lsViewOK_single,
      viewOK_const_of_denote, byteArrayMkTyOk_eq, Option.getD_some] =>
    vcgen [ConRon.Arena.byteArrayMkTyOk, ConRon.Arena.pinArray, ConRon.Arena.pinUInt8,
      ConRon.Arena.pinByteArray, ConRon.Arena.constEZero, ConRon.Arena.zeroLevel,
      pinAt_specE, constE_specA (eager := eager) (env := env) (fe := fe),
      internLsNode_okS (eager := eager) (env := env) (fe := fe),
      internE_specC (eager := eager) (env := env) (fe := fe)] <;>
    -- `gen := 16`, `ematch := 10`: the comparand's nodes' denotations carried along the
    -- interns' extension chain to the last store
    finish (gen := 16) (ematch := 10)

/-- con-leche: ConLeche/Kernel/CoreDefs.lean:592-600 uint8OfNatTyOk — its pattern match as
`lpFreeOn` at the one type it accepts. -/
theorem uint8OfNatTyOk_eq (oc : Option ConstantInfo) :
    ConLeche.uint8OfNatTyOk oc =
      lpFreeOn oc (.forallE (.const ConLeche.natName []) (.const ConLeche.uint8Name [])) := by
  cases oc with
  | none => rfl
  | some c =>
    simp only [ConLeche.uint8OfNatTyOk, lpFreeOn]
    congr 1
    split
    · next heq => rw [heq, Bool.eq_iff_iff]; simp
    · next h =>
      symm; rw [beq_eq_false_iff_ne]; intro he; exact h _ _ he

/-- con-leche: ConLeche/Kernel/CoreDefs.lean:592-600 uint8OfNatTyOk — **THEOREM 1 for
`uint8OfNatTyOk`**. -/
theorem uint8OfNatTyOk_spec (s₀ : AState) (oc : Option IConstantInfo)
    (oc' : Option ConstantInfo) (hok : CheckOK eager env fe s₀)
    (hrel : OptCI s₀.store oc oc') :
    ⦃fun s => s = s₀⦄ ConRon.Arena.uint8OfNatTyOk oc
    ⦃fun b s' => CheckOK eager env fe s' ∧ Ext s₀.store s'.store ∧
        s'.pins = s₀.pins ∧ b = ConLeche.uint8OfNatTyOk oc'; ⊤⦄ := by
  sym only [bridge_grind, uint8OfNatTyOk_eq, Option.getD_some] =>
    vcgen [ConRon.Arena.uint8OfNatTyOk, ConRon.Arena.pinNat, ConRon.Arena.pinUInt8,
      ConRon.Arena.arrowConsts,
      pinAt_specE, constE_specA (eager := eager) (env := env) (fe := fe),
      internE_specC (eager := eager) (env := env) (fe := fe)] <;> finish

/-- con-leche: ConLeche/Kernel/CoreDefs.lean:452-457 charOfNatOk — as `defnLpFreeOn`. -/
theorem charOfNatOk_eq (oc : Option ConstantInfo) :
    ConLeche.charOfNatOk oc =
      defnLpFreeOn oc (.forallE (.const ConLeche.natName []) (.const ConLeche.charName [])) := by
  rcases oc with _ | c
  · rfl
  · cases c <;> rfl

/-- con-leche: ConLeche/Kernel/CoreDefs.lean:452-457 charOfNatOk — **THEOREM 1 for
`charOfNatOk`**. -/
theorem charOfNatOk_spec (s₀ : AState) (oc : Option IConstantInfo)
    (oc' : Option ConstantInfo) (hok : CheckOK eager env fe s₀)
    (hrel : OptCI s₀.store oc oc') :
    ⦃fun s => s = s₀⦄ ConRon.Arena.charOfNatOk oc
    ⦃fun b s' => CheckOK eager env fe s' ∧ Ext s₀.store s'.store ∧
        s'.pins = s₀.pins ∧ b = ConLeche.charOfNatOk oc'; ⊤⦄ := by
  sym only [bridge_grind, charOfNatOk_eq, Option.getD_some] =>
    vcgen [ConRon.Arena.charOfNatOk, ConRon.Arena.pinNat, ConRon.Arena.pinChar,
      ConRon.Arena.arrowConsts,
      pinAt_specE, constE_specA (eager := eager) (env := env) (fe := fe),
      internE_specC (eager := eager) (env := env) (fe := fe)] <;> finish

/-- con-leche: ConLeche/Kernel/CoreDefs.lean:459-464 stringOfListOk — as `defnLpFreeOn`. -/
theorem stringOfListOk_eq (oc : Option ConstantInfo) :
    ConLeche.stringOfListOk oc =
      defnLpFreeOn oc (.forallE (.app (.const ConLeche.listName [.zero])
        (.const ConLeche.charName [])) (.const ConLeche.stringName [])) := by
  rcases oc with _ | c
  · rfl
  · cases c <;> rfl

/-- con-leche: ConLeche/Kernel/CoreDefs.lean:459-464 stringOfListOk — **THEOREM 1 for
`stringOfListOk`**. -/
theorem stringOfListOk_spec (s₀ : AState) (oc : Option IConstantInfo)
    (oc' : Option ConstantInfo) (hok : CheckOK eager env fe s₀)
    (hrel : OptCI s₀.store oc oc') :
    ⦃fun s => s = s₀⦄ ConRon.Arena.stringOfListOk oc
    ⦃fun b s' => CheckOK eager env fe s' ∧ Ext s₀.store s'.store ∧
        s'.pins = s₀.pins ∧ b = ConLeche.stringOfListOk oc'; ⊤⦄ := by
  sym only [bridge_grind, denoteLsView_eq, ConRon.Arena.denoteLList, ← lsViewOK_single,
      viewOK_const_of_denote, stringOfListOk_eq, Option.getD_some] =>
    vcgen [ConRon.Arena.stringOfListOk, ConRon.Arena.listCharTy, ConRon.Arena.pinList,
      ConRon.Arena.pinChar, ConRon.Arena.pinString, ConRon.Arena.constEZero,
      ConRon.Arena.zeroLevel,
      pinAt_specE, constE_specA (eager := eager) (env := env) (fe := fe),
      internLsNode_okS (eager := eager) (env := env) (fe := fe),
      internE_specC (eager := eager) (env := env) (fe := fe)] <;>
    -- `gen := 16`, `ematch := 10`: the comparand's nodes' denotations carried along the
    -- interns' extension chain to the last store
    finish (gen := 16) (ematch := 10)

/-- con-leche: ConLeche/Kernel/CoreDefs.lean:566-579 arrayMkTyOk — the one type its pattern
accepts, `∀ (α : Type p) (toList : List.{p} α), Array.{p} α`. -/
@[expose] def arrayMkTy (P : ConLeche.Name) : Expr :=
  .forallE (.sort (.succ (.param P)))
    (.forallE (.app (.const ConLeche.listName [.param P]) (.bvar 0))
      (.app (.const ConLeche.arrayName [.param P]) (.bvar 1)))

/-- con-leche: ConLeche/Kernel/CoreDefs.lean:566-579 arrayMkTyOk — at one level parameter,
its pattern match as an equality with `arrayMkTy`. -/
theorem arrayMkTyOk_eq {c : ConstantInfo} {P : ConLeche.Name}
    (h : c.toConstantVal.levelParams = [P]) :
    ConLeche.arrayMkTyOk (some c) = (c.toConstantVal.type == arrayMkTy P) := by
  simp only [ConLeche.arrayMkTyOk, h]
  split
  · next heq =>
    rw [heq, Bool.eq_iff_iff]; simp only [arrayMkTy]; simp
    exact ⟨fun ⟨⟨⟨⟨a, b⟩, c⟩, d⟩, e⟩ => ⟨a, ⟨b, d⟩, c, e⟩,
      fun ⟨a, ⟨b, d⟩, c, e⟩ => ⟨⟨⟨⟨a, b⟩, c⟩, d⟩, e⟩⟩
  · next h =>
    symm; rw [beq_eq_false_iff_ne]; intro he; exact h _ _ _ _ _ he

/-- con-leche: ConLeche/Kernel/CoreDefs.lean:566-579 arrayMkTyOk — at a constant that does
not have exactly one level parameter. -/
theorem arrayMkTyOk_not_single {c : ConstantInfo}
    (hl : ∀ P, c.toConstantVal.levelParams ≠ [P]) : ConLeche.arrayMkTyOk (some c) = false := by
  rcases h : c.toConstantVal.levelParams with _ | ⟨p, _ | ⟨q, rest⟩⟩
  · simp [ConLeche.arrayMkTyOk, h]
  · exact absurd h (hl p)
  · simp [ConLeche.arrayMkTyOk, h]

/-- con-leche: none — `internLNode (.succ u)`'s precondition, at a denoting level. -/
theorem lviewOK_succ_of {st : EStore} {u : LIdx} (h : (denoteL st.ls u).isSome = true) :
    st.ls.ViewOK (.succ u) := by
  obtain ⟨l, hl⟩ := Option.isSome_iff_exists.mp h
  obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp (lview_isSome_of_denote hl)
  exact lviewOK_succ hw

/-- con-leche: none — two denoting handles compare as their denotations. -/
theorem beq_denote_getD {st : EStore} (hwf : StoreWF st) {i j : EIdx}
    (hi : (denoteE st i).isSome = true) (hj : (denoteE st j).isSome = true) :
    (i == j) = ((denoteE st i).getD default == (denoteE st j).getD default) := by
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp hi
  obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp hj
  rw [hx, hy, Option.getD_some, Option.getD_some]
  exact beq_of_denoteE hwf hx hy

/-- con-leche: ConLeche/Kernel/CoreDefs.lean:566-579 arrayMkTyOk — the twin's comparand,
`arrayMkTy` interned at the level parameter's handle (the `[p]` arm's interns, before
its one comparison). -/
def arrayMkTyE (p : NIdx) : AM EIdx := do
  let pl ← internLNode (.param p)
  let sp ← internLNode (.succ pl)
  let sort ← internE (.sort sp)
  let ps ← internLsNode [pl]
  let li ← pinList
  let lc ← internE (.const li ps)
  let ai ← pinArray
  let ac ← internE (.const ai ps)
  let b0 ← internE (.bvar 0)
  let b1 ← internE (.bvar 1)
  let dom ← internE (.app lc b0)
  let cod ← internE (.app ac b1)
  let inner ← internE (.forallE dom cod)
  internE (.forallE sort inner)

/-- con-leche: ConLeche/Kernel/CoreDefs.lean:566-579 arrayMkTyOk — the twin as the
comparand's interning, then one comparison. -/
theorem arrayMkTyOk_split (ci : IConstantInfo) :
    ConRon.Arena.arrayMkTyOk (some ci) =
      (match ci.toConstantVal.levelParams with
       | [p] => do
         let t ← arrayMkTyE p
         pure (ci.toConstantVal.type == t)
       | _ => pure false) := by
  rcases h : ci.toConstantVal.levelParams with _ | ⟨p, _ | ⟨q, r⟩⟩ <;>
    simp [ConRon.Arena.arrayMkTyOk, arrayMkTyE, h, bind_assoc]

/-- con-leche: ConLeche/Kernel/CoreDefs.lean:566-579 arrayMkTyOk — the comparand's interning
denotes `arrayMkTy`. -/
theorem arrayMkTyE_spec (s₀ : AState) (p : NIdx) (P : ConLeche.Name)
    (hok : CheckOK eager env fe s₀) (hdp : denoteN s₀.store.ns p = some P) :
    ⦃fun s => s = s₀⦄ arrayMkTyE p
    ⦃fun t s' => CheckOK eager env fe s' ∧ Ext s₀.store s'.store ∧
        s'.pins = s₀.pins ∧ denoteE s'.store t = some (arrayMkTy P); ⊤⦄ := by
  sym only [bridge_grind, arrayMkTy, denoteLsView_eq, ConRon.Arena.denoteLList,
      ← lsViewOK_single, viewOK_const_of_denote, lviewOK_param hdp, ← lviewOK_succ_of,
      → denoteLView_param_ofE] =>
    vcgen [arrayMkTyE, ConRon.Arena.pinList, ConRon.Arena.pinArray, pinAt_specE,
      internLNode_okS (eager := eager) (env := env) (fe := fe),
      internLsNode_okS (eager := eager) (env := env) (fe := fe),
      internE_specC (eager := eager) (env := env) (fe := fe)] <;>
    -- `gen := 16`, `ematch := 10`: fourteen interns, each node's denotation carried along
    -- the extension chain to the last store
    finish (gen := 16) (ematch := 10)

/-- con-leche: ConLeche/Kernel/CoreDefs.lean:566-579 arrayMkTyOk — **THEOREM 1 for
`arrayMkTyOk`**: at one level parameter the twin interns `arrayMkTy` and compares the
stored type with it. -/
theorem arrayMkTyOk_spec (s₀ : AState) (oc : Option IConstantInfo)
    (oc' : Option ConstantInfo) (hok : CheckOK eager env fe s₀)
    (hrel : OptCI s₀.store oc oc') :
    ⦃fun s => s = s₀⦄ ConRon.Arena.arrayMkTyOk oc
    ⦃fun b s' => CheckOK eager env fe s' ∧ Ext s₀.store s'.store ∧
        s'.pins = s₀.pins ∧ b = ConLeche.arrayMkTyOk oc'; ⊤⦄ := by
  cases oc with
  | none =>
    sym only [bridge_grind, ConLeche.arrayMkTyOk] =>
      vcgen [ConRon.Arena.arrayMkTyOk] <;> finish
  | some ci =>
    obtain ⟨c, hci, rfl⟩ := hrel
    rw [arrayMkTyOk_split]
    have hlp := denoteCV_lps (denoteCI_toConstantVal hci)
    have hty := denoteCV_type (denoteCI_toConstantVal hci)
    generalize ci.toConstantVal = cv at hlp hty ⊢
    split
    case h_2 hnotsingle =>
      exact triple_pureS ⟨hok, (Ext.refl _), rfl,
        (arrayMkTyOk_not_single (denoteNList_not_single hlp hnotsingle)).symm⟩
    case' h_1 p hsingle => skip
    rw [hsingle] at hlp
    obtain ⟨P, hP, hdp⟩ := denoteNList_single hlp
    rw [arrayMkTyOk_eq hP]
    refine triple_seq (arrayMkTyE_spec s₀ p P hok hdp) ?_
    rintro t s1 ⟨hok1, hx1, hp1, ht⟩
    exact triple_pureS ⟨hok1, hx1, hp1,
      beq_of_denoteE hok1.state.wf (denote_ext hty hx1) ht⟩

/-! ## 6. `strLitStored` -/

/-! ## 7. The axiom census -/

section Census

#print axioms cvFieldsAt
#print axioms stringTyOk_spec
#print axioms charTyOk_spec
#print axioms listTyOk_spec
#print axioms listNilTyOk_spec
#print axioms listConsTyOk_spec
#print axioms charOfNatOk_spec
#print axioms stringOfListOk_spec
#print axioms isValidUTF8TyOk_spec
#print axioms stringOfByteArrayTyOk_spec
#print axioms byteArrayTyOk_spec
#print axioms uint8TyOk_spec
#print axioms arrayTyOk_spec
#print axioms byteArrayMkTyOk_spec
#print axioms uint8OfNatTyOk_spec
#print axioms arrayMkTyE_spec
#print axioms arrayMkTyOk_spec

end Census

end ConRon.Bridge.Core
