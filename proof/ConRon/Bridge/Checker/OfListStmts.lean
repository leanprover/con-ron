/-
# `ConRon.Bridge.Checker.OfListStmts` — the old string-literal rule's certificate statements

Theorem 1 of the twin's builders of `String.ofList`'s and `Char.ofNat`'s pinned
certificate statements (con-leche's `ofListCertStmts`, `charOfNatCertStmts`,
`ofListCertStmtsAt`, task #662): the interned telescopes denote con-leche's.  The
pieces they share with the UTF-8 certificates are `Bridge/Checker/StrCertStmts.lean`'s,
the code point (`charCode_spec`) `Bridge/Checker/ByteOpCore.lean`'s.  A telescope
statement list denotes through `denoteTele`; `Bridge/Checker/OfList.lean`'s loop reads it
as `StmtsDenote` (`stmtsDenote_of_denoteTele`).
-/
module

public import ConRon.Bridge.Checker.StrCertStmts
public import ConRon.Bridge.Checker.DivMod
import ConRon.Bridge.Checker.ByteOpCore
import ConRon.Bridge.Core.Walks.Cached
import ConRon.Bridge.Core.Walks.StrLit
import ConRon.Bridge.SpecsL
import ConRon.Bridge.Specs
import ConRon.Bridge.GrindAttr
import ConRon.Bridge.ExprOps.Subst
import ConRon.Bridge.Core.Memo

public section

namespace ConRon.Bridge.Core

set_option autoImplicit false
set_option experimental.vcgen true

open ConLeche ConRon.Arena ConRon.Bridge Std.WP
open scoped Lean.Order

variable {eager : Bool} {env : Env} {fe : IFEnv}

attribute [local bridge_grind =] denoteEView_fvar_eq optFVar_some
attribute [local bridge_grind ←] viewOK_fvar
attribute [local bridge_grind →] opt2_isSome_inv

/-! ## The pure side: con-leche's `let`s, named -/

/-- con-leche: ConLeche/Kernel/Checker.lean:575-622 ofListCertStmts — `String.ofByteArray
⟨⟨bs⟩⟩ h`. -/
@[expose] def ofBAE (bs h : Expr) : Expr :=
  .app (.app (.const ConLeche.stringOfByteArrayName []) (ConLeche.byteArrayOfList bs)) h

/-- con-leche: ConLeche/Kernel/Checker.lean:575-622 ofListCertStmts — `eqS a b`. -/
@[expose] def eqStrE (a b : Expr) : Expr :=
  .app (.app (.app (.const ConLeche.eqName [.succ .zero]) (.const ConLeche.stringName [])) a) b

/-- con-leche: ConLeche/Kernel/Checker.lean:575-622 ofListCertStmts — `charTy`. -/
@[expose] def charTyE : Expr := .const ConLeche.charName []

/-- con-leche: ConLeche/Kernel/Checker.lean:575-622 ofListCertStmts — `c := fvar 0`. -/
@[expose] def olCE : Expr := .fvar 0 charTyE

/-- con-leche: ConLeche/Kernel/Checker.lean:575-622 ofListCertStmts — `l := fvar 1`. -/
@[expose] def olLE : Expr := .fvar 1 ConLeche.listCharTy

/-- con-leche: ConLeche/Kernel/Checker.lean:575-622 ofListCertStmts — `t := fvar 2`. -/
@[expose] def olTE : Expr := .fvar 2 listU8TyE

/-- con-leche: ConLeche/Kernel/Checker.lean:575-622 ofListCertStmts — `heq`, over the
term `V` standing for `String.ofList`. -/
@[expose] def olHeqE (V : Expr) : Expr :=
  eqStrE (.app V olLE) (ofBAE olTE (.fvar 3 (utf8ValidE olTE)))

/-- con-leche: ConLeche/Kernel/Checker.lean:575-622 ofListCertStmts — `c :: l`. -/
@[expose] def olConsE : Expr :=
  .app (.app (.app (.const ConLeche.listConsName [.zero]) charTyE) olCE) olLE

/-- con-leche: ConLeche/Kernel/Checker.lean:575-622 ofListCertStmts — `step hyps bs`. -/
@[expose] def ofListStepE (V : Expr) (hyps bs : List Expr) : List Expr × Expr :=
  ([charTyE, ConLeche.listCharTy, listU8TyE, utf8ValidE olTE, olHeqE V] ++ hyps ++
      [utf8ValidE (bytesOntoE bs olTE)],
    eqStrE (.app V olConsE)
      (ofBAE (bytesOntoE bs olTE) (.fvar (5 + hyps.length) (utf8ValidE (bytesOntoE bs olTE)))))

/-- con-leche: ConLeche/Kernel/Checker.lean:575-622 ofListCertStmts — the range
statements onto `out`. -/
@[expose] def ofListStepsGoE (V : Expr) :
    List (List Expr × Expr) → List (List Expr × List Expr) → List (List Expr × Expr)
  | out, [] => out
  | out, (hs, bs) :: rest => ofListStepsGoE V (out ++ [ofListStepE V hs bs]) rest

@[bridge_grind =] theorem ofListStepsGoE_nil (V : Expr) (out : List (List Expr × Expr)) :
    ofListStepsGoE V out [] = out := rfl

@[bridge_grind =] theorem ofListStepsGoE_cons (V : Expr) (out : List (List Expr × Expr))
    (hs bs : List Expr) (rest : List (List Expr × List Expr)) :
    ofListStepsGoE V out ((hs, bs) :: rest) =
      ofListStepsGoE V (out ++ [ofListStepE V hs bs]) rest := rfl

/-- con-leche: ConLeche/Kernel/Checker.lean:575-622 ofListCertStmts — the empty list's
statement. -/
@[expose] def ofListFirstE (V : Expr) : List Expr × Expr :=
  ([utf8ValidE ConLeche.byteListNil],
    eqStrE (.app V (.app (.const ConLeche.listNilName [.zero]) charTyE))
      (ofBAE ConLeche.byteListNil (.fvar 0 (utf8ValidE ConLeche.byteListNil))))

/-- con-leche: ConLeche/Kernel/Checker.lean:575-622 ofListCertStmts — con-leche's six
statements, in the twin's factoring. -/
theorem ofListCertStmts_eq (V : Expr) :
    ConLeche.ofListCertStmts V =
      ofListStepsGoE V [ofListFirstE V] (utf8RangesE (ConLeche.charCode olCE)) := by
  rfl

/-! ## Telescope statement lists, denoted -/

/-- con-leche: none — one telescope statement's denotation. -/
@[expose] def denoteTeleOne (st : EStore) (p : List EIdx × EIdx) : Option (List Expr × Expr) :=
  opt2 Prod.mk (Frontend.denoteEList st p.1) (denoteE st p.2)

@[bridge_grind =] theorem denoteTeleOne_eq (st : EStore) (hs : List EIdx) (c : EIdx) :
    denoteTeleOne st (hs, c) = opt2 Prod.mk (Frontend.denoteEList st hs) (denoteE st c) := rfl

/-- con-leche: none — a telescope statement list's denotation. -/
@[expose] def denoteTele (st : EStore) :
    List (List EIdx × EIdx) → Option (List (List Expr × Expr))
  | [] => some []
  | a :: t => opt2 List.cons (denoteTeleOne st a) (denoteTele st t)

@[bridge_grind =] theorem denoteTele_nil_eq (st : EStore) : denoteTele st [] = some [] := rfl

@[bridge_grind =] theorem denoteTele_cons_eq (st : EStore) (a : List EIdx × EIdx)
    (t : List (List EIdx × EIdx)) :
    denoteTele st (a :: t) = opt2 List.cons (denoteTeleOne st a) (denoteTele st t) := rfl

/-- con-leche: none — a telescope list extended at the END denotes its denotation's
`concat`. -/
@[bridge_grind =] theorem denoteTele_concat_eq (st : EStore) (a : List EIdx × EIdx) :
    ∀ rs : List (List EIdx × EIdx), denoteTele st (rs ++ [a]) =
      opt2 List.concat (denoteTele st rs) (denoteTeleOne st a)
  | [] => by
    simp only [List.nil_append, denoteTele, opt2]
    cases denoteTeleOne st a <;> rfl
  | j :: js => by
    simp only [List.cons_append, denoteTele, denoteTele_concat_eq st a js, opt2]
    cases denoteTeleOne st j <;> cases denoteTele st js <;> cases denoteTeleOne st a <;> rfl

theorem denoteTeleOne_ext {st st' : EStore} (hx : Ext st st') (a : List EIdx × EIdx)
    (x : List Expr × Expr) (h : denoteTeleOne st a = some x) : denoteTeleOne st' a = some x := by
  obtain ⟨hs, c⟩ := a
  simp only [denoteTeleOne, opt2_eq_some_iff] at h ⊢
  obtain ⟨u, w, hu, hw, rfl⟩ := h
  exact ⟨u, w, denoteEList_ext hx _ _ hu, denote_ext hw hx, rfl⟩

theorem denoteTele_ext {st st' : EStore} (hx : Ext st st') :
    ∀ (l : List (List EIdx × EIdx)) (x : List (List Expr × Expr)),
      denoteTele st l = some x → denoteTele st' l = some x := by
  intro l
  induction l with
  | nil => intro x h; exact h
  | cons p t ih =>
    intro x hd
    simp only [denoteTele, opt2_eq_some_iff] at hd ⊢
    obtain ⟨a, b, ha, hb, rfl⟩ := hd
    exact ⟨a, b, denoteTeleOne_ext hx _ _ ha, ih b hb, rfl⟩

/-- con-leche: none — `denote_le` for a telescope list. -/
theorem denoteTele_le {st st' : EStore} {l : List (List EIdx × EIdx)} (hx : st ≤ st')
    (hd : denoteTele st l ≠ none) : denoteTele st' l = denoteTele st l := by
  obtain ⟨xs, h⟩ := Option.ne_none_iff_exists'.mp hd
  rw [h]; exact denoteTele_ext hx _ _ h
grind_pattern [bridge_grind] denoteTele_le => st ≤ st', denoteTele st l

@[bridge_grind →] theorem denoteTele_some_of_isSome {st : EStore}
    {l : List (List EIdx × EIdx)}
    (h : (denoteTele st l).isSome = true) : ∃ x, denoteTele st l = some x :=
  Option.isSome_iff_exists.mp h

/-- con-leche: none — a denoting handle list has its denotation's length (for
`grind`: a statement's binder index `5 + hyps.length`). -/
theorem denoteEList_length_eq {st : EStore} {l : List EIdx} {es : List Expr}
    (h : Frontend.denoteEList st l = some es) : l.length = es.length :=
  (ExprOps.denoteEList_length l es h).symm

/-! ## The builders -/

/-- con-leche: ConLeche/Kernel/CoreDefs.lean:449-450 listCharTy — **THEOREM 1 for
`listCharTy`**. -/
theorem listCharTy_spec (s₀ : AState)
    (hok : CheckOK eager env fe s₀) :
    ⦃fun s => s = s₀⦄ ConRon.Arena.listCharTy
    ⦃fun r s' => CheckOK eager env fe s' ∧ Ext s₀.store s'.store ∧
        s'.pins = s₀.pins ∧ denoteE s'.store r = some ConLeche.listCharTy; ⊤⦄ := by
  sym only [bridge_grind, ConLeche.listCharTy, Option.getD_some, denoteLsView_eq,
      ConRon.Arena.denoteLList, ← lsViewOK_single, viewOK_const_of_denote] =>
    vcgen [ConRon.Arena.listCharTy, ConRon.Arena.pinChar, ConRon.Arena.pinList,
      ConRon.Arena.constEZero, ConRon.Arena.zeroLevel, pinAt_specE,
      constE_specA (eager := eager) (env := env) (fe := fe),
      internLsNode_okS (eager := eager) (env := env) (fe := fe),
      internE_specC (eager := eager) (env := env) (fe := fe)] <;>
    -- `gen := 16`, `ematch := 10`: the nodes' denotations carried along the interns'
    -- extension chain to the last store
    finish (gen := 16) (ematch := 10)

/-- con-leche: ConLeche/Kernel/Checker.lean:575-622 ofListCertStmts — **THEOREM 1 for
`ofBA`**. -/
theorem ofBA_spec (s₀ : AState) (bs h : EIdx) (hok : CheckOK eager env fe s₀)
    (hbs : (denoteE s₀.store bs).isSome = true) (hh : (denoteE s₀.store h).isSome = true) :
    ⦃fun s => s = s₀⦄ ConRon.Arena.ofBA bs h
    ⦃fun r s' => CheckOK eager env fe s' ∧ Ext s₀.store s'.store ∧
        s'.pins = s₀.pins ∧
        denoteE s'.store r = opt2 ofBAE (denoteE s₀.store bs) (denoteE s₀.store h); ⊤⦄ := by
  sym only [bridge_grind, ofBAE] =>
    vcgen [ConRon.Arena.ofBA, ConRon.Arena.pinStringOfByteArray, pinAt_specE,
      byteArrayOfList_spec (eager := eager) (env := env) (fe := fe),
      natAp2_spec (eager := eager) (env := env) (fe := fe)] <;> finish

/-- con-leche: ConLeche/Kernel/Checker.lean:575-622 ofListCertStmts — **THEOREM 1 for
`eqStr`**. -/
theorem eqStr_spec (s₀ : AState) (a b : EIdx) (hok : CheckOK eager env fe s₀)
    (ha : (denoteE s₀.store a).isSome = true) (hb : (denoteE s₀.store b).isSome = true) :
    ⦃fun s => s = s₀⦄ ConRon.Arena.eqStr a b
    ⦃fun r s' => CheckOK eager env fe s' ∧ Ext s₀.store s'.store ∧
        s'.pins = s₀.pins ∧
        denoteE s'.store r = opt2 eqStrE (denoteE s₀.store a) (denoteE s₀.store b); ⊤⦄ := by
  sym only [bridge_grind, eqStrE] =>
    vcgen [ConRon.Arena.eqStr, ConRon.Arena.pinString, pinAt_specE,
      constE_specA (eager := eager) (env := env) (fe := fe),
      eqAt1_spec (eager := eager) (env := env) (fe := fe)] <;>
    -- `gen := 16`, `ematch := 10`: the nodes' denotations carried along the interns'
    -- extension chain to the last store
    finish (gen := 16) (ematch := 10)

/-- con-leche: ConLeche/Kernel/Checker.lean:575-622 ofListCertStmts — the context's
nine handles denote con-leche's `let`s, over the term `V` standing for
`String.ofList`. -/
@[expose] def OfListCtxOK (st : EStore) (V : Expr) (cx : OfListCtxA) : Prop :=
  denoteE st cx.charTy = some charTyE ∧ denoteE st cx.listChar = some ConLeche.listCharTy ∧
  denoteE st cx.listU8 = some listU8TyE ∧ denoteE st cx.c = some olCE ∧
  denoteE st cx.n = some (ConLeche.charCode olCE) ∧ denoteE st cx.l = some olLE ∧
  denoteE st cx.t = some olTE ∧ denoteE st cx.validT = some (utf8ValidE olTE) ∧
  denoteE st cx.heq = some (olHeqE V)

/-- con-leche: none — the context's denotations survive an arena extension. -/
theorem OfListCtxOK.le {st st' : EStore} {V : Expr} {cx : OfListCtxA} (hx : st ≤ st')
    (h : OfListCtxOK st V cx) : OfListCtxOK st' V cx := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  exact ⟨denote_ext h1 hx, denote_ext h2 hx, denote_ext h3 hx, denote_ext h4 hx,
    denote_ext h5 hx, denote_ext h6 hx, denote_ext h7 hx, denote_ext h8 hx, denote_ext h9 hx⟩
grind_pattern [bridge_grind] OfListCtxOK.le => st ≤ st', OfListCtxOK st V cx

/-- con-leche: ConLeche/Kernel/Checker.lean:575-622 ofListCertStmts — **THEOREM 1 for
`ofListCtx`**: the `let` prefix. -/
theorem ofListCtx_spec (s₀ : AState) (ofl : EIdx) (V : Expr) (hok : CheckOK eager env fe s₀)
    (hV : denoteE s₀.store ofl = some V) :
    ⦃fun s => s = s₀⦄ ConRon.Arena.ofListCtx ofl
    ⦃fun r s' => CheckOK eager env fe s' ∧ Ext s₀.store s'.store ∧
        s'.pins = s₀.pins ∧ OfListCtxOK s'.store V r; ⊤⦄ := by
  sym only [bridge_grind, OfListCtxOK, charTyE, olCE, olLE, olTE, olHeqE, eqStrE, ofBAE] =>
    vcgen [ConRon.Arena.ofListCtx, ConRon.Arena.pinChar, pinAt_specE,
      constE_specA (eager := eager) (env := env) (fe := fe),
      internE_specC (eager := eager) (env := env) (fe := fe),
      charCode_spec (eager := eager) (env := env) (fe := fe),
      listCharTy_spec (eager := eager) (env := env) (fe := fe),
      listU8Ty_spec (eager := eager) (env := env) (fe := fe),
      utf8Valid_spec (eager := eager) (env := env) (fe := fe),
      ofBA_spec (eager := eager) (env := env) (fe := fe),
      eqStr_spec (eager := eager) (env := env) (fe := fe)] <;>
    -- `gen := 16`, `ematch := 10`: nine handles' denotations carried along the interns'
    -- extension chain to the last store
    finish (gen := 16) (ematch := 10)

/-- con-leche: ConLeche/Kernel/Checker.lean:575-622 ofListCertStmts — **THEOREM 1 for
`ofListStep`**: one range's statement. -/
theorem ofListStep_spec (s₀ : AState) (ofl : EIdx) (V : Expr) (cx : OfListCtxA)
    (hyps bs : List EIdx) (Hs Bs : List Expr) (hok : CheckOK eager env fe s₀)
    (hV : denoteE s₀.store ofl = some V) (hcx : OfListCtxOK s₀.store V cx)
    (hhs : Frontend.denoteEList s₀.store hyps = some Hs)
    (hbs : Frontend.denoteEList s₀.store bs = some Bs) :
    ⦃fun s => s = s₀⦄ ConRon.Arena.ofListStep ofl cx hyps bs
    ⦃fun r s' => CheckOK eager env fe s' ∧ Ext s₀.store s'.store ∧
        s'.pins = s₀.pins ∧ denoteTeleOne s'.store r = some (ofListStepE V Hs Bs); ⊤⦄ := by
  have hlen : hyps.length = Hs.length := denoteEList_length_eq hhs
  simp only [OfListCtxOK] at hcx
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := hcx
  sym only [bridge_grind, ofListStepE, olConsE, eqStrE, ofBAE, charTyE, olCE, olLE,
      olTE, Option.getD_some, denoteLsView_eq, ConRon.Arena.denoteLList, ← lsViewOK_single,
      viewOK_const_of_denote, denoteEList_append_eq] =>
    vcgen [ConRon.Arena.ofListStep, ConRon.Arena.pinListCons, ConRon.Arena.constEZero,
      ConRon.Arena.zeroLevel, pinAt_specE,
      internLsNode_okS (eager := eager) (env := env) (fe := fe),
      internE_specC (eager := eager) (env := env) (fe := fe),
      bytesOnto_spec (eager := eager) (env := env) (fe := fe),
      utf8Valid_spec (eager := eager) (env := env) (fe := fe),
      ofBA_spec (eager := eager) (env := env) (fe := fe),
      eqStr_spec (eager := eager) (env := env) (fe := fe)] <;>
    -- `gen := 16`, `ematch := 10`: the context's handles' denotations carried along the
    -- interns' extension chain to the last store
    finish (gen := 16) (ematch := 10)

/-- con-leche: ConLeche/Kernel/Checker.lean:575-622 ofListCertStmts — `ofListStep_spec`,
answer-shaped (`opt2` over the handle lists' denotations). -/
theorem ofListStep_specA (s₀ : AState) (ofl : EIdx) (V : Expr) (cx : OfListCtxA)
    (hyps bs : List EIdx) (hok : CheckOK eager env fe s₀)
    (hV : denoteE s₀.store ofl = some V) (hcx : OfListCtxOK s₀.store V cx)
    (hhs : (Frontend.denoteEList s₀.store hyps).isSome = true)
    (hbs : (Frontend.denoteEList s₀.store bs).isSome = true) :
    ⦃fun s => s = s₀⦄ ConRon.Arena.ofListStep ofl cx hyps bs
    ⦃fun r s' => CheckOK eager env fe s' ∧ Ext s₀.store s'.store ∧
        s'.pins = s₀.pins ∧
        denoteTeleOne s'.store r = opt2 (ofListStepE V) (Frontend.denoteEList s₀.store hyps)
          (Frontend.denoteEList s₀.store bs); ⊤⦄ := by
  obtain ⟨Hs, hHs⟩ := Option.isSome_iff_exists.mp hhs
  obtain ⟨Bs, hBs⟩ := Option.isSome_iff_exists.mp hbs
  refine triple_mono (ofListStep_spec s₀ ofl V cx hyps bs Hs Bs hok hV hcx hHs hBs) ?_
  rintro r s' ⟨h1, h2, h3, h4⟩
  exact ⟨h1, h2, h3, by rw [h4, hHs, hBs]; rfl⟩

/-- con-leche: ConLeche/Kernel/Checker.lean:575-622 ofListCertStmts — **THEOREM 1 for
`ofListStepsGo`**: the range statements onto `out`. -/
theorem ofListStepsGo_spec (ofl : EIdx) (V : Expr) (cx : OfListCtxA) :
    ∀ (rest : List (List EIdx × List EIdx)) (out : List (List EIdx × EIdx)) (s₀ : AState),
      CheckOK eager env fe s₀ → denoteE s₀.store ofl = some V → OfListCtxOK s₀.store V cx →
      (denoteTele s₀.store out).isSome = true → (denotePairs s₀.store rest).isSome = true →
      ⦃fun s => s = s₀⦄ ConRon.Arena.ofListStepsGo ofl cx out rest
      ⦃fun r s' => CheckOK eager env fe s' ∧ Ext s₀.store s'.store ∧
          s'.pins = s₀.pins ∧
          denoteTele s'.store r = opt2 (ofListStepsGoE V) (denoteTele s₀.store out)
            (denotePairs s₀.store rest); ⊤⦄ := by
  intro rest
  induction rest with
  | nil =>
    intro out s₀ hok _ _ _ _
    sym only [bridge_grind] =>
      vcgen [ConRon.Arena.ofListStepsGo] <;> finish
  | cons p rest ih =>
    obtain ⟨hs, bs⟩ := p
    intro out s₀ hok hV hcx hout hrest
    sym only [bridge_grind] =>
      vcgen [ConRon.Arena.ofListStepsGo, ih,
        ofListStep_specA (eager := eager) (env := env) (fe := fe) (V := V)] <;> finish

/-- con-leche: ConLeche/Kernel/Checker.lean:575-622 ofListCertStmts — **THEOREM 1 for
`ofListCertStmts`**: the interned statements denote con-leche's, over the term `V`
standing for `String.ofList`. -/
theorem ofListCertStmts_spec (s₀ : AState) (ofl : EIdx) (V : Expr)
    (hok : CheckOK eager env fe s₀) (hV : denoteE s₀.store ofl = some V) :
    ⦃fun s => s = s₀⦄ ConRon.Arena.ofListCertStmts ofl
    ⦃fun r s' => CheckOK eager env fe s' ∧ Ext s₀.store s'.store ∧
        s'.pins = s₀.pins ∧ denoteTele s'.store r = some (ConLeche.ofListCertStmts V); ⊤⦄ := by
  sym only [bridge_grind, ofListCertStmts_eq, ofListFirstE, OfListCtxOK, eqStrE, ofBAE,
      charTyE, Option.getD_some, denoteLsView_eq, ConRon.Arena.denoteLList,
      ← lsViewOK_single, viewOK_const_of_denote] =>
    vcgen [ConRon.Arena.ofListCertStmts, ConRon.Arena.ofListSteps, ConRon.Arena.pinListNil,
      ConRon.Arena.constEZero, ConRon.Arena.zeroLevel, pinAt_specE,
      internLsNode_okS (eager := eager) (env := env) (fe := fe),
      internE_specC (eager := eager) (env := env) (fe := fe),
      ofListCtx_spec (eager := eager) (env := env) (fe := fe) (V := V),
      byteListNil_spec (eager := eager) (env := env) (fe := fe),
      utf8Valid_spec (eager := eager) (env := env) (fe := fe),
      ofBA_spec (eager := eager) (env := env) (fe := fe),
      eqStr_spec (eager := eager) (env := env) (fe := fe),
      utf8Ranges_spec (eager := eager) (env := env) (fe := fe),
      ofListStepsGo_spec (eager := eager) (env := env) (fe := fe) (V := V)] <;>
    -- `gen := 16`, `ematch := 10`: the first statement's parts carried along the
    -- interns' extension chain to the steps
    finish (gen := 16) (ematch := 10)

/-- con-leche: ConLeche/Kernel/Checker.lean:624-638 charOfNatCertStmts — **THEOREM 1 for
`charOfNatCertStmts`**, over the term `V` standing for `Char.ofNat`. -/
theorem charOfNatCertStmts_spec (s₀ : AState) (ofn : EIdx) (V : Expr)
    (hok : CheckOK eager env fe s₀) (hV : denoteE s₀.store ofn = some V) :
    ⦃fun s => s = s₀⦄ ConRon.Arena.charOfNatCertStmts ofn
    ⦃fun r s' => CheckOK eager env fe s' ∧ Ext s₀.store s'.store ∧
        s'.pins = s₀.pins ∧ denoteTele s'.store r = some (ConLeche.charOfNatCertStmts V); ⊤⦄ := by
  sym only [bridge_grind, ConLeche.charOfNatCertStmts, leqE, geqE, bleTrueE, litKE] =>
    vcgen [ConRon.Arena.charOfNatCertStmts, ConRon.Arena.pinNat, pinAt_specE,
      constE_specA (eager := eager) (env := env) (fe := fe),
      internE_specC (eager := eager) (env := env) (fe := fe),
      charCode_spec (eager := eager) (env := env) (fe := fe),
      eqAt1_spec (eager := eager) (env := env) (fe := fe),
      utf8Leq_spec (eager := eager) (env := env) (fe := fe),
      utf8Geq_spec (eager := eager) (env := env) (fe := fe)] <;>
    -- `gen := 16`, `ematch := 10`: the code point and the bounds carried along the
    -- interns' extension chain to the last store
    finish (gen := 16) (ematch := 10)

end ConRon.Bridge.Core

namespace ConRon.Bridge

open ConLeche ConRon.Arena ConRon.Bridge.Core

/-- con-leche: none — a denoting telescope list is `StmtsDenote`'s pairing. -/
theorem stmtsDenote_of_denoteTele {st : EStore} :
    ∀ (l : List (List EIdx × EIdx)) (x : List (List Expr × Expr)),
      Core.denoteTele st l = some x → StmtsDenote st l x := by
  intro l
  induction l with
  | nil =>
    intro x h
    simp only [Core.denoteTele, Option.some.injEq] at h
    subst h; trivial
  | cons p t ih =>
    intro x h
    obtain ⟨hs, c⟩ := p
    simp only [Core.denoteTele, Core.denoteTeleOne, opt2_eq_some_iff] at h
    obtain ⟨a, b, ⟨u, w, hu, hw, rfl⟩, hb, rfl⟩ := h
    exact ⟨hu, hw, ih b hb⟩

end ConRon.Bridge
