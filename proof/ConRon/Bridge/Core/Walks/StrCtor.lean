/-
# `ConRon.Bridge.Core.Walks.StrCtor` — the literals' built forms

`strLitOfList` (`Arena/Core.lean`) builds the `String.ofList (List.cons … (List.nil
Char))` spine of a string literal in the store; con-leche's `strLitOfList`
(`Kernel/CoreDefs.lean:432-440`, official v4.36's `string_lit_to_constructor`) is the
same term as a `foldr`.  One walk reads it: `lazyDeltaStep`'s old string-literal rule
(`strOfListExpand`, con-leche task #662).  `byteLitData` builds a byte array literal's
field the same way (`byteLitConsSpine`), the reduct of its projection (`litProj?`).  Each
is a postcondition built by a RECURSION of interns, which is why they are a module of
their own.

The recursion is `sym only [bridge_grind, …] => vcgen [strLitConsSpine, ih,
internE_specC] <;> finish` per list cell (`strSpineE_nil`/`_cons`); the
walk itself is staged over its sixteen calls.
-/
module

import ConRon.Bridge.Core.Walks.Nat
import ConRon.Bridge.Core.Walks.StrLit
import ConRon.Bridge.SpecsL
import ConRon.Bridge.Core.Memo
public import ConLeche.Verify.Shift
import ConRon.Bridge.Specs
import ConRon.Bridge.GrindAttr
public import ConRon.Bridge.StateOK
public import ConRon.Arena.Core

public section

namespace ConRon.Bridge.Core

set_option autoImplicit false
set_option experimental.vcgen true
set_option maxHeartbeats 1000000

open ConLeche ConRon.Arena ConRon.Bridge Std.WP
open scoped Lean.Order

variable {eager : Bool} {env : Env} {fe : IFEnv}

/-- con-leche: none — `internE_spec` at the checker's invariant: an intern
extends the store and leaves caches and pins alone, so `CheckOK` survives. -/
theorem internE_ok_spec (s₀ : AState) (w : ENodeView)
    (hok : CheckOK eager env fe s₀) (hv : s₀.store.ViewOK w) :
    ⦃fun s => s = s₀⦄ internE w
    ⦃fun h s' => CheckOK eager env fe s' ∧ Ext s₀.store s'.store ∧
        s'.pins = s₀.pins ∧ denoteE s'.store h = denoteEView s'.store w; ⊤⦄ :=
  triple_mono (internE_spec s₀ w hok.state.wf hv)
    (fun _ _ ⟨hwf', hx', _, _, _, hc', hp', _, hd⟩ =>
      ⟨hok.mono ⟨hwf'⟩ hx' hc' hp', hx', hp', hd⟩)

/-- con-leche: ConLeche/Kernel/CoreDefs.lean:432-440 strLitOfList — the
`List.cons` spine, as the `foldr` con-leche writes: each character becomes
`List.cons Char (Char.ofNat (lit c))` in front of the rest. -/
@[expose] def strSpineE (cx ox nx : Expr) (cs : List Char) : Expr :=
  cs.foldr (fun c e => .app (.app cx (.app ox (.lit (.natVal c.toNat)))) e) nx

/-- con-leche: ConLeche/Kernel/CoreDefs.lean:432-440 strLitOfList — the
empty spine. -/
theorem strSpineE_nil (cx ox nx : Expr) : strSpineE cx ox nx [] = nx := rfl

/-- con-leche: ConLeche/Kernel/CoreDefs.lean:432-440 strLitOfList — one
character in front of the rest. -/
theorem strSpineE_cons (cx ox nx : Expr) (c : Char) (cs : List Char) :
    strSpineE cx ox nx (c :: cs) =
      .app (.app cx (.app ox (.lit (.natVal c.toNat)))) (strSpineE cx ox nx cs) := rfl

/-- con-leche: ConLeche/Kernel/CoreDefs.lean:432-440 strLitOfList —
**THEOREM 1 for the spine recursion** `strLitConsSpine`: one character per
level, four interns each. -/
theorem strLitConsSpine_spec (cons ofNat nilE : EIdx) (cx ox nx : Expr) :
    ∀ (cs : List Char) (s₀ : AState), CheckOK eager env fe s₀ →
      denoteE s₀.store cons = some cx → denoteE s₀.store ofNat = some ox →
      denoteE s₀.store nilE = some nx →
      ⦃fun s => s = s₀⦄ ConRon.Arena.strLitConsSpine cons ofNat nilE cs
      ⦃fun r s' => CheckOK eager env fe s' ∧ Ext s₀.store s'.store ∧
          s'.pins = s₀.pins ∧
          denoteE s'.store r = some (strSpineE cx ox nx cs); ⊤⦄ := by
  intro cs
  induction cs with
  | nil =>
    intro s₀ hok _ _ hn
    sym only [bridge_grind, strSpineE_nil] =>
      vcgen [ConRon.Arena.strLitConsSpine] <;> finish
  | cons c cs ih =>
    intro s₀ hok hc ho hn
    sym only [bridge_grind, strSpineE_cons] =>
      vcgen [ConRon.Arena.strLitConsSpine, ih,
        internE_specC (eager := eager) (env := env) (fe := fe)] <;> finish

/-- con-leche: ConLeche/Kernel/CoreDefs.lean:432-440 strLitOfList —
**THEOREM 1 for `strLitOfList`**: the handle the twin builds denotes
con-leche's constructor form, staged over the five pins, three `constE`s,
five interns and the spine. -/
theorem strLitOfList_spec (s₀ : AState) (str : String)
    (hok : CheckOK eager env fe s₀) :
    ⦃fun s => s = s₀⦄ ConRon.Arena.strLitOfList str
    ⦃fun r s' => CheckOK eager env fe s' ∧ Ext s₀.store s'.store ∧
        s'.pins = s₀.pins ∧
        denoteE s'.store r = some (ConLeche.strLitOfList str); ⊤⦄ := by
  unfold ConRon.Arena.strLitOfList
  -- the universe list `[0]`
  refine triple_seq (pinZeroLevel_spec s₀ hok.pins) ?_
  rintro z s1 ⟨hs1, hz⟩
  subst s1
  refine triple_seq (internLsNode_spec s₀ [z] hok.state.wf
    (by intro c hc; simp at hc; subst hc
        exact lview_isSome_of_denote hz)) ?_
  rintro zs s2 ⟨hwf2, hx2, _, _, _, _, hc2, hp2, _, hzs⟩
  have hok2 : CheckOK eager env fe s2 := hok.mono ⟨hwf2⟩ hx2 hc2 hp2
  have hzs' : denoteLs s2.store.lss zs = some [Level.zero] := by
    rw [hzs]
    simp only [denoteLsView, denoteLList]
    have hz2 : denoteL s2.store.lss.ls z = some Level.zero := denoteL_ext hz hx2
    simp [hz2, opt2]
  -- `Char`
  refine triple_seq (pinAt_spec s2 PIN_CHAR hok2.pins) ?_
  rintro chN s3 ⟨hs3, hchN⟩
  subst s3
  refine triple_seq (constE_spec s2 chN ConLeche.charName hok2 (hchN _ rfl)) ?_
  rintro chC s4 ⟨hok4, hx4, hp4, hchC⟩
  -- `List.nil.{0} Char`
  refine triple_seq (pinAt_spec s4 PIN_LIST_NIL hok4.pins) ?_
  rintro lnN s5 ⟨hs5, hlnN⟩
  subst s5
  have hzs4 := denoteLs_ext hzs' hx4
  refine triple_seq (internE_ok_spec (eager := eager) (env := env) (fe := fe)
    s4 (.const lnN zs) hok4 (viewOK_const
      (nview_isSome_of_denote (hlnN _ rfl))
      (by obtain ⟨w, hw, _⟩ := denoteLs_view hzs4; rw [hw]; rfl))) ?_
  rintro ln s6 ⟨hok6, hx6, hp6, hln⟩
  have hln' : denoteE s6.store ln = some (.const ConLeche.listNilName [.zero]) := by
    rw [hln]
    simp only [denoteEView, denoteN_ext (hlnN _ rfl) hx6, denoteLs_ext hzs4 hx6,
      opt2]
  have hchC6 := denote_ext hchC hx6
  refine triple_seq (internE_ok_spec (eager := eager) (env := env) (fe := fe)
    s6 (.app ln chC) hok6 (viewOK_app (by rw [hln']; rfl)
      (by rw [hchC6]; rfl))) ?_
  rintro nilE s7 ⟨hok7, hx7, hp7, hnil⟩
  have hnil' : denoteE s7.store nilE = some (.app (.const ConLeche.listNilName
      [.zero]) (.const ConLeche.charName [])) := by
    rw [hnil]
    simp only [denoteEView, denote_ext hln' hx7, denote_ext hchC6 hx7, opt2]
  -- `List.cons.{0} Char`
  refine triple_seq (pinAt_spec s7 PIN_LIST_CONS hok7.pins) ?_
  rintro lcN s8 ⟨hs8, hlcN⟩
  subst s8
  have hzs7 := denoteLs_ext hzs4 (hx6.trans hx7)
  refine triple_seq (internE_ok_spec (eager := eager) (env := env) (fe := fe)
    s7 (.const lcN zs) hok7 (viewOK_const
      (nview_isSome_of_denote (hlcN _ rfl))
      (by obtain ⟨w, hw, _⟩ := denoteLs_view hzs7; rw [hw]; rfl))) ?_
  rintro lc s9 ⟨hok9, hx9, hp9, hlc⟩
  have hlc' : denoteE s9.store lc =
      some (.const ConLeche.listConsName [.zero]) := by
    rw [hlc]
    simp only [denoteEView, denoteN_ext (hlcN _ rfl) hx9, denoteLs_ext hzs7 hx9,
      opt2]
  have hchC9 := denote_ext hchC6 (hx7.trans hx9)
  refine triple_seq (internE_ok_spec (eager := eager) (env := env) (fe := fe)
    s9 (.app lc chC) hok9 (viewOK_app (by rw [hlc']; rfl)
      (by rw [hchC9]; rfl))) ?_
  rintro cons s10 ⟨hok10, hx10, hp10, hcons⟩
  have hcons' : denoteE s10.store cons = some (.app (.const
      ConLeche.listConsName [.zero]) (.const ConLeche.charName [])) := by
    rw [hcons]
    simp only [denoteEView, denote_ext hlc' hx10, denote_ext hchC9 hx10, opt2]
  -- `Char.ofNat`
  refine triple_seq (pinAt_spec s10 PIN_CHAR_OF_NAT hok10.pins) ?_
  rintro coN s11 ⟨hs11, hcoN⟩
  subst s11
  refine triple_seq (constE_spec s10 coN ConLeche.charOfNatName hok10
    (hcoN _ rfl)) ?_
  rintro ofNat s12 ⟨hok12, hx12, hp12, hofNat⟩
  -- the spine
  have hnil12 := denote_ext hnil' (hx9.trans (hx10.trans hx12))
  refine triple_seq (strLitConsSpine_spec cons ofNat nilE _ _ _ str.toList s12
    hok12 (denote_ext hcons' hx12) hofNat hnil12) ?_
  rintro spine s13 ⟨hok13, hx13, hp13, hspine⟩
  -- `String.ofList`
  refine triple_seq (pinAt_spec s13 PIN_STRING_OF_LIST hok13.pins) ?_
  rintro slN s14 ⟨hs14, hslN⟩
  subst s14
  refine triple_seq (constE_spec s13 slN ConLeche.stringOfListName hok13
    (hslN _ rfl)) ?_
  rintro sl s15 ⟨hok15, hx15, hp15, hsl⟩
  have hspine15 := denote_ext hspine hx15
  refine triple_mono (internE_ok_spec (eager := eager) (env := env) (fe := fe)
    s15 (.app sl spine) hok15 (viewOK_app (by rw [hsl]; rfl)
      (by rw [hspine15]; rfl))) ?_
  rintro r s16 ⟨hok16, hx16, hp16, hr⟩
  refine ⟨hok16,
    hx2.trans (hx4.trans (hx6.trans (hx7.trans (hx9.trans (hx10.trans
      (hx12.trans (hx13.trans (hx15.trans hx16)))))))),
    hp16.trans (hp15.trans (hp13.trans (hp12.trans (hp10.trans (hp9.trans
      (hp7.trans (hp6.trans (hp4.trans hp2)))))))), ?_⟩
  rw [hr]
  simp only [denoteEView, denote_ext hsl hx16, denote_ext hspine15 hx16, opt2,
    ConLeche.strLitOfList, strSpineE]

/-- con-leche: ConLeche/Kernel/CoreDefs.lean:432-440 strLitOfList — the
constructor form mentions no free variable, so it is well-scoped at every
depth. -/
theorem strLitOfList_WScoped (str : String) (d : Nat) :
    Expr.WScoped d (ConLeche.strLitOfList str) := by
  apply Expr.WScoped.of_not_hasFvar
  simp only [ConLeche.strLitOfList]
  induction str.toList with
  | nil => simp [Expr.hasFvar]
  | cons c cs ih => simp_all [Expr.hasFvar]

/-! ## A byte array literal's field

`byteLitData` (official's `byte_array_lit_data`) is the reduct of a byte array literal's
projection at `ByteArray`'s field 0: `Array.mk.{0} UInt8 [UInt8.ofNat (lit b₁), …]`, the
same `List.cons` recursion as the string literal's old form. -/

/-- con-leche: ConLeche/Kernel/CoreDefs.lean:496-505 byteLitData — the `List.cons` spine,
as the `foldr` con-leche writes. -/
@[expose] def byteSpineE (cx ox nx : Expr) (bs : List UInt8) : Expr :=
  bs.foldr (fun x e => .app (.app cx (.app ox (.lit (.natVal x.toNat)))) e) nx

/-- con-leche: ConLeche/Kernel/CoreDefs.lean:496-505 byteLitData — the empty spine. -/
theorem byteSpineE_nil (cx ox nx : Expr) : byteSpineE cx ox nx [] = nx := rfl

/-- con-leche: ConLeche/Kernel/CoreDefs.lean:496-505 byteLitData — one byte in front of the
rest. -/
theorem byteSpineE_cons (cx ox nx : Expr) (x : UInt8) (bs : List UInt8) :
    byteSpineE cx ox nx (x :: bs) =
      .app (.app cx (.app ox (.lit (.natVal x.toNat)))) (byteSpineE cx ox nx bs) := rfl

/-- con-leche: ConLeche/Kernel/CoreDefs.lean:496-505 byteLitData — **THEOREM 1 for the
spine recursion** `byteLitConsSpine`: one byte per level, four interns each. -/
theorem byteLitConsSpine_spec (cons ofNat nilE : EIdx) (cx ox nx : Expr) :
    ∀ (bs : List UInt8) (s₀ : AState), CheckOK eager env fe s₀ →
      denoteE s₀.store cons = some cx → denoteE s₀.store ofNat = some ox →
      denoteE s₀.store nilE = some nx →
      ⦃fun s => s = s₀⦄ ConRon.Arena.byteLitConsSpine cons ofNat nilE bs
      ⦃fun r s' => CheckOK eager env fe s' ∧ Ext s₀.store s'.store ∧
          s'.pins = s₀.pins ∧
          denoteE s'.store r = some (byteSpineE cx ox nx bs); ⊤⦄ := by
  intro bs
  induction bs with
  | nil =>
    intro s₀ hok _ _ hn
    sym only [bridge_grind, byteSpineE_nil] =>
      vcgen [ConRon.Arena.byteLitConsSpine] <;> finish
  | cons x bs ih =>
    intro s₀ hok hc ho hn
    sym only [bridge_grind, byteSpineE_cons] =>
      vcgen [ConRon.Arena.byteLitConsSpine, ih,
        internE_specC (eager := eager) (env := env) (fe := fe)] <;> finish

/-- con-leche: ConLeche/Kernel/CoreDefs.lean:496-505 byteLitData — `byteLitConsSpine_spec`
in answer shape: the spine over whatever the three handles denote. -/
theorem byteLitConsSpine_specA (cons ofNat nilE : EIdx) (bs : List UInt8) (s₀ : AState)
    (hok : CheckOK eager env fe s₀) (hc : (denoteE s₀.store cons).isSome = true)
    (ho : (denoteE s₀.store ofNat).isSome = true) (hn : (denoteE s₀.store nilE).isSome = true) :
    ⦃fun s => s = s₀⦄ ConRon.Arena.byteLitConsSpine cons ofNat nilE bs
    ⦃fun r s' => CheckOK eager env fe s' ∧ Ext s₀.store s'.store ∧
        s'.pins = s₀.pins ∧
        denoteE s'.store r = some (byteSpineE ((denoteE s₀.store cons).getD default)
          ((denoteE s₀.store ofNat).getD default) ((denoteE s₀.store nilE).getD default) bs);
      ⊤⦄ := by
  obtain ⟨cx, hcx⟩ := Option.isSome_iff_exists.mp hc
  obtain ⟨ox, hox⟩ := Option.isSome_iff_exists.mp ho
  obtain ⟨nx, hnx⟩ := Option.isSome_iff_exists.mp hn
  rw [hcx, hox, hnx]
  exact byteLitConsSpine_spec cons ofNat nilE cx ox nx bs s₀ hok hcx hox hnx

/-- con-leche: ConLeche/Kernel/CoreDefs.lean:496-505 byteLitData — con-leche's field as
`byteSpineE` under `Array.mk.{0} UInt8`. -/
theorem byteLitData_eq (b : ByteArray) :
    ConLeche.byteLitData b =
      .app (.app (.const ConLeche.arrayMkName [.zero]) (.const ConLeche.uint8Name []))
        (byteSpineE (.app (.const ConLeche.listConsName [.zero]) (.const ConLeche.uint8Name []))
          (.const ConLeche.uint8OfNatName [])
          (.app (.const ConLeche.listNilName [.zero]) (.const ConLeche.uint8Name []))
          b.data.toList) := rfl

/-- con-leche: ConLeche/Kernel/CoreDefs.lean:496-505 byteLitData — **THEOREM 1 for
`byteLitData`**: the handle the twin builds denotes con-leche's field. -/
theorem byteLitData_spec (s₀ : AState) (b : ByteArray) (hok : CheckOK eager env fe s₀) :
    ⦃fun s => s = s₀⦄ ConRon.Arena.byteLitData b
    ⦃fun r s' => CheckOK eager env fe s' ∧ Ext s₀.store s'.store ∧
        s'.pins = s₀.pins ∧ denoteE s'.store r = some (ConLeche.byteLitData b); ⊤⦄ := by
  sym only [bridge_grind, byteLitData_eq, Option.getD_some, denoteLsView_eq,
      ConRon.Arena.denoteLList, ← lsViewOK_single, viewOK_const_of_denote] =>
    vcgen [ConRon.Arena.byteLitData, ConRon.Arena.pinUInt8, ConRon.Arena.pinListNil,
      ConRon.Arena.pinListCons, ConRon.Arena.pinUInt8OfNat, ConRon.Arena.pinArrayMk,
      ConRon.Arena.constEZero, ConRon.Arena.zeroLevel, pinAt_specE,
      constE_specA (eager := eager) (env := env) (fe := fe),
      byteLitConsSpine_specA (eager := eager) (env := env) (fe := fe),
      internLsNode_okS (eager := eager) (env := env) (fe := fe),
      internE_specC (eager := eager) (env := env) (fe := fe)] <;>
    -- `gen := 16`, `ematch := 10`: the field's nodes' denotations carried along the interns'
    -- extension chain to the last store
    finish (gen := 16) (ematch := 10)

/-- con-leche: ConLeche/Kernel/CoreDefs.lean:496-505 byteLitData — the field mentions no
free variable, so it is well-scoped at every depth. -/
theorem byteLitData_WScoped (b : ByteArray) (d : Nat) :
    Expr.WScoped d (ConLeche.byteLitData b) := by
  apply Expr.WScoped.of_not_hasFvar
  simp only [ConLeche.byteLitData]
  induction b.data.toList with
  | nil => simp [Expr.hasFvar]
  | cons c cs ih => simp_all [Expr.hasFvar]

section Census

#print axioms internE_ok_spec
#print axioms strLitConsSpine_spec
#print axioms strLitOfList_spec
#print axioms strLitOfList_WScoped
#print axioms byteLitConsSpine_spec
#print axioms byteLitData_spec
#print axioms byteLitData_WScoped

end Census

end ConRon.Bridge.Core
