/-
# `ConRon.Bridge.Core.Walks.Nat` — the literal acceleration, `reduceNat`

`reduceNat`, the walk `Bridge/Core/Arms/Whnf.lean`'s `whnfBody_spec` runs
before delta-unfolding.  This module is that walk and the five
state-only walks under it (`rawNatLit?`, `natBinOpOfName?`,
`natBinOpResult`; `natLitSupported`, which the declaration
checker reads), each an EQUATION with the
con-leche function of the same name — none of them is fueled on the pure
side.

Every one of them is DESIGN §8.3's *"index equality IS structural
equality"* cashed at a pin: the twin compares an `NIdx` against a pinned
name handle, an `LsIdx` against the empty-levels pin and an `EIdx` against an
interned constant, where con-leche compares the values.

**The proofs are `vcgen` and `grind`**:
`sym only [bridge_grind] => vcgen [f, callee specs…] <;> finish` for every
walk.  What makes them `grind`-shaped:

* the index equality as an inverse function at each store (`idxOfName`,
  `idxOfLs`, `idxOfExpr`, `Bridge/Grind.lean` §6, registered here): a handle test
  `c == ns` is the name test by congruence closure, in both directions;
* every con-leche function the walks compare against as ONE unconditional
  equation over tags and projections (`rawNatLit?_eq`,
  `natIndOk_eq`, `natZeroOk_eq`, `natSuccOk_eq`), and the environment's
  stored inductives and constructors as projections (`iInd?`/`cInd?`,
  `OptCI.at`), so that `grind` never splits a `match`;
* `reduceNat`'s answer named (`NatRed`), its fourteen exits as `grind`
  lemmas over the subject's projections (`exprFn`, `exprArg`), and the
  callees it reads at handles it has only just made in answer shape
  (`KnotSpec.whnfS`, `rawNatLit?_specA`, `constE_specA`);
* the binary operation found once, as the cached tier's
  (`ConLeche.Cached.NatBinOp.ofName?`, an `if` chain over the fourteen names,
  `natBinOpSpecO`), so a fourteen-way name test is one equation per pin, not a
  disjunction, and the specification's disjunction is upstream's
  `NatBinOp.ofName?_some`/`_none`.

One `grind` limitation is worked around rather than met: a `vcgen`
fall-through hypothesis with a NESTED constructor pattern
(`∀ n, v = .lit (.natVal n) → False`) is invisible to `grind`
(`_tmp/corpus/vcgen-grind/nested-ctor-fallthrough-hyp.lean`), so
`rawNatLit?_spec` runs `vcgen` on `rawNatLit?_split`, the twin with its
literal arm one constructor deep.
-/
module

import ConRon.Bridge.Core.Walks.Spine
import ConRon.Bridge.Core.Walks.Proj
public import ConRon.Bridge.Grind
public import ConRon.Bridge.Core.Walks.Spec
import ConRon.Bridge.Core.Memo
public import ConRon.Bridge.Core.Knot
public import ConLeche.Cached.StateC
import ConLeche.Verify.Cached.DiscC1
public import ConLeche.Verify.Knot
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

/-! ## 1. Index equality is value equality, at the three stores -/

/-- con-leche: none — DESIGN §8.3 at the level-list store. -/
theorem beq_of_denoteLs {st : LsStore} (hwf : LsStoreWF st) {i j : LsIdx}
    {x y : List Level} (hi : denoteLs st i = some x)
    (hj : denoteLs st j = some y) : (i == j) = (x == y) := by
  rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]
  constructor
  · rintro rfl; rw [hi] at hj; exact Option.some.inj hj
  · rintro rfl; exact denoteLs_inj hwf hi hj

/-! ## The `Nat` walks' vocabulary

Beyond `Bridge/Grind.lean`: its handle inverses and tag values registered
locally, `internE` at the invariant, the pin reads as equations, and the
index's answer at a name against the environment's (`OptCI`). -/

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

/-- con-leche: none — membership in a cons as a `||` (`List.elem_cons`'s
`match` is what `grind` would otherwise split). -/
theorem List.elem_cons_or {α : Type} [BEq α] (a b : α) (bs : List α) :
    (b :: bs).elem a = (a == b || bs.elem a) := by
  simp only [List.elem_cons]; cases a == b <;> rfl

/-- con-leche: none — an application's argument is in scope where it is. -/
theorem wscoped_exprArg {d : Nat} {x : Expr} (h : Expr.WScoped d x) :
    Expr.WScoped d (exprArg x) := by
  cases x <;> simp_all [Expr.WScoped, exprArg]
grind_pattern [bridge_grind] wscoped_exprArg => Expr.WScoped d x, exprArg x

/-- con-leche: none — an application's function is in scope where it is. -/
theorem wscoped_exprFn {d : Nat} {x : Expr} (h : Expr.WScoped d x) :
    Expr.WScoped d (exprFn x) := by
  cases x <;> simp_all [Expr.WScoped, exprFn]
grind_pattern [bridge_grind] wscoped_exprFn => Expr.WScoped d x, exprFn x

/-- con-leche: none — `Bridge/Specs.lean`'s `internE_spec` at the tier's
invariant (`CheckOK.mono`), so that `grind` need not re-derive `CheckOK`. -/
theorem internE_specC (s₀ : AState) (w : ENodeView)
    (hok : CheckOK knot env fe s₀) (hv : s₀.store.ViewOK w) :
    ⦃fun s => s = s₀⦄ internE w
    ⦃fun h s' => CheckOK knot env fe s' ∧ Ext s₀.store s'.store ∧ s'.pins = s₀.pins ∧
        denoteE s'.store h = denoteEView s'.store w; ⊤⦄ :=
  triple_mono (internE_spec s₀ w hok.state.wf hv)
    (fun _ _ ⟨hwf, hx, _, _, _, hc, hp, _, hd⟩ => ⟨hok.mono ⟨hwf⟩ hx hc hp, hx, hp, hd⟩)

attribute [bridge_grind →] CheckOK.pins

/-- con-leche: ConLeche/Kernel/Basis/Names.lean reservedBasisNames — the pin
table's length. -/
theorem pinNames_length : pinNames.length = pinCount := by decide

/-- con-leche: none — `PinsOK.pinAt` as an equation: the pin at slot `i`
denotes `pinNames[i]?`. -/
theorem PinsOK.pinAtEq {s : AState} (hp : PinsOK s) {i : Nat} (hlt : i < s.pins.names.size) :
    denoteN s.store.ns s.pins.names[i] = pinNames[i]? := by
  have hl : i < pinNames.length := by rw [pinNames_length, ← hp.ready]; exact hlt
  rw [List.getElem?_eq_getElem hl]
  exact hp.pinAt hlt _ (List.getElem?_eq_getElem hl)

/-- con-leche: none — `Bridge/Specs.lean`'s `pinAt_spec` with its answer as an
EQUATION (`pinNames[i]?` is a closed term the `pinNames_eq_*` rules evaluate):
no `∀ x, … → …` whose pattern is every `some` in sight. -/
theorem pinAt_specE (s₀ : AState) (i : Nat) (hp : PinsOK s₀) :
    ⦃fun s => s = s₀⦄ pinAt i
    ⦃fun n s' => s' = s₀ ∧ denoteN s₀.store.ns n = pinNames[i]?; ⊤⦄ := by
  sym only [bridge_grind, PinsOK.pinAtEq] =>
    vcgen [pinAt] <;> finish

/-! ### The environment's inductives and constructors as projections

`Bridge/Grind.lean` §8's `iInd?`/`iCtor?` projections, read through `OptCI`
(the index's answer at a name against the environment's). -/

/-- con-leche: none — the index's answer at a name, against the
environment's, as ONE relation: a miss is a miss and a hit denotes the hit. -/
@[expose] def OptCI (st : EStore) : Option IConstantInfo → Option ConstantInfo → Prop
  | none, oc' => oc' = none
  | some ci, oc' => ∃ c, Frontend.denoteCI st ci = some c ∧ oc' = some c

/-- con-leche: ConLeche/Verify/SimI.lean:54 ISOK — the index's two halves at
one denoted name, packaged as `OptCI`. -/
theorem optCI_find {s : AState} (hok : CheckOK knot env fe s) {n : NIdx}
    {nm : ConLeche.Name} (hn : denoteN s.store.ns n = some nm) :
    OptCI s.store (fe.find? n) (env.find? nm) := by
  cases hf : fe.find? n with
  | none => exact IFEnvOK.miss hok.state hok.ienv hn hf
  | some ci =>
    obtain ⟨nm', c, hn', hci, hfind⟩ := hok.ienv.hit n ci hf
    obtain rfl := Option.some.inj (hn'.symm.trans hn)
    exact ⟨c, hci, hfind⟩

/-- con-leche: none — a stored inductive denotes an inductive, and nothing
else does. -/
theorem denoteCI_ind_iff {st : EStore} {ci : IConstantInfo} {c : ConstantInfo}
    (h : Frontend.denoteCI st ci = some c) :
    (∃ v caps, ci = .indInfo v caps) ↔ ∃ cv caps, c = .indInfo cv caps := by
  cases ci <;> simp only [Frontend.denoteCI, Option.map_eq_some_iff] at h
  all_goals first
    | (obtain ⟨_, _, rfl⟩ := h; simp)
    | (split at h
       · cases h; simp
       · simp at h)

/-- con-leche: none — the same at a constructor. -/
theorem denoteCI_ctor_iff {st : EStore} {ci : IConstantInfo} {c : ConstantInfo}
    (h : Frontend.denoteCI st ci = some c) :
    (∃ v nP nF T, ci = .ctorInfo v nP nF T) ↔ ∃ cv nP nF T, c = .ctorInfo cv nP nF T := by
  cases ci <;> simp only [Frontend.denoteCI, Option.map_eq_some_iff] at h
  all_goals first
    | (obtain ⟨_, _, rfl⟩ := h; simp)
    | (split at h
       · cases h; simp
       · simp at h)

/-- con-leche: none — `denoteCI` keeps the constructor: an `.indInfo`
(`Inductives/Positivity.lean`'s `denoteCI_indInfo_inv`, which this module
cannot import). -/
theorem denoteCI_indInfo_split {st : EStore} {cv : IConstantVal} {caps : IIndCaps}
    {c : ConstantInfo} (h : Frontend.denoteCI st (.indInfo cv caps) = some c) :
    ∃ cvP capsP, Frontend.denoteCV st cv = some cvP ∧
      Frontend.denoteCaps st caps = some capsP ∧ c = .indInfo cvP capsP := by
  simp only [Frontend.denoteCI] at h
  cases h1 : Frontend.denoteCV st cv with
  | none => rw [h1] at h; exact nomatch h
  | some cvP =>
  cases h2 : Frontend.denoteCaps st caps with
  | none => rw [h1, h2] at h; exact nomatch h
  | some capsP =>
  rw [h1, h2] at h
  exact ⟨cvP, capsP, rfl, rfl, (Option.some.inj h).symm⟩

/-- con-leche: ConLeche/Verify/SimI.lean:54 ISOK — **`OptCI` through the
projections**: the index and the environment agree on "inductive" and
"constructor", and at either the stored record denotes the environment's. -/
theorem OptCI.at {st : EStore} {oc : Option IConstantInfo} {oc' : Option ConstantInfo}
    (h : OptCI st oc oc') : cInd? oc' = iInd? oc ∧ cCtor? oc' = iCtor? oc ∧
    (iInd? oc = true → Frontend.denoteCV st (iIndVal oc) = some (cIndVal oc')) ∧
    (iCtor? oc = true → Frontend.denoteCV st (iCtorVal oc) = some (cCtorVal oc')) := by
  match oc, h with
  | none, h => simp only [OptCI] at h; subst h; exact ⟨rfl, rfl, nofun, nofun⟩
  | some ci, ⟨c, hci, hc⟩ =>
    subst hc
    cases ci with
    | indInfo v caps =>
      obtain ⟨cv, caps', hcv, _, rfl⟩ := denoteCI_indInfo_split hci
      exact ⟨rfl, rfl, fun _ => hcv, nofun⟩
    | ctorInfo v nP nF T =>
      obtain ⟨cv, hcv, rfl⟩ := denoteCI_ctorInfo_inv hci
      exact ⟨rfl, rfl, nofun, fun _ => hcv⟩
    | _ =>
      have h1 := denoteCI_ind_iff hci
      have h2 := denoteCI_ctor_iff hci
      refine ⟨?_, ?_, nofun, nofun⟩
      · cases c <;> simp_all [cInd?, iInd?]
      · cases c <;> simp_all [cCtor?, iCtor?]
grind_pattern [bridge_grind] OptCI.at => OptCI st oc oc'

/-- con-leche: none — a denoting name-handle list is empty exactly when its
denotation is. -/
theorem isEmpty_of_denoteNList {st : NStore} {hs : List NIdx}
    {xs : List ConLeche.Name} (h : Frontend.denoteNList st hs = some xs) :
    hs.isEmpty = xs.isEmpty := by
  have := denoteNList_len h
  cases hs <;> cases xs <;> simp_all

/-! ## 2. `rawNatLit?` -/

/-! ### `rawByteLit?` -/

/-- con-leche: ConLeche/Kernel/CoreDefs.lean:1136-1138 rawByteLit? — the function as ONE
equation over the tag and the literal. -/
theorem rawByteLit?_eq (x : Expr) : ConLeche.rawByteLit? x =
    if exprTag x = ETag.lit then litBytes? (exprLit x) else none := by
  cases x with
  | lit l => cases l <;> rfl
  | _ => rfl

/-- con-leche: ConLeche/Kernel/CoreDefs.lean:1136-1138 rawByteLit? — the twin with its
literal match one constructor deep (`litBytes?` reads the literal). -/
theorem rawByteLit?_split (h : EIdx) :
    ConRon.Arena.rawByteLit? h =
      (if h.tag == ETag.lit then do
        match ← viewLit h with
        | none => failDanglingE
        | some l => pure (litBytes? l)
      else pure none) := by
  unfold ConRon.Arena.rawByteLit?
  split
  · congr 1; funext o
    cases o with
    | none => rfl
    | some l => cases l <;> rfl
  · rfl

/-- con-leche: ConLeche/Kernel/CoreDefs.lean:1136-1138 rawByteLit? — **THEOREM 1 for
`rawByteLit?`**: the byte array literal reading of a head normal form. -/
theorem rawByteLit?_spec (s₀ : AState) (h : EIdx) (x : Expr)
    (hok : CheckOK knot env fe s₀) (hden : denoteE s₀.store h = some x) :
    ⦃fun s => s = s₀⦄ ConRon.Arena.rawByteLit? h
    ⦃fun r s' => s' = s₀ ∧ r = ConLeche.rawByteLit? x; ⊤⦄ := by
  sym only [bridge_grind, rawByteLit?_eq] =>
    vcgen [rawByteLit?_split, ConRon.Arena.viewLit] <;> finish

/-- con-leche: ConLeche/Kernel/CoreDefs.lean:1142-1143 byteGetAsNat — the twin's is
con-leche's. -/
@[bridge_grind =] theorem byteGetAsNat_eq (b : ByteArray) (i : Nat) :
    ConRon.Arena.byteGetAsNat b i = ConLeche.byteGetAsNat b i := rfl

/-! ## 3. The name test -/

/-- con-leche: ConLeche/Cached/StateC.lean:183-187 NatBinOp — the twin's
operation is the cached tier's, constructor for constructor. -/
@[expose] def natBinOpSpec : ConRon.Arena.NatBinOp → ConLeche.Cached.NatBinOp
  | .add => .add | .sub => .sub | .mul => .mul | .pow => .pow | .beq => .beq
  | .ble => .ble | .div => .div | .mod => .mod | .gcd => .gcd | .land => .land
  | .lor => .lor | .xor => .xor | .shiftLeft => .shiftLeft | .shiftRight => .shiftRight

/-- con-leche: none — `natBinOpSpec` through an optional operation. -/
@[expose] def natBinOpSpecO : Option ConRon.Arena.NatBinOp → Option ConLeche.Cached.NatBinOp
  | some op => some (natBinOpSpec op)
  | none => none
attribute [bridge_grind =] natBinOpSpecO

/-- con-leche: ConLeche/Cached/StateC.lean:199-215 NatBinOp.ofName? — **THEOREM 1
for `natBinOpOfName?`**: the fourteen pinned handles find the cached tier's
operation (`NatBinOp.ofName?_eq`: the chain of name tests in `reduceNat`'s
order). -/
theorem natBinOpOfName?_spec (s₀ : AState) (c : NIdx) (nm : ConLeche.Name)
    (hok : CheckOK knot env fe s₀) (hn : denoteN s₀.store.ns c = some nm) :
    ⦃fun s => s = s₀⦄ ConRon.Arena.natBinOpOfName? c
    ⦃fun o s' => s' = s₀ ∧ natBinOpSpecO o = ConLeche.Cached.NatBinOp.ofName? nm; ⊤⦄ := by
  sym only [bridge_grind, ConLeche.Cached.NatBinOp.ofName?_eq, natBinOpSpec] =>
    vcgen [ConRon.Arena.natBinOpOfName?,
      ConRon.Arena.natAddName, ConRon.Arena.pinNatAdd,
      ConRon.Arena.natSubName, ConRon.Arena.pinNatSub,
      ConRon.Arena.natMulName, ConRon.Arena.pinNatMul,
      ConRon.Arena.natPowName, ConRon.Arena.pinNatPow,
      ConRon.Arena.natBeqName, ConRon.Arena.pinNatBeq,
      ConRon.Arena.natBleName, ConRon.Arena.pinNatBle,
      ConRon.Arena.natDivName, ConRon.Arena.pinNatDiv,
      ConRon.Arena.natModName, ConRon.Arena.pinNatMod,
      ConRon.Arena.natGcdName, ConRon.Arena.pinNatGcd,
      ConRon.Arena.natLandName, ConRon.Arena.pinNatLand,
      ConRon.Arena.natLorName, ConRon.Arena.pinNatLor,
      ConRon.Arena.natXorName, ConRon.Arena.pinNatXor,
      ConRon.Arena.natShiftLeftName, ConRon.Arena.pinNatShiftLeft,
      ConRon.Arena.natShiftRightName, ConRon.Arena.pinNatShiftRight, pinAt_specE] <;> finish

/-! ## 4. `constE` and `natBinOpResult` -/

/-- con-leche: none — `ViewOK` of a constant node whose name and level list
denote (`constE`'s intern precondition, passed to `grind`). -/
theorem viewOK_const_of_denote {st : EStore} {n : NIdx} {us : LsIdx}
    {nm : ConLeche.Name} {ls : List Level}
    (hn : denoteN st.ns n = some nm) (hl : denoteLs st.lss us = some ls) :
    st.ViewOK (.const n us) := by
  obtain ⟨w, hw, _⟩ := denoteLs_view hl
  exact viewOK_const (nview_isSome_of_denote hn) (by rw [hw]; rfl)

/-- con-leche: none — **THEOREM 1 for `constE`**: the level-monomorphic
constant at a denoted name. -/
theorem constE_spec (s₀ : AState) (n : NIdx) (nm : ConLeche.Name)
    (hok : CheckOK knot env fe s₀) (hn : denoteN s₀.store.ns n = some nm) :
    ⦃fun s => s = s₀⦄ ConRon.Arena.constE n
    ⦃fun r s' => CheckOK knot env fe s' ∧ Ext s₀.store s'.store ∧
        s'.pins = s₀.pins ∧ denoteE s'.store r = some (.const nm []); ⊤⦄ := by
  sym only [bridge_grind, viewOK_const_of_denote] =>
    vcgen [ConRon.Arena.constE, ConRon.Arena.emptyLevels,
      internE_specC (knot := knot) (env := env) (fe := fe)] <;> finish

/-- con-leche: none — the level-monomorphic constant at a name. -/
@[expose] def const0 (nm : ConLeche.Name) : Expr := .const nm []

/-- con-leche: none — `const0` unfolded. -/
@[bridge_grind =] theorem const0_eq (nm : ConLeche.Name) : const0 nm = .const nm [] := rfl

/-- con-leche: none — `constE_spec` in answer shape: the constant at
whatever the name handle denotes. -/
theorem constE_specA (s₀ : AState) (n : NIdx)
    (hok : CheckOK knot env fe s₀) (hn : (denoteN s₀.store.ns n).isSome = true) :
    ⦃fun s => s = s₀⦄ ConRon.Arena.constE n
    ⦃fun r s' => CheckOK knot env fe s' ∧ Ext s₀.store s'.store ∧
        s'.pins = s₀.pins ∧ denoteE s'.store r = (denoteN s₀.store.ns n).map const0; ⊤⦄ := by
  obtain ⟨nm, hnm⟩ := Option.isSome_iff_exists.mp hn
  refine triple_mono (constE_spec s₀ n nm hok hnm) ?_
  rintro r s' ⟨h1, h2, h3, h4⟩
  exact ⟨h1, h2, h3, by rw [h4, hnm]; rfl⟩

/-! ## 5. `natLitSupported` — the three stored-declaration shapes

Each is a twin over the INDEX's lookup at a pinned name and con-leche's over
the environment's at the name it denotes; `OptCI.at` relates the two through
the projections, and con-leche's function is one equation over them. -/

/-- con-leche: ConLeche/Kernel/CoreDefs.lean:179-182 natZeroOk — the function
as ONE equation over the projections. -/
@[bridge_grind =] theorem natZeroOk_eq (o : Option ConstantInfo) : ConLeche.natZeroOk o =
    (cCtor? o && (cCtorVal o).levelParams.isEmpty &&
      (cCtorVal o).type == .const ConLeche.natName []) := by
  match o with
  | some (.ctorInfo _ _ _ _) => rfl
  | none | some (.axiomInfo _) | some (.defnInfo _ _ _) | some (.thmInfo _)
  | some (.indInfo _ _) | some (.recInfo _ _ _ _ _) => rfl

/-- con-leche: ConLeche/Kernel/CoreDefs.lean:185-192 natSuccOk — the function
as ONE equation over the projections: a `∀` from `Nat` to `Nat`. -/
@[bridge_grind =] theorem natSuccOk_eq (o : Option ConstantInfo) : ConLeche.natSuccOk o =
    (cCtor? o && (cCtorVal o).levelParams.isEmpty &&
      (exprTag (cCtorVal o).type == ETag.forallE &&
        exprBinderType (cCtorVal o).type == .const ConLeche.natName [] &&
        exprBody (cCtorVal o).type == .const ConLeche.natName [])) := by
  match o with
  | some (.ctorInfo cv _ _ _) =>
    simp only [ConLeche.natSuccOk, cCtor?, cCtorVal, Bool.true_and]
    congr 1
    generalize cv.type = t
    split
    · simp only [exprTag, exprBinderType, exprBody, beq_self_eq_true, Bool.true_and]
      rw [Bool.eq_iff_iff]; simp
    · next hne =>
      cases t <;> simp [exprTag, ETag.forallE, ETag.bvar, ETag.fvar, ETag.sort, ETag.const,
        ETag.app, ETag.lam, ETag.letE, ETag.lit, ETag.proj]
      next a b =>
      simp only [exprBinderType, exprBody]
      intro h1 h2
      subst h1 h2
      exact hne _ _ rfl
  | none | some (.axiomInfo _) | some (.defnInfo _ _ _) | some (.thmInfo _)
  | some (.indInfo _ _) | some (.recInfo _ _ _ _ _) => rfl

/-! ## 6. The axiom census -/

section Census

#print axioms natBinOpOfName?_spec
#print axioms constE_spec

end Census

end ConRon.Bridge.Core
