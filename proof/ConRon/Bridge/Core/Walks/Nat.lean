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

variable {mode : CheckMode} {eager : Bool} {env : Env} {fe : IFEnv}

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
    (hok : CheckOK eager env fe s₀) (hv : s₀.store.ViewOK w) :
    ⦃fun s => s = s₀⦄ internE w
    ⦃fun h s' => CheckOK eager env fe s' ∧ Ext s₀.store s'.store ∧ s'.pins = s₀.pins ∧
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
theorem optCI_find {s : AState} (hok : CheckOK eager env fe s) {n : NIdx}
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

/-- con-leche: ConLeche/Kernel/CoreDefs.lean:240-243 rawNatLit? — the function
as ONE equation over the tag and the projections. -/
theorem rawNatLit?_eq (x : Expr) : ConLeche.rawNatLit? x =
    if exprTag x = ETag.lit then litNat? (exprLit x)
    else if exprTag x = ETag.const ∧ exprConstLevels x = [] ∧
        exprConstName x = ConLeche.natZeroName then some 0
    else none := by
  cases x with
  | lit l => cases l <;> rfl
  | const n ls =>
    cases ls <;> simp [ConLeche.rawNatLit?, exprTag, exprConstLevels, exprConstName,
      ETag.const, ETag.lit]
  | _ => simp [ConLeche.rawNatLit?, exprTag, ETag.const, ETag.lit, ETag.bvar, ETag.fvar,
      ETag.sort, ETag.app, ETag.lam, ETag.forallE, ETag.letE, ETag.proj]

/-- con-leche: ConLeche/Kernel/CoreDefs.lean:240-243 rawNatLit? — the twin
with its literal arm one constructor deep (`litNat?` reads the literal): the
shape `vcgen` gives `grind` a usable fall-through for
(`_tmp/corpus/vcgen-grind/nested-ctor-fallthrough-hyp.lean`). -/
theorem rawNatLit?_split (h : EIdx) : ConRon.Arena.rawNatLit? h = (do
    match ← view h with
    | .lit l => pure (litNat? l)
    | .const c us => do
      let e ← emptyLevels
      let nz ← pinNatZero
      pure (if c == nz && us == e then some 0 else none)
    | _ => pure none) := by
  simp only [ConRon.Arena.rawNatLit?]
  congr; funext v
  cases v with
  | lit l => cases l <;> rfl
  | _ => rfl

/-- con-leche: ConLeche/Kernel/CoreDefs.lean:269-274 rawNatLit? — **THEOREM 1
for `rawNatLit?`**: the literal reading of a head normal form. -/
theorem rawNatLit?_spec (s₀ : AState) (h : EIdx) (x : Expr)
    (hok : CheckOK eager env fe s₀) (hden : denoteE s₀.store h = some x) :
    ⦃fun s => s = s₀⦄ ConRon.Arena.rawNatLit? h
    ⦃fun r s' => s' = s₀ ∧ r = ConLeche.rawNatLit? x; ⊤⦄ := by
  sym only [bridge_grind, rawNatLit?_eq] =>
    vcgen [rawNatLit?_split, ConRon.Arena.emptyLevels, ConRon.Arena.pinNatZero, pinAt_specE] <;> finish

/-- con-leche: ConLeche/Kernel/CoreDefs.lean:269-274 rawNatLit? — answer
shape: the reading of whatever the handle denotes, as an equation through
`Option.map`. -/
theorem rawNatLit?_specA (s₀ : AState) (h : EIdx)
    (hok : CheckOK eager env fe s₀) (hd : (denoteE s₀.store h).isSome = true) :
    ⦃fun s => s = s₀⦄ ConRon.Arena.rawNatLit? h
    ⦃fun r s' => s' = s₀ ∧ (denoteE s₀.store h).map ConLeche.rawNatLit? = some r; ⊤⦄ := by
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp hd
  refine triple_mono (rawNatLit?_spec s₀ h x hok hx) ?_
  rintro r s' ⟨h1, h2⟩
  exact ⟨h1, by rw [hx, h2]; rfl⟩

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
    (hok : CheckOK eager env fe s₀) (hden : denoteE s₀.store h = some x) :
    ⦃fun s => s = s₀⦄ ConRon.Arena.rawByteLit? h
    ⦃fun r s' => s' = s₀ ∧ r = ConLeche.rawByteLit? x; ⊤⦄ := by
  sym only [bridge_grind, rawByteLit?_eq] =>
    vcgen [rawByteLit?_split, ConRon.Arena.viewLit] <;> finish

/-- con-leche: ConLeche/Kernel/CoreDefs.lean:1136-1138 rawByteLit? — answer shape, as
`rawNatLit?_specA`. -/
theorem rawByteLit?_specA (s₀ : AState) (h : EIdx)
    (hok : CheckOK eager env fe s₀) (hd : (denoteE s₀.store h).isSome = true) :
    ⦃fun s => s = s₀⦄ ConRon.Arena.rawByteLit? h
    ⦃fun r s' => s' = s₀ ∧ (denoteE s₀.store h).map ConLeche.rawByteLit? = some r; ⊤⦄ := by
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp hd
  refine triple_mono (rawByteLit?_spec s₀ h x hok hx) ?_
  rintro r s' ⟨h1, h2⟩
  exact ⟨h1, by rw [hx, h2]; rfl⟩

/-- con-leche: ConLeche/Kernel/CoreDefs.lean:1142-1143 byteGetAsNat — the twin's is
con-leche's. -/
@[bridge_grind =] theorem byteGetAsNat_eq (b : ByteArray) (i : Nat) :
    ConRon.Arena.byteGetAsNat b i = ConLeche.byteGetAsNat b i := rfl

/-! ## 3. The name test -/

/-- con-leche: ConLeche/Kernel/Core.lean:168-209 reduceNat — the binary
test, named. -/
abbrev IsNatBinOp (c : ConLeche.Name) : Prop :=
  c = ConLeche.natAddName ∨
      c = ConLeche.natSubName ∨
      c = ConLeche.natMulName ∨
      c = ConLeche.natPowName ∨
      c = ConLeche.natBeqName ∨
      c = ConLeche.natBleName ∨
      c = ConLeche.natDivName ∨
      c = ConLeche.natModName ∨
      c = ConLeche.natGcdName ∨
      c = ConLeche.natLandName ∨
      c = ConLeche.natLorName ∨
      c = ConLeche.natXorName ∨
      c = ConLeche.natShiftLeftName ∨
      c = ConLeche.natShiftRightName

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
    (hok : CheckOK eager env fe s₀) (hn : denoteN s₀.store.ns c = some nm) :
    ⦃fun s => s = s₀⦄ ConRon.Arena.natBinOpOfName? c
    ⦃fun o s' => s' = s₀ ∧ natBinOpSpecO o = ConLeche.Cached.NatBinOp.ofName? nm; ⊤⦄ := by
  -- `splits := 20`: the fourteen-way pin-name dispatch splits once per name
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
      ConRon.Arena.natShiftRightName, ConRon.Arena.pinNatShiftRight, pinAt_specE] <;> finish (splits := 20)

/-- con-leche: ConLeche/Verify/Cached/DiscC1.lean:432-483 NatBinOp.ofName?_some —
a found operation's name is one of the fourteen. -/
theorem isNatBinOp_of_ne_none {c : ConLeche.Name}
    (h : ConLeche.Cached.NatBinOp.ofName? c ≠ none) : IsNatBinOp c := by
  obtain ⟨op, hop⟩ := Option.ne_none_iff_exists'.mp h
  exact (ConLeche.Cached.NatBinOp.ofName?_some hop).1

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
    (hok : CheckOK eager env fe s₀) (hn : denoteN s₀.store.ns n = some nm) :
    ⦃fun s => s = s₀⦄ ConRon.Arena.constE n
    ⦃fun r s' => CheckOK eager env fe s' ∧ Ext s₀.store s'.store ∧
        s'.pins = s₀.pins ∧ denoteE s'.store r = some (.const nm []); ⊤⦄ := by
  sym only [bridge_grind, viewOK_const_of_denote] =>
    vcgen [ConRon.Arena.constE, ConRon.Arena.emptyLevels,
      internE_specC (eager := eager) (env := env) (fe := fe)] <;> finish

/-- con-leche: none — the level-monomorphic constant at a name. -/
@[expose] def const0 (nm : ConLeche.Name) : Expr := .const nm []

/-- con-leche: none — `const0` unfolded. -/
@[bridge_grind =] theorem const0_eq (nm : ConLeche.Name) : const0 nm = .const nm [] := rfl

/-- con-leche: none — `constE_spec` in answer shape: the constant at
whatever the name handle denotes. -/
theorem constE_specA (s₀ : AState) (n : NIdx)
    (hok : CheckOK eager env fe s₀) (hn : (denoteN s₀.store.ns n).isSome = true) :
    ⦃fun s => s = s₀⦄ ConRon.Arena.constE n
    ⦃fun r s' => CheckOK eager env fe s' ∧ Ext s₀.store s'.store ∧
        s'.pins = s₀.pins ∧ denoteE s'.store r = (denoteN s₀.store.ns n).map const0; ⊤⦄ := by
  obtain ⟨nm, hnm⟩ := Option.isSome_iff_exists.mp hn
  refine triple_mono (constE_spec s₀ n nm hok hnm) ?_
  rintro r s' ⟨h1, h2, h3, h4⟩
  exact ⟨h1, h2, h3, by rw [h4, hnm]; rfl⟩

/-- con-leche: ConLeche/Cached/StateC.lean:159-162 natSizeBytes — the size test
against the run's maximum `Nat` size reads the state and leaves it.  Theorem 1
needs nothing more of a refusal: it only ever throws, and the specification
computes on (the cached core's exception postcondition is `⊤`). -/
theorem natSizeRefused_spec (s₀ : AState) (n : Nat) :
    ⦃fun s => s = s₀⦄ ConRon.Arena.natSizeRefused n ⦃fun _ s' => s' = s₀; ⊤⦄ := by
  sym only [bridge_grind] =>
    vcgen [ConRon.Arena.natSizeRefused, ConRon.Arena.maxNatSizeM] <;> finish

/-- con-leche: ConLeche/Cached/StateC.lean:178-195 natOpRefusal — `Nat.pow`'s
refusal test reads the state and leaves it. -/
theorem powRefused_spec (s₀ : AState) (a b : Nat) :
    ⦃fun s => s = s₀⦄ ConRon.Arena.powRefused a b ⦃fun _ s' => s' = s₀; ⊤⦄ := by
  sym only [bridge_grind] =>
    vcgen [ConRon.Arena.powRefused, ConRon.Arena.maxNatSizeM] <;> finish

/-- con-leche: ConLeche/Cached/StateC.lean:178-195 natOpRefusal — `Nat.pow`'s
guard: when it lets the operation compute, the state is as it was. -/
theorem powGuard_spec (s₀ : AState) (a b : Nat) :
    ⦃fun s => s = s₀⦄ ConRon.Arena.powGuard a b ⦃fun _ s' => s' = s₀; ⊤⦄ := by
  sym only [bridge_grind] =>
    vcgen [ConRon.Arena.powGuard, powRefused_spec] <;> finish

/-- con-leche: ConLeche/Cached/StateC.lean:178-195 natOpRefusal —
`Nat.shiftLeft`'s refusal test reads the state and leaves it. -/
theorem shiftLeftRefused_spec (s₀ : AState) (a b : Nat) :
    ⦃fun s => s = s₀⦄ ConRon.Arena.shiftLeftRefused a b ⦃fun _ s' => s' = s₀; ⊤⦄ := by
  sym only [bridge_grind] =>
    vcgen [ConRon.Arena.shiftLeftRefused, ConRon.Arena.maxNatSizeM] <;> finish

/-- con-leche: ConLeche/Cached/StateC.lean:178-195 natOpRefusal —
`Nat.shiftLeft`'s guard: when it lets the operation compute, the state is as it
was. -/
theorem shiftLeftGuard_spec (s₀ : AState) (a b : Nat) :
    ⦃fun s => s = s₀⦄ ConRon.Arena.shiftLeftGuard a b ⦃fun _ s' => s' = s₀; ⊤⦄ := by
  sym only [bridge_grind] =>
    vcgen [ConRon.Arena.shiftLeftGuard, shiftLeftRefused_spec] <;> finish

/-- con-leche: ConLeche/Cached/StateC.lean:197-204 natResultRefused — a
computed numeral, interned unless the maximum size refuses it: the literal. -/
theorem litNatSized_spec (s₀ : AState) (n : Nat) (hok : CheckOK eager env fe s₀) :
    ⦃fun s => s = s₀⦄ ConRon.Arena.litNatSized n
    ⦃fun r s' => CheckOK eager env fe s' ∧ Ext s₀.store s'.store ∧
        s'.pins = s₀.pins ∧ denoteEO s'.store r = some (some (.lit (.natVal n))); ⊤⦄ := by
  sym only [bridge_grind] =>
    vcgen [ConRon.Arena.litNatSized, natSizeRefused_spec,
      internE_specC (eager := eager) (env := env) (fe := fe)] <;> finish

/-- con-leche: ConLeche/Cached/StateC.lean:217-232 NatBinOp.result — the
reduct of an operation on two literals, the cached tier's `NatBinOp.result`. -/
theorem natBinOpResult_specR (s₀ : AState) (op : ConRon.Arena.NatBinOp) (a b : Nat)
    (hok : CheckOK eager env fe s₀) :
    ⦃fun s => s = s₀⦄ ConRon.Arena.natBinOpResult op a b
    ⦃fun r s' => CheckOK eager env fe s' ∧ Ext s₀.store s'.store ∧
        s'.pins = s₀.pins ∧
        denoteEO s'.store r = some (some ((natBinOpSpec op).result a b)); ⊤⦄ := by
  sym only [bridge_grind, natBinOpSpec, ConLeche.Cached.NatBinOp.result] =>
    vcgen [ConRon.Arena.natBinOpResult,
      ConRon.Arena.boolTrueName, ConRon.Arena.boolFalseName, ConRon.Arena.pinBoolTrue,
      ConRon.Arena.pinBoolFalse, internE_specC (eager := eager) (env := env) (fe := fe),
      litNatSized_spec (eager := eager) (env := env) (fe := fe), powGuard_spec,
      shiftLeftGuard_spec,
      constE_specA (eager := eager) (env := env) (fe := fe), pinAt_specE] <;> finish

/-- con-leche: ConLeche/Kernel/CoreDefs.lean:578-603 natOpResult — **THEOREM 1
for `natBinOpResult`**: at the operation the name test found, the reduct is
the specification's `natOpResult` of the name (`NatBinOp.ofName?_some`). -/
theorem natBinOpResult_spec (s₀ : AState) (op : ConRon.Arena.NatBinOp)
    (nm : ConLeche.Name) (a b : Nat) (hok : CheckOK eager env fe s₀)
    (hop : ConLeche.Cached.NatBinOp.ofName? nm = some (natBinOpSpec op)) :
    ⦃fun s => s = s₀⦄ ConRon.Arena.natBinOpResult op a b
    ⦃fun r s' => CheckOK eager env fe s' ∧ Ext s₀.store s'.store ∧
        s'.pins = s₀.pins ∧
        denoteEO s'.store r = some (ConLeche.natOpResult nm a b); ⊤⦄ := by
  refine triple_mono (natBinOpResult_specR s₀ op a b hok) ?_
  rintro r s' ⟨h1, h2, h3, h4⟩
  exact ⟨h1, h2, h3, by rw [h4, (ConLeche.Cached.NatBinOp.ofName?_some hop).2 a b]⟩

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

/-- con-leche: ConLeche/Kernel/CoreDefs.lean:48-56 Expr.isNatSuccApp — as one equation over
the tags and the projections. -/
theorem isNatSuccApp_eq (e : Expr) :
    e.isNatSuccApp = (exprTag e == ETag.app && exprTag (exprFn e) == ETag.const &&
      exprConstLevels (exprFn e) == [] && exprConstName (exprFn e) == ConLeche.natSuccName) := by
  cases e <;> try rfl
  rename_i f a
  cases f <;> try rfl
  rename_i c us
  cases us <;> rfl

/-- con-leche: ConLeche/Kernel/CoreDefs.lean:48-56 Expr.isNatSuccApp — **THEOREM 1 for
`isNatSuccApp`**: an application of the level-free `Nat.succ`. -/
theorem isNatSuccApp_spec (s₀ : AState) (a : EIdx) (x : Expr)
    (hok : CheckOK eager env fe s₀) (hda : denoteE s₀.store a = some x) :
    ⦃fun s => s = s₀⦄ ConRon.Arena.isNatSuccApp a
    ⦃fun r s' => s' = s₀ ∧ r = x.isNatSuccApp; ⊤⦄ := by
  sym only [bridge_grind, isNatSuccApp_eq] =>
    vcgen [ConRon.Arena.isNatSuccApp, ConRon.Arena.emptyLevels, ConRon.Arena.pinNatSucc,
      pinAt_specE] <;> finish

/-! ## 6. `reduceNat`'s pure side at its exits

con-leche's `reduceNat` at `pureFns F`, one equation per exit; the knot's
`whnf` slot is `ConLeche.whnf .verified eager env`. -/

/-- con-leche: ConLeche/Kernel/Core.lean:156-208 reduceNat — `Nat.succ` on a
literal-supported environment: the argument's head normal form, read. -/
theorem reduceNatP_succ {d : Nat} {c : ConLeche.Name} {a w : Expr}
    (hg : c = ConLeche.natSuccName ∧ ConLeche.natLitStored env = true)
    (hw : ConLeche.whnf mode eager env d a = .ok w) :
    ConLeche.reduceNat (ConLeche.pureFns mode eager env) env d (.app (.const c []) a) =
      .ok ((ConLeche.rawNatLit? w).map (fun n => .lit (.natVal (n + 1)))) := by
  have e1 : (ConLeche.pureFns mode eager env).whnf d a = .ok w := hw
  simp only [ConLeche.reduceNat, ite_eq_left hg, e1, bind,
    Except.bind]
  cases ConLeche.rawNatLit? w <;> rfl

/-- con-leche: ConLeche/Kernel/Core.lean:156-208 reduceNat — the unary guard
declines. -/
theorem reduceNatP_succ_no {d : Nat} {c : ConLeche.Name} {a : Expr}
    (hg : ¬ (c = ConLeche.natSuccName ∧ ConLeche.natLitStored env = true))
    (hs : c ≠ ConLeche.byteArraySizeName) :
    ConLeche.reduceNat (ConLeche.pureFns mode eager env) env d (.app (.const c []) a) = .ok none := by
  simp only [ConLeche.reduceNat, ite_eq_right hg, ite_eq_right hs]; rfl

/-- con-leche: ConLeche/Kernel/Core.lean:174-226 reduceNat — `ByteArray.size`'s reduct at
the argument's byte array literal reading (`none` unless it is one, or where the literal's
support is not stored). -/
@[expose] def sizeRes (env : Env) : Option ByteArray → Option Expr
  | some b => if ConLeche.byteLitStored env then some (.lit (.natVal b.size)) else none
  | none => none
attribute [bridge_grind =] sizeRes

/-- con-leche: ConLeche/Kernel/Core.lean:174-226 reduceNat — `ByteArray.getAsNat!`'s
reduct at the two literal readings. -/
@[expose] def getRes (env : Env) : Option ByteArray → Option Nat → Option Expr
  | some b, some i =>
    if ConLeche.byteLitStored env then some (.lit (.natVal (ConLeche.byteGetAsNat b i)))
    else none
  | _, _ => none
attribute [bridge_grind =] getRes

/-- con-leche: ConLeche/Kernel/Core.lean:174-226 reduceNat — `ByteArray.size`: the
argument's head normal form, read as a byte array literal. -/
theorem reduceNatP_size {d : Nat} {c : ConLeche.Name} {a w : Expr}
    (hc : c = ConLeche.byteArraySizeName)
    (hw : ConLeche.whnf mode eager env d a = .ok w) :
    ConLeche.reduceNat (ConLeche.pureFns mode eager env) env d (.app (.const c []) a) =
      .ok (sizeRes env (ConLeche.rawByteLit? w)) := by
  have e1 : (ConLeche.pureFns mode eager env).whnf d a = .ok w := hw
  have hg : ¬ (c = ConLeche.natSuccName ∧ ConLeche.natLitStored env = true) := by
    subst hc; exact fun h => absurd h.1 (by decide)
  simp only [ConLeche.reduceNat, ite_eq_right hg, ite_eq_left hc, e1, bind, Except.bind]
  cases ConLeche.rawByteLit? w <;> rfl

/-- con-leche: ConLeche/Kernel/Core.lean:156-208 reduceNat — the certified
binary operation: the FIRST argument is head-normalised and read; only on a
literal is the second. -/
theorem reduceNatP_bin {d : Nat} {c : ConLeche.Name} {a b w₁ : Expr}
    (hg : IsNatBinOp c)
    (h1 : ConLeche.whnf mode eager env d a = .ok w₁) :
    ConLeche.reduceNat (ConLeche.pureFns mode eager env) env d (.app (.app (.const c []) a) b) =
      (match ConLeche.rawNatLit? w₁ with
        | some n₁ => do
          match ConLeche.rawNatLit? (← ConLeche.whnf mode eager env d b) with
          | some n₂ => pure (ConLeche.natOpResult c n₁ n₂)
          | none => pure none
        | none => pure none) := by
  have e1 : (ConLeche.pureFns mode eager env).whnf d a = .ok w₁ := h1
  simp only [ConLeche.reduceNat, IsNatBinOp] at hg ⊢
  rw [ite_eq_left hg]
  simp only [e1, bind, Except.bind]
  rfl

/-- con-leche: ConLeche/Kernel/Core.lean:156-208 reduceNat — the binary
guard declines. -/
theorem reduceNatP_bin_no {d : Nat} {c : ConLeche.Name} {a b : Expr}
    (hg : ¬ (IsNatBinOp c)) (hn : c ≠ ConLeche.byteArrayGetAsNatName) :
    ConLeche.reduceNat (ConLeche.pureFns mode eager env) env d (.app (.app (.const c []) a) b) =
      .ok none := by
  simp only [ConLeche.reduceNat, IsNatBinOp] at hg ⊢
  rw [ite_eq_right hg, ite_eq_right hn]; rfl

/-- con-leche: ConLeche/Kernel/Core.lean:174-226 reduceNat — `ByteArray.getAsNat!`: the
byte array argument is head-normalised and read first; only behind a byte array literal
is the index. -/
theorem reduceNatP_get {d : Nat} {c : ConLeche.Name} {a b w₁ : Expr}
    (hc : c = ConLeche.byteArrayGetAsNatName)
    (h1 : ConLeche.whnf mode eager env d a = .ok w₁) :
    ConLeche.reduceNat (ConLeche.pureFns mode eager env) env d (.app (.app (.const c []) a) b) =
      (match ConLeche.rawByteLit? w₁ with
        | some ba => do
          let w₂ ← ConLeche.whnf mode eager env d b
          pure (getRes env (some ba) (ConLeche.rawNatLit? w₂))
        | none => pure none) := by
  have e1 : (ConLeche.pureFns mode eager env).whnf d a = .ok w₁ := h1
  have hg : ¬ IsNatBinOp c := by
    subst hc; simp only [IsNatBinOp]; decide
  simp only [ConLeche.reduceNat, IsNatBinOp] at hg ⊢
  rw [ite_eq_right hg, ite_eq_left hc]
  simp only [e1, bind, Except.bind]
  cases ConLeche.rawByteLit? w₁ with
  | none => rfl
  | some ba =>
    have e2 : (ConLeche.pureFns mode eager env).whnf d b = ConLeche.whnf mode eager env d b := rfl
    simp only [e2]
    cases ConLeche.whnf mode eager env d b with
    | error e => rfl
    | ok w₂ =>
      dsimp only
      cases ConLeche.rawNatLit? w₂ <;> rfl

/-- con-leche: ConLeche/Kernel/Core.lean:156-208 reduceNat — a subject of
neither shape declines. -/
theorem reduceNatP_none_of {d : Nat} {x : Expr}
    (h1 : ∀ c a, x ≠ .app (.const c []) a)
    (h2 : ∀ c a b, x ≠ .app (.app (.const c []) a) b) :
    ConLeche.reduceNat (ConLeche.pureFns mode eager env) env d x = .ok none := by
  simp only [ConLeche.reduceNat]
  rfl

/-- con-leche: ConLeche/Kernel/CoreDefs.lean:580-605 natOpResult — every
reduct is a literal or a `Bool` constant, hence closed. -/
theorem natOpResult_wscoped {c : ConLeche.Name} {a b d : Nat} {y : Expr}
    (h : ConLeche.natOpResult c a b = some y) : Expr.WScoped d y := by
  unfold ConLeche.natOpResult at h
  by_cases h0 : c = ConLeche.natPredName
  · rw [ite_eq_left h0] at h
    cases h; simp [Expr.WScoped]
  rw [ite_eq_right h0] at h
  by_cases h1 : c = ConLeche.natAddName
  · rw [ite_eq_left h1] at h
    cases h; simp [Expr.WScoped]
  rw [ite_eq_right h1] at h
  by_cases h2 : c = ConLeche.natSubName
  · rw [ite_eq_left h2] at h
    cases h; simp [Expr.WScoped]
  rw [ite_eq_right h2] at h
  by_cases h3 : c = ConLeche.natMulName
  · rw [ite_eq_left h3] at h
    cases h; simp [Expr.WScoped]
  rw [ite_eq_right h3] at h
  by_cases h4 : c = ConLeche.natPowName
  · rw [ite_eq_left h4] at h
    cases h; simp [Expr.WScoped]
  rw [ite_eq_right h4] at h
  by_cases h5 : c = ConLeche.natDivName
  · rw [ite_eq_left h5] at h
    cases h; simp [Expr.WScoped]
  rw [ite_eq_right h5] at h
  by_cases h6 : c = ConLeche.natModName
  · rw [ite_eq_left h6] at h
    cases h; simp [Expr.WScoped]
  rw [ite_eq_right h6] at h
  by_cases h7 : c = ConLeche.natGcdName
  · rw [ite_eq_left h7] at h
    cases h; simp [Expr.WScoped]
  rw [ite_eq_right h7] at h
  by_cases h8 : c = ConLeche.natLandName
  · rw [ite_eq_left h8] at h
    cases h; simp [Expr.WScoped]
  rw [ite_eq_right h8] at h
  by_cases h9 : c = ConLeche.natLorName
  · rw [ite_eq_left h9] at h
    cases h; simp [Expr.WScoped]
  rw [ite_eq_right h9] at h
  by_cases h10 : c = ConLeche.natXorName
  · rw [ite_eq_left h10] at h
    cases h; simp [Expr.WScoped]
  rw [ite_eq_right h10] at h
  by_cases h11 : c = ConLeche.natShiftLeftName
  · rw [ite_eq_left h11] at h
    cases h; simp [Expr.WScoped]
  rw [ite_eq_right h11] at h
  by_cases h12 : c = ConLeche.natShiftRightName
  · rw [ite_eq_left h12] at h
    cases h; simp [Expr.WScoped]
  rw [ite_eq_right h12] at h
  by_cases h13 : c = ConLeche.natBeqName
  · rw [ite_eq_left h13] at h
    cases h; simp [Expr.WScoped]
  rw [ite_eq_right h13] at h
  by_cases h14 : c = ConLeche.natBleName
  · rw [ite_eq_left h14] at h
    cases h; simp [Expr.WScoped]
  rw [ite_eq_right h14] at h
  cases h

/-! ### `reduceNat`'s exits

One `SimOOp` lemma per exit, over the subject and the callees' runs; the
`grind` lemmas of §7 restate them over the subject's projections. -/

/-- con-leche: none — a declining exit. -/
theorem reduceNat_decline {P : CheckM (Option Expr)} {d : Nat} {st : EStore} (h : P = .ok none) : SimOOp P d st none :=
  ⟨none, rfl, by simp, h⟩

/-- con-leche: ConLeche/Kernel/Core.lean:156-208 reduceNat — a unary
application of a constant WITH universe levels is no operation. -/
theorem simOOp_unary_levels {d : Nat} {st : EStore} {nm : ConLeche.Name}
    {ls : List Level} {a : Expr} (h : ls ≠ []) :
    SimOOp (ConLeche.reduceNat (ConLeche.pureFns mode eager env) env d (.app (.const nm ls) a))
      d st none :=
  reduceNat_decline <| reduceNatP_none_of
    (fun c a' h' => by
      simp only [Expr.app.injEq, Expr.const.injEq] at h'; exact h h'.1.2)
    (fun c a' b' h' => by simp at h')

/-- con-leche: ConLeche/Kernel/Core.lean:156-208 reduceNat — nor is a binary
one. -/
theorem simOOp_binary_levels {d : Nat} {st : EStore} {nm : ConLeche.Name}
    {ls : List Level} {a b : Expr} (h : ls ≠ []) :
    SimOOp (ConLeche.reduceNat (ConLeche.pureFns mode eager env) env d
      (.app (.app (.const nm ls) a) b)) d st none :=
  reduceNat_decline <| reduceNatP_none_of
    (fun c a' h' => by simp at h')
    (fun c a' b' h' => by
      simp only [Expr.app.injEq, Expr.const.injEq] at h'; exact h h'.1.1.2)

/-- con-leche: ConLeche/Kernel/Core.lean:156-208 reduceNat — the unary guard
declines. -/
theorem simOOp_succ_no {d : Nat} {st : EStore} {c : ConLeche.Name} {a : Expr}
    (hg : ¬ (c = ConLeche.natSuccName ∧ ConLeche.natLitStored env = true))
    (hs : c ≠ ConLeche.byteArraySizeName) :
    SimOOp (ConLeche.reduceNat (ConLeche.pureFns mode eager env) env d (.app (.const c []) a))
      d st none :=
  reduceNat_decline (reduceNatP_succ_no hg hs)

/-- con-leche: ConLeche/Kernel/Core.lean:156-208 reduceNat — the binary
guard declines. -/
theorem simOOp_bin_no {d : Nat} {st : EStore} {c : ConLeche.Name} {a b : Expr}
    (hg : ¬ (IsNatBinOp c)) (hn : c ≠ ConLeche.byteArrayGetAsNatName) :
    SimOOp (ConLeche.reduceNat (ConLeche.pureFns mode eager env) env d
      (.app (.app (.const c []) a) b)) d st none :=
  reduceNat_decline (reduceNatP_bin_no hg hn)

/-- con-leche: ConLeche/Kernel/Core.lean:156-208 reduceNat — a binary
application whose head is not a constant. -/
theorem simOOp_bin_nc {d : Nat} {st : EStore} {f a b : Expr}
    (h : ∀ n us, f ≠ .const n us) :
    SimOOp (ConLeche.reduceNat (ConLeche.pureFns mode eager env) env d (.app (.app f a) b))
      d st none :=
  reduceNat_decline <| reduceNatP_none_of
    (fun c a' h' => by simp at h')
    (fun c a' b' h' => by simp only [Expr.app.injEq] at h'; exact h c [] h'.1.1)

/-- con-leche: ConLeche/Kernel/Core.lean:156-208 reduceNat — not an
application at all. -/
theorem simOOp_na {d : Nat} {st : EStore} {x : Expr} (h : ∀ f a, x ≠ .app f a) :
    SimOOp (ConLeche.reduceNat (ConLeche.pureFns mode eager env) env d x) d st none :=
  reduceNat_decline <|
    reduceNatP_none_of (fun _ _ h' => h _ _ h') (fun _ _ _ h' => h _ _ h')

/-- con-leche: ConLeche/Kernel/Core.lean:156-208 reduceNat — the certified
binary operation FIRES. -/
theorem simOOp_bin_fire {d n₁ n₂ : Nat} {nm : ConLeche.Name}
    {a b w₁ w₂ : Expr} {st : EStore} {r : Option EIdx}
    (hb : IsNatBinOp nm)
    (hw₁ : ConLeche.whnf mode eager env d a = .ok w₁)
    (hr₁ : some n₁ = ConLeche.rawNatLit? w₁)
    (hw₂ : ConLeche.whnf mode eager env d b = .ok w₂)
    (hr₂ : some n₂ = ConLeche.rawNatLit? w₂)
    (hres : denoteEO st r = some (ConLeche.natOpResult nm n₁ n₂)) :
    SimOOp (ConLeche.reduceNat (ConLeche.pureFns mode eager env) env d
      (.app (.app (.const nm []) a) b)) d st r := by
  refine ⟨_, hres, fun y hy => natOpResult_wscoped hy, ?_⟩
  rw [reduceNatP_bin hb (hw₁), ← hr₁]
  simp only [bind, Except.bind, hw₂,
    ← hr₂]
  rfl

/-- con-leche: ConLeche/Kernel/Core.lean:156-208 reduceNat — the second
argument is not a literal. -/
theorem simOOp_bin_snd {d n₁ : Nat} {nm : ConLeche.Name}
    {a b w₁ w₂ : Expr} {st : EStore}
    (hb : IsNatBinOp nm)
    (hw₁ : ConLeche.whnf mode eager env d a = .ok w₁)
    (hr₁ : some n₁ = ConLeche.rawNatLit? w₁)
    (hw₂ : ConLeche.whnf mode eager env d b = .ok w₂)
    (hr₂ : none = ConLeche.rawNatLit? w₂) :
    SimOOp (ConLeche.reduceNat (ConLeche.pureFns mode eager env) env d
      (.app (.app (.const nm []) a) b)) d st none := by
  refine reduceNat_decline ?_
  rw [reduceNatP_bin hb (hw₁), ← hr₁]
  simp only [bind, Except.bind, hw₂,
    ← hr₂]
  rfl

/-- con-leche: ConLeche/Kernel/Core.lean:156-208 reduceNat — the first
argument is not a literal. -/
theorem simOOp_bin_fst {d : Nat} {nm : ConLeche.Name} {a b w₁ : Expr}
    {st : EStore}
    (hb : IsNatBinOp nm)
    (hw₁ : ConLeche.whnf mode eager env d a = .ok w₁)
    (hr₁ : none = ConLeche.rawNatLit? w₁) :
    SimOOp (ConLeche.reduceNat (ConLeche.pureFns mode eager env) env d
      (.app (.app (.const nm []) a) b)) d st none :=
  reduceNat_decline (by rw [reduceNatP_bin hb hw₁, ← hr₁]; rfl)

/-! ## 7. `reduceNat`'s exits as `grind` lemmas

Over the subject's projections: a unary application `.app (.const c []) a`
is `exprTag x = app`, `exprTag (exprFn x) = const`, `exprConstLevels (exprFn
x) = []`, with `c = exprConstName (exprFn x)` and `a = exprArg x`; a binary
one is the same one `exprFn` deeper.  Each exit's conclusion is its pattern,
with the callees' runs (`whnf`, `rawNatLit?`) whose answers it reads. -/

/-- con-leche: none — a term tagged `app` IS an application of its
projections. -/
theorem exprTag_app {e : Expr} (h : exprTag e = ETag.app) : e = .app (exprFn e) (exprArg e) := by
  cases e <;> first | rfl | (simp only [exprTag] at h; exact absurd h (by decide))

/-- con-leche: none — a term tagged `const` IS a constant of its
projections. -/
theorem exprTag_const {e : Expr} (h : exprTag e = ETag.const) :
    e = .const (exprConstName e) (exprConstLevels e) := by
  cases e <;> first | rfl | (simp only [exprTag] at h; exact absurd h (by decide))

/-- con-leche: ConLeche/Kernel/Core.lean:156-208 reduceNat — **`reduceNat`'s
answer, named** (the statement's `SimOOp (…)`, which `grind` must
not see as a `fun`). -/
def NatRed (mode : CheckMode) (eager : Bool) (env : Env) (d : Nat) (x : Expr) (st : EStore) (r : Option EIdx) : Prop :=
  SimOOp (ConLeche.reduceNat (ConLeche.pureFns mode eager env) env d x) d st r

/-- con-leche: ConLeche/Kernel/Core.lean:156-208 reduceNat — the `Nat.succ`
reduct of a literal. -/
@[expose] def succLit (n : Nat) : Expr := .lit (.natVal (n + 1))
/-- con-leche: none — `succLit` unfolded. -/
@[bridge_grind =] theorem succLit_eq (n : Nat) : succLit n = .lit (.natVal (n + 1)) := rfl

/-- con-leche: ConLeche/Kernel/Core.lean:156-208 reduceNat — the binary reduct
at the two literal readings (`none` unless both are literals). -/
def binRes (c : ConLeche.Name) : Option Nat → Option Nat → Option Expr
  | some a, some b => ConLeche.natOpResult c a b
  | _, _ => none
attribute [bridge_grind =] binRes

/-- con-leche: none — a declining exit. -/
theorem natRed_decline {d : Nat} {x : Expr} {st : EStore}
    (h : ConLeche.reduceNat (ConLeche.pureFns mode eager env) env d x = .ok none) : NatRed mode eager env d x st none :=
  reduceNat_decline h

/-- con-leche: ConLeche/Kernel/Core.lean:156-208 reduceNat — not an
application. -/
theorem natRed_na {d : Nat} {x : Expr} {st : EStore} (h : exprTag x ≠ ETag.app) :
    NatRed mode eager env d x st none :=
  simOOp_na (fun f a he => h (by rw [he]; rfl))
grind_pattern [bridge_grind] natRed_na => NatRed mode eager env d x st none

/-- con-leche: ConLeche/Kernel/Core.lean:156-208 reduceNat — the head is
neither a constant nor an application. -/
theorem natRed_un_other {d : Nat} {x : Expr} {st : EStore}
    (h1 : exprTag (exprFn x) ≠ ETag.const) (h2 : exprTag (exprFn x) ≠ ETag.app) :
    NatRed mode eager env d x st none := by
  refine natRed_decline (reduceNatP_none_of ?_ ?_)
  · intro c a he; subst he; exact h1 rfl
  · intro c a b he; subst he; exact h2 rfl
grind_pattern [bridge_grind] natRed_un_other => NatRed mode eager env d x st none

/-- con-leche: ConLeche/Kernel/Core.lean:156-208 reduceNat — a unary
application of a constant with universe levels. -/
theorem natRed_un_levels {d : Nat} {x : Expr} {st : EStore}
    (h1 : exprTag x = ETag.app) (h2 : exprTag (exprFn x) = ETag.const)
    (h3 : exprConstLevels (exprFn x) ≠ []) : NatRed mode eager env d x st none := by
  rw [exprTag_app h1, exprTag_const h2]
  exact simOOp_unary_levels h3
grind_pattern [bridge_grind] natRed_un_levels => NatRed mode eager env d x st none

/-- con-leche: ConLeche/Kernel/Core.lean:156-208 reduceNat — the unary guard
declines. -/
theorem natRed_succ_no {d : Nat} {x : Expr} {st : EStore}
    (h1 : exprTag x = ETag.app) (h2 : exprTag (exprFn x) = ETag.const)
    (h3 : exprConstLevels (exprFn x) = [])
    (hg : ¬ ((exprConstName (exprFn x) = ConLeche.natSuccName ∧
      ConLeche.natLitStored env = true) ∨ exprConstName (exprFn x) = ConLeche.byteArraySizeName)) :
    NatRed mode eager env d x st none := by
  rw [exprTag_app h1, exprTag_const h2, h3]
  exact simOOp_succ_no (fun h => hg (.inl h)) (fun h => hg (.inr h))
grind_pattern [bridge_grind] natRed_succ_no => NatRed mode eager env d x st none

/-- con-leche: ConLeche/Kernel/Core.lean:174-226 reduceNat — `ByteArray.size`: the
argument's head normal form, read as a byte array literal (`sizeRes`). -/
theorem natRed_size {d : Nat} {x w : Expr} {st : EStore} {r : Option EIdx}
    (h1 : exprTag x = ETag.app) (h2 : exprTag (exprFn x) = ETag.const)
    (h3 : exprConstLevels (exprFn x) = [])
    (hn : exprConstName (exprFn x) = ConLeche.byteArraySizeName)
    (hw : ConLeche.whnf mode eager env d (exprArg x) = .ok w)
    (hr : denoteEO st r = some (sizeRes env (ConLeche.rawByteLit? w))) :
    NatRed mode eager env d x st r := by
  refine ⟨_, hr, ?_, ?_⟩
  · intro y hy
    cases h : ConLeche.rawByteLit? w <;> rw [h] at hy <;> simp only [sizeRes] at hy
    · cases hy
    · split at hy <;> cases hy
      simp [Expr.WScoped]
  · rw [exprTag_app h1, exprTag_const h2, h3]
    exact reduceNatP_size hn hw
grind_pattern [bridge_grind] natRed_size =>
  NatRed mode eager env d x st r, ConLeche.whnf mode eager env d (exprArg x), ConLeche.rawByteLit? w

/-- con-leche: ConLeche/Kernel/Core.lean:156-208 reduceNat — `Nat.succ`: the
argument's head normal form, read (`none` on a non-literal). -/
theorem natRed_succ {d : Nat} {x w : Expr} {st : EStore} {r : Option EIdx}
    (h1 : exprTag x = ETag.app) (h2 : exprTag (exprFn x) = ETag.const)
    (h3 : exprConstLevels (exprFn x) = [])
    (hn : exprConstName (exprFn x) = ConLeche.natSuccName)
    (hs : ConLeche.natLitStored env = true)
    (hw : ConLeche.whnf mode eager env d (exprArg x) = .ok w)
    (hr : denoteEO st r = some ((ConLeche.rawNatLit? w).map succLit)) :
    NatRed mode eager env d x st r := by
  refine ⟨_, hr, ?_, ?_⟩
  · intro y hy
    cases h : ConLeche.rawNatLit? w <;> rw [h] at hy <;> cases hy
    simp [succLit, Expr.WScoped]
  · rw [exprTag_app h1, exprTag_const h2, h3, hn]
    exact reduceNatP_succ ⟨rfl, hs⟩ hw
grind_pattern [bridge_grind] natRed_succ =>
  NatRed mode eager env d x st r, ConLeche.whnf mode eager env d (exprArg x), ConLeche.rawNatLit? w

/-- con-leche: ConLeche/Kernel/Core.lean:156-208 reduceNat — a binary
application whose head is not a constant. -/
theorem natRed_bin_nc {d : Nat} {x : Expr} {st : EStore}
    (h1 : exprTag x = ETag.app) (h2 : exprTag (exprFn x) = ETag.app)
    (h3 : exprTag (exprFn (exprFn x)) ≠ ETag.const) : NatRed mode eager env d x st none := by
  rw [exprTag_app h1, exprTag_app h2]
  exact simOOp_bin_nc (fun n us he => h3 (by rw [he]; rfl))
grind_pattern [bridge_grind] natRed_bin_nc => NatRed mode eager env d x st none

/-- con-leche: ConLeche/Kernel/Core.lean:156-208 reduceNat — a binary
application of a constant with universe levels. -/
theorem natRed_bin_levels {d : Nat} {x : Expr} {st : EStore}
    (h1 : exprTag x = ETag.app) (h2 : exprTag (exprFn x) = ETag.app)
    (h3 : exprTag (exprFn (exprFn x)) = ETag.const)
    (h4 : exprConstLevels (exprFn (exprFn x)) ≠ []) : NatRed mode eager env d x st none := by
  rw [exprTag_app h1, exprTag_app h2, exprTag_const h3]
  exact simOOp_binary_levels h4
grind_pattern [bridge_grind] natRed_bin_levels => NatRed mode eager env d x st none

/-- con-leche: ConLeche/Kernel/Core.lean:156-208 reduceNat — neither binary
guard. -/
theorem natRed_bin_no {d : Nat} {x : Expr} {st : EStore}
    (h1 : exprTag x = ETag.app) (h2 : exprTag (exprFn x) = ETag.app)
    (h3 : exprTag (exprFn (exprFn x)) = ETag.const)
    (h4 : exprConstLevels (exprFn (exprFn x)) = [])
    (hg : ConLeche.Cached.NatBinOp.ofName? (exprConstName (exprFn (exprFn x))) = none ∧
      exprConstName (exprFn (exprFn x)) ≠ ConLeche.byteArrayGetAsNatName) :
    NatRed mode eager env d x st none := by
  rw [exprTag_app h1, exprTag_app h2, exprTag_const h3, h4]
  exact simOOp_bin_no (ConLeche.Cached.NatBinOp.ofName?_none hg.1) hg.2
grind_pattern [bridge_grind] natRed_bin_no => NatRed mode eager env d x st none

/-- con-leche: ConLeche/Kernel/Core.lean:174-226 reduceNat — `ByteArray.getAsNat!`, the
first argument not a byte array literal. -/
theorem natRed_get_fst {d : Nat} {x w : Expr} {st : EStore}
    (h1 : exprTag x = ETag.app) (h2 : exprTag (exprFn x) = ETag.app)
    (h3 : exprTag (exprFn (exprFn x)) = ETag.const)
    (h4 : exprConstLevels (exprFn (exprFn x)) = [])
    (hn : exprConstName (exprFn (exprFn x)) = ConLeche.byteArrayGetAsNatName)
    (hw : ConLeche.whnf mode eager env d (exprArg (exprFn x)) = .ok w)
    (hr : ConLeche.rawByteLit? w = none) : NatRed mode eager env d x st none := by
  refine natRed_decline ?_
  rw [exprTag_app h1, exprTag_app h2, exprTag_const h3, h4, reduceNatP_get hn hw, hr]
  rfl
grind_pattern [bridge_grind] natRed_get_fst =>
  NatRed mode eager env d x st none, ConLeche.whnf mode eager env d (exprArg (exprFn x)),
  ConLeche.rawByteLit? w

/-- con-leche: ConLeche/Kernel/Core.lean:174-226 reduceNat — `ByteArray.getAsNat!` on a
byte array literal: the index's head normal form, read (`getRes`). -/
theorem natRed_get {d : Nat} {x w₁ w₂ : Expr} {st : EStore} {r : Option EIdx}
    (h1 : exprTag x = ETag.app) (h2 : exprTag (exprFn x) = ETag.app)
    (h3 : exprTag (exprFn (exprFn x)) = ETag.const)
    (h4 : exprConstLevels (exprFn (exprFn x)) = [])
    (hn : exprConstName (exprFn (exprFn x)) = ConLeche.byteArrayGetAsNatName)
    (hw₁ : ConLeche.whnf mode eager env d (exprArg (exprFn x)) = .ok w₁)
    (hs : (ConLeche.rawByteLit? w₁).isSome = true)
    (hw₂ : ConLeche.whnf mode eager env d (exprArg x) = .ok w₂)
    (hr : denoteEO st r = some (getRes env (ConLeche.rawByteLit? w₁)
      (ConLeche.rawNatLit? w₂))) : NatRed mode eager env d x st r := by
  obtain ⟨ba, hba⟩ := Option.isSome_iff_exists.mp hs
  rw [hba] at hr
  refine ⟨_, hr, ?_, ?_⟩
  · intro y hy
    cases h : ConLeche.rawNatLit? w₂ <;> rw [h] at hy <;> simp only [getRes] at hy
    · cases hy
    · split at hy <;> cases hy
      simp [Expr.WScoped]
  · rw [exprTag_app h1, exprTag_app h2, exprTag_const h3, h4, reduceNatP_get hn hw₁, hba]
    simp only [bind, Except.bind, hw₂]
    cases ConLeche.rawNatLit? w₂ <;> rfl
grind_pattern [bridge_grind] natRed_get =>
  NatRed mode eager env d x st r, ConLeche.whnf mode eager env d (exprArg (exprFn x)),
  ConLeche.whnf mode eager env d (exprArg x), ConLeche.rawByteLit? w₁, ConLeche.rawNatLit? w₂

/-- con-leche: ConLeche/Kernel/Core.lean:156-208 reduceNat — the certified
operation, the first argument not a literal. -/
theorem natRed_bin_fst {d : Nat} {x w : Expr} {st : EStore}
    (h1 : exprTag x = ETag.app) (h2 : exprTag (exprFn x) = ETag.app)
    (h3 : exprTag (exprFn (exprFn x)) = ETag.const)
    (h4 : exprConstLevels (exprFn (exprFn x)) = [])
    (hg : ConLeche.Cached.NatBinOp.ofName? (exprConstName (exprFn (exprFn x))) ≠ none)
    (hw : ConLeche.whnf mode eager env d (exprArg (exprFn x)) = .ok w)
    (hr : ConLeche.rawNatLit? w = none) : NatRed mode eager env d x st none := by
  rw [exprTag_app h1, exprTag_app h2, exprTag_const h3, h4]
  exact simOOp_bin_fst (isNatBinOp_of_ne_none hg) hw hr.symm
grind_pattern [bridge_grind] natRed_bin_fst =>
  NatRed mode eager env d x st none, ConLeche.whnf mode eager env d (exprArg (exprFn x)), ConLeche.rawNatLit? w

/-- con-leche: ConLeche/Kernel/Core.lean:156-208 reduceNat — the certified
operation on a literal first argument: it fires, or the second is not a
literal (`binRes`). -/
theorem natRed_bin {d : Nat} {x w₁ w₂ : Expr} {st : EStore} {r : Option EIdx}
    (h1 : exprTag x = ETag.app) (h2 : exprTag (exprFn x) = ETag.app)
    (h3 : exprTag (exprFn (exprFn x)) = ETag.const)
    (h4 : exprConstLevels (exprFn (exprFn x)) = [])
    (hg : ConLeche.Cached.NatBinOp.ofName? (exprConstName (exprFn (exprFn x))) ≠ none)
    (hw₁ : ConLeche.whnf mode eager env d (exprArg (exprFn x)) = .ok w₁)
    (hs : (ConLeche.rawNatLit? w₁).isSome = true)
    (hw₂ : ConLeche.whnf mode eager env d (exprArg x) = .ok w₂)
    (hr : denoteEO st r = some (binRes (exprConstName (exprFn (exprFn x)))
      (ConLeche.rawNatLit? w₁) (ConLeche.rawNatLit? w₂))) : NatRed mode eager env d x st r := by
  rw [exprTag_app h1, exprTag_app h2, exprTag_const h3, h4]
  have hg := isNatBinOp_of_ne_none hg
  obtain ⟨n₁, hn₁⟩ := Option.isSome_iff_exists.mp hs
  rw [hn₁] at hr
  cases hn₂ : ConLeche.rawNatLit? w₂ with
  | none =>
    rw [hn₂] at hr
    simp only [binRes, denoteEO] at hr
    cases r with
    | none => exact simOOp_bin_snd hg hw₁ hn₁.symm hw₂ hn₂.symm
    | some r => simp [Option.map_eq_some_iff] at hr
  | some n₂ =>
    rw [hn₂] at hr
    exact simOOp_bin_fire hg hw₁ hn₁.symm hw₂ hn₂.symm hr
grind_pattern [bridge_grind] natRed_bin =>
  NatRed mode eager env d x st r, ConLeche.whnf mode eager env d (exprArg (exprFn x)),
  ConLeche.whnf mode eager env d (exprArg x), ConLeche.rawNatLit? w₁, ConLeche.rawNatLit? w₂

/-! ## 8. `reduceNat` -/

/-- con-leche: ConLeche/Kernel/Core.lean:156-208 reduceNat — `reduceNat` at a
given subject, its answer `NatRed`: fifty verification conditions,
one per exit and per callee precondition, each closed by `grind` from the
exits of §7. -/
theorem reduceNat_specR {fuel : Nat} (hsim : KnotSpec eager env fe fuel)
    (s₀ : AState) (d : Nat) (e : EIdx) (x : Expr) (hok : CheckOK eager env fe s₀)
    (hden : denoteE s₀.store e = some x) (hwx : Expr.WScoped d x) :
    ⦃fun s => s = s₀⦄
      ConRon.Arena.reduceNat (coreKnot .verified eager fe id fuel) fe d e
    ⦃fun r s' => CheckOK eager env fe s' ∧ Ext s₀.store s'.store ∧
        s'.pins = s₀.pins ∧ NatRed .verified eager env d x s'.store r; ⊤⦄ := by
  -- `gen := 16`, `ematch := 10`: the callees are stated at `exprFn (exprFn x)`, behind the
  -- application spine and the knot's `whnf`, past the default generation and e-matching limits
  sym only [bridge_grind, hok.natLitEq, hok.byteLitEq] =>
    vcgen [ConRon.Arena.reduceNat, ConRon.Arena.emptyLevels, ConRon.Arena.pinNatSucc,
      ConRon.Arena.reduceNatByteSize, ConRon.Arena.reduceNatByteGet,
      ConRon.Arena.byteArraySizeName, ConRon.Arena.pinByteArraySize,
      ConRon.Arena.byteArrayGetAsNatName, ConRon.Arena.pinByteArrayGetAsNat,
      KnotSpec.whnfS hsim, rawNatLit?_specA (eager := eager) (env := env) (fe := fe),
      rawByteLit?_specA (eager := eager) (env := env) (fe := fe),
      natBinOpOfName?_spec (eager := eager) (env := env) (fe := fe)
        (nm := exprConstName (exprFn (exprFn x))),
      natBinOpResult_spec (eager := eager) (env := env) (fe := fe)
        (nm := exprConstName (exprFn (exprFn x))),
      litNatSized_spec (eager := eager) (env := env) (fe := fe),
      internE_specC (eager := eager) (env := env) (fe := fe), pinAt_specE] <;> finish (gen := 16) (ematch := 10)

/-- con-leche: ConLeche/Kernel/Core.lean:156-208 reduceNat — **THEOREM 1 for
`reduceNat`**: the literal acceleration, run in the `whnf` loop before
delta-unfolding.  The divergence audit's D15 is preserved by the twin —
the FIRST argument is head-normalised and, unless it is a literal, the step
declines without touching the second — so the two call sequences agree and
the proof is a straight walk (`reduceNat_specR`, by `vcgen` and `grind`). -/
theorem reduceNat_spec {fuel : Nat} (hsim : KnotSpec eager env fe fuel)
    (s₀ : AState) (d : Nat) (e : EIdx) (hok : CheckOK eager env fe s₀)
    (hdw : ∃ x, denoteE s₀.store e = some x ∧ Expr.WScoped d x) :
    ⦃fun s => s = s₀⦄
      ConRon.Arena.reduceNat (coreKnot .verified eager fe id fuel) fe d e
    ⦃fun r s' => CheckOK eager env fe s' ∧ Ext s₀.store s'.store ∧
        s'.pins = s₀.pins ∧
        ∀ x, denoteE s₀.store e = some x →
          SimOOp (ConLeche.reduceNat (ConLeche.pureFns .verified eager env) env d x) d
            s'.store r; ⊤⦄ := by
  obtain ⟨x, hden, hwx⟩ := hdw
  refine triple_mono (reduceNat_specR hsim s₀ d e x hok hden hwx) ?_
  rintro r s' ⟨h1, h2, h3, h4⟩
  refine ⟨h1, h2, h3, fun y hy => ?_⟩
  rw [hden] at hy
  cases hy
  exact h4

/-! ## 9. The axiom census -/

section Census

#print axioms rawNatLit?_spec
#print axioms natBinOpOfName?_spec
#print axioms natBinOpResult_spec
#print axioms constE_spec
#print axioms natOpResult_wscoped
#print axioms reduceNat_spec

end Census

end ConRon.Bridge.Core
