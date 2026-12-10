/-
# `ConRon.Bridge.Checker.ByteOpCore` — the certified byte array operations' core family

lean4#16917 certifies `ByteArray.size`, `ByteArray.getAsNat!` and `UInt8.ofNat` at their
definitions (`Bridge/Checker/ByteOp.lean`, `checkByteOp_bridge`).  This module is Theorem 1
of the core functions that gate reads (`ConLeche/Kernel/CoreDefs.lean:990-1133`), each an
EQUATION with the con-leche function of the same name:

* the recurrences' terms — `byteArrayOfList`, `byteListCons`, `byteListNil`, `byteNat`,
  `charCode` — as denotations, and `byteOpEquations` as `EqPairsDenote`;
* the guards — `byteArraySupported`, `byteLitSupported`, `byteOpGuard`, `byteOpStoredOk`
  (with `byteOpTy`), `byteOpReads` — at an index `fe2` answering an environment `env2`
  through `IFEnvOK` alone (the gates read them in the environment WITH the declaration,
  where the core invariant `CheckOK` is not available);
* the projection towers — `appOfConst`, `fieldBodyOk`, `structTypeValued`, `byteFieldOk`,
  `bitVecFinOk`, `byteTowerOk`, `charTowerOk`, `byteOpTowerOk` — at the core invariant's
  own index (`structTypeValued` reads a level through the `readL` memo).
-/
module

public import ConRon.Bridge.Checker.DeclVal
public import ConRon.Bridge.Core.Walks.StrLit
import ConRon.Bridge.Core.Walks.ProjLit
public import ConRon.Bridge.Core.Walks.PropRead
import ConRon.Bridge.Core.Walks.IotaLeaves
import ConRon.Bridge.Core.Walks.Former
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

/-! ## 1. The recurrences' terms -/

/-- con-leche: ConLeche/Kernel/CoreDefs.lean:1002-1005 byteNat — **THEOREM 1 for
`byteNat`**: three projections. -/
theorem byteNat_spec (s₀ : AState) (x : EIdx)
    (hok : CheckOK eager env fe s₀) (hx : (denoteE s₀.store x).isSome = true) :
    ⦃fun s => s = s₀⦄ ConRon.Arena.byteNat x
    ⦃fun h s' => CheckOK eager env fe s' ∧ Ext s₀.store s'.store ∧
        s'.pins = s₀.pins ∧ denoteE s'.store h = (denoteE s₀.store x).map ConLeche.byteNat; ⊤⦄ := by
  sym only [bridge_grind, ConLeche.byteNat] =>
    vcgen [ConRon.Arena.byteNat, ConRon.Arena.pinUInt8, ConRon.Arena.pinBitVec,
      ConRon.Arena.pinFin, pinAt_specE,
      internE_specC (eager := eager) (env := env) (fe := fe)] <;> finish

/-- con-leche: ConLeche/Kernel/CoreDefs.lean:1127-1129 charCode — **THEOREM 1 for
`charCode`**: four projections. -/
theorem charCode_spec (s₀ : AState) (c : EIdx)
    (hok : CheckOK eager env fe s₀) (hc : (denoteE s₀.store c).isSome = true) :
    ⦃fun s => s = s₀⦄ ConRon.Arena.charCode c
    ⦃fun h s' => CheckOK eager env fe s' ∧ Ext s₀.store s'.store ∧
        s'.pins = s₀.pins ∧ denoteE s'.store h = (denoteE s₀.store c).map ConLeche.charCode; ⊤⦄ := by
  sym only [bridge_grind, ConLeche.charCode] =>
    vcgen [ConRon.Arena.charCode, ConRon.Arena.pinChar, ConRon.Arena.pinUInt32,
      ConRon.Arena.pinBitVec, ConRon.Arena.pinFin, pinAt_specE,
      internE_specC (eager := eager) (env := env) (fe := fe)] <;>
    -- `gen := 16`, `ematch := 10`: four interns, the code point's handle's denotation carried
    -- along the extension chain to the last store
    finish (gen := 16) (ematch := 10)

/-- con-leche: ConLeche/Kernel/CoreDefs.lean:999-1000 byteListNil — **THEOREM 1 for
`byteListNil`**. -/
theorem byteListNil_spec (s₀ : AState) (hok : CheckOK eager env fe s₀) :
    ⦃fun s => s = s₀⦄ ConRon.Arena.byteListNil
    ⦃fun h s' => CheckOK eager env fe s' ∧ Ext s₀.store s'.store ∧
        s'.pins = s₀.pins ∧ denoteE s'.store h = some ConLeche.byteListNil; ⊤⦄ := by
  sym only [bridge_grind, denoteLsView_eq, ConRon.Arena.denoteLList, ← lsViewOK_single,
      viewOK_const_of_denote, ConLeche.byteListNil] =>
    vcgen [ConRon.Arena.byteListNil, ConRon.Arena.pinListNil, ConRon.Arena.pinUInt8,
      ConRon.Arena.constEZero, ConRon.Arena.zeroLevel, pinAt_specE,
      internLsNode_okS (eager := eager) (env := env) (fe := fe),
      constE_specA (eager := eager) (env := env) (fe := fe),
      internE_specC (eager := eager) (env := env) (fe := fe)] <;>
    -- `gen := 16`, `ematch := 10`: the spine's nodes' denotations carried along the interns'
    -- extension chain to the last store
    finish (gen := 16) (ematch := 10)

/-- con-leche: ConLeche/Kernel/CoreDefs.lean:995-997 byteListCons — **THEOREM 1 for
`byteListCons`**. -/
theorem byteListCons_spec (s₀ : AState) (x l : EIdx)
    (hok : CheckOK eager env fe s₀) (hx : (denoteE s₀.store x).isSome = true)
    (hl : (denoteE s₀.store l).isSome = true) :
    ⦃fun s => s = s₀⦄ ConRon.Arena.byteListCons x l
    ⦃fun h s' => CheckOK eager env fe s' ∧ Ext s₀.store s'.store ∧
        s'.pins = s₀.pins ∧ denoteE s'.store h = opt2 ConLeche.byteListCons (denoteE s₀.store x) (denoteE s₀.store l); ⊤⦄ := by
  sym only [bridge_grind, denoteLsView_eq, ConRon.Arena.denoteLList, ← lsViewOK_single,
      viewOK_const_of_denote, ConLeche.byteListCons] =>
    vcgen [ConRon.Arena.byteListCons, ConRon.Arena.pinListCons, ConRon.Arena.pinUInt8,
      ConRon.Arena.constEZero, ConRon.Arena.zeroLevel, pinAt_specE,
      internLsNode_okS (eager := eager) (env := env) (fe := fe),
      constE_specA (eager := eager) (env := env) (fe := fe),
      internE_specC (eager := eager) (env := env) (fe := fe)] <;>
    -- `gen := 16`, `ematch := 10`: the spine's nodes' denotations carried along the interns'
    -- extension chain to the last store
    finish (gen := 16) (ematch := 10)

/-- con-leche: ConLeche/Kernel/CoreDefs.lean:990-993 byteArrayOfList — **THEOREM 1 for
`byteArrayOfList`**. -/
theorem byteArrayOfList_spec (s₀ : AState) (l : EIdx)
    (hok : CheckOK eager env fe s₀) (hl : (denoteE s₀.store l).isSome = true) :
    ⦃fun s => s = s₀⦄ ConRon.Arena.byteArrayOfList l
    ⦃fun h s' => CheckOK eager env fe s' ∧ Ext s₀.store s'.store ∧
        s'.pins = s₀.pins ∧ denoteE s'.store h = (denoteE s₀.store l).map ConLeche.byteArrayOfList; ⊤⦄ := by
  sym only [bridge_grind, denoteLsView_eq, ConRon.Arena.denoteLList, ← lsViewOK_single,
      viewOK_const_of_denote, ConLeche.byteArrayOfList] =>
    vcgen [ConRon.Arena.byteArrayOfList, ConRon.Arena.pinArrayMk, ConRon.Arena.pinUInt8,
      ConRon.Arena.pinByteArrayMk,
      ConRon.Arena.constEZero, ConRon.Arena.zeroLevel, pinAt_specE,
      internLsNode_okS (eager := eager) (env := env) (fe := fe),
      constE_specA (eager := eager) (env := env) (fe := fe),
      internE_specC (eager := eager) (env := env) (fe := fe)] <;>
    -- `gen := 16`, `ematch := 10`: the spine's nodes' denotations carried along the interns'
    -- extension chain to the last store
    finish (gen := 16) (ematch := 10)

section Equations

/-! The operation is compared against three pins: the name handles as `idxOfName`
(`Bridge/Grind.lean` §6), for these walks only. -/
local grind_pattern [bridge_grind] nameIdx => denoteN st.ns n
local grind_pattern [bridge_grind] NameIdx.some => NameIdx st n (some nm)

/-- con-leche: ConLeche/Kernel/CoreDefs.lean:1007-1029 byteOpEquations — the variable
`x : UInt8`. -/
@[expose] def byteX (d : Nat) : Expr := .fvar d (.const ConLeche.uint8Name [])

/-- con-leche: ConLeche/Kernel/CoreDefs.lean:1007-1029 byteOpEquations — the variable
`l : List UInt8`. -/
@[expose] def byteL (d : Nat) : Expr :=
  .fvar (d + 1) (.app (.const ConLeche.listName [.zero]) (.const ConLeche.uint8Name []))

/-- con-leche: ConLeche/Kernel/CoreDefs.lean:1007-1029 byteOpEquations — the variable
`i : Nat`. -/
@[expose] def byteI (d : Nat) : Expr := .fvar (d + 2) (.const ConLeche.natName [])

/-- con-leche: ConLeche/Kernel/CoreDefs.lean:1007-1029 byteOpEquations — the function with
its `let` prefix named (`byteX`, `byteL`, `byteI`). -/
theorem byteOpEquations_eq (d : Nat) (c : ConLeche.Name) :
    ConLeche.byteOpEquations d c =
      if c = ConLeche.byteArraySizeName then
        [(.app (.const c []) (ConLeche.byteArrayOfList ConLeche.byteListNil),
            .const ConLeche.natZeroName []),
         (.app (.const c []) (ConLeche.byteArrayOfList (ConLeche.byteListCons (byteX d) (byteL d))),
            .app (.const ConLeche.natSuccName [])
              (.app (.const c []) (ConLeche.byteArrayOfList (byteL d))))]
      else if c = ConLeche.byteArrayGetAsNatName then
        [(.app (.app (.const c []) (ConLeche.byteArrayOfList ConLeche.byteListNil)) (byteI d),
            .const ConLeche.natZeroName []),
         (.app (.app (.const c [])
              (ConLeche.byteArrayOfList (ConLeche.byteListCons (byteX d) (byteL d))))
              (.app (.const ConLeche.natSuccName []) (byteI d)),
            .app (.app (.const c []) (ConLeche.byteArrayOfList (byteL d))) (byteI d)),
         (.app (.app (.const c [])
              (ConLeche.byteArrayOfList (ConLeche.byteListCons (byteX d) (byteL d))))
              (.const ConLeche.natZeroName []),
            ConLeche.byteNat (byteX d))]
      else if c = ConLeche.uint8OfNatName then
        [(ConLeche.byteNat (.app (.const c []) (byteI d)),
            .app (.app (.const ConLeche.natModName []) (byteI d)) (.lit (.natVal 256)))]
      else [] := rfl

/-- con-leche: ConLeche/Kernel/CoreDefs.lean:1007-1029 byteOpEquations — the twin's `let`
prefix: the three variables, `Nat.zero`, `Nat.succ` and the three byte arrays. -/
structure ByteEqCtx where
  x : EIdx
  i : EIdx
  z : EIdx
  sN : NIdx
  baNil : EIdx
  baCons : EIdx
  baL : EIdx

/-- con-leche: ConLeche/Kernel/CoreDefs.lean:1007-1029 byteOpEquations — the twin's `let`
prefix's first stage: the variables `x : UInt8` and `l : List UInt8`. -/
def byteEqXL (d : Nat) : AM (EIdx × EIdx) := do
  let un ← pinUInt8
  let uc ← constE un
  let x ← internE (.fvar d uc)
  let ln ← pinList
  let lc ← constEZero ln
  let lty ← internE (.app lc uc)
  let l ← internE (.fvar (d + 1) lty)
  pure (x, l)

/-- con-leche: ConLeche/Kernel/CoreDefs.lean:1007-1029 byteOpEquations — the twin's `let`
prefix's second stage: the variable `i : Nat`, `Nat.zero` and `Nat.succ`'s name. -/
def byteEqIZ (d : Nat) : AM (EIdx × EIdx × NIdx) := do
  let nn ← pinNat
  let natTy ← constE nn
  let i ← internE (.fvar (d + 2) natTy)
  let zn ← pinNatZero
  let z ← constE zn
  let sN ← pinNatSucc
  pure (i, z, sN)

/-- con-leche: ConLeche/Kernel/CoreDefs.lean:1007-1029 byteOpEquations — the twin's `let`
prefix, interned (the Rust's `byte_eq_ctx`), in three stages. -/
def byteEqCtx (d : Nat) : AM ByteEqCtx := do
  let xl ← byteEqXL d
  let iz ← byteEqIZ d
  let nilE ← byteListNil
  let baNil ← byteArrayOfList nilE
  let consE ← byteListCons xl.1 xl.2
  let baCons ← byteArrayOfList consE
  let baL ← byteArrayOfList xl.2
  pure ⟨xl.1, iz.1, iz.2.1, iz.2.2, baNil, baCons, baL⟩

/-- con-leche: ConLeche/Kernel/CoreDefs.lean:1007-1029 byteOpEquations — the twin as its
`let` prefix, then the three-way choice. -/
theorem byteOpEquations_split (d : Nat) (c : NIdx) :
    ConRon.Arena.byteOpEquations d c = (do
      let cx ← byteEqCtx d
      let sz ← pinByteArraySize
      let gt ← pinByteArrayGetAsNat
      let on ← pinUInt8OfNat
      if c == sz then do
        let l1 ← natAp1 c cx.baNil
        let l2 ← natAp1 c cx.baCons
        let inner ← natAp1 c cx.baL
        let r2 ← natAp1 cx.sN inner
        pure [(l1, cx.z), (l2, r2)]
      else if c == gt then do
        let l1 ← natAp2 c cx.baNil cx.i
        let si ← natAp1 cx.sN cx.i
        let l2 ← natAp2 c cx.baCons si
        let r2 ← natAp2 c cx.baL cx.i
        let l3 ← natAp2 c cx.baCons cx.z
        let r3 ← byteNat cx.x
        pure [(l1, cx.z), (l2, r2), (l3, r3)]
      else if c == on then do
        let oi ← natAp1 c cx.i
        let l1 ← byteNat oi
        let k ← internE (.lit (.natVal 256))
        let mo ← natModName
        let r1 ← natAp2 mo cx.i k
        pure [(l1, r1)]
      else pure []) := by
  simp only [ConRon.Arena.byteOpEquations, byteEqCtx, byteEqXL, byteEqIZ, bind_assoc, pure_bind]

/-- con-leche: ConLeche/Kernel/CoreDefs.lean:1007-1029 byteOpEquations — the first stage
denotes `x` and `l`. -/
theorem byteEqXL_spec (s₀ : AState) (d : Nat) (hok : CheckOK eager env fe s₀) :
    ⦃fun s => s = s₀⦄ byteEqXL d
    ⦃fun p s' => CheckOK eager env fe s' ∧ Ext s₀.store s'.store ∧ s'.pins = s₀.pins ∧
        denoteE s'.store p.1 = some (byteX d) ∧ denoteE s'.store p.2 = some (byteL d); ⊤⦄ := by
  sym only [bridge_grind, denoteLsView_eq, ConRon.Arena.denoteLList, ← lsViewOK_single,
      viewOK_const_of_denote, byteX, byteL] =>
    vcgen [byteEqXL, ConRon.Arena.pinUInt8, ConRon.Arena.pinList,
      ConRon.Arena.constEZero, ConRon.Arena.zeroLevel, pinAt_specE,
      internLsNode_okS (eager := eager) (env := env) (fe := fe),
      constE_specA (eager := eager) (env := env) (fe := fe),
      internE_specC (eager := eager) (env := env) (fe := fe)] <;>
    -- `gen := 16`, `ematch := 10`: the two variables' denotations carried along the
    -- interns' extension chain to the last store
    finish (gen := 16) (ematch := 10)

/-- con-leche: ConLeche/Kernel/CoreDefs.lean:1007-1029 byteOpEquations — the second stage
denotes `i`, `Nat.zero` and `Nat.succ`. -/
theorem byteEqIZ_spec (s₀ : AState) (d : Nat) (hok : CheckOK eager env fe s₀) :
    ⦃fun s => s = s₀⦄ byteEqIZ d
    ⦃fun p s' => CheckOK eager env fe s' ∧ Ext s₀.store s'.store ∧ s'.pins = s₀.pins ∧
        denoteE s'.store p.1 = some (byteI d) ∧
        denoteE s'.store p.2.1 = some (.const ConLeche.natZeroName []) ∧
        denoteN s'.store.ns p.2.2 = some ConLeche.natSuccName; ⊤⦄ := by
  sym only [bridge_grind, byteI] =>
    vcgen [byteEqIZ, ConRon.Arena.pinNat, ConRon.Arena.pinNatZero, ConRon.Arena.pinNatSucc,
      pinAt_specE, constE_specA (eager := eager) (env := env) (fe := fe),
      internE_specC (eager := eager) (env := env) (fe := fe)] <;>
    -- `gen := 16`, `ematch := 10`: the variable's denotation carried along the interns'
    -- extension chain to the last store
    finish (gen := 16) (ematch := 10)

/-- con-leche: ConLeche/Kernel/CoreDefs.lean:1007-1029 byteOpEquations — the `let` prefix
denotes the cited one. -/
theorem byteEqCtx_spec (s₀ : AState) (d : Nat) (hok : CheckOK eager env fe s₀) :
    ⦃fun s => s = s₀⦄ byteEqCtx d
    ⦃fun cx s' => CheckOK eager env fe s' ∧ Ext s₀.store s'.store ∧ s'.pins = s₀.pins ∧
        denoteE s'.store cx.x = some (byteX d) ∧ denoteE s'.store cx.i = some (byteI d) ∧
        denoteE s'.store cx.z = some (.const ConLeche.natZeroName []) ∧
        denoteN s'.store.ns cx.sN = some ConLeche.natSuccName ∧
        denoteE s'.store cx.baNil = some (ConLeche.byteArrayOfList ConLeche.byteListNil) ∧
        denoteE s'.store cx.baCons =
          some (ConLeche.byteArrayOfList (ConLeche.byteListCons (byteX d) (byteL d))) ∧
        denoteE s'.store cx.baL = some (ConLeche.byteArrayOfList (byteL d)); ⊤⦄ := by
  sym only [bridge_grind] =>
    vcgen [byteEqCtx,
      byteEqXL_spec (eager := eager) (env := env) (fe := fe),
      byteEqIZ_spec (eager := eager) (env := env) (fe := fe),
      byteListNil_spec (eager := eager) (env := env) (fe := fe),
      byteListCons_spec (eager := eager) (env := env) (fe := fe),
      byteArrayOfList_spec (eager := eager) (env := env) (fe := fe)] <;>
    -- `gen := 16`, `ematch := 10`: the stages' denotations carried along the interns'
    -- extension chain to the last store
    finish (gen := 16) (ematch := 10)

/-- con-leche: ConLeche/Kernel/CoreDefs.lean:1007-1029 byteOpEquations — **THEOREM 1 for
`byteOpEquations`**: the `let` prefix (`byteEqCtx_spec`), then the three-way choice on the
operation's name. -/
theorem byteOpEquations_spec (s₀ : AState) (d : Nat) (c : NIdx) (nm : ConLeche.Name)
    (hok : CheckOK eager env fe s₀) (hn : denoteN s₀.store.ns c = some nm) :
    ⦃fun s => s = s₀⦄ ConRon.Arena.byteOpEquations d c
    ⦃fun r s' => CheckOK eager env fe s' ∧ Ext s₀.store s'.store ∧
        s'.pins = s₀.pins ∧ EqPairsDenote s'.store r (ConLeche.byteOpEquations d nm); ⊤⦄ := by
  sym only [bridge_grind, byteOpEquations_eq, eqPairsDenote_nil, eqPairsDenote_cons] =>
    vcgen [byteOpEquations_split, ConRon.Arena.pinByteArraySize, ConRon.Arena.pinByteArrayGetAsNat,
      ConRon.Arena.pinUInt8OfNat, ConRon.Arena.natModName, ConRon.Arena.pinNatMod,
      ConRon.Arena.natAp1, ConRon.Arena.natAp2, pinAt_specE,
      byteEqCtx_spec (eager := eager) (env := env) (fe := fe),
      constE_specA (eager := eager) (env := env) (fe := fe),
      internE_specC (eager := eager) (env := env) (fe := fe),
      byteNat_spec (eager := eager) (env := env) (fe := fe)] <;>
    -- `gen := 16`, `ematch := 10`: the equations' nodes' denotations carried along the
    -- interns' extension chain to the last store
    finish (gen := 16) (ematch := 10)

end Equations

/-! ## 2. The projection towers -/

section Towers

local grind_pattern [bridge_grind] nameIdx => denoteN st.ns n
local grind_pattern [bridge_grind] NameIdx.some => NameIdx st n (some nm)
local grind_pattern [bridge_grind] lsIdxAt => denoteLs st.lss n
local grind_pattern [bridge_grind] LsIdxAt.some => LsIdxAt st n (some ls)
local grind_pattern [bridge_grind] eIdxAt => denoteE st n
local grind_pattern [bridge_grind] EIdxAt.some => EIdxAt st n (some e)
attribute [local bridge_grind =] ETag.bvar ETag.fvar ETag.sort ETag.const ETag.app ETag.lam
  ETag.forallE ETag.letE ETag.lit ETag.proj exprTag

/-- con-leche: ConLeche/Kernel/CoreDefs.lean:1085-1088 appOfConst — the function as ONE
equation over the tags and the projections. -/
theorem appOfConst_eq (n : ConLeche.Name) (e : Expr) :
    ConLeche.appOfConst n e = (exprTag e == ETag.app && exprTag (exprFn e) == ETag.const &&
      exprConstLevels (exprFn e) == [] && exprConstName (exprFn e) == n) := by
  cases e <;> try rfl
  rename_i f a
  cases f <;> try rfl
  rename_i c us
  cases us <;> simp [ConLeche.appOfConst, exprTag, exprFn, exprConstLevels, exprConstName]

/-- con-leche: ConLeche/Kernel/CoreDefs.lean:1085-1088 appOfConst — **THEOREM 1 for
`appOfConst`**: an application of the level-free constant `n`. -/
theorem appOfConst_spec (s₀ : AState) (n : NIdx) (e : EIdx) (nm : ConLeche.Name) (x : Expr)
    (hok : CheckOK eager env fe s₀) (hn : denoteN s₀.store.ns n = some nm)
    (hx : denoteE s₀.store e = some x) :
    ⦃fun s => s = s₀⦄ ConRon.Arena.appOfConst n e
    ⦃fun r s' => s' = s₀ ∧ r = ConLeche.appOfConst nm x; ⊤⦄ := by
  sym only [bridge_grind, appOfConst_eq] =>
    vcgen [ConRon.Arena.appOfConst, ConRon.Arena.emptyLevels, pinAt_specE] <;> finish

/-- con-leche: ConLeche/Kernel/CoreDefs.lean:1090-1098 structTypeValued — its verdict at the
sort a stored type ends in. -/
@[expose] def sortNotZero : Option Level → Bool
  | some s => !s.isAlwaysZero
  | none => false
attribute [local bridge_grind =] sortNotZero

/-- con-leche: ConLeche/Kernel/CoreDefs.lean:1090-1098 structTypeValued — the function as ONE
equation over the lookup's projections. -/
theorem structTypeValued_eq (env : Env) (T : ConLeche.Name) :
    ConLeche.structTypeValued env T =
      (cInd? (env.find? T) && sortNotZero (ConLeche.formerResSort (cIndVal (env.find? T)).type)) := by
  simp only [ConLeche.structTypeValued]
  match env.find? T with
  | some (.indInfo cv _) =>
    simp only [cInd?, cIndVal, Bool.true_and]
    cases ConLeche.formerResSort cv.type <;> rfl
  | none | some (.axiomInfo _) | some (.defnInfo _ _ _) | some (.thmInfo _)
  | some (.ctorInfo _ _ _ _) | some (.recInfo _ _ _ _ _) => rfl

/-- con-leche: ConLeche/Kernel/CoreDefs.lean:1090-1098 structTypeValued — **THEOREM 1 for
`structTypeValued`**: the stored structure is an inductive whose type ends in a sort that is
not zero at every valuation. -/
theorem structTypeValued_spec (s₀ : AState) (t : NIdx) (T : ConLeche.Name)
    (hok : CheckOK eager env fe s₀) (ht : denoteN s₀.store.ns t = some T) :
    ⦃fun s => s = s₀⦄ ConRon.Arena.structTypeValued fe t
    ⦃fun r s' => CheckOK eager env fe s' ∧ Ext s₀.store s'.store ∧
        s'.pins = s₀.pins ∧ r = ConLeche.structTypeValued env T; ⊤⦄ := by
  sym only [bridge_grind, structTypeValued_eq] =>
    vcgen [ConRon.Arena.structTypeValued,
      formerResSort_spec (eager := eager) (env := env) (fe := fe)
        (tyP := (cIndVal (env.find? T)).type),
      readLevelM_specC (eager := eager) (env := env) (fe := fe)] <;> finish

/-- con-leche: ConLeche/Kernel/CoreDefs.lean:1100-1106 byteFieldOk — the `appOfConst n`
body. -/
theorem fieldBodyOk_appOf_spec (s₀ : AState) (n : NIdx) (e : EIdx) (nm : ConLeche.Name)
    (x : Expr) (hok : CheckOK eager env fe s₀) (hn : denoteN s₀.store.ns n = some nm)
    (hx : denoteE s₀.store e = some x) :
    ⦃fun s => s = s₀⦄ ConRon.Arena.fieldBodyOk (.appOf n) e
    ⦃fun r s' => CheckOK eager env fe s' ∧ Ext s₀.store s'.store ∧
        s'.pins = s₀.pins ∧ r = ConLeche.appOfConst nm x; ⊤⦄ := by
  sym only [bridge_grind] =>
    vcgen [ConRon.Arena.fieldBodyOk,
      appOfConst_spec (eager := eager) (env := env) (fe := fe) (nm := nm) (x := x)] <;> finish

/-- con-leche: ConLeche/Kernel/CoreDefs.lean:1100-1106 byteFieldOk — the
`(· == .const n [])` body. -/
theorem fieldBodyOk_isConst_spec (s₀ : AState) (n : NIdx) (e : EIdx) (nm : ConLeche.Name)
    (x : Expr) (hok : CheckOK eager env fe s₀) (hn : denoteN s₀.store.ns n = some nm)
    (hx : denoteE s₀.store e = some x) :
    ⦃fun s => s = s₀⦄ ConRon.Arena.fieldBodyOk (.isConst n) e
    ⦃fun r s' => CheckOK eager env fe s' ∧ Ext s₀.store s'.store ∧
        s'.pins = s₀.pins ∧ r = (x == .const nm []); ⊤⦄ := by
  sym only [bridge_grind] =>
    vcgen [ConRon.Arena.fieldBodyOk,
      constE_specA (eager := eager) (env := env) (fe := fe)] <;> finish

/-- con-leche: ConLeche/Kernel/CoreDefs.lean:1100-1106 byteFieldOk — the function as ONE
equation over the table lookup's projections. -/
theorem byteFieldOk_eq (env : Env) (T : ConLeche.Name) (nP : Nat) (body : Expr → Bool) :
    ConLeche.byteFieldOk env T nP body =
      ((env.findProj? T 0).isSome && (projOf (env.findProj? T 0)).numParams == nP &&
        (projOf (env.findProj? T 0)).levelParams.isEmpty &&
        body (projOf (env.findProj? T 0)).body && ConLeche.structTypeValued env T) := by
  simp only [ConLeche.byteFieldOk]
  cases env.findProj? T 0 <;> simp [projOf, Bool.and_assoc]

local grind_pattern [bridge_grind] isEmpty_of_denoteNList =>
  Frontend.denoteNList st hs, some xs, hs.isEmpty where
  guard Frontend.denoteNList st hs = some xs

/-- con-leche: ConLeche/Kernel/CoreDefs.lean:1100-1106 byteFieldOk — **THEOREM 1 for
`byteFieldOk`** at the `appOfConst n` body. -/
theorem byteFieldOk_appOf_spec (s₀ : AState) (t n : NIdx) (T N : ConLeche.Name) (nP : Nat)
    (hok : CheckOK eager env fe s₀) (ht : denoteN s₀.store.ns t = some T)
    (hn : denoteN s₀.store.ns n = some N) :
    ⦃fun s => s = s₀⦄ ConRon.Arena.byteFieldOk fe t nP (.appOf n)
    ⦃fun r s' => CheckOK eager env fe s' ∧ Ext s₀.store s'.store ∧
        s'.pins = s₀.pins ∧ r = ConLeche.byteFieldOk env T nP (ConLeche.appOfConst N); ⊤⦄ := by
  sym only [bridge_grind, byteFieldOk_eq] =>
    vcgen [ConRon.Arena.byteFieldOk,
      fieldBodyOk_appOf_spec (eager := eager) (env := env) (fe := fe) (nm := N)
        (x := (projOf (env.findProj? T 0)).body),
      structTypeValued_spec (eager := eager) (env := env) (fe := fe) (T := T)] <;>
    -- `ematch := 10`: the table entry's level parameters reach their emptiness through the
    -- entry's denotation, then its field list
    finish (ematch := 10)

/-- con-leche: ConLeche/Kernel/CoreDefs.lean:1100-1106 byteFieldOk — **THEOREM 1 for
`byteFieldOk`** at the `(· == .const n [])` body. -/
theorem byteFieldOk_isConst_spec (s₀ : AState) (t n : NIdx) (T N : ConLeche.Name) (nP : Nat)
    (hok : CheckOK eager env fe s₀) (ht : denoteN s₀.store.ns t = some T)
    (hn : denoteN s₀.store.ns n = some N) :
    ⦃fun s => s = s₀⦄ ConRon.Arena.byteFieldOk fe t nP (.isConst n)
    ⦃fun r s' => CheckOK eager env fe s' ∧ Ext s₀.store s'.store ∧
        s'.pins = s₀.pins ∧ r = ConLeche.byteFieldOk env T nP (· == .const N []); ⊤⦄ := by
  sym only [bridge_grind, byteFieldOk_eq] =>
    vcgen [ConRon.Arena.byteFieldOk,
      fieldBodyOk_isConst_spec (eager := eager) (env := env) (fe := fe) (nm := N)
        (x := (projOf (env.findProj? T 0)).body),
      structTypeValued_spec (eager := eager) (env := env) (fe := fe) (T := T)] <;>
    -- `ematch := 10`: the table entry's level parameters reach their emptiness through the
    -- entry's denotation, then its field list
    finish (ematch := 10)

/-- con-leche: ConLeche/Kernel/CoreDefs.lean:1108-1125 byteTowerOk, charTowerOk — the towers'
common last two steps (the twin's `bitVecFinOk`). -/
@[expose] def bitVecFinOkP (env : Env) : Bool :=
  ConLeche.byteFieldOk env ConLeche.bitVecName 1 (ConLeche.appOfConst ConLeche.finName) &&
    ConLeche.byteFieldOk env ConLeche.finName 1 (· == .const ConLeche.natName [])

/-- con-leche: ConLeche/Kernel/CoreDefs.lean:1108-1115 byteTowerOk — as its first step and
`bitVecFinOkP`. -/
theorem byteTowerOk_eq (env : Env) :
    ConLeche.byteTowerOk env =
      (ConLeche.byteFieldOk env ConLeche.uint8Name 0 (ConLeche.appOfConst ConLeche.bitVecName) &&
        bitVecFinOkP env) := by
  simp only [ConLeche.byteTowerOk, bitVecFinOkP, Bool.and_assoc]

/-- con-leche: ConLeche/Kernel/CoreDefs.lean:1117-1125 charTowerOk — as its first two steps
and `bitVecFinOkP`. -/
theorem charTowerOk_eq (env : Env) :
    ConLeche.charTowerOk env =
      (ConLeche.byteFieldOk env ConLeche.charName 0 (· == .const ConLeche.uint32Name []) &&
        (ConLeche.byteFieldOk env ConLeche.uint32Name 0 (ConLeche.appOfConst ConLeche.bitVecName) &&
          bitVecFinOkP env)) := by
  simp only [ConLeche.charTowerOk, bitVecFinOkP, Bool.and_assoc]

/-- con-leche: ConLeche/Kernel/CoreDefs.lean:1108-1125 byteTowerOk, charTowerOk — **THEOREM 1
for the twin's `bitVecFinOk`**. -/
theorem bitVecFinOk_spec (s₀ : AState) (hok : CheckOK eager env fe s₀) :
    ⦃fun s => s = s₀⦄ ConRon.Arena.bitVecFinOk fe
    ⦃fun r s' => CheckOK eager env fe s' ∧ Ext s₀.store s'.store ∧
        s'.pins = s₀.pins ∧ r = bitVecFinOkP env; ⊤⦄ := by
  sym only [bridge_grind, bitVecFinOkP] =>
    vcgen [ConRon.Arena.bitVecFinOk, ConRon.Arena.pinBitVec, ConRon.Arena.pinFin,
      ConRon.Arena.pinNat, pinAt_specE,
      byteFieldOk_appOf_spec (eager := eager) (env := env) (fe := fe)
        (T := ConLeche.bitVecName) (N := ConLeche.finName),
      byteFieldOk_isConst_spec (eager := eager) (env := env) (fe := fe)
        (T := ConLeche.finName) (N := ConLeche.natName)] <;> finish

/-- con-leche: ConLeche/Kernel/CoreDefs.lean:1108-1115 byteTowerOk — **THEOREM 1 for
`byteTowerOk`**. -/
theorem byteTowerOk_spec (s₀ : AState) (hok : CheckOK eager env fe s₀) :
    ⦃fun s => s = s₀⦄ ConRon.Arena.byteTowerOk fe
    ⦃fun r s' => CheckOK eager env fe s' ∧ Ext s₀.store s'.store ∧
        s'.pins = s₀.pins ∧ r = ConLeche.byteTowerOk env; ⊤⦄ := by
  sym only [bridge_grind, byteTowerOk_eq] =>
    vcgen [ConRon.Arena.byteTowerOk, ConRon.Arena.pinUInt8, ConRon.Arena.pinBitVec, pinAt_specE,
      byteFieldOk_appOf_spec (eager := eager) (env := env) (fe := fe)
        (T := ConLeche.uint8Name) (N := ConLeche.bitVecName),
      bitVecFinOk_spec (eager := eager) (env := env) (fe := fe)] <;> finish

/-- con-leche: ConLeche/Kernel/CoreDefs.lean:1117-1125 charTowerOk — **THEOREM 1 for
`charTowerOk`**. -/
theorem charTowerOk_spec (s₀ : AState) (hok : CheckOK eager env fe s₀) :
    ⦃fun s => s = s₀⦄ ConRon.Arena.charTowerOk fe
    ⦃fun r s' => CheckOK eager env fe s' ∧ Ext s₀.store s'.store ∧
        s'.pins = s₀.pins ∧ r = ConLeche.charTowerOk env; ⊤⦄ := by
  sym only [bridge_grind, charTowerOk_eq] =>
    vcgen [ConRon.Arena.charTowerOk, ConRon.Arena.pinChar, ConRon.Arena.pinUInt32,
      ConRon.Arena.pinBitVec, pinAt_specE,
      byteFieldOk_appOf_spec (eager := eager) (env := env) (fe := fe)
        (T := ConLeche.uint32Name) (N := ConLeche.bitVecName),
      byteFieldOk_isConst_spec (eager := eager) (env := env) (fe := fe)
        (T := ConLeche.charName) (N := ConLeche.uint32Name),
      bitVecFinOk_spec (eager := eager) (env := env) (fe := fe)] <;> finish

/-- con-leche: ConLeche/Kernel/CoreDefs.lean:1131-1133 byteOpTowerOk — **THEOREM 1 for
`byteOpTowerOk`**: all but `ByteArray.size` read the byte tower. -/
theorem byteOpTowerOk_spec (s₀ : AState) (c : NIdx) (nm : ConLeche.Name)
    (hok : CheckOK eager env fe s₀) (hn : denoteN s₀.store.ns c = some nm) :
    ⦃fun s => s = s₀⦄ ConRon.Arena.byteOpTowerOk fe c
    ⦃fun r s' => CheckOK eager env fe s' ∧ Ext s₀.store s'.store ∧
        s'.pins = s₀.pins ∧ r = ConLeche.byteOpTowerOk env nm; ⊤⦄ := by
  sym only [bridge_grind, ConLeche.byteOpTowerOk] =>
    vcgen [ConRon.Arena.byteOpTowerOk, ConRon.Arena.pinByteArraySize, pinAt_specE,
      byteTowerOk_spec (eager := eager) (env := env) (fe := fe)] <;> finish

end Towers

/-! ## 3. The guards, at an index known through `IFEnvOK` alone

The gates read these in the environment WITH the declaration (`fe.push ci`, con-leche's
`env2`), where the core invariant `CheckOK` does not hold.  The invariant is carried at the
gate's own environment (`env`, `fe`), and the index read, `fe2`, answers `env2` by
`IFEnvOK env2 fe2 s₀` at the starting state, transported along the run's extension. -/

section Guards

variable {env2 : Env} {fe2 : IFEnv}

local grind_pattern [bridge_grind] nameIdx => denoteN st.ns n
local grind_pattern [bridge_grind] NameIdx.some => NameIdx st n (some nm)

/-- con-leche: ConLeche/Verify/SimI.lean:54 ISOK — the index's two halves at one denoted
name, packaged as `OptCI`, from `IFEnvOK` at an earlier state. -/
theorem optCI_findI {s₀ s : AState} (hie : IFEnvOK env2 fe2 s₀) (hx : Ext s₀.store s.store)
    (hst : StateOK s) {n : NIdx} {nm : ConLeche.Name} (hn : denoteN s.store.ns n = some nm) :
    OptCI s.store (fe2.find? n) (env2.find? nm) := by
  have hie' := hie.mono (s' := s) hx
  cases hf : fe2.find? n with
  | none => exact IFEnvOK.miss hst hie' hn hf
  | some ci =>
    obtain ⟨nm', c, hn', hci, hfind⟩ := hie'.hit n ci hf
    obtain rfl := Option.some.inj (hn'.symm.trans hn)
    exact ⟨c, hci, hfind⟩
local grind_pattern [bridge_grind] optCI_findI =>
  IFEnvOK env2 fe2 s₀, OptCI s.store (fe2.find? n) (env2.find? nm)

/-- con-leche: ConLeche/Verify/SimI.lean:54 ISOK — a lookup's presence at a denoted name, from
`IFEnvOK` at an earlier state. -/
theorem isSome_findI {s₀ s : AState} (hie : IFEnvOK env2 fe2 s₀) (hx : Ext s₀.store s.store)
    (hst : StateOK s) {n : NIdx} {nm : ConLeche.Name} (hn : denoteN s.store.ns n = some nm) :
    (fe2.find? n).isSome = (env2.find? nm).isSome :=
  IFEnvOK.isSome_find hst (hie.mono hx) hn
local grind_pattern [bridge_grind] isSome_findI =>
  IFEnvOK env2 fe2 s₀, (fe2.find? n).isSome, (env2.find? nm).isSome, denoteN s.store.ns n

/-- con-leche: ConLeche/Kernel/CoreDefs.lean:225-233 natLitSupported — **THEOREM 1 for
`natLitSupported`** at an index known through `IFEnvOK` (`natLitSupported_run`). -/
theorem natLitSupported_specI (s₀ : AState) (hok : CheckOK eager env fe s₀)
    (hie : IFEnvOK env2 fe2 s₀) :
    ⦃fun s => s = s₀⦄ ConRon.Arena.natLitSupported fe2
    ⦃fun r s' => CheckOK eager env fe s' ∧ Ext s₀.store s'.store ∧
        s'.pins = s₀.pins ∧ r = ConLeche.natLitSupported env2; ⊤⦄ :=
  AM.triple_of_run_at fun r s' h => by
    obtain ⟨hs, rfl⟩ := natLitSupported_run hok.state hok.pins hie r s' h
    exact ⟨hok.mono hs.ok hs.ext hs.caches hs.pins, hs.ext, hs.pins, rfl⟩

/-- con-leche: ConLeche/Kernel/CoreDefs.lean:1043-1054 byteArraySupported — **THEOREM 1 for
`byteArraySupported`**: the cited `&&` chain, short-circuiting. -/
theorem byteArraySupported_specI (s₀ : AState) (hok : CheckOK eager env fe s₀)
    (hie : IFEnvOK env2 fe2 s₀) :
    ⦃fun s => s = s₀⦄ ConRon.Arena.byteArraySupported fe2
    ⦃fun r s' => CheckOK eager env fe s' ∧ Ext s₀.store s'.store ∧
        s'.pins = s₀.pins ∧ r = ConLeche.byteArraySupported env2; ⊤⦄ := by
  sym only [bridge_grind, ConLeche.byteArraySupported] =>
    vcgen [ConRon.Arena.byteArraySupported, ConRon.Arena.pinByteArray,
      ConRon.Arena.pinByteArrayMk, ConRon.Arena.pinArray, ConRon.Arena.pinArrayMk,
      ConRon.Arena.pinUInt8, ConRon.Arena.pinList, ConRon.Arena.pinListNil,
      ConRon.Arena.pinListCons, pinAt_specE,
      natLitSupported_specI (eager := eager) (env := env) (fe := fe) (hie := hie),
      byteArrayTyOk_spec (eager := eager) (env := env) (fe := fe)
        (oc' := env2.find? ConLeche.byteArrayName),
      byteArrayMkTyOk_spec (eager := eager) (env := env) (fe := fe)
        (oc' := env2.find? ConLeche.byteArrayMkName),
      arrayTyOk_spec (eager := eager) (env := env) (fe := fe)
        (oc' := env2.find? ConLeche.arrayName),
      arrayMkTyOk_spec (eager := eager) (env := env) (fe := fe)
        (oc' := env2.find? ConLeche.arrayMkName),
      uint8TyOk_spec (eager := eager) (env := env) (fe := fe)
        (oc' := env2.find? ConLeche.uint8Name),
      listTyOk_spec (eager := eager) (env := env) (fe := fe)
        (oc' := env2.find? ConLeche.listName),
      listNilTyOk_spec (eager := eager) (env := env) (fe := fe)
        (oc' := env2.find? ConLeche.listNilName),
      listConsTyOk_spec (eager := eager) (env := env) (fe := fe)
        (oc' := env2.find? ConLeche.listConsName)] <;> finish

/-- con-leche: ConLeche/Kernel/CoreDefs.lean:602-616 byteLitSupported — as
`byteArraySupported` and `UInt8.ofNat`'s test (the twin's order: every test is a pure lookup
and comparison). -/
theorem byteLitSupported_eq (env : Env) :
    ConLeche.byteLitSupported env =
      (ConLeche.byteArraySupported env &&
        ConLeche.uint8OfNatTyOk (env.find? ConLeche.uint8OfNatName)) := by
  simp only [ConLeche.byteLitSupported, ConLeche.byteArraySupported]
  cases ConLeche.uint8OfNatTyOk (env.find? ConLeche.uint8OfNatName) <;> simp

/-- con-leche: ConLeche/Kernel/CoreDefs.lean:602-616 byteLitSupported — **THEOREM 1 for
`byteLitSupported`**. -/
theorem byteLitSupported_specI (s₀ : AState) (hok : CheckOK eager env fe s₀)
    (hie : IFEnvOK env2 fe2 s₀) :
    ⦃fun s => s = s₀⦄ ConRon.Arena.byteLitSupported fe2
    ⦃fun r s' => CheckOK eager env fe s' ∧ Ext s₀.store s'.store ∧
        s'.pins = s₀.pins ∧ r = ConLeche.byteLitSupported env2; ⊤⦄ := by
  sym only [bridge_grind, byteLitSupported_eq] =>
    vcgen [ConRon.Arena.byteLitSupported, ConRon.Arena.pinUInt8OfNat, pinAt_specE,
      byteArraySupported_specI (eager := eager) (env := env) (fe := fe) (hie := hie),
      uint8OfNatTyOk_spec (eager := eager) (env := env) (fe := fe)
        (oc' := env2.find? ConLeche.uint8OfNatName)] <;> finish

/-- con-leche: ConLeche/Kernel/CoreDefs.lean:1056-1067 byteOpGuard — **THEOREM 1 for
`byteOpGuard`**: the three operations' support constants. -/
theorem byteOpGuard_spec (s₀ : AState) (c : NIdx) (nm : ConLeche.Name)
    (hok : CheckOK eager env fe s₀) (hie : IFEnvOK env2 fe2 s₀)
    (hn : denoteN s₀.store.ns c = some nm) :
    ⦃fun s => s = s₀⦄ ConRon.Arena.byteOpGuard fe2 c
    ⦃fun r s' => CheckOK eager env fe s' ∧ Ext s₀.store s'.store ∧
        s'.pins = s₀.pins ∧ r = ConLeche.byteOpGuard env2 nm; ⊤⦄ := by
  sym only [bridge_grind, ConLeche.byteOpGuard] =>
    vcgen [ConRon.Arena.byteOpGuard, ConRon.Arena.pinByteArraySize,
      ConRon.Arena.pinByteArrayGetAsNat, ConRon.Arena.pinBitVec, ConRon.Arena.pinFin,
      ConRon.Arena.pinUInt8, ConRon.Arena.natModName, ConRon.Arena.pinNatMod, pinAt_specE,
      byteArraySupported_specI (eager := eager) (env := env) (fe := fe) (hie := hie),
      natLitSupported_specI (eager := eager) (env := env) (fe := fe) (hie := hie),
      uint8TyOk_spec (eager := eager) (env := env) (fe := fe)
        (oc' := env2.find? ConLeche.uint8Name)] <;> finish

/-- con-leche: ConLeche/Kernel/CoreDefs.lean:1031-1038 byteOpTy — **THEOREM 1 for
`byteOpTy`**: the pinned type, interned. -/
theorem byteOpTy_spec (s₀ : AState) (c : NIdx) (nm : ConLeche.Name)
    (hok : CheckOK eager env fe s₀) (hn : denoteN s₀.store.ns c = some nm) :
    ⦃fun s => s = s₀⦄ ConRon.Arena.byteOpTy c
    ⦃fun t s' => CheckOK eager env fe s' ∧ Ext s₀.store s'.store ∧
        s'.pins = s₀.pins ∧ denoteE s'.store t = some (ConLeche.byteOpTy nm); ⊤⦄ := by
  sym only [bridge_grind, ConLeche.byteOpTy] =>
    vcgen [ConRon.Arena.byteOpTy, ConRon.Arena.pinByteArraySize,
      ConRon.Arena.pinByteArrayGetAsNat, ConRon.Arena.pinByteArray, ConRon.Arena.pinNat,
      ConRon.Arena.pinUInt8, ConRon.Arena.arrowConsts, pinAt_specE,
      constE_specA (eager := eager) (env := env) (fe := fe),
      internE_specC (eager := eager) (env := env) (fe := fe)] <;>
    -- `gen := 16`, `ematch := 10`: the type's nodes' denotations carried along the interns'
    -- extension chain to the last store
    finish (gen := 16) (ematch := 10)

/-- con-leche: ConLeche/Kernel/CoreDefs.lean:1079-1083 byteOpStoredOk — as `defnLpFreeOn` at
the pinned type. -/
theorem byteOpStoredOk_eq (env : Env) (n : ConLeche.Name) :
    ConLeche.byteOpStoredOk env n = defnLpFreeOn (env.find? n) (ConLeche.byteOpTy n) := by
  simp only [ConLeche.byteOpStoredOk, ConLeche.byteOpTyPinned]
  rcases env.find? n with _ | c
  · rfl
  · cases c <;> rfl

/-- con-leche: ConLeche/Kernel/CoreDefs.lean:1079-1083 byteOpStoredOk — **THEOREM 1 for
`byteOpStoredOk`**: the pinned type interned (`byteOpTy_spec`), then one comparison with the
stored definition's (`defnLpFreeTyIs_rel`). -/
theorem byteOpStoredOk_spec (s₀ : AState) (c : NIdx) (nm : ConLeche.Name)
    (hok : CheckOK eager env fe s₀) (hie : IFEnvOK env2 fe2 s₀)
    (hn : denoteN s₀.store.ns c = some nm) :
    ⦃fun s => s = s₀⦄ ConRon.Arena.byteOpStoredOk fe2 c
    ⦃fun r s' => CheckOK eager env fe s' ∧ Ext s₀.store s'.store ∧
        s'.pins = s₀.pins ∧ r = ConLeche.byteOpStoredOk env2 nm; ⊤⦄ := by
  simp only [ConRon.Arena.byteOpStoredOk]
  refine triple_seq (byteOpTy_spec s₀ c nm hok hn) ?_
  rintro t s1 ⟨hok1, hx1, hp1, ht⟩
  refine triple_pureS ⟨hok1, hx1, hp1, ?_⟩
  rw [byteOpStoredOk_eq, defnLpFreeTyIs_rel hok1.state.wf hx1
    (optCI_findI hie (Ext.refl _) hok.state hn) (by rw [ht]; rfl), ht, Option.getD_some]

end Guards

section Census

#print axioms byteNat_spec
#print axioms charCode_spec
#print axioms byteListNil_spec
#print axioms byteListCons_spec
#print axioms byteArrayOfList_spec
#print axioms byteOpEquations_eq
#print axioms byteOpEquations_split
#print axioms byteEqXL_spec
#print axioms byteEqIZ_spec
#print axioms byteEqCtx_spec
#print axioms byteOpEquations_spec
#print axioms appOfConst_eq
#print axioms appOfConst_spec
#print axioms structTypeValued_eq
#print axioms structTypeValued_spec
#print axioms fieldBodyOk_appOf_spec
#print axioms fieldBodyOk_isConst_spec
#print axioms byteFieldOk_eq
#print axioms byteFieldOk_appOf_spec
#print axioms byteFieldOk_isConst_spec
#print axioms byteTowerOk_eq
#print axioms charTowerOk_eq
#print axioms bitVecFinOk_spec
#print axioms byteTowerOk_spec
#print axioms charTowerOk_spec
#print axioms byteOpTowerOk_spec
#print axioms optCI_findI
#print axioms isSome_findI
#print axioms natLitSupported_specI
#print axioms byteArraySupported_specI
#print axioms byteLitSupported_eq
#print axioms byteLitSupported_specI
#print axioms byteOpGuard_spec
#print axioms byteOpTy_spec
#print axioms byteOpStoredOk_eq
#print axioms byteOpStoredOk_spec

end Census

end ConRon.Bridge.Core
