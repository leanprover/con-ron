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

end ConRon.Bridge.Core
