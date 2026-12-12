/-
# `ConRon.Arena.Pins` — the reserved names, interned ONCE (task #97-P6-4a)

con-leche compares its reserved names — `natName`, `natZeroName`,
`natSuccName`, the sixteen `Nat`-operation names, the `Bool` trio, the
`String`/`List`/`Char` family, the standard and the trusted axiom names — as
`Name` VALUES, which Lean builds once per nullary `def` and caches.  The arena
compares them as HANDLES, so `Arena/Core.lean`'s `pin` turned each one into
`internName` of a freshly built `Name`: one cons-table probe per path segment,
every time.  Task #97-P6-1's counter measured what that costs on `Init`:
**140 083 646 `NStore.intern` calls, of which 88 854 033 are probes of a `str`
node built purely to be compared and dropped** — tens of millions of rebuilds
of about forty constants.

This module is DESIGN §8.3's answer, flagged at task #97c ("the `Pins` record
that is NOT here") and deferred there for want of a number: one record, filled
once at the driver by `internReservedPins`, and every `pin` of a reserved constant
name becomes a field read.

## The table is an `Array`, and that is what kills task #97c's hazard

Task #97c declined the record because of an initialisation-order hazard: "a
pin read before it is filled compares against the zero word and silently says
*not `Nat`*".  A record of handle FIELDS has that hazard, because every 32-bit
word is a syntactically valid handle.  An `Array NIdx` does not: before
`internReservedPins` runs the table is EMPTY, so `pinAt` takes its bounds branch and
raises `.internal` — a loud stop, never a quiet wrong answer.

## What is pinned

The sixty-six names below and `reservedBasisNames`' sixteen, plus the three
interned values every `pin` site around them needs: the empty
universe-argument list, the level `0` and the expression `Sort 1`
(`Arena/Core.lean`'s `emptyLevels`, `zeroLevel` and `sortOne`, which now read
this record instead of interning).

All of them go into the PERSISTENT tier, because `internReservedPins` runs before
the parse, while the scratch tier is closed.  That matters twice: a pinned
handle must survive every `dropScratch` (it is read across all of them), and
the "a persistent node's children are persistent" clause of `StoreWF` gets the
bottom-up intern of a closed scratch tier for free.

**Denotation unchanged.**  A pin is `internName` of the same `Name`, so the
handle this record holds is the handle `pin` computed before — `denoteN` is
injective and `intern` is idempotent, so pre-interning a name the export also
carries hands the export's parse the very same handle.  What changes is only
WHEN the intern happens, and how many times.  The one obligation the bridge
owes is an instance of `intern_spec`:

    pinsOK st → st.pins.names[PIN_NAT] = (internName st natName).1
-/
module

public import ConRon.Arena.Monad
public import ConLeche.Kernel.Basis.Names
public import ConLeche.Kernel.Basis.And
public import ConLeche.Kernel.StdAxioms
public import ConLeche.Kernel.TrustAxioms

@[expose] public section

namespace ConRon.Arena

open ConLeche

/-! ## The slots -/

/-- con-leche: none — the arena's own pin table; the number of pinned names. -/
def pinCount : Nat := 66

/-- con-leche: none — the arena's own pin table; `eqName`'s slot. -/
def PIN_EQ : Nat := 0
/-- con-leche: none — the arena's own pin table; `natName`'s slot. -/
def PIN_NAT : Nat := 1
/-- con-leche: none — the arena's own pin table; `natZeroName`'s slot. -/
def PIN_NAT_ZERO : Nat := 2
/-- con-leche: none — the arena's own pin table; `natSuccName`'s slot. -/
def PIN_NAT_SUCC : Nat := 3
/-- con-leche: none — the arena's own pin table; `Quot.sound`'s slot. -/
def PIN_QUOT_SOUND : Nat := 4
/-- con-leche: none — the arena's own pin table; `stringName`'s slot. -/
def PIN_STRING : Nat := 5
/-- con-leche: none — the arena's own pin table; `stringOfListName`'s slot. -/
def PIN_STRING_OF_LIST : Nat := 6
/-- con-leche: none — the arena's own pin table; `listName`'s slot. -/
def PIN_LIST : Nat := 7
/-- con-leche: none — the arena's own pin table; `listNilName`'s slot. -/
def PIN_LIST_NIL : Nat := 8
/-- con-leche: none — the arena's own pin table; `listConsName`'s slot. -/
def PIN_LIST_CONS : Nat := 9
/-- con-leche: none — the arena's own pin table; `charName`'s slot. -/
def PIN_CHAR : Nat := 10
/-- con-leche: none — the arena's own pin table; `andName`'s slot. -/
def PIN_AND : Nat := 11
/-- con-leche: none — the arena's own pin table; `charOfNatName`'s slot. -/
def PIN_CHAR_OF_NAT : Nat := 12
/-- con-leche: none — the arena's own pin table; `sorryAxName`'s slot. -/
def PIN_SORRY_AX : Nat := 13
/-- con-leche: none — the arena's own pin table; `Nat.pred`'s slot. -/
def PIN_NAT_PRED : Nat := 14
/-- con-leche: none — the arena's own pin table; `Nat.add`'s slot. -/
def PIN_NAT_ADD : Nat := 15
/-- con-leche: none — the arena's own pin table; `Nat.sub`'s slot. -/
def PIN_NAT_SUB : Nat := 16
/-- con-leche: none — the arena's own pin table; `Nat.mul`'s slot. -/
def PIN_NAT_MUL : Nat := 17
/-- con-leche: none — the arena's own pin table; `Nat.pow`'s slot. -/
def PIN_NAT_POW : Nat := 18
/-- con-leche: none — the arena's own pin table; `Nat.beq`'s slot. -/
def PIN_NAT_BEQ : Nat := 19
/-- con-leche: none — the arena's own pin table; `Nat.ble`'s slot. -/
def PIN_NAT_BLE : Nat := 20
/-- con-leche: none — the arena's own pin table; `Nat.div`'s slot. -/
def PIN_NAT_DIV : Nat := 21
/-- con-leche: none — the arena's own pin table; `Nat.mod`'s slot. -/
def PIN_NAT_MOD : Nat := 22
/-- con-leche: none — the arena's own pin table; `Nat.gcd`'s slot. -/
def PIN_NAT_GCD : Nat := 23
/-- con-leche: none — the arena's own pin table; `Nat.land`'s slot. -/
def PIN_NAT_LAND : Nat := 24
/-- con-leche: none — the arena's own pin table; `Nat.lor`'s slot. -/
def PIN_NAT_LOR : Nat := 25
/-- con-leche: none — the arena's own pin table; `Nat.xor`'s slot. -/
def PIN_NAT_XOR : Nat := 26
/-- con-leche: none — the arena's own pin table; `Nat.shiftLeft`'s slot. -/
def PIN_NAT_SHIFT_LEFT : Nat := 27
/-- con-leche: none — the arena's own pin table; `Nat.shiftRight`'s slot. -/
def PIN_NAT_SHIFT_RIGHT : Nat := 28
/-- con-leche: none — the arena's own pin table; `Bool`'s slot. -/
def PIN_BOOL : Nat := 29
/-- con-leche: none — the arena's own pin table; `Bool.true`'s slot. -/
def PIN_BOOL_TRUE : Nat := 30
/-- con-leche: none — the arena's own pin table; `Bool.false`'s slot. -/
def PIN_BOOL_FALSE : Nat := 31
/-- con-leche: none — the arena's own pin table; `propextName`'s slot. -/
def PIN_PROPEXT : Nat := 32
/-- con-leche: none — the arena's own pin table; `choiceName`'s slot. -/
def PIN_CHOICE : Nat := 33
/-- con-leche: none — the arena's own pin table; `iffName`'s slot. -/
def PIN_IFF : Nat := 34
/-- con-leche: none — the arena's own pin table; `iffIntroName`'s slot. -/
def PIN_IFF_INTRO : Nat := 35
/-- con-leche: none — the arena's own pin table; `iffRecName`'s slot. -/
def PIN_IFF_REC : Nat := 36
/-- con-leche: none — the arena's own pin table; `nonemptyName`'s slot. -/
def PIN_NONEMPTY : Nat := 37
/-- con-leche: none — the arena's own pin table; `nonemptyIntroName`'s slot. -/
def PIN_NONEMPTY_INTRO : Nat := 38
/-- con-leche: none — the arena's own pin table; `nonemptyRecName`'s slot. -/
def PIN_NONEMPTY_REC : Nat := 39
/-- con-leche: none — the arena's own pin table; `trueName`'s slot. -/
def PIN_TRUE : Nat := 40
/-- con-leche: none — the arena's own pin table; `trueIntroName`'s slot. -/
def PIN_TRUE_INTRO : Nat := 41
/-- con-leche: none — the arena's own pin table; `trustCompilerName`'s slot. -/
def PIN_TRUST_COMPILER : Nat := 42
/-- con-leche: none — the arena's own pin table; `reduceNatName`'s slot. -/
def PIN_REDUCE_NAT : Nat := 43
/-- con-leche: none — the arena's own pin table; `reduceBoolName`'s slot. -/
def PIN_REDUCE_BOOL : Nat := 44
/-- con-leche: none — the arena's own pin table; `ofReduceNatName`'s slot. -/
def PIN_OF_REDUCE_NAT : Nat := 45
/-- con-leche: none — the arena's own pin table; `ofReduceBoolName`'s slot. -/
def PIN_OF_REDUCE_BOOL : Nat := 46
/-- con-leche: none — the arena's own pin table; `quotName`'s slot (task
#105: the positivity check's `n == quotName`). -/
def PIN_QUOT : Nat := 47
/-- con-leche: none — the arena's own pin table; `andIntroName`'s slot (task
#106: the fold's `And` pin, `andPinOk`'s `andPinNames`). -/
def PIN_AND_INTRO : Nat := 48
/-- con-leche: none — the arena's own pin table; `andRecName`'s slot (task
#106: the fold's `And` pin, `andPinOk`'s `andPinNames`). -/
def PIN_AND_REC : Nat := 49
/-- con-leche: none — the arena's own pin table; `eagerReduceName`'s slot (the
argument check's `eagerReduce` test, `isEagerReduce`). -/
def PIN_EAGER_REDUCE : Nat := 50
/-- con-leche: none — the arena's own pin table; `quotMkName`'s slot (a
quotient record's slots stored before it, `quotPredsOk`). -/
def PIN_QUOT_MK : Nat := 51
/-- con-leche: none — the arena's own pin table; `stringOfByteArrayName`'s slot (task #210:
lean4#16917's byte array and string literals). -/
def PIN_STRING_OF_BYTE_ARRAY : Nat := 52
/-- con-leche: none — the arena's own pin table; `listUtf8EncodeName`'s slot (task #210:
lean4#16917's byte array and string literals). -/
def PIN_LIST_UTF8_ENCODE : Nat := 53
/-- con-leche: none — the arena's own pin table; `byteArrayName`'s slot (task #210:
lean4#16917's byte array and string literals). -/
def PIN_BYTE_ARRAY : Nat := 54
/-- con-leche: none — the arena's own pin table; `byteArrayIsValidUTF8Name`'s slot (task #210:
lean4#16917's byte array and string literals). -/
def PIN_BYTE_ARRAY_IS_VALID_UTF8 : Nat := 55
/-- con-leche: none — the arena's own pin table; `byteArrayMkName`'s slot (task #210:
lean4#16917's byte array and string literals). -/
def PIN_BYTE_ARRAY_MK : Nat := 56
/-- con-leche: none — the arena's own pin table; `arrayName`'s slot (task #210:
lean4#16917's byte array and string literals). -/
def PIN_ARRAY : Nat := 57
/-- con-leche: none — the arena's own pin table; `arrayMkName`'s slot (task #210:
lean4#16917's byte array and string literals). -/
def PIN_ARRAY_MK : Nat := 58
/-- con-leche: none — the arena's own pin table; `uint8Name`'s slot (task #210:
lean4#16917's byte array and string literals). -/
def PIN_UINT8 : Nat := 59
/-- con-leche: none — the arena's own pin table; `uint8OfNatName`'s slot (task #210:
lean4#16917's byte array and string literals). -/
def PIN_UINT8_OF_NAT : Nat := 60
/-- con-leche: none — the arena's own pin table; `bitVecName`'s slot (task #210:
lean4#16917's byte array and string literals). -/
def PIN_BIT_VEC : Nat := 61
/-- con-leche: none — the arena's own pin table; `finName`'s slot (task #210:
lean4#16917's byte array and string literals). -/
def PIN_FIN : Nat := 62
/-- con-leche: none — the arena's own pin table; `uint32Name`'s slot (task #210:
lean4#16917's byte array and string literals). -/
def PIN_UINT32 : Nat := 63
/-- con-leche: none — the arena's own pin table; `byteArraySizeName`'s slot (task #210:
lean4#16917's byte array and string literals). -/
def PIN_BYTE_ARRAY_SIZE : Nat := 64
/-- con-leche: none — the arena's own pin table; `byteArrayGetAsNatName`'s slot (task #210:
lean4#16917's byte array and string literals). -/
def PIN_BYTE_ARRAY_GET_AS_NAT : Nat := 65

/-! ## Filling the table -/

/-- con-leche: ConLeche/Kernel/Basis/Names.lean:133-140 reservedBasisNames —
the pinned names, in `PIN_*` order.  This is the list `internReservedPins` interns
and `pinAt` indexes. -/
def pinNames : List ConLeche.Name :=
  [ConLeche.eqName, ConLeche.natName, ConLeche.natZeroName, ConLeche.natSuccName,
    ConLeche.quotName.str "sound", ConLeche.stringName,
    ConLeche.stringOfListName, ConLeche.listName, ConLeche.listNilName,
    ConLeche.listConsName, ConLeche.charName, ConLeche.andName,
    ConLeche.charOfNatName, ConLeche.sorryAxName,
    ConLeche.natName.str "pred", ConLeche.natName.str "add",
    ConLeche.natName.str "sub", ConLeche.natName.str "mul",
    ConLeche.natName.str "pow", ConLeche.natName.str "beq",
    ConLeche.natName.str "ble", ConLeche.natName.str "div",
    ConLeche.natName.str "mod", ConLeche.natName.str "gcd",
    ConLeche.natName.str "land", ConLeche.natName.str "lor",
    ConLeche.natName.str "xor", ConLeche.natName.str "shiftLeft",
    ConLeche.natName.str "shiftRight",
    ConLeche.Name.anonymous.str "Bool",
    (ConLeche.Name.anonymous.str "Bool").str "true",
    (ConLeche.Name.anonymous.str "Bool").str "false",
    ConLeche.propextName, ConLeche.choiceName, ConLeche.iffName,
    ConLeche.iffIntroName, ConLeche.iffRecName, ConLeche.nonemptyName,
    ConLeche.nonemptyIntroName, ConLeche.nonemptyRecName,
    ConLeche.trueName, ConLeche.trueIntroName, ConLeche.trustCompilerName,
    ConLeche.reduceNatName, ConLeche.reduceBoolName,
    ConLeche.ofReduceNatName, ConLeche.ofReduceBoolName, ConLeche.quotName,
    ConLeche.andIntroName, ConLeche.andRecName,
    ConLeche.Name.anonymous.str "eagerReduce", ConLeche.quotMkName,
    ConLeche.stringOfByteArrayName, ConLeche.listUtf8EncodeName, ConLeche.byteArrayName,
    ConLeche.byteArrayIsValidUTF8Name, ConLeche.byteArrayMkName, ConLeche.arrayName,
    ConLeche.arrayMkName, ConLeche.uint8Name, ConLeche.uint8OfNatName,
    ConLeche.bitVecName, ConLeche.finName, ConLeche.uint32Name,
    ConLeche.byteArrayName.str "size", ConLeche.byteArrayName.str "getAsNat!"]

/-- con-leche: ConLeche/Kernel/Basis/Names.lean:133-140 reservedBasisNames —
the sixteen names a stream may not declare, as con-leche's values.  Its own
list rather than sixteen slots of `names`, because its only reader wants the
whole vector and because four of the sixteen are `rec` forms that nothing
else pins. -/
def reservedBasisNameValues : List ConLeche.Name :=
  [ConLeche.eqName, ConLeche.eqReflName, ConLeche.eqName.str "rec",
    ConLeche.natName, ConLeche.natZeroName, ConLeche.natSuccName,
    ConLeche.natName.str "rec", ConLeche.emptyName, ConLeche.emptyName.str "rec",
    ConLeche.falseName, ConLeche.falseName.str "rec",
    ConLeche.quotName, ConLeche.quotName.str "mk",
    ConLeche.quotName.str "lift", ConLeche.quotName.str "ind",
    ConLeche.quotName.str "sound"]

/-- con-leche: none — intern a list of transient names, one handle each; the
cursor recursion `internReservedPins` runs twice. -/
def internNameList : List ConLeche.Name → AM (List NIdx)
  | [] => pure []
  | n :: ns => do
    let h ← internName n
    let hs ← internNameList ns
    pure (h :: hs)

/-- con-leche: none — **intern every reserved constant into the store, ONCE,
and install the table.**  The driver calls this immediately after the state is
made and before the prelude, so the scratch tier is closed and every handle
below is persistent (the module note says why that matters). -/
def internReservedPins : AM Unit := do
  let hs ← internNameList pinNames
  let rs ← internNameList reservedBasisNameValues
  let us ← internLsNode []
  let z ← internLNode .zero
  let o ← internLNode (.succ z)
  let s1 ← internSortE o
  let s ← get
  set { s with pins :=
    { names := hs.toArray, reserved := rs, emptyLevels := us,
      zeroLevel := z, sortOne := s1, maxNatSize := maxNatSizeDefault } }

/-! ## Reading the table -/

/-- con-leche: none — has the driver filled the table?  An unfilled table is
EMPTY, which is why the test is a length and not a sentinel handle. -/
@[inline] def pinsReady (st : AState) : Bool := st.pins.names.size = pinCount

/-- con-leche: none — one pinned name handle.  The bounds branch is task
#97c's hazard, turned into a stop: a pin read before the driver's
`internReservedPins` raises `.internal` rather than answering with a word that
happens to parse as a handle. -/
@[inline] def pinAt (i : Nat) : AM NIdx := do
  let s ← get
  if h : i < s.pins.names.size then pure s.pins.names[i]
  else fail (.internal "arena: reserved-name pins not interned")

/-- con-leche: ConLeche/Kernel/Basis/Names.lean:133-140 reservedBasisNames —
the sixteen reserved names, off the table. -/
def pinReserved : AM (List NIdx) := do
  let s ← get
  if pinsReady s then pure s.pins.reserved
  else fail (.internal "arena: reserved-name pins not interned")

/-- con-leche: none — the empty universe-argument list, off the table. -/
def pinEmptyLevels : AM LsIdx := do
  let s ← get
  if pinsReady s then pure s.pins.emptyLevels
  else fail (.internal "arena: reserved-name pins not interned")

/-- con-leche: none — the level `0`, off the table. -/
def pinZeroLevel : AM LIdx := do
  let s ← get
  if pinsReady s then pure s.pins.zeroLevel
  else fail (.internal "arena: reserved-name pins not interned")

/-- con-leche: none — the expression `Sort 1`, off the table. -/
def pinSortOne : AM EIdx := do
  let s ← get
  if pinsReady s then pure s.pins.sortOne
  else fail (.internal "arena: reserved-name pins not interned")

/-- con-leche: ConLeche/Cached/StateC.lean:329-333 maxNatSizeM — the run's
maximum `Nat` size, read off the record, which it leaves as it is. -/
@[inline] def maxNatSizeM : AM Nat := do
  let s ← get
  pure s.pins.maxNatSize

/-! ## The sixty-six named readers, one per slot -/

/-- con-leche: ConLeche/Kernel/Basis/Names.lean:18 eqName — off the table. -/
def pinEq : AM NIdx := pinAt PIN_EQ
/-- con-leche: ConLeche/Kernel/Basis/Names.lean:24 natName — off the table. -/
def pinNat : AM NIdx := pinAt PIN_NAT
/-- con-leche: ConLeche/Kernel/Basis/Names.lean:27 natZeroName — off the table. -/
def pinNatZero : AM NIdx := pinAt PIN_NAT_ZERO
/-- con-leche: ConLeche/Kernel/Basis/Names.lean:30 natSuccName — off the table. -/
def pinNatSucc : AM NIdx := pinAt PIN_NAT_SUCC
/-- con-leche: ConLeche/Kernel/Basis/Names.lean:53 quotSoundName — `Quot.sound`. -/
def pinQuotSound : AM NIdx := pinAt PIN_QUOT_SOUND
/-- con-leche: ConLeche/Kernel/Basis/Names.lean:63 stringName — off the table. -/
def pinString : AM NIdx := pinAt PIN_STRING
/-- con-leche: ConLeche/Kernel/Basis/Names.lean:83 stringOfListName — off the table. -/
def pinStringOfList : AM NIdx := pinAt PIN_STRING_OF_LIST
/-- con-leche: ConLeche/Kernel/Basis/Names.lean:70 listName — off the table. -/
def pinList : AM NIdx := pinAt PIN_LIST
/-- con-leche: ConLeche/Kernel/Basis/Names.lean:92 listNilName — off the table. -/
def pinListNil : AM NIdx := pinAt PIN_LIST_NIL
/-- con-leche: ConLeche/Kernel/Basis/Names.lean:95 listConsName — off the table. -/
def pinListCons : AM NIdx := pinAt PIN_LIST_CONS
/-- con-leche: ConLeche/Kernel/Basis/Names.lean:86 charName — off the table. -/
def pinChar : AM NIdx := pinAt PIN_CHAR
/-- con-leche: ConLeche/Kernel/Basis/Names.lean:107 andName — off the table. -/
-- con-leche: CHANGED since ae06c0a0 — re-port, re-test, re-prove Pins.pinAnd_bridge, then delete this line
def pinAnd : AM NIdx := pinAt PIN_AND
/-- con-leche: ConLeche/Kernel/Basis/Names.lean:89 charOfNatName — off the table. -/
def pinCharOfNat : AM NIdx := pinAt PIN_CHAR_OF_NAT
/-- con-leche: ConLeche/Kernel/Basis/Names.lean:156 sorryAxName — off the table. -/
def pinSorryAx : AM NIdx := pinAt PIN_SORRY_AX
/-- con-leche: ConLeche/Kernel/CoreDefs.lean:678 natPredName — off the table. -/
def pinNatPred : AM NIdx := pinAt PIN_NAT_PRED
/-- con-leche: ConLeche/Kernel/CoreDefs.lean:679 natAddName — off the table. -/
def pinNatAdd : AM NIdx := pinAt PIN_NAT_ADD
/-- con-leche: ConLeche/Kernel/CoreDefs.lean:680 natSubName — off the table. -/
def pinNatSub : AM NIdx := pinAt PIN_NAT_SUB
/-- con-leche: ConLeche/Kernel/CoreDefs.lean:681 natMulName — off the table. -/
def pinNatMul : AM NIdx := pinAt PIN_NAT_MUL
/-- con-leche: ConLeche/Kernel/CoreDefs.lean:682 natPowName — off the table. -/
def pinNatPow : AM NIdx := pinAt PIN_NAT_POW
/-- con-leche: ConLeche/Kernel/CoreDefs.lean:683 natBeqName — off the table. -/
def pinNatBeq : AM NIdx := pinAt PIN_NAT_BEQ
/-- con-leche: ConLeche/Kernel/CoreDefs.lean:684 natBleName — off the table. -/
def pinNatBle : AM NIdx := pinAt PIN_NAT_BLE
/-- con-leche: ConLeche/Kernel/CoreDefs.lean:685 natDivName — off the table. -/
def pinNatDiv : AM NIdx := pinAt PIN_NAT_DIV
/-- con-leche: ConLeche/Kernel/CoreDefs.lean:686 natModName — off the table. -/
def pinNatMod : AM NIdx := pinAt PIN_NAT_MOD
/-- con-leche: ConLeche/Kernel/CoreDefs.lean:687 natGcdName — off the table. -/
def pinNatGcd : AM NIdx := pinAt PIN_NAT_GCD
/-- con-leche: ConLeche/Kernel/CoreDefs.lean:688 natLandName — off the table. -/
def pinNatLand : AM NIdx := pinAt PIN_NAT_LAND
/-- con-leche: ConLeche/Kernel/CoreDefs.lean:689 natLorName — off the table. -/
def pinNatLor : AM NIdx := pinAt PIN_NAT_LOR
/-- con-leche: ConLeche/Kernel/CoreDefs.lean:690 natXorName — off the table. -/
def pinNatXor : AM NIdx := pinAt PIN_NAT_XOR
/-- con-leche: ConLeche/Kernel/CoreDefs.lean:691 natShiftLeftName — off the table. -/
def pinNatShiftLeft : AM NIdx := pinAt PIN_NAT_SHIFT_LEFT
/-- con-leche: ConLeche/Kernel/CoreDefs.lean:692 natShiftRightName — off the table. -/
def pinNatShiftRight : AM NIdx := pinAt PIN_NAT_SHIFT_RIGHT
/-- con-leche: ConLeche/Kernel/CoreDefs.lean:693 boolName — off the table. -/
def pinBool : AM NIdx := pinAt PIN_BOOL
/-- con-leche: ConLeche/Kernel/CoreDefs.lean:705 boolTrueName — off the table. -/
def pinBoolTrue : AM NIdx := pinAt PIN_BOOL_TRUE
/-- con-leche: ConLeche/Kernel/CoreDefs.lean:706 boolFalseName — off the table. -/
def pinBoolFalse : AM NIdx := pinAt PIN_BOOL_FALSE
/-- con-leche: ConLeche/Kernel/StdAxioms.lean:34 propextName — off the table. -/
def pinPropext : AM NIdx := pinAt PIN_PROPEXT
/-- con-leche: ConLeche/Kernel/StdAxioms.lean:37 choiceName — off the table. -/
def pinChoice : AM NIdx := pinAt PIN_CHOICE
/-- con-leche: ConLeche/Kernel/StdAxioms.lean:40 iffName — off the table. -/
def pinIff : AM NIdx := pinAt PIN_IFF
/-- con-leche: ConLeche/Kernel/StdAxioms.lean:43 iffIntroName — off the table. -/
def pinIffIntro : AM NIdx := pinAt PIN_IFF_INTRO
/-- con-leche: ConLeche/Kernel/StdAxioms.lean:46 iffRecName — off the table. -/
def pinIffRec : AM NIdx := pinAt PIN_IFF_REC
/-- con-leche: ConLeche/Kernel/StdAxioms.lean:49 nonemptyName — off the table. -/
def pinNonempty : AM NIdx := pinAt PIN_NONEMPTY
/-- con-leche: ConLeche/Kernel/StdAxioms.lean:52 nonemptyIntroName — off the table. -/
def pinNonemptyIntro : AM NIdx := pinAt PIN_NONEMPTY_INTRO
/-- con-leche: ConLeche/Kernel/StdAxioms.lean:55 nonemptyRecName — off the table. -/
def pinNonemptyRec : AM NIdx := pinAt PIN_NONEMPTY_REC
/-- con-leche: ConLeche/Kernel/TrustAxioms.lean:50 trueName — off the table. -/
def pinTrue : AM NIdx := pinAt PIN_TRUE
/-- con-leche: ConLeche/Kernel/TrustAxioms.lean:53 trueIntroName — off the table. -/
def pinTrueIntro : AM NIdx := pinAt PIN_TRUE_INTRO
/-- con-leche: ConLeche/Kernel/TrustAxioms.lean:56 trustCompilerName — off the table. -/
def pinTrustCompiler : AM NIdx := pinAt PIN_TRUST_COMPILER
/-- con-leche: ConLeche/Kernel/TrustAxioms.lean:59 reduceNatName — off the table. -/
def pinReduceNat : AM NIdx := pinAt PIN_REDUCE_NAT
/-- con-leche: ConLeche/Kernel/TrustAxioms.lean:62 reduceBoolName — off the table. -/
def pinReduceBool : AM NIdx := pinAt PIN_REDUCE_BOOL
/-- con-leche: ConLeche/Kernel/TrustAxioms.lean:65 ofReduceNatName — off the table. -/
def pinOfReduceNat : AM NIdx := pinAt PIN_OF_REDUCE_NAT
/-- con-leche: ConLeche/Kernel/TrustAxioms.lean:68 ofReduceBoolName — off the table. -/
def pinOfReduceBool : AM NIdx := pinAt PIN_OF_REDUCE_BOOL
/-- con-leche: none — the arena's own pin table; `quotName`'s handle, off the
table (task #105: the positivity check's `n == quotName`). -/
def pinQuot : AM NIdx := pinAt PIN_QUOT
/-- con-leche: ConLeche/Kernel/Basis/And.lean:40 andIntroName — off the table
-- con-leche: CHANGED since ae06c0a0 — re-port, re-test, re-prove Pins.pinAndIntro_bridge, then delete this line
(task #106: the fold's `And` pin). -/
def pinAndIntro : AM NIdx := pinAt PIN_AND_INTRO
/-- con-leche: ConLeche/Kernel/Basis/And.lean:43 andRecName — off the table
-- con-leche: CHANGED since ae06c0a0 — re-port, re-test, re-prove Pins.pinAndRec_bridge, then delete this line
(task #106: the fold's `And` pin). -/
def pinAndRec : AM NIdx := pinAt PIN_AND_REC
/-- con-leche: ConLeche/Kernel/CoreDefs.lean:695-697 eagerReduceName — off the
table (the argument check's `eagerReduce` test). -/
def pinEagerReduce : AM NIdx := pinAt PIN_EAGER_REDUCE
/-- con-leche: none — the arena's own pin table; `quotMkName`'s handle, off the
table (`quotPredsOk`). -/
def pinQuotMk : AM NIdx := pinAt PIN_QUOT_MK
/-- con-leche: none — the arena's own pin table; `stringOfByteArrayName`'s handle, off the
table (task #210). -/
def pinStringOfByteArray : AM NIdx := pinAt PIN_STRING_OF_BYTE_ARRAY
/-- con-leche: none — the arena's own pin table; `listUtf8EncodeName`'s handle, off the
table (task #210). -/
def pinListUtf8Encode : AM NIdx := pinAt PIN_LIST_UTF8_ENCODE
/-- con-leche: none — the arena's own pin table; `byteArrayName`'s handle, off the
table (task #210). -/
def pinByteArray : AM NIdx := pinAt PIN_BYTE_ARRAY
/-- con-leche: none — the arena's own pin table; `byteArrayIsValidUTF8Name`'s handle, off the
table (task #210). -/
def pinByteArrayIsValidUtf8 : AM NIdx := pinAt PIN_BYTE_ARRAY_IS_VALID_UTF8
/-- con-leche: none — the arena's own pin table; `byteArrayMkName`'s handle, off the
table (task #210). -/
def pinByteArrayMk : AM NIdx := pinAt PIN_BYTE_ARRAY_MK
/-- con-leche: none — the arena's own pin table; `arrayName`'s handle, off the
table (task #210). -/
def pinArray : AM NIdx := pinAt PIN_ARRAY
/-- con-leche: none — the arena's own pin table; `arrayMkName`'s handle, off the
table (task #210). -/
def pinArrayMk : AM NIdx := pinAt PIN_ARRAY_MK
/-- con-leche: none — the arena's own pin table; `uint8Name`'s handle, off the
table (task #210). -/
def pinUInt8 : AM NIdx := pinAt PIN_UINT8
/-- con-leche: none — the arena's own pin table; `uint8OfNatName`'s handle, off the
table (task #210). -/
def pinUInt8OfNat : AM NIdx := pinAt PIN_UINT8_OF_NAT
/-- con-leche: none — the arena's own pin table; `bitVecName`'s handle, off the
table (task #210). -/
def pinBitVec : AM NIdx := pinAt PIN_BIT_VEC
/-- con-leche: none — the arena's own pin table; `finName`'s handle, off the
table (task #210). -/
def pinFin : AM NIdx := pinAt PIN_FIN
/-- con-leche: none — the arena's own pin table; `uint32Name`'s handle, off the
table (task #210). -/
def pinUInt32 : AM NIdx := pinAt PIN_UINT32
/-- con-leche: none — the arena's own pin table; `byteArraySizeName`'s handle, off the
table (task #210). -/
def pinByteArraySize : AM NIdx := pinAt PIN_BYTE_ARRAY_SIZE
/-- con-leche: none — the arena's own pin table; `byteArrayGetAsNatName`'s handle, off the
table (task #210). -/
def pinByteArrayGetAsNat : AM NIdx := pinAt PIN_BYTE_ARRAY_GET_AS_NAT

end ConRon.Arena
