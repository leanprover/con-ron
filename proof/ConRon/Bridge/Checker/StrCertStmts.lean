/-
# `ConRon.Bridge.Checker.StrCertStmts` — the UTF-8 certificates' builders

The twin builds the pinned statements of the string literal's UTF-8
certificates (con-leche's `strCertStmts`, task #657) and, in the old
string-literal rule's gate, those of `String.ofList` (task #662) from the same
pieces: `bleTrue`, `litK`, `utf8Geq`/`Leq`/`U`/`Byte`, the five ranges
(`utf8RangeHyps`, `utf8RangeBytes`, `utf8Ranges`), `bytesOnto`, `utf8Valid`,
`listU8Ty`.  Each is THEOREM 1 here: the handle (or handle list) it interns
denotes con-leche's `Expr` (`…E` below, con-leche's local lambdas named).  The
statements themselves (`strCertStmts_spec`) denote `ConLeche.strCertStmts`.

The environment reads the two gates share are here too: `namesStored`,
`charOfNatEnvNames`/`strCertEnvNames`, `defnLpFree`, `byteLitSupported`,
`strCertEnvGuard`, `defnValue`, `utf8EncodeStored`.
-/
module

public import ConRon.Bridge.Core.Walks.StrCtor
public import ConRon.Bridge.Core.Walks.Nat
import ConRon.Bridge.Core.Walks.StrLit
import ConRon.Bridge.SpecsL
import ConRon.Bridge.Specs
import ConRon.Bridge.GrindAttr
public import ConRon.Arena.DeclCheck
public import ConLeche.Kernel.Checker

public section

namespace ConRon.Bridge.Core

set_option autoImplicit false
set_option experimental.vcgen true

open ConLeche ConRon.Arena ConRon.Bridge Std.WP
open scoped Lean.Order

variable {eager : Bool} {env : Env} {fe : IFEnv}

/-! ## The pure side: con-leche's local lambdas, named

Each takes the code point (or the byte list) LAST, so that a builder's answer is
`Option.map` of a partial application over the handle's denotation. -/

/-- con-leche: ConLeche/Kernel/Checker.lean:433-464 strCertStmts — `eqB (ble2 a b)
(.const boolTrueName [])`. -/
@[expose] def bleTrueE (a b : Expr) : Expr :=
  .app (.app (.app (.const ConLeche.eqName [.succ .zero]) (.const ConLeche.boolName []))
    (.app (.app (.const ConLeche.natBleName []) a) b)) (.const ConLeche.boolTrueName [])

/-- con-leche: ConLeche/Kernel/Checker.lean:433-464 strCertStmts — `lit k`. -/
@[expose] def litKE (k : Nat) : Expr := .lit (.natVal k)

/-- con-leche: ConLeche/Kernel/Checker.lean:433-464 strCertStmts — `geq k`. -/
@[expose] def geqE (k : Nat) (n : Expr) : Expr := bleTrueE (litKE k) n

/-- con-leche: ConLeche/Kernel/Checker.lean:433-464 strCertStmts — `leq k`. -/
@[expose] def leqE (k : Nat) (n : Expr) : Expr := bleTrueE n (litKE k)

/-- con-leche: ConLeche/Kernel/Checker.lean:433-464 strCertStmts — `u x`. -/
@[expose] def utf8UE (x : Expr) : Expr := .app (.const ConLeche.uint8OfNatName []) x

/-- con-leche: ConLeche/Kernel/Checker.lean:433-464 strCertStmts — `op2 c a b`. -/
@[expose] def op2SE (c : ConLeche.Name) (a b : Expr) : Expr := .app (.app (.const c []) a) b

/-- con-leche: ConLeche/Kernel/Checker.lean:433-464 strCertStmts — the quotient one
byte reads: the code point itself (`d = 1`) or `Nat.div n (lit d)`. -/
@[expose] def utf8QE (d : Nat) (n : Expr) : Expr :=
  if d == 1 then n else op2SE ConLeche.natDivName n (litKE d)

/-- con-leche: ConLeche/Kernel/Checker.lean:433-464 strCertStmts — one encoded byte:
`tail`, `mid d` and `lead d m k`. -/
@[expose] def utf8ByteE (d m k : Nat) (n : Expr) : Expr :=
  utf8UE (op2SE ConLeche.natAddName (op2SE ConLeche.natModName (utf8QE d n) (litKE m))
    (litKE k))

/-- con-leche: ConLeche/Kernel/Checker.lean:433-464 strCertStmts — `bs.foldr
byteListCons t`. -/
@[expose] def bytesOntoE (bs : List Expr) (t : Expr) : Expr :=
  bs.foldr ConLeche.byteListCons t

/-- con-leche: ConLeche/Kernel/Checker.lean:433-464 strCertStmts — `valid bs`. -/
@[expose] def utf8ValidE (bs : Expr) : Expr :=
  .app (.const ConLeche.byteArrayIsValidUTF8Name []) (ConLeche.byteArrayOfList bs)

/-- con-leche: ConLeche/Kernel/Checker.lean:433-464 strCertStmts — `List.{0} UInt8`. -/
@[expose] def listU8TyE : Expr :=
  .app (.const ConLeche.listName [.zero]) (.const ConLeche.uint8Name [])

/-! ## The builders, answer-shaped

Every spec states its answer over the denotations of its handle arguments
(`Option.map`, `opt2`), with `isSome` preconditions, so that a caller's `vcgen`
instantiates it from the program alone. -/

/-- con-leche: none — `Bridge/Grind.lean`'s `denote_some_of_isSome` at a NAME handle
(the answer-shaped specs below take their name handles as `isSome`). -/
theorem denoteN_some_of_isSome {st : EStore} {n : NIdx}
    (hs : (denoteN st.ns n).isSome = true) : ∃ x, denoteN st.ns n = some x :=
  Option.isSome_iff_exists.mp hs
attribute [local bridge_grind →] denoteN_some_of_isSome

/-- con-leche: none — `denoteEView` at an `fvar` view (the open statements' variables;
registered locally, as `Bridge/Grind.lean` has no `fvar` view: a module that interns one
adds `attribute [local bridge_grind =] denoteEView_fvar_eq` and
`attribute [local bridge_grind ←] viewOK_fvar`). -/
theorem denoteEView_fvar_eq (st : EStore) (k : Nat) (ty : EIdx) :
    denoteEView st (.fvar k ty) = (denoteE st ty).map (Expr.fvar k) := rfl
attribute [local bridge_grind =] denoteEView_fvar_eq
attribute [local bridge_grind ←] viewOK_fvar

/-- con-leche: ConLeche/Kernel/CoreDefs.lean:999-1000 byteListNil — **THEOREM 1 for
`byteListNil`**. -/
theorem byteListNil_spec (s₀ : AState) (hok : CheckOK eager env fe s₀) :
    ⦃fun s => s = s₀⦄ ConRon.Arena.byteListNil
    ⦃fun r s' => CheckOK eager env fe s' ∧ Ext s₀.store s'.store ∧
        s'.pins = s₀.pins ∧ denoteE s'.store r = some ConLeche.byteListNil; ⊤⦄ := by
  sym only [bridge_grind, ConLeche.byteListNil, Option.getD_some, denoteLsView_eq,
      ConRon.Arena.denoteLList, ← lsViewOK_single, viewOK_const_of_denote] =>
    vcgen [ConRon.Arena.byteListNil, ConRon.Arena.pinUInt8, ConRon.Arena.pinListNil,
      ConRon.Arena.constEZero, ConRon.Arena.zeroLevel, pinAt_specE,
      constE_specA (eager := eager) (env := env) (fe := fe),
      internLsNode_okS (eager := eager) (env := env) (fe := fe),
      internE_specC (eager := eager) (env := env) (fe := fe)] <;>
    -- `gen := 16`, `ematch := 10`: the nodes' denotations carried along the interns'
    -- extension chain to the last store
    finish (gen := 16) (ematch := 10)

/-- con-leche: ConLeche/Kernel/CoreDefs.lean:995-997 byteListCons — **THEOREM 1 for
`byteListCons`**. -/
theorem byteListCons_spec (s₀ : AState) (x l : EIdx) (hok : CheckOK eager env fe s₀)
    (hx : (denoteE s₀.store x).isSome = true) (hl : (denoteE s₀.store l).isSome = true) :
    ⦃fun s => s = s₀⦄ ConRon.Arena.byteListCons x l
    ⦃fun r s' => CheckOK eager env fe s' ∧ Ext s₀.store s'.store ∧
        s'.pins = s₀.pins ∧
        denoteE s'.store r = opt2 ConLeche.byteListCons (denoteE s₀.store x)
          (denoteE s₀.store l); ⊤⦄ := by
  sym only [bridge_grind, ConLeche.byteListCons, Option.getD_some, denoteLsView_eq,
      ConRon.Arena.denoteLList, ← lsViewOK_single, viewOK_const_of_denote] =>
    vcgen [ConRon.Arena.byteListCons, ConRon.Arena.pinUInt8, ConRon.Arena.pinListCons,
      ConRon.Arena.constEZero, ConRon.Arena.zeroLevel, pinAt_specE,
      constE_specA (eager := eager) (env := env) (fe := fe),
      internLsNode_okS (eager := eager) (env := env) (fe := fe),
      internE_specC (eager := eager) (env := env) (fe := fe)] <;>
    -- `gen := 16`, `ematch := 10`: the nodes' denotations carried along the interns'
    -- extension chain to the last store
    finish (gen := 16) (ematch := 10)

/-- con-leche: ConLeche/Kernel/CoreDefs.lean:990-993 byteArrayOfList — **THEOREM 1 for
`byteArrayOfList`**. -/
theorem byteArrayOfList_spec (s₀ : AState) (l : EIdx) (hok : CheckOK eager env fe s₀)
    (hl : (denoteE s₀.store l).isSome = true) :
    ⦃fun s => s = s₀⦄ ConRon.Arena.byteArrayOfList l
    ⦃fun r s' => CheckOK eager env fe s' ∧ Ext s₀.store s'.store ∧
        s'.pins = s₀.pins ∧
        denoteE s'.store r = (denoteE s₀.store l).map ConLeche.byteArrayOfList; ⊤⦄ := by
  sym only [bridge_grind, ConLeche.byteArrayOfList, Option.getD_some, denoteLsView_eq,
      ConRon.Arena.denoteLList, ← lsViewOK_single, viewOK_const_of_denote] =>
    vcgen [ConRon.Arena.byteArrayOfList, ConRon.Arena.pinUInt8, ConRon.Arena.pinArrayMk,
      ConRon.Arena.pinByteArrayMk, ConRon.Arena.constEZero, ConRon.Arena.zeroLevel,
      pinAt_specE, constE_specA (eager := eager) (env := env) (fe := fe),
      internLsNode_okS (eager := eager) (env := env) (fe := fe),
      internE_specC (eager := eager) (env := env) (fe := fe)] <;>
    -- `gen := 16`, `ematch := 10`: the nodes' denotations carried along the interns'
    -- extension chain to the last store
    finish (gen := 16) (ematch := 10)

/-! ## The statements' atoms -/

/-- con-leche: ConLeche/Kernel/CoreDefs.lean:826-855 natOpEquations — **THEOREM 1 for
`natAp1`**: `ap1 n a`, over whatever the handles denote. -/
theorem natAp1_spec (s₀ : AState) (n : NIdx) (a : EIdx) (hok : CheckOK eager env fe s₀)
    (hn : (denoteN s₀.store.ns n).isSome = true) (ha : (denoteE s₀.store a).isSome = true) :
    ⦃fun s => s = s₀⦄ ConRon.Arena.natAp1 n a
    ⦃fun r s' => CheckOK eager env fe s' ∧ Ext s₀.store s'.store ∧
        s'.pins = s₀.pins ∧
        denoteE s'.store r = opt2 Expr.app ((denoteN s₀.store.ns n).map const0)
          (denoteE s₀.store a); ⊤⦄ := by
  sym only [bridge_grind] =>
    vcgen [ConRon.Arena.natAp1, constE_specA (eager := eager) (env := env) (fe := fe),
      internE_specC (eager := eager) (env := env) (fe := fe)] <;> finish

/-- con-leche: ConLeche/Kernel/CoreDefs.lean:826-855 natOpEquations — **THEOREM 1 for
`natAp2`**: `ap2 n a b`, over whatever the handles denote. -/
theorem natAp2_spec (s₀ : AState) (n : NIdx) (a b : EIdx) (hok : CheckOK eager env fe s₀)
    (hn : (denoteN s₀.store.ns n).isSome = true) (ha : (denoteE s₀.store a).isSome = true)
    (hb : (denoteE s₀.store b).isSome = true) :
    ⦃fun s => s = s₀⦄ ConRon.Arena.natAp2 n a b
    ⦃fun r s' => CheckOK eager env fe s' ∧ Ext s₀.store s'.store ∧
        s'.pins = s₀.pins ∧
        denoteE s'.store r = opt2 Expr.app (opt2 Expr.app ((denoteN s₀.store.ns n).map const0)
          (denoteE s₀.store a)) (denoteE s₀.store b); ⊤⦄ := by
  sym only [bridge_grind] =>
    vcgen [ConRon.Arena.natAp2, natAp1_spec (eager := eager) (env := env) (fe := fe),
      internE_specC (eager := eager) (env := env) (fe := fe)] <;> finish

/-- con-leche: ConLeche/Kernel/Checker.lean:181-259 divModCertStmts — **THEOREM 1 for
`eqAt1`**: `Eq.{1} τ a b`, over whatever the handles denote. -/
theorem eqAt1_spec (s₀ : AState) (ty a b : EIdx) (hok : CheckOK eager env fe s₀)
    (ht : (denoteE s₀.store ty).isSome = true) (ha : (denoteE s₀.store a).isSome = true)
    (hb : (denoteE s₀.store b).isSome = true) :
    ⦃fun s => s = s₀⦄ ConRon.Arena.eqAt1 ty a b
    ⦃fun r s' => CheckOK eager env fe s' ∧ Ext s₀.store s'.store ∧
        s'.pins = s₀.pins ∧
        denoteE s'.store r = opt2 Expr.app (opt2 Expr.app (opt2 Expr.app
          (some (.const ConLeche.eqName [.succ .zero])) (denoteE s₀.store ty))
          (denoteE s₀.store a)) (denoteE s₀.store b); ⊤⦄ := by
  sym only [bridge_grind, Option.getD_some, denoteLsView_eq,
      ConRon.Arena.denoteLList, ← lsViewOK_single, viewOK_const_of_denote,
      ← lviewOK_succ_of] =>
    vcgen [ConRon.Arena.eqAt1, ConRon.Arena.pinEq, ConRon.Arena.zeroLevel, pinAt_specE,
      internLNode_okS (eager := eager) (env := env) (fe := fe),
      internLsNode_okS (eager := eager) (env := env) (fe := fe),
      internE_specC (eager := eager) (env := env) (fe := fe)] <;>
    -- `gen := 16`, `ematch := 10`: the nodes' denotations carried along the interns'
    -- extension chain to the last store
    finish (gen := 16) (ematch := 10)

/-- con-leche: ConLeche/Kernel/Checker.lean:433-464 strCertStmts — **THEOREM 1 for
`bleTrue`**: `Nat.ble a b = true` at `Bool`. -/
theorem bleTrue_spec (s₀ : AState) (a b : EIdx) (hok : CheckOK eager env fe s₀)
    (ha : (denoteE s₀.store a).isSome = true) (hb : (denoteE s₀.store b).isSome = true) :
    ⦃fun s => s = s₀⦄ ConRon.Arena.bleTrue a b
    ⦃fun r s' => CheckOK eager env fe s' ∧ Ext s₀.store s'.store ∧
        s'.pins = s₀.pins ∧
        denoteE s'.store r = opt2 bleTrueE (denoteE s₀.store a) (denoteE s₀.store b); ⊤⦄ := by
  sym only [bridge_grind, bleTrueE] =>
    vcgen [ConRon.Arena.bleTrue, ConRon.Arena.natBleName, ConRon.Arena.pinNatBle,
      ConRon.Arena.boolName, ConRon.Arena.pinBool, ConRon.Arena.boolTrueName,
      ConRon.Arena.pinBoolTrue, pinAt_specE,
      natAp2_spec (eager := eager) (env := env) (fe := fe),
      constE_specA (eager := eager) (env := env) (fe := fe),
      eqAt1_spec (eager := eager) (env := env) (fe := fe)] <;>
    -- `gen := 16`, `ematch := 10`: the nodes' denotations carried along the interns'
    -- extension chain to the last store
    finish (gen := 16) (ematch := 10)

/-- con-leche: ConLeche/Kernel/Checker.lean:433-464 strCertStmts — **THEOREM 1 for
`litK`**. -/
theorem litK_spec (s₀ : AState) (k : Nat) (hok : CheckOK eager env fe s₀) :
    ⦃fun s => s = s₀⦄ ConRon.Arena.litK k
    ⦃fun r s' => CheckOK eager env fe s' ∧ Ext s₀.store s'.store ∧
        s'.pins = s₀.pins ∧ denoteE s'.store r = some (litKE k); ⊤⦄ := by
  sym only [bridge_grind, litKE] =>
    vcgen [ConRon.Arena.litK, internE_specC (eager := eager) (env := env) (fe := fe)] <;>
      finish

/-- con-leche: ConLeche/Kernel/Checker.lean:433-464 strCertStmts — **THEOREM 1 for
`utf8Geq`**: `geq k`. -/
theorem utf8Geq_spec (s₀ : AState) (n : EIdx) (k : Nat) (hok : CheckOK eager env fe s₀)
    (hn : (denoteE s₀.store n).isSome = true) :
    ⦃fun s => s = s₀⦄ ConRon.Arena.utf8Geq n k
    ⦃fun r s' => CheckOK eager env fe s' ∧ Ext s₀.store s'.store ∧
        s'.pins = s₀.pins ∧ denoteE s'.store r = (denoteE s₀.store n).map (geqE k); ⊤⦄ := by
  sym only [bridge_grind, geqE] =>
    vcgen [ConRon.Arena.utf8Geq, litK_spec (eager := eager) (env := env) (fe := fe),
      bleTrue_spec (eager := eager) (env := env) (fe := fe)] <;> finish

/-- con-leche: ConLeche/Kernel/Checker.lean:433-464 strCertStmts — **THEOREM 1 for
`utf8Leq`**: `leq k`. -/
theorem utf8Leq_spec (s₀ : AState) (n : EIdx) (k : Nat) (hok : CheckOK eager env fe s₀)
    (hn : (denoteE s₀.store n).isSome = true) :
    ⦃fun s => s = s₀⦄ ConRon.Arena.utf8Leq n k
    ⦃fun r s' => CheckOK eager env fe s' ∧ Ext s₀.store s'.store ∧
        s'.pins = s₀.pins ∧ denoteE s'.store r = (denoteE s₀.store n).map (leqE k); ⊤⦄ := by
  sym only [bridge_grind, leqE] =>
    vcgen [ConRon.Arena.utf8Leq, litK_spec (eager := eager) (env := env) (fe := fe),
      bleTrue_spec (eager := eager) (env := env) (fe := fe)] <;> finish

/-- con-leche: ConLeche/Kernel/Checker.lean:433-464 strCertStmts — **THEOREM 1 for
`utf8U`**: `u x`. -/
theorem utf8U_spec (s₀ : AState) (x : EIdx) (hok : CheckOK eager env fe s₀)
    (hx : (denoteE s₀.store x).isSome = true) :
    ⦃fun s => s = s₀⦄ ConRon.Arena.utf8U x
    ⦃fun r s' => CheckOK eager env fe s' ∧ Ext s₀.store s'.store ∧
        s'.pins = s₀.pins ∧ denoteE s'.store r = (denoteE s₀.store x).map utf8UE; ⊤⦄ := by
  sym only [bridge_grind, utf8UE] =>
    vcgen [ConRon.Arena.utf8U, ConRon.Arena.pinUInt8OfNat, pinAt_specE,
      natAp1_spec (eager := eager) (env := env) (fe := fe)] <;> finish

/-- con-leche: ConLeche/Kernel/Checker.lean:433-464 strCertStmts — **THEOREM 1 for
`utf8Byte`**: `tail`, `mid d`, `lead d m k`. -/
theorem utf8Byte_spec (s₀ : AState) (n : EIdx) (d m k : Nat) (hok : CheckOK eager env fe s₀)
    (hn : (denoteE s₀.store n).isSome = true) :
    ⦃fun s => s = s₀⦄ ConRon.Arena.utf8Byte n d m k
    ⦃fun r s' => CheckOK eager env fe s' ∧ Ext s₀.store s'.store ∧
        s'.pins = s₀.pins ∧
        denoteE s'.store r = (denoteE s₀.store n).map (utf8ByteE d m k); ⊤⦄ := by
  sym only [bridge_grind, utf8ByteE, utf8QE, op2SE] =>
    vcgen [ConRon.Arena.utf8Byte, ConRon.Arena.natDivName, ConRon.Arena.pinNatDiv,
      ConRon.Arena.natModName, ConRon.Arena.pinNatMod, ConRon.Arena.natAddName,
      ConRon.Arena.pinNatAdd, pinAt_specE,
      litK_spec (eager := eager) (env := env) (fe := fe),
      natAp2_spec (eager := eager) (env := env) (fe := fe),
      utf8U_spec (eager := eager) (env := env) (fe := fe)] <;>
    -- `gen := 16`, `ematch := 10`: the nodes' denotations carried along the interns'
    -- extension chain to the last store
    finish (gen := 16) (ematch := 10)

/-- con-leche: ConLeche/Kernel/Checker.lean:433-464 strCertStmts — **THEOREM 1 for
`listU8Ty`**. -/
theorem listU8Ty_spec (s₀ : AState) (hok : CheckOK eager env fe s₀) :
    ⦃fun s => s = s₀⦄ ConRon.Arena.listU8Ty
    ⦃fun r s' => CheckOK eager env fe s' ∧ Ext s₀.store s'.store ∧
        s'.pins = s₀.pins ∧ denoteE s'.store r = some listU8TyE; ⊤⦄ := by
  sym only [bridge_grind, listU8TyE, Option.getD_some, denoteLsView_eq,
      ConRon.Arena.denoteLList, ← lsViewOK_single, viewOK_const_of_denote] =>
    vcgen [ConRon.Arena.listU8Ty, ConRon.Arena.pinUInt8, ConRon.Arena.pinList,
      ConRon.Arena.constEZero, ConRon.Arena.zeroLevel, pinAt_specE,
      constE_specA (eager := eager) (env := env) (fe := fe),
      internLsNode_okS (eager := eager) (env := env) (fe := fe),
      internE_specC (eager := eager) (env := env) (fe := fe)] <;>
    -- `gen := 16`, `ematch := 10`: the nodes' denotations carried along the interns'
    -- extension chain to the last store
    finish (gen := 16) (ematch := 10)

/-- con-leche: ConLeche/Kernel/Checker.lean:181-259 divModCertStmts — **THEOREM 1 for
`natVar`**: `fvar i : Nat`. -/
theorem natVar_spec (s₀ : AState) (i : Nat) (hok : CheckOK eager env fe s₀) :
    ⦃fun s => s = s₀⦄ ConRon.Arena.natVar i
    ⦃fun r s' => CheckOK eager env fe s' ∧ Ext s₀.store s'.store ∧
        s'.pins = s₀.pins ∧
        denoteE s'.store r = some (.fvar i (.const ConLeche.natName [])); ⊤⦄ := by
  sym only [bridge_grind] =>
    vcgen [ConRon.Arena.natVar, ConRon.Arena.pinNat, pinAt_specE,
      constE_specA (eager := eager) (env := env) (fe := fe),
      internE_specC (eager := eager) (env := env) (fe := fe)] <;> finish

/-! ## Lists of handles

The five ranges are lists of handle lists, the statements lists of triples; each
gets its denotation, its two equations and its transport along the store order,
as `Bridge/Grind.lean` §2 and §6 give `Frontend.denoteEList`. -/

/-- con-leche: none — the denotation of a list of handle lists. -/
@[expose] def denoteELL (st : EStore) : List (List EIdx) → Option (List (List Expr))
  | [] => some []
  | h :: t => opt2 List.cons (Frontend.denoteEList st h) (denoteELL st t)

@[bridge_grind =] theorem denoteELL_nil_eq (st : EStore) : denoteELL st [] = some [] := rfl

@[bridge_grind =] theorem denoteELL_cons_eq (st : EStore) (h : List EIdx) (t : List (List EIdx)) :
    denoteELL st (h :: t) = opt2 List.cons (Frontend.denoteEList st h) (denoteELL st t) := rfl

theorem denoteELL_ext {st st' : EStore} (hx : Ext st st') :
    ∀ (l : List (List EIdx)) (x : List (List Expr)), denoteELL st l = some x →
      denoteELL st' l = some x := by
  intro l
  induction l with
  | nil => intro x h; exact h
  | cons h t ih =>
    intro x hd
    simp only [denoteELL, opt2_eq_some_iff] at hd ⊢
    obtain ⟨a, b, ha, hb, rfl⟩ := hd
    exact ⟨a, b, denoteEList_ext hx _ _ ha, ih b hb, rfl⟩

/-- con-leche: none — `denote_le` for a list of handle lists. -/
theorem denoteELL_le {st st' : EStore} {l : List (List EIdx)} (hx : st ≤ st')
    (hd : denoteELL st l ≠ none) : denoteELL st' l = denoteELL st l := by
  obtain ⟨xs, h⟩ := Option.ne_none_iff_exists'.mp hd
  rw [h]; exact denoteELL_ext hx _ _ h
grind_pattern [bridge_grind] denoteELL_le => st ≤ st', denoteELL st l

@[bridge_grind →] theorem denoteELL_some_of_isSome {st : EStore} {l : List (List EIdx)}
    (h : (denoteELL st l).isSome = true) : ∃ x, denoteELL st l = some x :=
  Option.isSome_iff_exists.mp h

/-- con-leche: none — an `opt2` that is present has both arguments present (a
present pair list's head is a present pair). -/
theorem opt2_isSome_inv {α β γ : Type} {f : α → β → γ} {a : Option α} {b : Option β}
    (h : (opt2 f a b).isSome = true) : a.isSome = true ∧ b.isSome = true := by
  cases a <;> cases b <;> simp_all [opt2]
attribute [local bridge_grind →] opt2_isSome_inv

/-- con-leche: none — the denotation of a list of pairs of handle lists (the ranges'
hypotheses and bytes). -/
@[expose] def denotePairs (st : EStore) :
    List (List EIdx × List EIdx) → Option (List (List Expr × List Expr))
  | [] => some []
  | (a, b) :: t => opt2 List.cons (opt2 Prod.mk (Frontend.denoteEList st a)
      (Frontend.denoteEList st b)) (denotePairs st t)

@[bridge_grind =] theorem denotePairs_nil_eq (st : EStore) : denotePairs st [] = some [] := rfl

@[bridge_grind =] theorem denotePairs_cons_eq (st : EStore) (a b : List EIdx)
    (t : List (List EIdx × List EIdx)) :
    denotePairs st ((a, b) :: t) = opt2 List.cons (opt2 Prod.mk (Frontend.denoteEList st a)
      (Frontend.denoteEList st b)) (denotePairs st t) := rfl

theorem denotePairs_ext {st st' : EStore} (hx : Ext st st') :
    ∀ (l : List (List EIdx × List EIdx)) (x : List (List Expr × List Expr)),
      denotePairs st l = some x → denotePairs st' l = some x := by
  intro l
  induction l with
  | nil => intro x h; exact h
  | cons p t ih =>
    obtain ⟨a, b⟩ := p
    intro x hd
    simp only [denotePairs, opt2_eq_some_iff] at hd ⊢
    obtain ⟨pr, y, ⟨u, v, hu, hv, rfl⟩, hy, rfl⟩ := hd
    exact ⟨_, y, ⟨u, v, denoteEList_ext hx _ _ hu, denoteEList_ext hx _ _ hv, rfl⟩,
      ih y hy, rfl⟩

/-- con-leche: none — `denote_le` for a list of pairs of handle lists. -/
theorem denotePairs_le {st st' : EStore} {l : List (List EIdx × List EIdx)} (hx : st ≤ st')
    (hd : denotePairs st l ≠ none) : denotePairs st' l = denotePairs st l := by
  obtain ⟨xs, h⟩ := Option.ne_none_iff_exists'.mp hd
  rw [h]; exact denotePairs_ext hx _ _ h
grind_pattern [bridge_grind] denotePairs_le => st ≤ st', denotePairs st l

@[bridge_grind →] theorem denotePairs_some_of_isSome {st : EStore}
    {l : List (List EIdx × List EIdx)}
    (h : (denotePairs st l).isSome = true) : ∃ x, denotePairs st l = some x :=
  Option.isSome_iff_exists.mp h

/-- con-leche: none — the zip of two denoting handle-list lists denotes the zip of
their denotations. -/
theorem denotePairs_zip_some (st : EStore) :
    ∀ (a b : List (List EIdx)) (A B : List (List Expr)), denoteELL st a = some A →
      denoteELL st b = some B → denotePairs st (a.zip b) = some (A.zip B)
  | [], _, A, B, ha, _ => by
    simp only [denoteELL, Option.some.injEq] at ha; subst ha; rfl
  | _ :: _, [], A, B, _, hb => by
    simp only [denoteELL, Option.some.injEq] at hb; subst hb; simp [denotePairs]
  | x :: xs, y :: ys, A, B, ha, hb => by
    simp only [denoteELL, opt2_eq_some_iff] at ha hb
    obtain ⟨x', xs', hx, hxs, rfl⟩ := ha
    obtain ⟨y', ys', hy, hys, rfl⟩ := hb
    simp only [List.zip_cons_cons, denotePairs, hx, hy, denotePairs_zip_some st xs ys xs' ys' hxs hys,
      opt2]

/-- con-leche: none — `denotePairs_zip_some` as an equation, at two lists that denote. -/
theorem denotePairs_zip (st : EStore) (a b : List (List EIdx))
    (ha : denoteELL st a ≠ none) (hb : denoteELL st b ≠ none) :
    denotePairs st (a.zip b) = opt2 List.zip (denoteELL st a) (denoteELL st b) := by
  obtain ⟨A, hA⟩ := Option.ne_none_iff_exists'.mp ha
  obtain ⟨B, hB⟩ := Option.ne_none_iff_exists'.mp hb
  rw [denotePairs_zip_some st a b A B hA hB, hA, hB]; rfl
grind_pattern [bridge_grind] denotePairs_zip => denotePairs st (a.zip b)

/-- con-leche: none — a statement, `(vars, hyps, concl)`, from its parts. -/
@[expose] def stmtE (v : Nat) (hs : List Expr) (c : Expr) : Nat × List Expr × Expr := (v, hs, c)

@[bridge_grind =] theorem stmtE_eq (v : Nat) (hs : List Expr) (c : Expr) :
    stmtE v hs c = (v, hs, c) := rfl

/-- con-leche: none — the denotation of one statement. -/
@[expose] def denoteStmt (st : EStore) : Nat × List EIdx × EIdx → Option (Nat × List Expr × Expr)
  | (v, hs, c) => opt2 (stmtE v) (Frontend.denoteEList st hs) (denoteE st c)

@[bridge_grind =] theorem denoteStmt_eq (st : EStore) (v : Nat) (hs : List EIdx) (c : EIdx) :
    denoteStmt st (v, hs, c) = opt2 (stmtE v) (Frontend.denoteEList st hs) (denoteE st c) := rfl

/-- con-leche: none — the denotation of a statement list. -/
@[expose] def denoteStmts (st : EStore) :
    List (Nat × List EIdx × EIdx) → Option (List (Nat × List Expr × Expr))
  | [] => some []
  | a :: t => opt2 List.cons (denoteStmt st a) (denoteStmts st t)

@[bridge_grind =] theorem denoteStmts_nil_eq (st : EStore) : denoteStmts st [] = some [] := rfl

@[bridge_grind =] theorem denoteStmts_cons_eq (st : EStore) (a : Nat × List EIdx × EIdx)
    (t : List (Nat × List EIdx × EIdx)) :
    denoteStmts st (a :: t) = opt2 List.cons (denoteStmt st a) (denoteStmts st t) := rfl

/-- con-leche: none — a statement list extended at the END denotes its denotation's
`concat`. -/
@[bridge_grind =] theorem denoteStmts_concat_eq (st : EStore) (a : Nat × List EIdx × EIdx) :
    ∀ rs : List (Nat × List EIdx × EIdx), denoteStmts st (rs ++ [a]) =
      opt2 List.concat (denoteStmts st rs) (denoteStmt st a)
  | [] => by
    simp only [List.nil_append, denoteStmts, opt2]
    cases denoteStmt st a <;> rfl
  | j :: js => by
    simp only [List.cons_append, denoteStmts, denoteStmts_concat_eq st a js, opt2]
    cases denoteStmt st j <;> cases denoteStmts st js <;> cases denoteStmt st a <;> rfl

theorem denoteStmt_ext {st st' : EStore} (hx : Ext st st') (a : Nat × List EIdx × EIdx)
    (x : Nat × List Expr × Expr) (h : denoteStmt st a = some x) : denoteStmt st' a = some x := by
  obtain ⟨v, hs, c⟩ := a
  simp only [denoteStmt, opt2_eq_some_iff] at h ⊢
  obtain ⟨u, w, hu, hw, rfl⟩ := h
  exact ⟨u, w, denoteEList_ext hx _ _ hu, denote_ext hw hx, rfl⟩

theorem denoteStmts_ext {st st' : EStore} (hx : Ext st st') :
    ∀ (l : List (Nat × List EIdx × EIdx)) (x : List (Nat × List Expr × Expr)),
      denoteStmts st l = some x → denoteStmts st' l = some x := by
  intro l
  induction l with
  | nil => intro x h; exact h
  | cons p t ih =>
    intro x hd
    simp only [denoteStmts, opt2_eq_some_iff] at hd ⊢
    obtain ⟨a, b, ha, hb, rfl⟩ := hd
    exact ⟨a, b, denoteStmt_ext hx _ _ ha, ih b hb, rfl⟩

/-- con-leche: none — `denote_le` for a statement list. -/
theorem denoteStmts_le {st st' : EStore} {l : List (Nat × List EIdx × EIdx)} (hx : st ≤ st')
    (hd : denoteStmts st l ≠ none) : denoteStmts st' l = denoteStmts st l := by
  obtain ⟨xs, h⟩ := Option.ne_none_iff_exists'.mp hd
  rw [h]; exact denoteStmts_ext hx _ _ h
grind_pattern [bridge_grind] denoteStmts_le => st ≤ st', denoteStmts st l

@[bridge_grind →] theorem denoteStmts_some_of_isSome {st : EStore}
    {l : List (Nat × List EIdx × EIdx)}
    (h : (denoteStmts st l).isSome = true) : ∃ x, denoteStmts st l = some x :=
  Option.isSome_iff_exists.mp h

/-! ## The five ranges -/

/-- con-leche: ConLeche/Kernel/Checker.lean:433-464 strCertStmts — the ranges'
hypotheses over the code point `n`. -/
@[expose] def utf8RangeHypsE (first : Bool) : List (Nat × Nat) → Expr → List (List Expr)
  | [], _ => []
  | (lo, hi) :: rest, n =>
    ((if first then [] else [geqE lo n]) ++ [leqE hi n]) :: utf8RangeHypsE false rest n

@[bridge_grind =] theorem utf8RangeHypsE_nil (first : Bool) (n : Expr) :
    utf8RangeHypsE first [] n = [] := rfl

@[bridge_grind =] theorem utf8RangeHypsE_cons (first : Bool) (lo hi : Nat)
    (rest : List (Nat × Nat)) (n : Expr) :
    utf8RangeHypsE first ((lo, hi) :: rest) n =
      ((if first then [] else [geqE lo n]) ++ [leqE hi n]) :: utf8RangeHypsE false rest n := rfl

/-- con-leche: ConLeche/Kernel/Checker.lean:433-464 strCertStmts — **THEOREM 1 for
`utf8RangeHypsGo`**. -/
theorem utf8RangeHypsGo_spec (n : EIdx) :
    ∀ (bounds : List (Nat × Nat)) (first : Bool) (s₀ : AState), CheckOK eager env fe s₀ →
      (denoteE s₀.store n).isSome = true →
      ⦃fun s => s = s₀⦄ ConRon.Arena.utf8RangeHypsGo n first bounds
      ⦃fun r s' => CheckOK eager env fe s' ∧ Ext s₀.store s'.store ∧
          s'.pins = s₀.pins ∧
          denoteELL s'.store r = (denoteE s₀.store n).map (utf8RangeHypsE first bounds); ⊤⦄ := by
  intro bounds
  induction bounds with
  | nil =>
    intro first s₀ hok hn
    sym only [bridge_grind] =>
      vcgen [ConRon.Arena.utf8RangeHypsGo] <;> finish
  | cons p rest ih =>
    obtain ⟨lo, hi⟩ := p
    intro first s₀ hok hn
    sym only [bridge_grind] =>
      vcgen [ConRon.Arena.utf8RangeHypsGo, ih,
        utf8Geq_spec (eager := eager) (env := env) (fe := fe),
        utf8Leq_spec (eager := eager) (env := env) (fe := fe)] <;> finish

/-- con-leche: ConLeche/Kernel/Checker.lean:433-464 strCertStmts — **THEOREM 1 for
`utf8RangeHyps`**. -/
theorem utf8RangeHyps_spec (s₀ : AState) (n : EIdx) (hok : CheckOK eager env fe s₀)
    (hn : (denoteE s₀.store n).isSome = true) :
    ⦃fun s => s = s₀⦄ ConRon.Arena.utf8RangeHyps n
    ⦃fun r s' => CheckOK eager env fe s' ∧ Ext s₀.store s'.store ∧
        s'.pins = s₀.pins ∧
        denoteELL s'.store r =
          (denoteE s₀.store n).map (utf8RangeHypsE true ConRon.Arena.utf8Bounds); ⊤⦄ :=
  utf8RangeHypsGo_spec n _ true s₀ hok hn

/-- con-leche: ConLeche/Kernel/Checker.lean:433-464 strCertStmts — the ranges'
bytes over the code point `n`. -/
@[expose] def utf8RangeBytesE (n : Expr) : List (List Expr) :=
  [[utf8UE n], [utf8ByteE 64 32 192 n, utf8ByteE 1 64 128 n],
    [utf8ByteE 4096 16 224 n, utf8ByteE 64 64 128 n, utf8ByteE 1 64 128 n],
    [utf8ByteE 4096 16 224 n, utf8ByteE 64 64 128 n, utf8ByteE 1 64 128 n],
    [utf8ByteE 262144 8 240 n, utf8ByteE 4096 64 128 n, utf8ByteE 64 64 128 n,
      utf8ByteE 1 64 128 n]]

/-- con-leche: ConLeche/Kernel/Checker.lean:433-464 strCertStmts — **THEOREM 1 for
`utf8RangeBytes`**. -/
theorem utf8RangeBytes_spec (s₀ : AState) (n : EIdx) (hok : CheckOK eager env fe s₀)
    (hn : (denoteE s₀.store n).isSome = true) :
    ⦃fun s => s = s₀⦄ ConRon.Arena.utf8RangeBytes n
    ⦃fun r s' => CheckOK eager env fe s' ∧ Ext s₀.store s'.store ∧
        s'.pins = s₀.pins ∧ denoteELL s'.store r = (denoteE s₀.store n).map utf8RangeBytesE; ⊤⦄ := by
  sym only [bridge_grind, utf8RangeBytesE] =>
    vcgen [ConRon.Arena.utf8RangeBytes,
      utf8U_spec (eager := eager) (env := env) (fe := fe),
      utf8Byte_spec (eager := eager) (env := env) (fe := fe)] <;>
    -- `gen := 16`, `ematch := 10`: seven bytes, each denotation carried along the
    -- interns' extension chain to the last store
    finish (gen := 16) (ematch := 10)

/-- con-leche: ConLeche/Kernel/Checker.lean:433-464 strCertStmts — the five ranges
over the code point `n`: per range its hypotheses and its bytes. -/
@[expose] def utf8RangesE (n : Expr) : List (List Expr × List Expr) :=
  (utf8RangeHypsE true ConRon.Arena.utf8Bounds n).zip (utf8RangeBytesE n)

/-- con-leche: ConLeche/Kernel/Checker.lean:433-464 strCertStmts — **THEOREM 1 for
`utf8Ranges`**. -/
theorem utf8Ranges_spec (s₀ : AState) (n : EIdx) (hok : CheckOK eager env fe s₀)
    (hn : (denoteE s₀.store n).isSome = true) :
    ⦃fun s => s = s₀⦄ ConRon.Arena.utf8Ranges n
    ⦃fun r s' => CheckOK eager env fe s' ∧ Ext s₀.store s'.store ∧
        s'.pins = s₀.pins ∧ denotePairs s'.store r = (denoteE s₀.store n).map utf8RangesE; ⊤⦄ := by
  sym only [bridge_grind, utf8RangesE] =>
    vcgen [ConRon.Arena.utf8Ranges,
      utf8RangeHyps_spec (eager := eager) (env := env) (fe := fe),
      utf8RangeBytes_spec (eager := eager) (env := env) (fe := fe)] <;> finish

/-! ## Byte lists and validity -/

/-- con-leche: ConLeche/Kernel/Checker.lean:433-464 strCertStmts — **THEOREM 1 for
`bytesOnto`**: `bs.foldr byteListCons t`. -/
theorem bytesOnto_spec (t : EIdx) :
    ∀ (bs : List EIdx) (s₀ : AState), CheckOK eager env fe s₀ →
      (Frontend.denoteEList s₀.store bs).isSome = true → (denoteE s₀.store t).isSome = true →
      ⦃fun s => s = s₀⦄ ConRon.Arena.bytesOnto bs t
      ⦃fun r s' => CheckOK eager env fe s' ∧ Ext s₀.store s'.store ∧
          s'.pins = s₀.pins ∧
          denoteE s'.store r = opt2 bytesOntoE (Frontend.denoteEList s₀.store bs)
            (denoteE s₀.store t); ⊤⦄ := by
  intro bs
  induction bs with
  | nil =>
    intro s₀ hok _ ht
    sym only [bridge_grind, bytesOntoE, List.foldr_nil] =>
      vcgen [ConRon.Arena.bytesOnto] <;> finish
  | cons b bs ih =>
    intro s₀ hok hbs ht
    sym only [bridge_grind, bytesOntoE, List.foldr_cons] =>
      vcgen [ConRon.Arena.bytesOnto, ih,
        byteListCons_spec (eager := eager) (env := env) (fe := fe)] <;> finish

/-- con-leche: ConLeche/Kernel/Checker.lean:433-464 strCertStmts — **THEOREM 1 for
`utf8Valid`**: `valid bs`. -/
theorem utf8Valid_spec (s₀ : AState) (bs : EIdx) (hok : CheckOK eager env fe s₀)
    (hbs : (denoteE s₀.store bs).isSome = true) :
    ⦃fun s => s = s₀⦄ ConRon.Arena.utf8Valid bs
    ⦃fun r s' => CheckOK eager env fe s' ∧ Ext s₀.store s'.store ∧
        s'.pins = s₀.pins ∧ denoteE s'.store r = (denoteE s₀.store bs).map utf8ValidE; ⊤⦄ := by
  sym only [bridge_grind, utf8ValidE] =>
    vcgen [ConRon.Arena.utf8Valid, ConRon.Arena.pinByteArrayIsValidUtf8, pinAt_specE,
      byteArrayOfList_spec (eager := eager) (env := env) (fe := fe),
      natAp1_spec (eager := eager) (env := env) (fe := fe)] <;> finish

/-! ## The statements -/

/-- con-leche: ConLeche/Kernel/Checker.lean:433-464 strCertStmts — the five range
statements, `step bs = ∀ (_ : valid l), valid (bs ++ l)`, onto `out`. -/
@[expose] def strCertStepsE (l vl : Expr) :
    List (Nat × List Expr × Expr) → List (List Expr × List Expr) → List (Nat × List Expr × Expr)
  | out, [] => out
  | out, (hs, bs) :: rest =>
    strCertStepsE l vl (out ++ [(2, hs, .forallE vl (utf8ValidE (bytesOntoE bs l)))]) rest

@[bridge_grind =] theorem strCertStepsE_nil (l vl : Expr) (out : List (Nat × List Expr × Expr)) :
    strCertStepsE l vl out [] = out := rfl

@[bridge_grind =] theorem strCertStepsE_cons (l vl : Expr) (out : List (Nat × List Expr × Expr))
    (hs bs : List Expr) (rest : List (List Expr × List Expr)) :
    strCertStepsE l vl out ((hs, bs) :: rest) =
      strCertStepsE l vl (out ++ [(2, hs, .forallE vl (utf8ValidE (bytesOntoE bs l)))]) rest :=
  rfl

/-- con-leche: ConLeche/Kernel/Checker.lean:433-464 strCertStmts — **THEOREM 1 for
`strCertSteps`**. -/
theorem strCertSteps_spec (l vl : EIdx) (L VL : Expr) :
    ∀ (rest : List (List EIdx × List EIdx)) (out : List (Nat × List EIdx × EIdx)) (s₀ : AState),
      CheckOK eager env fe s₀ → denoteE s₀.store l = some L → denoteE s₀.store vl = some VL →
      (denoteStmts s₀.store out).isSome = true → (denotePairs s₀.store rest).isSome = true →
      ⦃fun s => s = s₀⦄ ConRon.Arena.strCertSteps l vl out rest
      ⦃fun r s' => CheckOK eager env fe s' ∧ Ext s₀.store s'.store ∧
          s'.pins = s₀.pins ∧
          denoteStmts s'.store r = opt2 (strCertStepsE L VL) (denoteStmts s₀.store out)
            (denotePairs s₀.store rest); ⊤⦄ := by
  intro rest
  induction rest with
  | nil =>
    intro out s₀ hok _ _ _ _
    sym only [bridge_grind] =>
      vcgen [ConRon.Arena.strCertSteps] <;> finish
  | cons p rest ih =>
    obtain ⟨hs, bs⟩ := p
    intro out s₀ hok hl hvl hout hrest
    sym only [bridge_grind] =>
      vcgen [ConRon.Arena.strCertSteps, ih,
        bytesOnto_spec (eager := eager) (env := env) (fe := fe),
        utf8Valid_spec (eager := eager) (env := env) (fe := fe),
        internE_specC (eager := eager) (env := env) (fe := fe)] <;>
      -- `gen := 16`, `ematch := 10`: the new statement's parts carried along the
      -- interns' extension chain to the recursive call
      finish (gen := 16) (ematch := 10)

/-- con-leche: ConLeche/Kernel/Checker.lean:433-464 strCertStmts — the open variables
`n := fvar 0 : Nat` and `l := fvar 1 : List UInt8`. -/
@[expose] def strNE : Expr := .fvar 0 (.const ConLeche.natName [])
@[expose] def strLE : Expr := .fvar 1 listU8TyE

/-- con-leche: ConLeche/Kernel/Checker.lean:433-464 strCertStmts — con-leche's six
statements, in the twin's factoring. -/
theorem strCertStmts_eq :
    ConLeche.strCertStmts = strCertStepsE strLE (utf8ValidE strLE)
      [(0, [], utf8ValidE ConLeche.byteListNil)] (utf8RangesE strNE) := by
  rfl

/-- con-leche: ConLeche/Kernel/Checker.lean:433-464 strCertStmts — `strCertSteps_spec`
in answer shape: the steps over whatever `l` and `vl` denote. -/
theorem strCertSteps_specA (l vl : EIdx) (rest : List (List EIdx × List EIdx))
    (out : List (Nat × List EIdx × EIdx)) (s₀ : AState) (hok : CheckOK eager env fe s₀)
    (hl : (denoteE s₀.store l).isSome = true) (hvl : (denoteE s₀.store vl).isSome = true)
    (hout : (denoteStmts s₀.store out).isSome = true)
    (hrest : (denotePairs s₀.store rest).isSome = true) :
    ⦃fun s => s = s₀⦄ ConRon.Arena.strCertSteps l vl out rest
    ⦃fun r s' => CheckOK eager env fe s' ∧ Ext s₀.store s'.store ∧
        s'.pins = s₀.pins ∧
        denoteStmts s'.store r = opt2 (strCertStepsE ((denoteE s₀.store l).getD default)
          ((denoteE s₀.store vl).getD default)) (denoteStmts s₀.store out)
          (denotePairs s₀.store rest); ⊤⦄ := by
  obtain ⟨L, hL⟩ := Option.isSome_iff_exists.mp hl
  obtain ⟨VL, hVL⟩ := Option.isSome_iff_exists.mp hvl
  rw [hL, hVL]
  exact strCertSteps_spec l vl L VL rest out s₀ hok hL hVL hout hrest

/-- con-leche: ConLeche/Kernel/Checker.lean:433-464 strCertStmts — the twin's
factoring, interned. -/
theorem strCertStmts_specF (s₀ : AState) (hok : CheckOK eager env fe s₀) :
    ⦃fun s => s = s₀⦄ ConRon.Arena.strCertStmts
    ⦃fun r s' => CheckOK eager env fe s' ∧ Ext s₀.store s'.store ∧
        s'.pins = s₀.pins ∧ denoteStmts s'.store r = some (strCertStepsE strLE (utf8ValidE strLE)
          [(0, [], utf8ValidE ConLeche.byteListNil)] (utf8RangesE strNE)); ⊤⦄ := by
  sym only [bridge_grind, strNE, strLE, Option.getD_some] =>
    vcgen [ConRon.Arena.strCertStmts,
      natVar_spec (eager := eager) (env := env) (fe := fe),
      listU8Ty_spec (eager := eager) (env := env) (fe := fe),
      byteListNil_spec (eager := eager) (env := env) (fe := fe),
      utf8Valid_spec (eager := eager) (env := env) (fe := fe),
      utf8Ranges_spec (eager := eager) (env := env) (fe := fe),
      strCertSteps_specA (eager := eager) (env := env) (fe := fe),
      internE_specC (eager := eager) (env := env) (fe := fe)] <;>
    -- `gen := 16`, `ematch := 10`: the statements' parts carried along the interns'
    -- extension chain to the steps
    finish (gen := 16) (ematch := 10)

/-- con-leche: ConLeche/Kernel/Checker.lean:433-464 strCertStmts — **THEOREM 1 for
`strCertStmts`**: the interned statements denote con-leche's. -/
theorem strCertStmts_spec (s₀ : AState) (hok : CheckOK eager env fe s₀) :
    ⦃fun s => s = s₀⦄ ConRon.Arena.strCertStmts
    ⦃fun r s' => CheckOK eager env fe s' ∧ Ext s₀.store s'.store ∧
        s'.pins = s₀.pins ∧ denoteStmts s'.store r = some ConLeche.strCertStmts; ⊤⦄ := by
  rw [strCertStmts_eq]
  exact strCertStmts_specF s₀ hok

end ConRon.Bridge.Core
