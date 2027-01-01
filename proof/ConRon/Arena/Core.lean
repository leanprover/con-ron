/-
# `ConRon.Arena.Core` — the checker core of (B), over handles

The twin of `ConLeche/Kernel/Core.lean`, clause for clause: the five bodies
(`whnfCore`, `whnf`, `infer`, `inferIO`, `defeq`), the helpers
they call, and the knot `coreKnot` that ties them at fuel through the
record `CoreFnsA`.  `ConLeche/Kernel/TypeChecker.lean`'s seven fueled
entry points are at the bottom of this module, beside the knot they call
(deviation 5 below).

Everything here is DESIGN §8.4's "Rust-shaped Lean": one `def` per
intended Rust function, the monad is `AM` and nothing else, fuel is an
explicit `Nat`, and the arms are INLINE — P2b's reversal (task #97b, "The
arms are INLINE, and that is a deliberate reversal") holds for this module
too, because the alternative passes the dispatcher to each arm as a
function argument and a closure is what DESIGN §3.4 forbids.

## The six systematic deviations from con-leche's clause structure

1. **`env : Env` becomes `fe : IFEnv`.**  con-leche's kernel tier reads a
   linear association list and its `Cached` tier reads the index
   (`ConLeche/Cached/CoreC.lean` takes `fe : FEnv` throughout); the arena
   has ONE environment type, the index, because DESIGN §8.3's lesson 13
   makes `find?` the only read of the environment.  Consequently every
   `…Of`/`…F` PAIR of con-leche declarations — `natLitSupported` /
   `natLitSupportedF`, `natOpGuard` /
   `natOpGuardF` — collapses into
   ONE twin, which carries a `con-leche:` line per collapsed declaration.
   That is P2b's own rule for the `…Go`/`…Fast` triples, applied to the
   lookup abstraction instead of to the memo.
2. **Every structural match on a term is a `view`**, so a pure `Expr → α`
   is an `EIdx → AM α` and a walk takes an explicit `fuel : Nat`
   (`coreWalkFuel` below).  Recursions that are structural on something
   else — a binder count, an argument list, a `Nat` — take none, exactly
   as con-leche's do.
3. **Reserved names are INTERNED, not compared structurally**
   (`pin` below).  `natName`, `eqName`, … are `AM NIdx` and every
   comparison against them is handle equality, which DESIGN §8.3 licenses:
   `denoteN` is injective, so index inequality IS structural inequality.
4. **Levels are read back, not twinned** (DESIGN §8.3, lesson 4):
   `Level.isEquiv`, `Level.subst`, `Level.substPW`, `Level.zeronessOf` and
   `Level.isNeverZero` are con-leche's own, run on transient
   `ConLeche.Level` trees, with the two VERDICTS cached on the handles
   (`lvlEq?`, `lvlsEq?`).
5. **One knot, the memoized one.**  con-leche has three (`coreKnot` at
   `id`, the cached tier's entry points `whnfCoreI` … `defeqEI` with the memos,
   `coreKnotGated`); the arena's
   `coreKnot` carries the memo probes in its own slots, exactly as the
   Rust port has one knot (DESIGN §3.1, `kernel/type_checker.rs`'s module
   note).  `TypeChecker.lean`'s entries therefore live here.
6. **The memo probes are INLINE in the knot's slots**, not a higher-order
   `memoEI`: con-leche's spelling passes a getter and a setter lambda per
   table, and two closures per slot is what §3.4 rules out.  The BODIES
   stay pure of memo logic, which is the property that matters.

## The caches this module installs

`Arena/CoreState.lean` holds the record; the probes are here.  Four
entry-point memos keyed on the node alone (the depth is not in the key —
a handle carries its own typing context, DESIGN §8.3), `defeq` on the
ordered pair with the verdict, the two level-verdict tables, and the three
lazy instantiated-constant tables that replace every
`cv.type.instantiateLevelParams cv.levelParams us` in the checker.
-/
module

public import ConRon.Arena.LoopSpec

@[expose] public section

namespace ConRon.Arena

open ConLeche

/-! ## δ: a definition's unfolding, with its β steps -/

/-- con-leche: ConLeche/Cached/CoreC.lean:42-48 headBetaC — **the application
`e` with the leading λs of its head applied to its arguments**, all at once, as
many as there are arguments for; `e` itself where there is none. -/
def headBeta (e : EIdx) : AM EIdx := do
  let v ← getAppFn coreWalkFuel e
  let args := (← getAppArgs coreWalkFuel e).toArray
  let j ← lamsUpto args.size v
  if j = 0 then pure e
  else do
    let q := clampTo j args.size
    let b ← lamBody j v
    let r ← instantiateRevRange coreWalkFuel b args 0 q 0
    mkAppRange r args q args.size

/-- con-leche: ConLeche/Cached/CoreC.lean:50-55 headRedexC — `headBeta` at `r`,
a definition's value `v` applied to arguments where there are no β steps at
`v`'s own leading λs: `r`, but where `v` is itself a redex.  With `opn` a redex
is left as it is. -/
def headRedex (opn : Bool) (v r : EIdx) : AM EIdx :=
  if v.tag == ETag.app then
    if opn then pure r else headBeta r
  else pure r

/-- con-leche: ConLeche/Cached/CoreC.lean:64-90 unfoldDefinitionI — with `opn`,
is the spine `e` with its last `k` arguments dropped open?  The test
`unfoldDefinition` leaves a loop rule's prefix unreduced at. -/
def prefixOpen (opn : Bool) (k : Nat) (e : EIdx) : AM Bool :=
  if opn then do
    let p ← dropArgs k e
    isOpen p
  else pure false

/-- con-leche: ConLeche/Cached/CoreC.lean:64-90 unfoldDefinitionI —
`unfoldDefinition`'s tail once the head is a stored definition `n` at levels
`us` of its arity: the three arms. -/
def unfoldDefinitionAt (opn : Bool) (e : EIdx) (n : NIdx) (lps : List NIdx) (val : EIdx)
    (us : LsIdx) : AM (Option EIdx) := do
  let m ← numArgs coreWalkFuel e
  let j ← lamsUpto m val
  if j = 0 then do
    let v ← constValAt n lps val us
    let args ← getAppArgs coreWalkFuel e
    let r ← mkAppN v args
    let r2 ← headRedex opn v r
    pure (some r2)
  else if ← prefixOpen opn (m - j) e then do
    let v ← constValAt n lps val us
    let args ← getAppArgs coreWalkFuel e
    let r ← mkAppN v args
    pure (some r)
  else do
    let b ← constBodyAt n lps val us j
    let args := (← getAppArgs coreWalkFuel e).toArray
    let r ← instantiateRevRange coreWalkFuel b args 0 (clampTo j args.size) 0
    if m = j then pure (some r)
    else do
      let r2 ← mkAppRange r args (clampTo j args.size) (clampTo m args.size)
      pure (some r2)

/-- con-leche: ConLeche/Cached/CoreC.lean:64-90 unfoldDefinitionI — unfold the
(application of a) definition at the head, one step, **with the β steps at its
value's leading λs taken at once**, as official's `unfold_app` (lean4#17724):
at `m` arguments and `k` leading λs, `j = min k m` of them are substituted in
one walk into the body under them (`constBodyAt`, cached by `(name, levels,
j)`), applied to the other `m − j` arguments.  Without a β step the value is
read through `constValAt`, and where it is itself a redex its head is
β-reduced (`headRedex`).  `opn`: `e` may have loose bound variables, as part of
a loop's rule; then a prefix that has one is left as the plain unfolding, since
the bulk substitution takes closed arguments. -/
def unfoldDefinition (fe : IFEnv) (opn : Bool) (e : EIdx) : AM (Option EIdx) := do
  let hh ← getAppFn coreWalkFuel e
  if hh.tag == ETag.const then
    match ← view hh with
    | .const n us =>
      match fe.find? n with
      | some (.defnInfo cv value _) => do
        match ← viewLsLen us with
        | none => failDanglingLs
        | some usl =>
          if usl = cv.levelParams.length then
            unfoldDefinitionAt opn e n cv.levelParams value us
          else pure none
      | _ => pure none
    | _ => pure none
  else pure none

/-! ## The record of mutually recursive entry points -/

/-- con-leche: ConLeche/Kernel/Core.lean:115-139 CoreFns — the record of
mutually recursive core entry points, over handles.  con-leche is
polymorphic in the monad; the arena is at `AM` and nothing else (DESIGN
§8.4), so the `m` parameter is gone and the name carries an `A`. -/
structure CoreFnsA where
  /-- Head normalization without delta, as the lazy δ comparison asks for it;
  the `Bool` is the official kernel's `cheap_proj` (`whnfCoreBody`). -/
  whnfCore : Bool → Nat → EIdx → AM EIdx
  /-- The same as `whnf`'s loop asks for it (con-leche's `CoreAt.loops`): it
  looks for loops, and once a recursor is specialised its terms can mention one
  (`whnfCoreLoopIn`). -/
  whnfCoreIn : Nat → EIdx → AM EIdx
  whnf : Nat → EIdx → AM EIdx
  /-- `whnf` inside its own loop, once a recursor is specialised (con-leche's
  `whnfInI`). -/
  whnfIn : Nat → EIdx → AM EIdx
  /-- `whnf`'s loop on a body that is stored, past the memo (con-leche's
  `whnfRuleI`). -/
  whnfRule : Nat → EIdx → AM EIdx
  infer : Nat → EIdx → AM EIdx
  defeq : Nat → EIdx → EIdx → AM Bool
  /-- Definitional equality in the **eager tower**: the official kernel's
  `is_def_eq` with `m_eager_reduce` set, which `infer_app` sets for the
  comparison of an `eagerReduce _ _` argument's type with its domain
  (`defeqArg`). -/
  defeqE : Nat → EIdx → EIdx → AM Bool
  /-- Type inference at the **infer-only grade** (con-leche's task #170):
  the entry every *internal* inference call site uses. -/
  inferIO : Nat → EIdx → AM EIdx

/-- con-leche: ConLeche/Kernel/Core.lean:141-147 CoreFns.ioView — the
**io-grade view** of a core record: the record whose full-grade `infer`
slot is the io slot, so a body written against `r.infer` recurses at the io
grade when handed `r.ioView`. -/
def CoreFnsA.ioView (r : CoreFnsA) : CoreFnsA :=
  { r with infer := r.inferIO }

/-! ### Loops: reading a major premise (con-leche's `Cached/CoreC.lean`, "Loops") -/

/-- con-leche: ConLeche/Cached/CoreC.lean:269-284 headNormalisedFirst — at a single rule, of the
constructor `ctor`: its family is no structure. -/
def headNormalisedOne (fe : IFEnv) (ctor : NIdx) : Bool :=
  match fe.find? ctor with
  | some (.ctorInfo cvj _ _ T) =>
    match fe.find? T with
    | some (.indInfo cvT caps) => (etaRescueTable? (fe.findTable? T) ctor cvj cvT caps).isNone
    | _ => true
  | _ => true

/-- con-leche: ConLeche/Cached/CoreC.lean:269-284 headNormalisedFirst — **the major premises that are
head-normalised first**: those of a family that is never a proposition and no structure. -/
def headNormalisedFirst (fe : IFEnv) (rules : List IRecRule) : Bool :=
  if rulesNeverZero fe rules then
    match rules with
    | [rl] => headNormalisedOne fe rl.ctor
    | _ => true
  else false

/-- con-leche: ConLeche/Cached/CoreC.lean:285-294 isAppliedLit — a literal or a truth value, applied
to arguments. -/
def isAppliedLit (e : EIdx) : AM Bool := do
  if e.tag == ETag.app then do
    let h ← getAppFn coreWalkFuel e
    if h.tag == ETag.lit then pure true
    else if h.tag == ETag.const then
      match ← viewConstName h with
      | none => failDanglingE
      | some c => do
        let t ← boolTrueName
        let f ← boolFalseName
        pure (c == t || c == f)
    else pure false
  else pure false

/-- con-leche: ConLeche/Cached/CoreC.lean:296-306 isOpenCtor — **can an open constructor application
`e` be a major premise as it stands?**  `Nat.succ t` only where `t` is a literal, or the variable
`nv`, known to be a field. -/
def isOpenCtor (nv : Option Nat) (e : EIdx) : AM Bool := do
  if ← isNatSuccApp e then
    match ← viewApp e with
    | none => failDanglingE
    | some (_, a) =>
      if a.tag == ETag.lit then pure true
      else if a.tag == ETag.bvar then
        match ← viewBVar a with
        | none => failDanglingE
        | some i =>
          match nv with
          | none => pure false
          | some n => pure (n == i)
      else pure false
  else do
    let b ← isAppliedLit e
    pure (!b)

/-- con-leche: ConLeche/Cached/CoreC.lean:308-310 openMajorView — the view of an open major
premise. -/
def openMajorView (v : MajorView) : AM MajorView := do
  let nv := (← get).caches.loops.natVar
  if ← isOpenCtor nv v.expr then pure v else pure (.stuck v.expr)

/-- con-leche: ConLeche/Cached/CoreC.lean:312-314 SpecRec.natVar — the variable of `openMajorView` in
the rule `rl` of a specialised recursor. -/
def specNatVar (fe : IFEnv) (sr : ISpecRec) (rl : IRecRule) : AM (Option Nat) :=
  ruleNatVar (!sr.isK && headNormalisedFirst fe sr.rules) rl.ctor

/-- con-leche: ConLeche/Cached/CoreC.lean:316-330 isWhnfAnswer — is `e`, an answer of `whnf`'s loop,
`whnf`'s answer? -/
def isWhnfAnswer (fe : IFEnv) (e : EIdx) : AM Bool := do
  if ← isAppliedLit e then pure false
  else do
    let h ← getAppFn coreWalkFuel e
    if h.tag == ETag.const then
      match ← viewConstName h with
      | none => failDanglingE
      | some c =>
        match fe.find? c with
        | none => pure false
        | some (.recInfo _ _ _ _ _) => pure false
        | some (.defnInfo _ _ _) => pure false
        | some _ => pure true
    else if h.tag == ETag.fvar then
      match ← specNum? h with
      | none => pure true
      | some _ => pure false
    else if h.tag == ETag.lam then pure (e.tag == ETag.lam)
    else pure (h.tag == ETag.sort || h.tag == ETag.forallE || h.tag == ETag.lit)

/-- con-leche: ConLeche/Cached/CoreC.lean:636-647 whnfArgI — inside `whnf`'s loop: where the loop's
answer for a closed argument is not `whnf`'s, `whnf` is asked, on the term it stands for. -/
def whnfArgIn (r : CoreFnsA) (fe : IFEnv) (depth : Nat) (e : EIdx) : AM EIdx := do
  let w ← r.whnfIn depth e
  if w.tag == ETag.lit then pure w
  else if ← isOpen e then pure w
  else if ← isWhnfAnswer fe w then pure w
  else do
    let out ← unspec e
    let b ← enterBody none
    let x ← r.whnf depth out
    leaveBody b
    pure x

/-- con-leche: ConLeche/Cached/CoreC.lean:636-647 whnfArgI — `whnf` of an argument of an operation
computed on literals; `spd`, inside `whnf`'s loop. -/
def whnfArg (r : CoreFnsA) (fe : IFEnv) (spd : Bool) (depth : Nat) (e : EIdx) : AM EIdx :=
  if spd then whnfArgIn r fe depth e else r.whnf depth e

/-! ## Structural-`Nat` literal acceleration, in the knot -/

/-- con-leche: ConLeche/Kernel/Core.lean:157-227 reduceNat
con-leche: ConLeche/Cached/CoreC.lean:649-720 reduceNatI
`ByteArray.size` on a byte array literal (official `reduce_byte_array_size`):
the argument head-normalised, then, at a byte array literal, its size where its
support is stored (`byteLitStoredBy`, read after the literal test).  No size
refusal, as upstream's (a literal's length is below any bound). -/
def reduceNatByteSize (r : CoreFnsA) (fe : IFEnv) (spd : Bool) (depth : Nat) (b : EIdx) :
    AM (Option EIdx) := do
  let w ← whnfArg r fe spd depth b
  match ← rawByteLit? w with
  | some ba =>
    if fe.byteLitStoredBy then do
      let x ← internE (.lit (.natVal ba.size))
      pure (some x)
    else pure none
  | none => pure none

/-- con-leche: ConLeche/Kernel/Core.lean:157-227 reduceNat
con-leche: ConLeche/Cached/CoreC.lean:649-720 reduceNatI
`ByteArray.getAsNat!` on a byte array literal and a `Nat` literal (official
`reduce_byte_array_get_as_nat`): the byte array first, the index only behind a
literal, the guard read after both literal tests. -/
def reduceNatByteGet (r : CoreFnsA) (fe : IFEnv) (spd : Bool) (depth : Nat) (a b : EIdx) :
    AM (Option EIdx) := do
  let wa ← whnfArg r fe spd depth a
  match ← rawByteLit? wa with
  | none => pure none
  | some ba => do
    let wb ← whnfArg r fe spd depth b
    match ← rawNatLit? wb with
    | none => pure none
    | some i =>
      if fe.byteLitStoredBy then do
        let x ← internE (.lit (.natVal (byteGetAsNat ba i)))
        pure (some x)
      else pure none

/-- con-leche: ConLeche/Kernel/Core.lean:157-227 reduceNat
con-leche: ConLeche/Cached/CoreC.lean:649-720 reduceNatI — literal
acceleration (the official kernel's `reduceNat`, run in the `whnf` loop
*before* delta-unfolding).  The divergence audit's D15 is preserved: the
FIRST argument is head-normalised and, unless it is a literal, the step
fails WITHOUT touching the second.  The binary operation is found once
(`natBinOpOfName?`, the cached `reduceNatI`'s `NatBinOp.ofName?`) and the
result and its refusals are by operation (`natBinOpResult`); the
specification's name test is the same fourteen names in the same order. -/
def reduceNat (r : CoreFnsA) (fe : IFEnv) (spd : Bool) (depth : Nat) (e : EIdx) :
    AM (Option EIdx) := do
  if e.tag == ETag.app then
    match ← view e with
    | .app f b => do
      match ← view f with
      | .const c us => do
        -- con-leche's `.app (.const c []) a`: `b` is its `a`
        let el ← emptyLevels
        if us != el then pure none else do
          let ns ← pinNatSucc
          if c == ns && fe.natLit then do
            match ← rawNatLit? (← whnfArg r fe spd depth b) with
            | some n => litNatSized (n + 1)
            | none => pure none
          else do
            let sz ← byteArraySizeName
            if c == sz then reduceNatByteSize r fe spd depth b else pure none
      | .app g a => do
        -- con-leche's `.app (.app (.const c []) a) b`
        if g.tag == ETag.const then
          match ← view g with
          | .const c us => do
            let el ← emptyLevels
            if us != el then pure none else do
              match ← natBinOpOfName? c with
              | some op => do
                match ← rawNatLit? (← whnfArg r fe spd depth a) with
                | some n₁ => do
                  match ← rawNatLit? (← whnfArg r fe spd depth b) with
                  | some n₂ => natBinOpResult op n₁ n₂
                  | none => pure none
                | none => pure none
              | none => do
                let gt ← byteArrayGetAsNatName
                if c == gt then reduceNatByteGet r fe spd depth a b else pure none
          | _ => pure none
        else pure none
      | _ => pure none
    | _ => pure none
  else pure none

/-! ## The certification helpers

con-leche's `Core.lean`:865-1310.  Every one of these recurses structurally
on a LIST (an argument spine, a slot index list), so none of them takes
fuel; what they call into the store does. -/

/-- con-leche: ConLeche/Cached/CoreC.lean:722-746 iotaCertsFullIAux — certify a
spine against a constructor telescope at ι's case 3 (con-leche's task #342
L10): each argument's FULL-grade inferred type is defeq to the corresponding
(instantiated) domain.  Every slot is certified.

**Batched** (task #97-P6-9), which is con-leche's own CACHED-tier clause: the
chained spec runs one `instantiate1` per slot down the telescope; this carries
the pending substitutions in an accumulator and opens each domain in ONE
`instantiateList`.

The accumulator is an `Array` in PUSH order (task #97-P6-15). -/
def iotaCertsFullAux (r : CoreFnsA) (fe : IFEnv) (depth : Nat)
    (h : EIdx) (acc : Array EIdx) (args : Array EIdx) (i : Nat) : AM Bool := do
  if hi : i < args.size then do
    match ← view h with
    | .forallE ty body => do
      let arg := args[i]
      let ty2 ← instantiateListFast coreWalkFuel ty acc 0
      let ta ← r.infer depth arg
      if ← r.defeq depth ta ty2 then
        iotaCertsFullAux r fe depth body (acc.push arg) args (i + 1)
      else pure false
    | .bvar _ => do
      -- The telescope ran out of syntactic binders with a pending
      -- substitution: flush it and look again.  This is `iotaCertsFullIAux`'s
      -- own re-entry clause and is why the measure is lexicographic.
      if acc.size = 0 then pure false
      else do
        let ty2 ← instantiateListFast coreWalkFuel h acc 0
        iotaCertsFullAux r fe depth ty2 #[] args i
    | _ => pure false
  else pure true
termination_by (args.size - i, acc.size)

/-- con-leche: ConLeche/Kernel/Core.lean:230-245 iotaCertsFull
con-leche: ConLeche/Cached/CoreC.lean:748-751 iotaCertsFullI — the
empty-accumulator entry of `iotaCertsFullAux`. -/
def iotaCertsFull (r : CoreFnsA) (fe : IFEnv) (depth : Nat)
    (h : EIdx) (args : List EIdx) : AM Bool :=
  iotaCertsFullAux r fe depth h #[] args.toArray 0

/-- con-leche: ConLeche/Kernel/CoreDefs.lean:1222-1227 piResidual — peel a
∀-telescope along an argument list. -/
def piResidual : EIdx → List EIdx → AM (Option EIdx)
  | e, [] => pure (some e)
  | h, a :: as => do
    if h.tag == ETag.forallE then
      match ← viewBind h with
      | none => failDanglingE
      | some (_, b) => do
        let b' ← instantiate1Fast coreWalkFuel b a 0
        piResidual b' as
    else pure none

/-- con-leche: ConLeche/Kernel/Core.lean:247-256 defEqList — pairwise
definitional equality of two spines. -/
def defEqList (r : CoreFnsA) (fe : IFEnv) (depth : Nat) :
    List EIdx → List EIdx → AM Bool
  | [], [] => pure true
  | a :: as, b :: bs => do
    if ← r.defeq depth a b then defEqList r fe depth as bs else pure false
  | _, _ => pure false

/-- con-leche: ConLeche/Kernel/Core.lean:258-272 iotaIndexOk — the
canonical-index comparison of a firing ι redex. -/
def iotaIndexOk (r : CoreFnsA) (fe : IFEnv) (depth : Nat) (mI rP cnP : Nat)
    (tyCtor : EIdx) (margs idx : List EIdx) : AM Bool :=
  if mI = rP then pure true
  else do
    match ← piResidual tyCtor margs with
    | some residual => do
      let args ← getAppArgs coreWalkFuel residual
      defEqList r fe depth (args.drop cnP) idx
    | none => pure false

/-- con-leche: ConLeche/Kernel/Core.lean:274-296 proofIrrel — proof
irrelevance certification: both sides' types' *sorts* are `Prop` (the
unit-like branch went with con-leche's PUNIT). -/
def proofIrrel (r : CoreFnsA) (_fe : IFEnv) (depth : Nat) (a b : EIdx) :
    AM Bool := do
  -- con-leche's task #172 B4: every inference here is at the io grade
  let ta ← r.inferIO depth a
  let hh ← r.whnf depth (← r.inferIO depth ta)
  if hh.tag == ETag.sort then
    match ← view hh with
    | .sort uT => do
      let z ← zeroLevel
      let okA ← lvlEq? uT z
      let tb ← r.inferIO depth b
      let hh ← r.whnf depth (← r.inferIO depth tb)
      if hh.tag == ETag.sort then
        match ← view hh with
        | .sort vT => do
          -- the Rust's `prop_sorts_zero_right` reads `zeroLevel` again here
          let z ← zeroLevel
          let okB ← lvlEq? vT z
          pure (okA && okB)
        | _ => pure false
      else pure false
    | _ => pure false
  else pure false

/-- con-leche: ConLeche/Kernel/Core.lean:298-340 propIrrel — **the hoisted
proof-irrelevance test** (con-leche's task #168, Option U): the `Prop`
branch of `proofIrrel` alone, with the head-symbol readers deciding both
fast arms before any inference. -/
def propIrrel (r : CoreFnsA) (fe : IFEnv) (depth : Nat) (a b : EIdx) :
    AM Bool := do
  if (← notProofFast fe coreWalkFuel a) || (← notProofFast fe coreWalkFuel b) then
    pure false
  else if (← isProofFast fe coreWalkFuel a) && (← isProofFast fe coreWalkFuel b) then
    -- the yes arm (con-leche's task #168 stage 3): the squash-regime licence
    pure true
  else do
    let ta ← r.inferIO depth a
    let hh ← r.whnf depth (← r.inferIO depth ta)
    if hh.tag == ETag.sort then
      match ← view hh with
      | .sort uT => do
        let z ← zeroLevel
        let okA ← lvlEq? uT z
        let tb ← r.inferIO depth b
        let hh ← r.whnf depth (← r.inferIO depth tb)
        if hh.tag == ETag.sort then
          match ← view hh with
          | .sort vT => do
            -- the Rust's `prop_sorts_zero_right` reads `zeroLevel` again here
            let z ← zeroLevel
            let okB ← lvlEq? vT z
            pure (okA && okB)
          | _ => pure false
        else pure false
      | _ => pure false
    else pure false

/-- con-leche: ConLeche/Kernel/CoreDefs.lean:1229-1233 etaProjs — the `.proj`
spine, as a counted recursion (con-leche's `(List.range nF).map`). -/
def projNodesGo (T : NIdx) (b : EIdx) : Nat → Nat → AM (List EIdx)
  | 0, _ => pure []
  | n + 1, j => do
    let p ← internE (.proj T j b)
    let rest ← projNodesGo T b n (j + 1)
    pure (p :: rest)

/-- con-leche: ConLeche/Kernel/CoreDefs.lean:1229-1233 etaProjs
con-leche: ConLeche/Cached/CoreC.lean:137-144 projNodesI — the fabricated
projections of a structure-eta spine: the `.proj T j b` nodes, one per field
of the family's projection table. -/
def etaProjs (T : NIdx) (b : EIdx) (nF : Nat) : AM (List EIdx) :=
  projNodesGo T b nF 0

/-- con-leche: ConLeche/Kernel/Basis/Names.lean:133-140 reservedBasisNames —
the names reserved for the pinned basis blocks, interned.  `contains` is
then handle equality, as everywhere else in this module. -/
def reservedBasisNames : AM (List NIdx) :=
  pinReserved

/-- con-leche: ConLeche/Kernel/CoreDefs.lean:785-790 litGuardNames — the names
whose declarations `litShapeOk` pins: the `Nat` guard's three, `String`,
`String.ofByteArray`, the `List` trio and the byte array literal's six, off the
pin table (every one is pinned; the Rust splits the last six off,
`lit_guard_names_bytes`, for its nesting only).  Placed after
`reservedBasisNames` (its one reader's other list) rather than beside
`natOpName` as in the Rust: a module-order difference only. -/
def litGuardNames : AM (List NIdx) := do
  let a ← pinNat
  let b ← pinNatZero
  let c ← pinNatSucc
  let d ← pinString
  let f ← pinStringOfByteArray
  let g ← pinList
  let h ← pinListNil
  let i ← pinListCons
  let j ← pinByteArray
  let k ← pinByteArrayMk
  let l ← pinArray
  let m ← pinArrayMk
  let o ← pinUInt8
  let q ← pinUInt8OfNat
  pure [a, b, c, d, f, g, h, i, j, k, l, m, o, q]

/-- con-leche: ConLeche/Kernel/CoreDefs.lean:792-807 reservedRecName — the last
three disjuncts: `n == boolName || n == boolTrueName || n == boolFalseName`. -/
def reservedRecBool (n : NIdx) : AM Bool := do
  let b ← pinBool
  if n == b then pure true
  else do
    let t ← pinBoolTrue
    if n == t then pure true
    else do
      let f ← pinBoolFalse
      pure (n == f)

/-- con-leche: ConLeche/Kernel/CoreDefs.lean:792-807 reservedRecName — **a
name no block RECURSOR may take**: one a literal guard looks up, one of the
certified `Nat` or byte array operations, one of the old string-literal rule's
two names, or `Bool` and its two constructors, whose stored entries the
certified operations' guards read.  The basis names are `basisNamesOk`'s (a
pinned block's own recursor carries one).  The cited `||` chain, each list read
off the pin table (handle equality); the Rust splits the tail off
(`reserved_rec_rest`) for its nesting only. -/
def reservedRecName (n : NIdx) : AM Bool := do
  let ls ← litGuardNames
  if ls.contains n then pure true
  else do
    let os ← natOpNames
    if os.contains n then pure true
    else do
      let ds ← natDivModNames
      if ds.contains n then pure true
      else do
        let bs ← byteOpNames
        if bs.contains n then pure true
        else do
          let gs ← ofListGateNames
          if gs.contains n then pure true
          else reservedRecBool n

/-- con-leche: ConLeche/Kernel/Core.lean:342-381 structEtaCertWith
con-leche: ConLeche/Cached/CoreC.lean:842-878 structEtaCertWithI — the
structure-eta certificate against a *given* weak-head-normal type of the stuck
side: the type's head is a stored η family whose projection table's
constructor is the candidate's, at the table's parameter count and the
former's level parameters; the level comparison, then the parameters and the
fields against the fabricated projections (no type-application certificate,
con-leche's task #342 L11b).  The constructor and the counts are the table's,
at every field count. -/
def structEtaCertWith (r : CoreFnsA) (fe : IFEnv)
    (depth : Nat) (a b wtb : EIdx) : AM Bool := do
  let hh ← getAppFn coreWalkFuel a
  if hh.tag == ETag.const then
    match ← view hh with
    | .const c us =>
      match fe.find? c with
      | some (.ctorInfo cvc cnP cnF _) => do
        let aargs ← getAppArgs coreWalkFuel a
        if aargs.length = cnP + cnF then do
          let hh ← getAppFn coreWalkFuel wtb
          if hh.tag == ETag.const then
            match ← view hh with
            | .const T us' =>
              match fe.find? T with
              | some (.indInfo cvT caps) =>
                match fe.findTable? T with
                | none => pure false
                | some tbl => do
                  let targs ← getAppArgs coreWalkFuel wtb
                  match ← viewLsLen us' with
                  | none => failDanglingLs
                  | some uslen =>
                  if caps.eta = true ∧ tbl.ctor = c ∧
                      targs.length = tbl.numParams ∧
                      uslen = cvT.levelParams.length ∧
                      cvc.levelParams = cvT.levelParams then do
                    if ← lvlsEq? us us' then do
                      if ← defEqList r fe depth (aargs.take tbl.numParams) targs then do
                        let projs ← etaProjs T b tbl.numFields
                        defEqList r fe depth (aargs.drop tbl.numParams) projs
                      else pure false
                    else pure false
                  else pure false
              | _ => pure false
            | _ => pure false
          else pure false
        else pure false
      | _ => pure false
    | _ => pure false
  else pure false

/-- con-leche: ConLeche/Kernel/CoreDefs.lean:1235-1246 etaCtorShape — the
constructor shape official's `try_eta_struct_core` tests before inferring
anything: the candidate's head is a stored constructor applied to exactly
its parameters and fields. -/
def etaCtorShape (fe : IFEnv) (a : EIdx) : AM Bool := do
  let hh ← getAppFn coreWalkFuel a
  if hh.tag == ETag.const then
    match ← view hh with
    | .const c _ =>
      match fe.find? c with
      | some (.ctorInfo _ cnP cnF _) => do
        let args ← getAppArgs coreWalkFuel a
        pure (args.length == cnP + cnF)
      | _ => pure false
    | _ => pure false
  else pure false

/-- con-leche: ConLeche/Kernel/CoreDefs.lean:1248-1271 etaCtorPartial
con-leche: ConLeche/Cached/StateC.lean:89-107 etaCtorPartialC — the family
half of `etaCtorPartial`: the constructor's family (its record's `induct`,
`T`) is a stored η family whose projection table's constructor is `c`.  One
lookup, no walk. -/
def etaCtorPartialFam (fe : IFEnv) (c T : NIdx) : Bool :=
  match fe.find? T with
  | some (.indInfo _ caps) =>
    match fe.findTable? T with
    | some tbl => if caps.eta then tbl.ctor == c else false
    | none => false
  | _ => false

/-- con-leche: ConLeche/Kernel/CoreDefs.lean:1248-1271 etaCtorPartial
con-leche: ConLeche/Cached/StateC.lean:89-107 etaCtorPartialC — **a
partially applied η constructor** (official's `try_eta_struct_core` since
lean4#15373): the candidate's head is a stored constructor applied to fewer
than its parameters and fields, of a stored η family whose projection table's
constructor it is.  `some k`, `k > 0` the arguments it lacks.  Read off the
stored records alone, before any inference. -/
def etaCtorPartial (fe : IFEnv) (a : EIdx) : AM (Option Nat) := do
  let hh ← getAppFn coreWalkFuel a
  if hh.tag == ETag.const then
    match ← view hh with
    | .const c _ =>
      match fe.find? c with
      | some (.ctorInfo _ cnP cnF T) => do
        let args ← getAppArgs coreWalkFuel a
        if args.length < cnP + cnF then do
          if etaCtorPartialFam fe c T then pure (some (cnP + cnF - args.length))
          else pure none
        else pure none
      | _ => pure none
    | _ => pure none
  else pure none

/-- con-leche: ConLeche/Kernel/CoreDefs.lean:1273-1287 recMajorEta — **does a
recursor's major premise range over an η family?**  The single rule's
constructor's family carries the η flag (`IIndCaps.eta`).  Two lookups, no
walk. -/
def recMajorEta (fe : IFEnv) (rules : List IRecRule) : Bool :=
  match rules with
  | [rl] =>
    match fe.find? rl.ctor with
    | some (.ctorInfo _ _ _ T) =>
      match fe.find? T with
      | some (.indInfo _ caps) => caps.eta
      | _ => false
    | _ => false
  | _ => false

/-- con-leche: ConLeche/Kernel/CoreDefs.lean:1289-1305 recEtaPartial
con-leche: ConLeche/Cached/StateC.lean:109-119 recEtaPartialC — **a partially
applied recursor that η-expands** (official's
`eta_expand_iota_reduce_recursor` gate since lean4#15374): the candidate's
head is a stored recursor applied to at most `mI` arguments, whose recursor is
K or whose major ranges over an η family (`recMajorEta`).  `some k`, `k > 0`
the arguments it lacks up to the major.  Read off the stored records alone,
before any inference; the spine is counted (`numArgs`), not listed. -/
def recEtaPartial (fe : IFEnv) (e : EIdx) : AM (Option Nat) := do
  let hh ← getAppFn coreWalkFuel e
  if hh.tag == ETag.const then
    match ← view hh with
    | .const c _ =>
      match fe.find? c with
      | some (.recInfo _ mI _ isK rules) => do
        let n ← numArgs coreWalkFuel e
        if n ≤ mI then
          if isK then pure (some (mI + 1 - n))
          else if recMajorEta fe rules then pure (some (mI + 1 - n))
          else pure none
        else pure none
      | _ => pure none
    | _ => pure none
  else pure none

/-- con-leche: ConLeche/Kernel/CoreDefs.lean:1307-1325 ctorTarget
con-leche: ConLeche/Cached/CoreC.lean:181-194 ctorTargetC — **the constructor
shortcut's target** (`defeqBody`): `some c` when `e` is a closed application
of the stored constructor `c` to exactly its parameters and fields, whose
family is never a proposition (`IIndCaps.neverZero`), has no η law
(`IIndCaps.eta`) and is not `Nat`.  The spine is counted (`numArgs`), not
listed. -/
def ctorTarget (fe : IFEnv) (e : EIdx) : AM (Option NIdx) := do
  if ← hasFvarFast coreWalkFuel e then pure none else do
  let h ← getAppFn coreWalkFuel e
  if h.tag == ETag.const then
    match ← view h with
    | .const c _ =>
      match fe.find? c with
      | some (.ctorInfo _ cnP cnF T) => do
        let nn ← pinNat
        if T == nn then pure none else do
        let n ← numArgs coreWalkFuel e
        if n == cnP + cnF then
          match fe.find? T with
          | some (.indInfo _ caps) =>
            if caps.neverZero && !caps.eta then pure (some c) else pure none
          | _ => pure none
        else pure none
      | _ => pure none
    | _ => pure none
  else pure none

/-- con-leche: ConLeche/Kernel/CoreDefs.lean:1327-1332 ctorTargetFor
con-leche: ConLeche/Cached/CoreC.lean:196-198 ctorTargetForC — **the
constructor shortcut's gate**: the target `e` (`ctorTarget`) when the other
side `o`, the one to be head-normalised, is fvar-free or the eager flag is set
(official's `!has_fvar(t) || m_eager_reduce`). -/
def ctorTargetFor (fe : IFEnv) (eager : Bool) (o e : EIdx) : AM (Option NIdx) := do
  if eager then ctorTarget fe e
  else if ← hasFvarFast coreWalkFuel o then pure none
  else ctorTarget fe e

/-- con-leche: ConLeche/Kernel/CoreDefs.lean:1334-1344 ctorHeadAgainst
con-leche: ConLeche/Cached/CoreC.lean:200-208 ctorHeadAgainstC — **a head
normal form against the constructor `c`**: `some true` when its head is `c`,
`some false` when it is another stored constructor, `none` otherwise. -/
def ctorHeadAgainst (fe : IFEnv) (c : NIdx) (w : EIdx) : AM (Option Bool) := do
  let h ← getAppFn coreWalkFuel w
  if h.tag == ETag.const then
    match ← view h with
    | .const d _ =>
      if d == c then pure (some true) else
      match fe.find? d with
      | some (.ctorInfo ..) => pure (some false)
      | _ => pure none
    | _ => pure none
  else pure none

/-- con-leche: ConLeche/Kernel/Core.lean:383-404 structEtaFull
con-leche: ConLeche/Cached/CoreC.lean:880-889 structEtaFullI — the body of
**structure η at a fully applied constructor**, past the constructor-shape
gate: `b`'s io-inferred type, head-normalised, and the certificate against
it. -/
def structEtaFullAt (r : CoreFnsA) (fe : IFEnv)
    (depth : Nat) (a b : EIdx) : AM Bool := do
  let tb ← r.inferIO depth b
  let wtb ← r.whnf depth tb
  structEtaCertWith r fe depth a b wtb

/-- con-leche: ConLeche/Kernel/Core.lean:383-404 structEtaFull
con-leche: ConLeche/Cached/CoreC.lean:880-889 structEtaFullI — **structure η
at a fully applied constructor**.  The constructor-shape test comes FIRST (the
divergence audit's D13). -/
def structEtaFull (r : CoreFnsA) (fe : IFEnv)
    (depth : Nat) (a b : EIdx) : AM Bool := do
  if ← etaCtorShape fe a then structEtaFullAt r fe depth a b
  else pure false

/-- con-leche: ConLeche/Kernel/Core.lean:406-418 structEtaExpand
con-leche: ConLeche/Cached/CoreC.lean:891-899 structEtaExpandI — **the
η-expansion of a partially applied constructor**: both sides applied to fresh
variables along the constructor side's type `ta`, one binder per missing
argument, read syntactically; at the full application, `structEtaFull`. -/
def structEtaExpand (r : CoreFnsA) (fe : IFEnv) :
    Nat → Nat → EIdx → EIdx → EIdx → AM Bool
  | 0, depth, a, b, _ => structEtaFull r fe depth a b
  | k + 1, depth, a, b, ta => do
    if ta.tag == ETag.forallE then
      match ← viewBind ta with
      | none => failDanglingE
      | some (dom, body) => do
        let fv ← internE (.fvar depth dom)
        let a2 ← internE (.app a fv)
        let b2 ← internE (.app b fv)
        let body2 ← instantiate1Fast coreWalkFuel body fv 0
        structEtaExpand r fe k (depth + 1) a2 b2 body2
    else pure false

/-- con-leche: ConLeche/Kernel/Core.lean:420-438 structEtaCert
con-leche: ConLeche/Cached/CoreC.lean:901-913 structEtaCertI — the
partial-constructor arm of `structEtaCert`, at `k` missing arguments: the
other side neutral, the two io-inferred types compared (official's
`is_def_eq(t_type, s_type)`), then both sides η-expanded. -/
def structEtaCertPartial (r : CoreFnsA) (fe : IFEnv)
    (depth k : Nat) (a b : EIdx) : AM Bool := do
  if !(← ioNeutral b) then pure false
  else do
    let ta ← r.inferIO depth a
    let tb ← r.inferIO depth b
    if ← r.defeq depth tb ta then structEtaExpand r fe k depth a b ta
    else pure false

/-- con-leche: ConLeche/Kernel/Core.lean:420-438 structEtaCert
con-leche: ConLeche/Cached/CoreC.lean:901-913 structEtaCertI — structural eta
certification (official's `try_eta_struct_core`): `a` is a constructor
application of a stored η family, fully applied (`structEtaFull`'s body: the
shape gate is read once) or partially (`etaCtorPartial`). -/
def structEtaCert (r : CoreFnsA) (fe : IFEnv)
    (depth : Nat) (a b : EIdx) : AM Bool := do
  if ← etaCtorShape fe a then structEtaFullAt r fe depth a b
  else
    match ← etaCtorPartial fe a with
    | some k => structEtaCertPartial r fe depth k a b
    | none => pure false

/-- con-leche: ConLeche/Kernel/Core.lean:440-445 isPropType
con-leche: ConLeche/Cached/CoreC.lean:915-923 isPropTypeI — **is a
proposition** (official's `is_prop`): `T`'s io-inferred type head-normalises
to a sort equivalent to `Prop`. -/
def isPropType (r : CoreFnsA) (depth : Nat) (T : EIdx) : AM Bool := do
  let tt ← r.inferIO depth T
  let w ← r.whnf depth tt
  if w.tag == ETag.sort then
    match ← viewSort w with
    | none => failDanglingE
    | some u => do
      let z ← zeroLevel
      lvlEq? u z
  else pure false

/-- con-leche: ConLeche/Kernel/Core.lean:447-460 majorIsProof
con-leche: ConLeche/Cached/CoreC.lean:925-934 majorIsProofI — **is a recursor's
major premise a proof?** (official's `is_prop(infer_type(major))`,
lean4#15371): the rules first (`rulesNeverZero`), then the head-symbol
readers, then `isPropType` of the major's io-inferred type. -/
def majorIsProof (r : CoreFnsA) (fe : IFEnv) (depth : Nat) (rules : List IRecRule)
    (m : EIdx) : AM Bool := do
  if rulesNeverZero fe rules then pure false
  else if ← notProofFast fe coreWalkFuel m then pure false
  else if ← isProofFast fe coreWalkFuel m then pure true
  else isPropType r depth (← r.inferIO depth m)

/-- con-leche: ConLeche/Kernel/Core.lean:462-477 unitLikeFields
con-leche: ConLeche/Cached/CoreC.lean:936-949 unitLikeFieldsI — **the field
loop of official's `is_unit_like`**: each of the `n` field binders of an η
family's instance telescope has a proposition or a unit-like type (`ul`,
official's recursive `is_unit_like`), the field opened at a fresh variable
before the next.  The binders are syntactic. -/
def unitLikeFields (r : CoreFnsA) (ul : Nat → EIdx → AM Bool) :
    Nat → Nat → EIdx → AM Bool
  | 0, _, _ => pure true
  | n + 1, depth, tele => do
    if tele.tag == ETag.forallE then
      match ← viewBind tele with
      | none => failDanglingE
      | some (dom, body) => do
        if ← isPropType r depth dom then do
          let fv ← internE (.fvar depth dom)
          let body2 ← instantiate1Fast coreWalkFuel body fv 0
          unitLikeFields r ul n (depth + 1) body2
        else if ← ul depth dom then do
          let fv ← internE (.fvar depth dom)
          let body2 ← instantiate1Fast coreWalkFuel body fv 0
          unitLikeFields r ul n (depth + 1) body2
        else pure false
    else pure false

/-- con-leche: ConLeche/Kernel/Core.lean:479-482 unitLikeFuel — recursion
budget of the unit-like test (`unitLikeLoop`).  Exhaustion is "not
unit-like", which is always sound. -/
@[noinline] def unitLikeFuel : Nat := 4611686018427387904  -- 2^62

/-- con-leche: ConLeche/Kernel/CoreDefs.lean:1354-1381 unitLikeShape
con-leche: ConLeche/Kernel/CoreDefs.lean:1346-1352 unitFieldTele
con-leche: ConLeche/Cached/CoreC.lean:146-167 unitLikeShapeF — the field
telescope of an instance at its family's table: the table's constructor,
stored, its type at the instance's levels `us`, the table's `nP` parameter
binders dropped and instantiated with the instance's arguments in one pass. -/
def unitLikeShapeAt (fe : IFEnv) (us : LsIdx) (targs : List EIdx) (tctor : NIdx)
    (nP nF : Nat) : AM (Option (EIdx × Nat)) := do
  match fe.find? tctor with
  | some (.ctorInfo cvc _ _ _) => do
    let cty ← instLPFast coreWalkFuel cvc.levelParams us cvc.type
    match ← peelPis nP cty with
    | none => pure none
    | some body => do
      let tele ← instantiateListFast coreWalkFuel body targs.toArray 0
      pure (some (tele, nF))
  | _ => pure none

/-- con-leche: ConLeche/Kernel/CoreDefs.lean:1354-1381 unitLikeShape
con-leche: ConLeche/Cached/CoreC.lean:146-167 unitLikeShapeF — **the shape of
an instance in official's `is_unit_like`**, read off the stored records: `w`
is an instance of a stored η family at its parameters (the table's count),
whose constructor's field telescope at the instance's parameters is `tele`
with `n` fields to check (`some (tele, n)`), or not (`none`). -/
def unitLikeShape (fe : IFEnv) (w : EIdx) : AM (Option (EIdx × Nat)) := do
  let hh ← getAppFn coreWalkFuel w
  if hh.tag == ETag.const then
    match ← view hh with
    | .const S us =>
      match fe.find? S with
      | some (.indInfo cvS caps) => do
        match ← viewLsLen us with
        | none => failDanglingLs
        | some usl =>
        if caps.eta = true ∧ usl = cvS.levelParams.length then
          match fe.findTable? S with
          | none => pure none
          | some tbl => do
            let targs ← getAppArgs coreWalkFuel w
            if targs.length = tbl.numParams then
              unitLikeShapeAt fe us targs tbl.ctor tbl.numParams tbl.numFields
            else pure none
        else pure none
      | _ => pure none
    | _ => pure none
  else pure none

/-- con-leche: ConLeche/Kernel/Core.lean:484-494 unitLikeStruct
con-leche: ConLeche/Cached/CoreC.lean:951-956 unitLikeStructI — **the
structure arm of official's `is_unit_like`**: `w`, a head normal form that is
no ∀, is an instance of a stored η family every field of whose constructor,
at the instance's parameters, has a proposition or a unit-like type (`ul`). -/
def unitLikeStruct (r : CoreFnsA) (ul : Nat → EIdx → AM Bool) (fe : IFEnv)
    (depth : Nat) (w : EIdx) : AM Bool := do
  match ← unitLikeShape fe w with
  | some (tele, n) => unitLikeFields r ul n depth tele
  | none => pure false

/-- con-leche: ConLeche/Kernel/Core.lean:496-508 unitLikeLoop
con-leche: ConLeche/Cached/CoreC.lean:958-967 unitLikeLoopI — **is a type
unit-like** (official's `is_unit_like`, lean4#15372): its head normal form is
a ∀ whose codomain, opened at a fresh variable, is unit-like, or an instance
of a stored η family every field of whose constructor is a proposition or
unit-like (`unitLikeStruct`). -/
def unitLikeLoop (r : CoreFnsA) (fe : IFEnv) : Nat → Nat → EIdx → AM Bool
  | 0, _, _ => pure false
  | fuel + 1, depth, T => do
    let w ← r.whnf depth T
    if w.tag == ETag.forallE then
      match ← viewBind w with
      | none => failDanglingE
      | some (dom, body) => do
        let fv ← internE (.fvar depth dom)
        let body2 ← instantiate1Fast coreWalkFuel body fv 0
        unitLikeLoop r fe fuel (depth + 1) body2
    else unitLikeStruct r (unitLikeLoop r fe fuel) fe depth w

/-- con-leche: ConLeche/Kernel/Core.lean:510-527 structUnitCert
con-leche: ConLeche/Cached/CoreC.lean:969-980 structUnitCertI —
**unit-likeness** (official's `is_def_eq_unit_like`): `a`'s io-inferred type,
head-normalised, is unit-like (`unitLikeLoop`), and `b`'s type is
definitionally equal to it (no type-application certificate).  A side whose
type is a ∀ must be neutral (`ioNeutral`, con-leche's task #342 L18). -/
def structUnitCert (r : CoreFnsA) (fe : IFEnv)
    (depth : Nat) (a b : EIdx) : AM Bool := do
  let ta ← r.inferIO depth a
  let wta ← r.whnf depth ta
  let ga ← if isForallE wta then ioNeutral a else pure true
  if !ga then pure false
  else if ← unitLikeLoop r fe unitLikeFuel depth wta then do
    let tb ← r.inferIO depth b
    let wtb ← r.whnf depth tb
    let gb ← if isForallE wtb then ioNeutral b else pure true
    if !gb then pure false
    else r.defeq depth wta wtb
  else pure false

/-- con-leche: ConLeche/Kernel/Core.lean:529-555 etaCert — eta
certification for a one-sided λ against a stuck term `b`: `b`'s head must be
neutral (`ioNeutral`), its type a ∀ whose domain is the λ's; the bodies are
compared at a fresh variable, and at the verified mode the λ body's FULL-grade
type is compared with the ∀'s codomain there (con-leche's task #342, T2). -/
def etaCert (mode : CheckMode) (r : CoreFnsA) (_fe : IFEnv) (depth : Nat)
    (ty₁ body₁ : EIdx) (b : EIdx) : AM Bool := do
  if !(← ioNeutral b) then pure false
  else do
  let tb ← r.inferIO depth b
  let hh ← r.whnf depth tb
  if hh.tag == ETag.forallE then
    match ← view hh with
    | .forallE ty₂ cod₂ => do
      if ← r.defeq depth ty₂ ty₁ then do
        let fv ← internE (.fvar depth ty₁)
        let lhs ← instantiate1Fast coreWalkFuel body₁ fv 0
        let rhs ← internE (.app b fv)
        if !(← r.defeq (depth + 1) lhs rhs) then pure false else do
          if mode.verifiedChecks then do
            let t₁ ← r.infer (depth + 1) lhs
            let t₂ ← instantiate1Fast coreWalkFuel cod₂ fv 0
            r.defeq (depth + 1) t₁ t₂
          else pure true
      else pure false
    | _ => pure false
  else pure false

/-- con-leche: ConLeche/Kernel/Core.lean:557-568 formerSortLoop
con-leche: ConLeche/Cached/CoreC.lean:1007-1020 formerSortLoopI
**Official's walk to a family's sort** (the loop of `check_inductive_types` at
the use): `n` binders down, each reached by head normalization (`r.whnf`),
then a sort; `none` where the type does not get there.  Structural on `n`;
the body is instantiated through the memoized `instantiate1`, as the cached
twin's `inst1M`. -/
def formerSortLoop (r : CoreFnsA) : Nat → Nat → EIdx → AM (Option LIdx)
  | d, 0, e => do
    let w ← r.whnf d e
    if w.tag == ETag.sort then
      match ← viewSort w with
      | none => failDanglingE
      | some s => pure (some s)
    else pure none
  | d, n + 1, e => do
    let w ← r.whnf d e
    if w.tag == ETag.forallE then
      match ← viewBind w with
      | none => failDanglingE
      | some (dom, b) => do
        let fv ← internE (.fvar d dom)
        let b2 ← instantiate1Fast coreWalkFuel b fv 0
        formerSortLoop r (d + 1) n b2
    else pure none

/-- con-leche: ConLeche/Kernel/Core.lean:570-583 formerNeverZeroAt
con-leche: ConLeche/Cached/CoreC.lean:1022-1032 formerNeverZeroI
**Is a family's sort never zero at the levels `us`** (official
`is_never_zero`), computed where it is asked.  A stored type that ends in a
sort is read off directly (`formerNeverZero`); any other is walked by
`formerSortLoop` at the use's levels, and where the walk reaches no sort the
answer is the conservative `false`. -/
def formerNeverZeroAt (r : CoreFnsA) (cvT : IConstantVal) (caps : IIndCaps)
    (us : LsIdx) : AM Bool := do
  match ← formerResSort cvT.type with
  | some _ => formerNeverZero cvT us
  | none => do
    let ty ← instLPFast coreWalkFuel cvT.levelParams us cvT.type
    match ← formerSortLoop r 0 (caps.nparams + caps.nIdx) ty with
    | some s => do
      let l ← readLevelM s
      pure (Level.zeronessOf l).isNever
    | none => pure false

/-- con-leche: ConLeche/Kernel/Core.lean:585-606 iotaCase3At
con-leche: ConLeche/Cached/CoreC.lean:1034-1044 iotaCase3I
**Case 3 of the ι case split** (con-leche task #342 L10, S5c): a rule that is
not K (the record's `isK`) whose constructor's family may be `Prop` at the
comparand levels `us` (its family stored at its `induct`).  The family is not
read at a K recursor. -/
def iotaCase3At (r : CoreFnsA) (fe : IFEnv) (isK : Bool) (induct : NIdx)
    (us : LsIdx) : AM Bool := do
  if isK then pure false
  else
    match ctorFamily fe induct with
    | some (cvT, caps) => do
      match ← viewLsLen us with
      | none => failDanglingLs
      | some usl =>
        if cvT.levelParams.length == usl then do
          let nz ← formerNeverZeroAt r cvT caps us
          pure !nz
        else pure true
    | none => pure true

/-- con-leche: ConLeche/Kernel/CoreDefs.lean:1383-1387 etaFabArgsE — the
eta-rescue fabrication's argument spine: the major's type's arguments, then
the major's projections (`etaProjs`). -/
def etaFabArgsE (T : NIdx) (targs : List EIdx) (major : EIdx) (nF : Nat) :
    AM (List EIdx) := do
  let ps ← etaProjs T major nF
  pure (targs ++ ps)

/-! ## The stuck-major rescue and the ι step

con-leche's `Core.lean`:1311-1832. -/

/-- con-leche: ConLeche/Kernel/Core.lean:617-720 majorToCtor
con-leche: ConLeche/Cached/CoreC.lean:1046-1117 majorToCtorI — the scope guard
the two rescue branches share (cf. `annotateProjElim`): the fabricated major
is well-scoped, closed under loose bvars, and mentions no free variable the
stuck major does not.

**The three tests are the EXECUTED tier's** (task #97g).  `Kernel/Core.lean`
spells the last one `fab.fvarLeaves.all (fun l => major.fvarLeaves.contains
l)`, and task #97d twinned that literally: two unmemoized DAG walks and a
quadratic list containment, which on `core.ndjson` was 43.9 % of the whole
run's cycles.  `Cached/CoreC.lean` runs `wscopedBC`, `looseBVarsBounded` off
the packed field and `leafGuard` instead — the same predicate, one memoized
walk each — and those are what (B) runs now.  `fvarLeavesSubset` below stays
as the specification of what `leafGuard` decides. -/
def fabScopeOk (depth : Nat) (fab major : EIdx) : AM Bool := do
  if !(← wscopedBFast coreWalkFuel depth fab) then pure false
  else if !(← looseBVarsBoundedFast coreWalkFuel 0 fab) then pure false
  else leafGuard coreWalkFuel fab major

/-- con-leche: ConLeche/Kernel/Core.lean:617-720 majorToCtor
con-leche: ConLeche/Cached/CoreC.lean:1046-1117 majorToCtorI — **the
stuck-major rescue** (`to_cnstr_when_K` and `to_cnstr_when_structure`) at a
recursor's major premise that is not a constructor application: it may still
be *replaced* by one — K-flagged (the record's `isK`) or η-capable
(`etaRescueTable?`, at any instance of the family, a proposition included:
con-leche task #669), the family the one stored at the constructor's `induct`
(no walk).  No certificate
on a fabricated spine (con-leche's task #342 L-DEAD, L11b); the K fabrication
keeps official's type check, and its proof-irrelevance run is a
certificate family (off at `.trusted`).  The answer is the fabricated major,
or the major itself where no rescue fires. -/
def majorToCtorRescue (mode : CheckMode) (r : CoreFnsA) (fe : IFEnv) (depth : Nat)
    (_recName : NIdx) (isK : Bool) (rules : List IRecRule) (major : EIdx) :
    AM EIdx := do
  match rules with
  | [rl] =>
    match fe.find? rl.ctor with
    | some (.ctorInfo cvj cnP _cnF T) => do
          match fe.find? T with
          | some (.indInfo cvT caps) => do
            if isK = true then do
              -- io grade (lean4lean `toCtorWhenK`'s `inferType`)
              let tmaj ← r.whnf depth (← r.inferIO depth major)
              let hh ← getAppFn coreWalkFuel tmaj
              if hh.tag == ETag.const then
                match ← view hh with
                | .const T' ust => do
                  let ustl ← viewLs ust
                  if T' = T ∧ cvj.levelParams.length = ustl.length then do
                    let targs ← getAppArgs coreWalkFuel tmaj
                    if cnP ≤ targs.length then do
                      let hd ← internE (.const rl.ctor ust)
                      let fab ← mkAppN hd (targs.take cnP)
                      if ← fabScopeOk depth fab major then do
                        -- the official `to_cnstr_when_K` type check, both modes
                        if ← r.defeq depth tmaj (← r.inferIO depth fab) then do
                          -- `proofIrrel`, a certificate family (official stops
                          -- at the type check): off at `.trusted`
                          let irK ←
                            if mode.verifiedChecks then proofIrrel r fe depth fab major
                            else pure true
                          if irK then pure fab else pure major
                        else pure major
                      else pure major
                    else pure major
                  else pure major
                | _ => pure major
              else pure major
            else match etaRescueTable? (fe.findTable? T) rl.ctor cvj cvT caps with
            | some tbl => do
              let tmaj ← r.whnf depth (← r.inferIO depth major)
              let hh ← getAppFn coreWalkFuel tmaj
              if hh.tag == ETag.const then
                match ← view hh with
                | .const T' ust => do
                  let ustl ← viewLs ust
                  let targs ← getAppArgs coreWalkFuel tmaj
                  if T' = T ∧ targs.length = tbl.numParams ∧
                      ustl.length = cvT.levelParams.length then do
                    -- the family at any instance, a proposition included
                    -- (official's `to_cnstr_when_structure`); the constructor
                    -- and the counts are the table's
                    let fabArgs ← etaFabArgsE T targs major tbl.numFields
                    let hd ← internE (.const tbl.ctor ust)
                    let fab ← mkAppN hd fabArgs
                    -- no certificate on the fabricated spine (task #342 L11b)
                    if ← fabScopeOk depth fab major then pure fab
                    else pure major
                  else pure major
                | _ => pure major
              else pure major
            | none => pure major
          | _ => pure major
    | _ => pure major
  | _ => pure major

/-- con-leche: ConLeche/Kernel/Core.lean:617-720 majorToCtor
con-leche: ConLeche/Cached/CoreC.lean:1046-1117 majorToCtorI — the rescue,
answering with the result classified (`MajorView`): the major's own
classification where it is a constructor application; otherwise
`majorToCtorRescue`, whose answer is the stuck major itself where no rescue
fires (`.stuck`, no lookup: a rescue's fabrication is a constructor
application, so it is never the major) and the fabricated spine's
classification where one does. -/
def majorToCtor (mode : CheckMode) (r : CoreFnsA) (fe : IFEnv) (depth : Nat)
    (recName : NIdx) (isK : Bool) (rules : List IRecRule) (major : EIdx) :
    AM MajorView := do
  let v ← ctorView fe major
  if v.isCtor then pure v else do
  let x ← majorToCtorRescue mode r fe depth recName isK rules major
  if x == major then pure (.stuck x) else ctorView fe x

/-- con-leche: ConLeche/Kernel/Core.lean:741-825 prepareMajor
con-leche: ConLeche/Cached/CoreC.lean:1119-1140 prepareMajorI — the non-K path
past a rescue that produced no constructor (or produced `Nat.succ x`):
head-normalize the major, convert a `Nat` literal one layer (`litToCtorIfNat`),
try the rescue once more on the reduct. -/
def prepareMajorWhnf (mode : CheckMode) (r : CoreFnsA) (fe : IFEnv) (depth : Nat)
    (recName : NIdx) (isK : Bool) (rules : List IRecRule) (majorE : EIdx) :
    AM MajorView := do
  let major₀ ← r.whnf depth majorE
  let major₁ ← litToCtorIfNat fe major₀
  majorToCtor mode r fe depth recName isK rules major₁

/-- con-leche: ConLeche/Kernel/Core.lean:741-825 prepareMajor
con-leche: ConLeche/Cached/CoreC.lean:1119-1140 prepareMajorI — the non-K path
past a rescue that produced no constructor (or `Nat.succ x`): a major that is
a proof (`majorIsProof`, con-leche task #658) is left as found and the redex
is stuck; any other is head-normalized (`prepareMajorWhnf`). -/
def prepareMajorProof (mode : CheckMode) (r : CoreFnsA) (fe : IFEnv) (depth : Nat)
    (recName : NIdx) (isK : Bool) (rules : List IRecRule) (vE : MajorView) :
    AM MajorView := do
  if ← majorIsProof r fe depth rules vE.expr then pure vE
  else prepareMajorWhnf mode r fe depth recName isK rules vE.expr

/-- con-leche: ConLeche/Kernel/Core.lean:741-825 prepareMajor
con-leche: ConLeche/Cached/CoreC.lean:1119-1140 prepareMajorI — the major
premise's preparation before a rule fires, answering with the result
classified (`MajorView`): at a K-flagged recursor (the record's `isK`) the K
rescue runs on the **raw** major and its answer is final (con-leche task #334;
the spec's literal conversion of a constructor application is the identity);
elsewhere the structure rescues run on the major AS FOUND first (lean4#15351,
con-leche's task #342 R2; a `String` or byte array literal too: lean4#16917
sends it to `to_cnstr_when_structure` like any value of an η structure), and
only if they produce no constructor — or a `Nat.succ x` (`isNatSuccApp`),
whose whnf folds it to a literal — is the major head-normalized, a `Nat`
literal converted one layer and the rescue tried on the reduct, unless it is a
proof (`prepareMajorProof`, con-leche task #658). -/
def prepareMajor (mode : CheckMode) (r : CoreFnsA) (fe : IFEnv) (depth : Nat)
    (recName : NIdx) (isK : Bool) (rules : List IRecRule) (major : EIdx) :
    AM MajorView := do
  if isK then majorToCtor mode r fe depth recName isK rules major
  else do
    let vE ← majorToCtor mode r fe depth recName isK rules major
    if vE.isCtor then
      if ← isNatSuccApp vE.expr then prepareMajorProof mode r fe depth recName isK rules vE
      else pure vE
    else prepareMajorProof mode r fe depth recName isK rules vE

/-- con-leche: ConLeche/Kernel/CoreDefs.lean:1529-1551 recFireComparands — the
nested rule's stored level comparands, substituted and re-interned
(`lvls.map (Level.subst lps us)` as a named recursion). -/
def substLevelsAt (ks : List ConLeche.Name) (vs : List Level) :
    List LIdx → AM (List LIdx)
  | [] => pure []
  | u :: us => do
    let l ← readLevelM u
    let h ← internLevel (Level.subst ks vs l)
    let rest ← substLevelsAt ks vs us
    pure (h :: rest)

/-- con-leche: ConLeche/Kernel/CoreDefs.lean:1529-1551 recFireComparands — the
canonical rule's level comparands, `cvjLps.map fun p => Level.subst lps us
(.param p)`, as a named recursion. -/
def substParamLevels (ks : List ConLeche.Name) (vs : List Level) :
    List NIdx → AM (List LIdx)
  | [] => pure []
  | p :: ps => do
    let pn ← readNameM p
    let h ← internLevel (Level.subst ks vs (.param pn))
    let rest ← substParamLevels ks vs ps
    pure (h :: rest)

/-- con-leche: ConLeche/Kernel/CoreDefs.lean:1529-1551 recFireComparands — the
nested rule's stored parameter pins, level-instantiated and instantiated at
the recursor's leading-argument spine, as a named recursion. -/
def instSpinePins (lps : List NIdx) (us : LsIdx) (args : List EIdx) (rP : Nat) :
    List EIdx → AM (List EIdx)
  | [] => pure []
  | p :: ps => do
    let q ← instLPFast coreWalkFuel lps us p
    let s ← instSpine coreWalkFuel (args.take rP) (rP - 1) q
    let rest ← instSpinePins lps us args rP ps
    pure (s :: rest)

/-- con-leche: ConLeche/Kernel/CoreDefs.lean:1529-1551 recFireComparands — the
LEVEL comparands of a firing rule (`(recFireComparands …).1`), interned: a
`.nested` or `.levels` rule's stored levels at the recursor's instantiation,
a `.plain` rule's constructor level parameters linked to the recursor's.  The
ι case split is decided at them (`iotaCase3At`), so they are computed before the
parameter comparands, which only case 3 reads (con-leche's task #342 S5c). -/
def recFireLevels (rl : IRecRule) (lps : List NIdx) (us : LsIdx)
    (cvjLps : List NIdx) : AM LsIdx := do
  match rl.fire with
  | .nested lvls _ => do
    let ks ← readNamesM lps
    let vs ← readLevelsM us
    let ls ← substLevelsAt ks vs lvls
    internLsNode ls
  | .plain => do
    let ks ← readNamesM lps
    let vs ← readLevelsM us
    let ls ← substParamLevels ks vs cvjLps
    internLsNode ls
  | .levels lvls => do
    let ks ← readNamesM lps
    let vs ← readLevelsM us
    let ls ← substLevelsAt ks vs lvls
    internLsNode ls

/-- con-leche: ConLeche/Kernel/CoreDefs.lean:1529-1551 recFireComparands — the
constructor-PARAMETER comparands of a firing rule (`(recFireComparands …).2`):
a `.nested` rule's stored pins at the recursor's levels and leading-argument
spine, a `.plain` or `.levels` rule's the recursor's leading `cnP` arguments
(the stored constructor's parameter count). -/
def recFireArgs (rl : IRecRule) (cnP : Nat) (lps : List NIdx) (us : LsIdx)
    (args : List EIdx) (rP : Nat) : AM (List EIdx) := do
  match rl.fire with
  | .nested _ pins => instSpinePins lps us args rP pins
  | .plain => pure (args.take cnP)
  | .levels _ => pure (args.take cnP)

/-- con-leche: ConLeche/Cached/CoreC.lean:215-222 iotaVals — **the values an
ι reduct substitutes for the rule's binders**: the recursor's leading
arguments `args[0:p]`, then the constructor's fields `margs[q:]`, in push
order (`instantiateListFast`'s order: the last field is substituted for
`bvar 0`). -/
def iotaVals (args : Array EIdx) (p : Nat) (margs : Array EIdx) (q : Nat) : Array EIdx :=
  eidxCopyUpto margs margs.size q (eidxCopyUpto args p 0 #[])

/-- con-leche: ConLeche/Cached/CoreC.lean:230-233 iotaValsAt — **the values an
ι reduct substitutes for the FOLDED rule body's binders** (`ruleBodyAt`,
con-leche task #670): the redex's prefix node `pn` for the variable bound
outside the prefix, then `iotaVals`' two ranges. -/
def iotaValsAt (pn : EIdx) (args : Array EIdx) (p : Nat) (margs : Array EIdx) (q : Nat) :
    Array EIdx :=
  eidxCopyUpto margs margs.size q (eidxCopyUpto args p 0 #[pn])

/-- con-leche: ConLeche/Kernel/Core.lean:827-924 iotaRec
con-leche: ConLeche/Cached/CoreC.lean:1142-1233 iotaRecI — **the ι step at the
stored recursor `c`**, its record (`cv mI rP isK rules`) found by the caller,
at the levels `us`, which the caller has checked against the record, on the
redex's arguments `sargs`, exactly `mI + 1` of them (the caller cuts the
spine; con-leche's `iotaRecI` takes the longer spine and reads its prefix):
the redex is `c.{us} sargs`, a prefix of the spine `e` (`ne` arguments), whose
first `rP` arguments are the induction hypotheses' prefix node the reduct
reuses (con-leche task #670).  The recursor's stored type's syntactic arity
(con-leche's task #342 L18) is what the uncertified spine is read against;
then the major is prepared and classified once (`prepareMajor`) and the rule
fires off the classification (`MajorView`), whose constructor record is the
one the classification found. -/
def iotaRecAt (mode : CheckMode) (r : CoreFnsA) (fe : IFEnv) (depth : Nat)
    (c : NIdx) (us : LsIdx) (cv : IConstantVal) (mI rP : Nat) (isK : Bool)
    (rules : List IRecRule) (e : EIdx) (ne : Nat) (sargs : Array EIdx) :
    AM (Option EIdx) := do
  match ← peelPis (mI + 1) cv.type with
  | none => pure none
  | some _ => do
  let b0 ← internE (.bvar 0)
  let args := sargs.toList
  match ← prepareMajor mode r fe depth c isK rules (args.getD mI b0) with
  | .ctor major cj usj cvj cnP _ induct =>
    match findRule rules cj with
    | some rl => do
      let margs ← getAppArgs coreWalkFuel major
      -- the parameter count is the stored constructor's, the field count the
      -- rule's
      if margs.length = cnP + rl.nfields then do
        let fam ←
          if !mode.verifiedChecks then pure true
          else if iotaNoCert fe isK induct
              (recFireLevelCount rl cvj.levelParams) then pure true
          else do
            let cmpL ← recFireLevels rl cv.levelParams us cvj.levelParams
            if ← iotaCase3At r fe isK induct cmpL then do
              if ← lvlsEq? usj cmpL then do
                let cmpA ← recFireArgs rl cnP cv.levelParams us args rP
                if ← defEqList r fe depth (margs.take cnP) cmpA then do
                  let tyC ← constTyAt cvj usj
                  if ← iotaCertsFull r fe depth tyC margs then
                    iotaIndexOk r fe depth mI rP cnP tyC
                      margs ((args.take mI).drop rP)
                  else pure false
                else pure false
              else pure false
            else pure true
        if fam then do
          -- lean4 PR #10565's ι step: the rule's body under its
          -- binders (the per-declaration memo), one substitution
          -- of the leading arguments and the fields, no β-redex; the
          -- hypotheses' prefix is the redex's own prefix node (task #670)
          let pn ← dropArgs (ne - rP) e
          if ← looseBVarsBoundedFast coreWalkFuel 0 pn then do
            let body ← ruleBodyAt c rl.ctor cv.levelParams rl.rhs rP rl.nfields us
            let p := if rP < args.length then rP else args.length
            let q := if cnP < margs.length then cnP else margs.length
            let x ← instantiateListFast coreWalkFuel body
              (iotaValsAt pn args.toArray p margs.toArray q) 0
            markHyps c rl.ctor x
            pure (some x)
          else do
            -- a prefix with a loose bound variable (no term the checker
            -- builds has one): the rule's own body, unmemoized
            let b ← lamBody (rP + rl.nfields) rl.rhs
            let body ← instLPFast coreWalkFuel cv.levelParams us b
            let p := if rP < args.length then rP else args.length
            let q := if cnP < margs.length then cnP else margs.length
            let x ← instantiateListFast coreWalkFuel body
              (iotaVals args.toArray p margs.toArray q) 0
            pure (some x)
        else pure none
      else pure none
    | none => pure none
  | .stuck _ => pure none

/-! ## The application spine, the batched β, and the two stuck tags

DESIGN §8.6 item 9 (`whnfAppI` / `betaPeelI`) and item 7 (the stuck tags). -/

/-- con-leche: none — `internE` with task #97-P6-5's upward cutoff at the
`.app` node the reduction rebuilds: applying one more argument to a spine
whose head did not move is the node the spine already has. -/
@[inline] def internAppRebuilt (h : EIdx) (same : Bool) (f a : EIdx) : AM EIdx :=
  if same then pure h else internE (.app f a)

/-- con-leche: ConLeche/Kernel/ExprOps.lean:848-851 getAppFn
con-leche: ConLeche/Kernel/ExprOps.lean:853-856 getAppArgs
The head, the argument vector AND the spine's own `.app` NODES, in ONE walk —
the third result is the arena's own and is what carries `internAppRebuilt`'s
`same` (the node the reduction may hand back unchanged). -/
def getAppSpineGo : Nat → EIdx → AM (EIdx × Array EIdx × Array EIdx)
  | 0, _ => fail (.internal "fuel exhausted: getAppSpine")
  | fuel + 1, h => do
    if h.tag == ETag.app then
      match ← viewApp h with
      | none => failDanglingE
      | some (f, a) => do
        let t ← getAppSpineGo fuel f
        pure (t.1, t.2.1.push a, t.2.2.push h)
    else pure (h, #[], #[])

/-- con-leche: ConLeche/Kernel/ExprOps.lean:848-851 getAppFn — the spine walk's
entry. -/
def getAppSpine (fuel : Nat) (h : EIdx) : AM (EIdx × Array EIdx × Array EIdx) :=
  getAppSpineGo fuel h

/-- con-leche: ConLeche/Kernel/ExprOps.lean:848-851 getAppFn — the head and the
argument vector of a reduct, which is what `whnfApp` re-enters on.  A
non-application is its own head with no arguments. -/
def headAndArgs (v : EIdx) : AM (EIdx × Array EIdx) := do
  if v.tag == ETag.app then do
    let hd ← getAppFn coreWalkFuel v
    let va ← getAppArgs coreWalkFuel v
    pure (hd, va.toArray)
  else pure (v, #[])

/-- con-leche: ConLeche/Kernel/Core.lean:1042-1091 whnfCoreBody
con-leche: ConLeche/Cached/CoreC.lean:455-463 whnfCoreEasy — **the head
kinds `whnfCoreBody` returns unchanged, off the handle's TAG**: `sort`, `fvar`,
`forallE`, `lam`, `const` and `lit` are the body's own first six clauses and
exactly `whnfCoreEasy`'s kinds, and a handle carries the tag of its own view
on a well-formed store, so the loop (`whnfCoreLoop`) skips the memo probe and
the node read at every step, in both modes, as the cited loop does.  The obligation is `whnfCoreBody e =
pure e` for the six tags. -/
@[inline] def whnfCoreStuckTag (e : EIdx) : Bool :=
  let t := e.tag
  if t == ETag.app then false
  else if t == ETag.proj then false
  else if t == ETag.letE then false
  else if t == ETag.bvar then false
  else true

/-- con-leche: ConLeche/Kernel/Core.lean:1129-1135 whnfBody
con-leche: ConLeche/Cached/CoreC.lean:569-577 whnfEasy — **the head kinds
`whnfBody` returns unchanged**, the same test one rung up: `sort`, `fvar`,
`lam`, `forallE` and `lit`.  Deviation: `whnfEasy` leaves `lam` to the memo
(official `whnf` does); a `lam` is its own head normal form, so the memo could
only answer it with itself, and the test returns that answer before the probe.  The obligation adds `reduceNat e = none` (its
`match` is on `.app`) and `unfoldDefinition e = none` (`getAppFn` of a
non-`app` is the node itself and the `match` is on `.const`). -/
@[inline] def whnfStuckTag (e : EIdx) : Bool :=
  let t := e.tag
  if t == ETag.sort then true
  else if t == ETag.fvar then true
  else if t == ETag.lam then true
  else if t == ETag.forallE then true
  else if t == ETag.lit then true
  else false

/-! ### The step a reduction loop iterates (con-leche's task #342 R2) -/

/-- con-leche: ConLeche/Kernel/Core.lean:1093-1102 WhnfStep — the outcome of one
step of a head-normalization loop: the head normal form, or the term the loop
continues with.  A step RETURNS its continuation instead of calling it, so
every reduction step is the loop's own iteration and a chain of any length —
a non-terminating one included — runs in constant native stack. -/
inductive WhnfStep where
  | done (e : EIdx)
  | cont (e : EIdx)
  deriving Inhabited

/-- con-leche: none — con-leche's loop is a `partial_fixpoint` without a budget (its task #684).  The step budget
of the head-normalization loop: `2^62`, con-leche's value (task #330);
exhaustion is an internal error, never a verdict.  `@[noinline]` for
con-leche's reason: a literal at or above `2^32` is parsed from its decimal
string at every use otherwise. -/
@[noinline] def whnfCoreLoopFuel : Nat := 4611686018427387904  -- 2^62

/-! ### The batched β spine

con-leche's own CACHED-tier clauses (`Cached/CoreC.lean:739-766 whnfAppI` and
`:720-737 betaPeelI`), whose identification with the chained spec bodies
con-leche proves in `Verify/BetaSpine.lean` over `Expr.instantiateList_cons`.
The spec-shaped clause they replace re-entered the knot once per argument;
these peel a consecutive run of λ binders into ONE `instantiateList` walk.
Both RETURN a `WhnfStep` (con-leche's task #342 R2): a fired ι or a finished
peel hands the loop its reduct applied to the rest of the spine.

The peeled arguments are the spine range `args[s:i]`, which the substitution
reads from its end — the same list con-leche's specification chain builds,
the other way round. -/

/-- con-leche: ConLeche/Cached/CoreC.lean:1599-1623 betaPeelI — peel a
consecutive run of λ binders, their arguments the spine range `args[s:i]`,
and substitute the whole run in ONE walk straight from the spine
(`instantiateRevRange`: bound variable `j` is `args[i - 1 - j]`); the reduct,
applied to the arguments left over, is the term the loop continues with.  β
is uniform (con-leche's task #342 S0: no certificate, no gate). -/
def betaPeel (opn : Bool) (t : EIdx) (s : Nat) (args : Array EIdx) (i : Nat) :
    AM WhnfStep := do
  if _hi : i < args.size then do
    if t.tag == ETag.lam then
      match ← viewBind t with
      | none => failDanglingE
      | some (_, body) => betaPeel opn body s args (i + 1)
    else do
      let e2 ← instRevRangeAt opn t args s i
      let e3 ← mkAppNFrom e2 args i
      pure (.cont e3)
  else do
    let e2 ← instRevRangeAt opn t args s i
    pure (.cont e2)
termination_by args.size - i

/-- con-leche: ConLeche/Cached/CoreC.lean:1625-1666 whnfAppI — the ι step of
`whnfApp`'s loop at the application `hd vargs` it has accumulated (`n`
arguments), tried only where it can fire: a stored recursor at its own number
of levels, applied to exactly `mI + 1` arguments.  The recursor's record is
looked up here, once, and handed to the step (`iotaRecAt`). -/
def whnfAppIota (mode : CheckMode) (r : CoreFnsA) (fe : IFEnv) (depth : Nat)
    (node hd : EIdx) (vargs : Array EIdx) (n : Nat) : AM (Option EIdx) := do
  if hd.tag == ETag.const then
    match ← viewConst hd with
    | none => failDanglingE
    | some (c, us) =>
      match fe.find? c with
      | some (.recInfo cv mI rP isK rules) => do
        if n ≠ mI + 1 then pure none
        else do
        match ← viewLsLen us with
        | none => failDanglingLs
        | some usl =>
          if usl ≠ cv.levelParams.length then pure none
          else iotaRecAt mode r fe depth c us cv mI rP isK rules node n vargs
      | _ => pure none
  else pure none

/-- con-leche: ConLeche/Kernel/Core.lean:827-924 iotaRec
con-leche: ConLeche/Cached/CoreC.lean:1235-1249 iotaRecAtI — **the ι step at a
spine `e`** (the dispatch of `iotaRec`): the head and the arguments read off the
term (`headAndArgs`), then `whnfAppIota`'s gate and step. -/
def iotaRecSpine (mode : CheckMode) (r : CoreFnsA) (fe : IFEnv) (depth : Nat)
    (e : EIdx) : AM (Option EIdx) := do
  let (hd, args) ← headAndArgs e
  whnfAppIota mode r fe depth e hd args args.size

/-- con-leche: ConLeche/Kernel/Core.lean:926-955 recEtaTele
con-leche: ConLeche/Cached/CoreC.lean:1549-1573 recEtaTeleI — **the
η-expansion of a partially applied recursor, ι-reduced** (official's
`eta_expand_iota_reduce_recursor`, lean4#15374): `f`, of type `T`, applied to
`k` fresh variables along `T`'s binders, each reached by head normalization;
the full application ι-reduced (`iotaRecSpine`); the reduct abstracted over
the variables, `λ x⃗. r`.  At the verified mode, the typing certificate
(con-leche task #632): the reduct's full-grade type against the codomain at
the variables.  The abstraction is the memoized `abstract1`. -/
def recEtaTele (mode : CheckMode) (r : CoreFnsA) (fe : IFEnv) :
    Nat → Nat → EIdx → EIdx → AM (Option EIdx)
  | 0, depth, f, T => do
    match ← iotaRecSpine mode r fe depth f with
    | none => pure none
    | some e =>
      if mode.verifiedChecks then do
        let te ← r.infer depth e
        if ← r.defeq depth te T then pure (some e) else pure none
      else pure (some e)
  | k + 1, depth, f, T => do
    let w ← r.whnf depth T
    if w.tag == ETag.forallE then
      match ← viewBind w with
      | none => failDanglingE
      | some (dom, body) => do
        let fv ← internE (.fvar depth dom)
        let body2 ← instantiate1Fast coreWalkFuel body fv 0
        let f2 ← internE (.app f fv)
        match ← recEtaTele mode r fe k (depth + 1) f2 body2 with
        | none => pure none
        | some e => do
          let ea ← abstract1Fast coreWalkFuel e depth 0
          let lam ← internLamE dom ea
          pure (some lam)
    else pure none

/-- con-leche: ConLeche/Kernel/Core.lean:957-974 recEtaCert
con-leche: ConLeche/Cached/CoreC.lean:1575-1586 recEtaCertI — **recursor η**
(official's `try_eta_expansion_core` arm since lean4#15374): `b` a partially
applied recursor (`recEtaPartial`), expanded and ι-reduced to `λ x⃗. r` along
its io-inferred type (`recEtaTele`), and `a`, neutral, definitionally equal to
that λ. -/
def recEtaCert (mode : CheckMode) (r : CoreFnsA) (fe : IFEnv) (depth : Nat)
    (a b : EIdx) : AM Bool := do
  if !(← ioNeutral a) then pure false
  else do
  match ← recEtaPartial fe b with
  | none => pure false
  | some k => do
    let tb ← r.inferIO depth b
    match ← recEtaTele mode r fe k depth b tb with
    | none => pure false
    | some lam => r.defeq depth a lam

/-- con-leche: ConLeche/Kernel/Core.lean:976-987 stuckIrrel
con-leche: ConLeche/Cached/CoreC.lean:1588-1597 stuckIrrelI — the fallback for
structurally distinct stuck terms: recursor η in either direction, structural
eta in either direction, unit-likeness, else proof irrelevance. -/
def stuckIrrel (mode : CheckMode) (r : CoreFnsA) (fe : IFEnv) (depth : Nat)
    (a b : EIdx) : AM Bool := do
  if ← recEtaCert mode r fe depth a b then pure true
  else if ← recEtaCert mode r fe depth b a then pure true
  else if ← structEtaCert r fe depth a b then pure true
  else if ← structEtaCert r fe depth b a then pure true
  else if ← structUnitCert r fe depth a b then pure true
  else proofIrrel r fe depth a b

/-- con-leche: ConLeche/Cached/CoreC.lean:1625-1666 whnfAppI — walk the spine's
arguments, applying each to the head's reduct: a λ head opens a peel group
(`betaPeel`), a stuck head applies the argument and tries one ι step at the
spine the walk already holds; a fired ι hands the loop its reduct applied to
the rest of the spine (`.cont`), the stuck spine is `.done`. -/
def whnfApp (mode : CheckMode) (r : CoreFnsA) (fe : IFEnv) (depth : Nat)
    (v hd : EIdx) (vargs : Array EIdx) (same : Bool) (args nodes : Array EIdx)
    (i : Nat) : AM WhnfStep := do
  if hi : i < args.size then do
    let a := args[i]
    let node := nodes[i]!
    if v.tag == ETag.lam then
      match ← viewBind v with
      | none => failDanglingE
      | some (_, body) => betaPeel false body i args (i + 1)
    else do
      let ap ← internAppRebuilt node same v a
      let same2 := ap == node
      let va := vargs.push a
      match ← whnfAppIota mode r fe depth ap hd va va.size with
      | none => whnfApp mode r fe depth ap hd va same2 args nodes (i + 1)
      | some e2 => do
        let e3 ← mkAppNFrom e2 args (i + 1)
        pure (.cont e3)
  else pure (.done v)
termination_by args.size - i

/-! ### The stuck spine (con-leche's task #556 P-A) -/

/-- con-leche: ConLeche/Cached/CoreC.lean:235-239 isStuckHeadC — **a spine
head that is its own head normal form and not a λ**, off the handle's tag: a
sort, a free variable, a Π-type, a constant or a literal. -/
@[inline] def isStuckHead (h : EIdx) : Bool :=
  let t := h.tag
  if t == ETag.sort then true
  else if t == ETag.fvar then true
  else if t == ETag.forallE then true
  else if t == ETag.const then true
  else if t == ETag.lit then true
  else false

/-- con-leche: ConLeche/Cached/CoreC.lean:1684-1724 whnfStuckI — **a spine
`e` whose head `h` is its own head normal form and not a λ** (official
`whnf_core`'s `f == f0` arm): the ι step, tried once, at the one prefix where
it can fire (a stored recursor at its own number of levels: the prefix of
`mI + 1` arguments), on the spine's argument vector, and otherwise the input
itself, with nothing rebuilt.  The recursor's record is looked up here, once,
and handed to the ι step.  The vector is built at a recursor head and its
length is con-leche's `iotaNumArgs` count. -/
def whnfStuck (mode : CheckMode) (r : CoreFnsA) (fe : IFEnv) (depth : Nat)
    (h e : EIdx) : AM WhnfStep := do
  if h.tag == ETag.const then
    match ← viewConst h with
    | none => failDanglingE
    | some (c, us) =>
      match fe.find? c with
      | some (.recInfo cv mI rP isK rules) => do
        match ← viewLsLen us with
        | none => failDanglingLs
        | some usl =>
          if usl ≠ cv.levelParams.length then pure (.done e) else do
          let sargs := (← getAppArgs coreWalkFuel e).toArray
          if mI + 1 ≤ sargs.size then do
            let args := takeEidx sargs (mI + 1)
            match ← iotaRecAt mode r fe depth c us cv mI rP isK rules e sargs.size args with
            | none => pure (.done e)
            | some e2 => do
              let e3 ← mkAppNFrom e2 sargs (mI + 1)
              pure (.cont e3)
          else pure (.done e)
      | _ => pure (.done e)
  else pure (.done e)

/-! ## The projection certificate and the reduction bodies

con-leche's `Core.lean`:1834-2074. -/

/-- con-leche: ConLeche/Kernel/CoreDefs.lean:1591-1600 ProjEntry.typeAt — **the
type of a `.proj` node at a tower-backed entry**: the stored body,
level-instantiated at the subject type's levels, with the subject type's
arguments and the subject substituted for its `numParams + 1` loose
variables in ONE traversal. -/
def IProjEntry.typeAt (entry : IProjEntry) (us : LsIdx) (targs : List EIdx)
    (pe : EIdx) : AM EIdx := do
  let b ← instLPFast coreWalkFuel entry.levelParams us entry.body
  -- push order (task #97-P6-15): `pe :: targs.reverse` as a list is
  -- `targs ++ [pe]` as a push-order array, which is what the accumulator
  -- ruling makes every substituting site look like.
  instantiateListFast coreWalkFuel b (targs.toArray.push pe) 0

/-- con-leche: ConLeche/Kernel/CoreDefs.lean:1389-1397 teleArityOk — **the
telescope check of a spine** (con-leche's task #342 L18): the telescope's
syntactic arity, nothing else. -/
def teleArityOk (ty : EIdx) (args : List EIdx) : AM Bool := do
  let p ← peelPis args.length ty
  pure p.isSome

/-- con-leche: ConLeche/Kernel/Core.lean:989-1001 projCert
con-leche: ConLeche/Cached/CoreC.lean:337-341 projCertF — **the structural
projection's certificate**: the redex `proj_i (C p⃗ x⃗)`'s spine has the arity
of `C`'s stored (uninstantiated) type (`teleArityOk`). -/
def projCert (fe : IFEnv) (c : NIdx) (args : List EIdx) : AM Bool := do
  match fe.find? c with
  | some (.ctorInfo cvC _ _ _) => teleArityOk cvC.type args
  | _ => pure false

/-- con-leche: ConLeche/Kernel/Core.lean:1003-1010 projCertAt
con-leche: ConLeche/Cached/CoreC.lean:343-346 projCertAtF — **the fire
certificate as the mode runs it**: the verified core checks the arity; the
trusted core is the official kernel's, which checks nothing. -/
def projCertAt (fe : IFEnv) (verified : Bool) (c : NIdx) (args : List EIdx) :
    AM Bool :=
  if verified then projCert fe c args else pure true

/-- con-leche: ConLeche/Kernel/Core.lean:1012-1040 reduceProjCore
con-leche: ConLeche/Cached/CoreC.lean:348-369 reduceProjCoreF — **the
projection rule on a reduced scrutinee** (the official kernel's
`reduce_proj_core`): a literal scrutinee's own projection (`litProj?`,
lean4#16917), else `proj_i (ctor p⃗ x⃗) ↦ x_i`, driven by the projection table;
the rule fires unguarded; at the verified mode the fire is certified
(`projCertAt`).  Outside the knot, as upstream's (no fuel, no depth).  `none`
when the rule does not fire.  Callers: `whnfCoreBody`'s `.proj` clause and
`lazyDeltaProjReduction`. -/
def reduceProjCore (mode : CheckMode) (fe : IFEnv)
    (sn : NIdx) (i : Nat) (e' : EIdx) : AM (Option EIdx) := do
  match ← litProj? fe sn i e' with
  | some x => pure (some x)
  | none =>
  match fe.findProj? sn i with
  | some entry => do
    let hh ← getAppFn coreWalkFuel e'
    if hh.tag == ETag.const then
      match ← view hh with
      | .const k us => do
        let args ← getAppArgs coreWalkFuel e'
        match ← viewLsLen us with
        | none => failDanglingLs
        | some usl =>
        if k = entry.ctor ∧ i < entry.numFields ∧
            args.length = entry.numParams + entry.numFields ∧
            usl = entry.levelParams.length then do
          let b0 ← internE (.bvar 0)
          let arg := args.getD (entry.numParams + i) b0
          if ← projCertAt fe mode.verifiedChecks k args then
            pure (some arg)
          else pure none
        else pure none
      | _ => pure none
    else pure none
  | none => pure none

/-- con-leche: ConLeche/Cached/CoreC.lean:371-376 ctorField? — the field that the projection `(sn, i)`
of the application `e` is, where `e` is a constructor application; not of `Nat.succ`, which may stand
for a literal. -/
def ctorField (mode : CheckMode) (fe : IFEnv) (sn : NIdx) (i : Nat) (e : EIdx) : AM (Option EIdx) := do
  if e.tag == ETag.app then
    if ← isNatSuccApp e then pure none
    else reduceProjCore mode fe sn i e
  else pure none

/-- con-leche: ConLeche/Cached/CoreC.lean:392-412 resolveProjsM — **the projections `ps` (innermost
first) of `e`, where the syntax alone resolves them**: of a constructor application the field, of a
specialised recursor its projection (`foldProjs`).  By a fuel, where con-leche recurses on the term. -/
def resolveProjs (mode : CheckMode) (fe : IFEnv) : Nat → EIdx → List (NIdx × Nat) → AM (Option EIdx)
  | 0, _, _ => fail (.internal "fuel exhausted: resolveProjs")
  | fuel + 1, e, ps => do
    if e.tag == ETag.proj then
      match ← viewProj e with
      | none => failDanglingE
      | some (sn, j, b) => resolveProjs mode fe fuel b ((sn, j) :: ps)
    else
      match ps with
      | [] => pure (some e)
      | (sn, j) :: ps => do
        match ← foldProjs e sn j ps with
        | some f => pure (some f)
        | none => do
          match ← ctorField mode fe sn j e with
          | none => pure none
          | some m => resolveProjs mode fe fuel m ps

/-- con-leche: ConLeche/Cached/CoreC.lean:414-421 resolveProjM — the projection `(sn, j)` of `b` in
`whnf`'s loop, where the syntax alone resolves it.  One projection of a constructor application is left
to the evaluation of the scrutinee, which finds nothing to do. -/
def resolveProj (mode : CheckMode) (fe : IFEnv) (sn : NIdx) (j : Nat) (b : EIdx) : AM (Option EIdx) :=
  if b.tag == ETag.proj then resolveProjs mode fe coreWalkFuel b [(sn, j)]
  else foldProjs b sn j []

/-- con-leche: ConLeche/Cached/CoreC.lean:423-427 resolveHeadM — `resolveProj` at a spine's head. -/
def resolveHead (mode : CheckMode) (fe : IFEnv) (h : EIdx) : AM (Option EIdx) := do
  if h.tag == ETag.proj then
    match ← viewProj h with
    | none => failDanglingE
    | some (sn, j, b) => resolveProj mode fe sn j b
  else pure none

/-- con-leche: ConLeche/Kernel/Core.lean:1042-1091 whnfCoreBody
con-leche: ConLeche/Cached/CoreC.lean:1742-1803 whnfCoreStepI — the `.proj`
clause of the step: the scrutinee by `whnf`, or — in the CHEAP mode (official
`cheap_proj`) — by the cheap `whnfCore`, then the projection rule: a fired
field is the term the loop continues with, a stuck projection is its own
input. -/
def whnfCoreStepProj (mode : CheckMode) (r : CoreFnsA) (fe : IFEnv) (cheap : Bool)
    (depth : Nat) (e : EIdx) (sn : NIdx) (i : Nat) (pe : EIdx) : AM WhnfStep := do
  let c ← if cheap then r.whnfCore true depth pe else r.whnf depth pe
  match ← reduceProjCore mode fe sn i c with
  | some m' => pure (.cont m')
  | none => pure (.done e)

/-- con-leche: ConLeche/Cached/CoreC.lean:1742-1803 whnfCoreStepI — the `.app`
clause of the step at a head that is NOT its own head normal form (a λ, a
projection, a let-expression): **the batched β spine** (task #97-P6-9), the
spine's head normalized once and the whole argument vector run through
`whnfApp`. -/
def whnfCoreStepApp (mode : CheckMode) (r : CoreFnsA) (fe : IFEnv) (cheap : Bool)
    (depth : Nat) (e : EIdx) : AM WhnfStep := do
  let sp ← getAppSpine coreWalkFuel e
  let v ← r.whnfCore cheap depth sp.1
  let same := v == sp.1
  let hv ← headAndArgs v
  whnfApp mode r fe depth v hv.1 hv.2 same sp.2.1 sp.2.2 0

/-- con-leche: ConLeche/Kernel/Core.lean:1042-1091 whnfCoreBody
con-leche: ConLeche/Cached/CoreC.lean:1742-1803 whnfCoreStepI — **one
head-normalization step** (β, ι, projection, ζ — **no δ**), returning the head
normal form or the term to continue with.  Only the spine head's
normalization stays a knot call (genuine nesting, bounded by the term's
depth); every *reduction* step is the loop's iteration.  Values return
themselves, which over handles is the handle itself. -/
def whnfCoreStep (mode : CheckMode) (r : CoreFnsA) (fe : IFEnv) (cheap : Bool)
    (depth : Nat) (h e : EIdx) : AM WhnfStep := do
  match ← view e with
  | .sort _ | .fvar _ _ | .forallE _ _ | .lam _ _ | .const _ _
  | .lit _ => pure (.done e)
  -- `h` is the spine head, computed by the loop
  | .app _ _ => do
    -- a head that is its own head normal form: the spine is stuck but for ι,
    -- and is answered by itself
    if isStuckHead h then whnfStuck mode r fe depth h e
    else whnfCoreStepApp mode r fe cheap depth e
  | .proj sn i pe => whnfCoreStepProj mode r fe cheap depth e sn i pe
  | .letE _ v b => do
    -- ζ, Lean's way (con-leche's task #342 S0: lets are stored as Lean
    -- stores them)
    let e' ← instantiate1Fast coreWalkFuel b v 0
    pure (.cont e')
  | .bvar _ =>
    fail (.notImplemented "whnf beyond the supported fragment")

/-! ### The memo policy (con-leche's task #572) -/

/-- con-leche: ConLeche/Cached/CoreC.lean:465-476 whnfCoreKeyC — **a
`whnfCore` memo key**: a projection, a let-expression, or an application
whose head `h` is not its own head normal form. -/
@[inline] def whnfCoreKey (h e : EIdx) : Bool :=
  let t := e.tag
  if t == ETag.app then !isStuckHead h
  else if t == ETag.proj then true
  else if t == ETag.letE then true
  else false

/-- con-leche: ConLeche/Cached/CoreC.lean:478-486 whnfCoreStoresDone — a
key whose step ended the chain with `v` is stored, but for an application
answered by itself. -/
@[inline] def whnfCoreStoresDone (key : Bool) (e v : EIdx) : Bool :=
  if e.tag == ETag.app then (if key then !(v == e) else false) else key

/-- con-leche: ConLeche/Cached/CoreC.lean:488-500 whnfCoreCheapSafeC — **a
step the two modes take alike**: a let-expression, or an application whose
head is a λ or stuck. -/
@[inline] def whnfCoreCheapSafe (h e : EIdx) : Bool :=
  let t := e.tag
  if t == ETag.app then (if h.tag == ETag.lam then true else isStuckHead h)
  else if t == ETag.letE then true
  else false

/-- con-leche: ConLeche/Cached/CoreC.lean:515-518 pushKey — the pending keys
past a step on `e`: `e` joins them where it is stored (`b`). -/
@[inline] def pushKey (b : Bool) (e : EIdx) (pend : Array EIdx) : Array EIdx :=
  if b then pend.push e else pend

/-- con-leche: ConLeche/Cached/CoreC.lean:520-524 pushCheapKey — the cheap
mode's pending keys past a step on `e`: kept past a step the two modes take
alike (`safe`), dropped past any other. -/
@[inline] def pushCheapKey (safe b : Bool) (e : EIdx) (pendC : Array EIdx) :
    Array EIdx :=
  if safe then pushKey b e pendC else #[]

/-- con-leche: ConLeche/Cached/CoreC.lean:593-611 memoEI — record a
`whnfCore` answer (detach before update, DESIGN §8.4 lesson 14).  A plain
insert, as con-leche's: the table's cap was removed by task #115. -/
@[noinline] def whnfCoreSet (e r : EIdx) : AM Unit := do
  let s ← get
  let mp := s.caches.whnfCoreC
  let s := { s with caches := { s.caches with whnfCoreC := ∅ } }
  set { s with caches := { s.caches with whnfCoreC := mp.insert e r } }

/-- con-leche: ConLeche/Cached/CoreC.lean:593-611 memoEI — record a
key in the CHEAP mode's OWN table (con-leche's `whnfCoreCheapC`), which the
full mode's chains fill with their cheap-safe keys. -/
@[noinline] def whnfCoreCheapSet (e r : EIdx) : AM Unit := do
  let s ← get
  let mp := s.caches.whnfCoreCheapC
  let s := { s with caches := { s.caches with whnfCoreCheapC := ∅ } }
  set { s with caches := { s.caches with whnfCoreCheapC := mp.insert e r } }

/-- con-leche: ConLeche/Cached/CoreC.lean:502-513 storeChain — the keys
`pend[i:]` map to `v` in the full mode's memo. -/
def whnfCoreStoreKeys (pend : Array EIdx) (i : Nat) (v : EIdx) : AM Unit := do
  if h : i < pend.size then do
    whnfCoreSet pend[i] v
    whnfCoreStoreKeys pend (i + 1) v
  else pure ()
termination_by pend.size - i

/-- con-leche: ConLeche/Cached/CoreC.lean:502-513 storeChain — the cheap keys
`pendC[i:]` map to `v` in the cheap mode's memo. -/
def whnfCoreStoreCheapKeys (pendC : Array EIdx) (i : Nat) (v : EIdx) : AM Unit := do
  if h : i < pendC.size then do
    whnfCoreCheapSet pendC[i] v
    whnfCoreStoreCheapKeys pendC (i + 1) v
  else pure ()
termination_by pendC.size - i

/-- con-leche: ConLeche/Cached/CoreC.lean:548-554 storeChainI — **store a
finished chain**: its keys map to the answer in the full mode's memo, its
cheap keys in the cheap mode's; the cheap mode stores nothing, and a chain
without keys has nothing to store. -/
def whnfCoreStoreChain (cheap : Bool) (pend pendC : Array EIdx) (v : EIdx) : AM Unit :=
  if cheap then pure ()
  else if pend.size = 0 then pure ()
  else do
    whnfCoreStoreKeys pend 0 v
    whnfCoreStoreCheapKeys pendC 0 v

/-- con-leche: ConLeche/Cached/CoreC.lean:556-567 whnfCoreLookupI — the
`whnfCore` memo of a mode. -/
def whnfCoreLookup (cheap : Bool) (e : EIdx) : AM (Option EIdx) := do
  if cheap then pure (← get).caches.whnfCoreCheapC[e]?
  else pure (← get).caches.whnfCoreC[e]?

/-- con-leche: ConLeche/Cached/CoreC.lean:1805-1850 whnfCoreLoopI — the loop's
lookup: the mode's memo at a key (`whnfCoreKey`), nothing at a term no arm
stores. -/
def whnfCoreLookupAt (key cheap : Bool) (e : EIdx) : AM (Option EIdx) :=
  if key then whnfCoreLookup cheap e else pure none

/-- con-leche: ConLeche/Cached/CoreC.lean:1805-1850 whnfCoreLoopI — iterate
`whnfCoreStep` on its own step budget, with official `whnf_core`'s memo
policy: an easy case (`whnfCoreStuckTag`) ends the chain before any lookup;
every other step looks its term up (`whnfCoreKey`), a hit ends the chain,
and the keys of the steps taken so far (`pend`) wait for the chain's answer,
stored at its end (`whnfCoreStoreChain`).  The cheap mode reads its own memo
and stores nothing; the full mode also writes there the keys whose chain
from the key on takes only steps the two modes take alike
(`whnfCoreCheapSafe`, `pendC`).  The continuation is the loop's own tail call
(con-leche's task #342 R2); the Rust spells the iteration as a loop. -/
def whnfCoreLoop (mode : CheckMode) (r : CoreFnsA) (fe : IFEnv) (cheap : Bool)
    (depth : Nat) : Nat → EIdx → Array EIdx → Array EIdx → AM EIdx
  | 0, _, _, _ => fail (.internal "fuel exhausted: whnfCore loop")
  | n + 1, e, pend, pendC => do
    if whnfCoreStuckTag e then do
      whnfCoreStoreChain cheap pend pendC e
      pure e
    else do
      let h ← getAppFn coreWalkFuel e
      let key := whnfCoreKey h e
      match ← whnfCoreLookupAt key cheap e with
      | some x => do
        whnfCoreStoreChain cheap pend #[] x
        pure x
      | none => do
        let safe := whnfCoreCheapSafe h e
        match ← whnfCoreStep mode r fe cheap depth h e with
        | .done v => do
          let stb ← (if cheap then pure false else pure (whnfCoreStoresDone key e v) : AM Bool)
          let pend2 ← pure (pushKey stb e pend)
          let pendC2 ← pure (pushCheapKey safe stb e pendC)
          whnfCoreStoreChain cheap pend2 pendC2 v
          pure v
        | .cont e' => do
          let stb ← (if cheap then pure false else pure key : AM Bool)
          let pend1 ← pure (pushKey stb e pend)
          let pendC1 ← pure (pushCheapKey safe stb e pendC)
          whnfCoreLoop mode r fe cheap depth n e' pend1 pendC1

/-- con-leche: ConLeche/Kernel/Core.lean:1042-1091 whnfCoreBody
con-leche: ConLeche/Cached/CoreC.lean:1852-1855 whnfCoreBodyI — the
head-normalization body: the loop at its own step budget.  `cheap` is the
official kernel's `cheap_proj`: a projection's scrutinee is reduced by
`whnfCore` itself instead of `whnf`, and the flag propagates to every
recursive head normalization. -/
def whnfCoreBody (mode : CheckMode) (r : CoreFnsA) (fe : IFEnv) :
    Bool → Nat → EIdx → AM EIdx :=
  fun cheap depth e => whnfCoreLoop mode r fe cheap depth whnfCoreLoopFuel e #[] #[]

/-! ### Loops: `whnf`'s own, with its recursors specialised (con-leche's `Cached/CoreC.lean`)

con-leche's `whnfCoreI` takes who asks (`CoreAt`); here what `whnf`'s loop asks (`.loops`) is a slot of
its own (`CoreFnsA.whnfCoreIn`) over functions of their own, and the slot `whnfCore` is the lazy δ
comparison's (`.full`, `.cheap`).  The two share the ι step, the projection rule and the β step; what
is left of the plain ones costs nothing where loops are not specialised. -/

/-- con-leche: ConLeche/Cached/CoreC.lean:1251-1262 rescueInLoopI — the rescue of a major premise for
a closed term of `whnf`'s loop, on the term that it stands for. -/
def rescueInLoop (mode : CheckMode) (r : CoreFnsA) (fe : IFEnv) (depth : Nat)
    (recName : NIdx) (isK : Bool) (rules : List IRecRule) (major : EIdx) : AM MajorView := do
  let out ← unspec major
  let b ← enterBody none
  let v ← majorToCtor mode r fe depth recName isK rules out
  leaveBody b
  if v.isCtor then pure v else pure (.stuck major)

/-- con-leche: ConLeche/Cached/CoreC.lean:1262-1297 prepareInLoopI — is the closed major premise `e`
of `whnf`'s loop a proof?  Asked of the term that it stands for. -/
def proofInLoop (r : CoreFnsA) (fe : IFEnv) (depth : Nat) (rules : List IRecRule) (e : EIdx) :
    AM Bool := do
  let out ← unspec e
  let b ← enterBody none
  let x ← majorIsProof r fe depth rules out
  leaveBody b
  pure x

/-- con-leche: ConLeche/Cached/CoreC.lean:1262-1297 prepareInLoopI — an open major premise. -/
def prepareOpen (r : CoreFnsA) (fe : IFEnv) (depth : Nat) (isK first : Bool) (major : EIdx)
    (v : MajorView) : AM MajorView := do
  if v.isCtor then
    if first || isK then openMajorView v
    else if ← isNatSuccApp major then pure (.stuck major)
    else openMajorView v
  else if first then do
    let w ← r.whnfIn depth major
    let w1 ← litToCtorIfNat fe w
    let v1 ← ctorView fe w1
    openMajorView v1
  else pure v

/-- con-leche: ConLeche/Cached/CoreC.lean:1262-1297 prepareInLoopI — a closed major premise,
head-normalised by the loop. -/
def prepareWhnfIn (mode : CheckMode) (r : CoreFnsA) (fe : IFEnv) (depth : Nat)
    (recName : NIdx) (isK first : Bool) (rules : List IRecRule) (e : EIdx) : AM MajorView := do
  let w ← r.whnfIn depth e
  if ← isWhnfAnswer fe w then do
    let w1 ← litToCtorIfNat fe w
    let v ← ctorView fe w1
    if v.isCtor || first then pure v
    else rescueInLoop mode r fe depth recName isK rules w1
  else pure (.stuck w)

/-- con-leche: ConLeche/Cached/CoreC.lean:1262-1297 prepareInLoopI — a closed major premise past the
first rescue: a proof stays as it is. -/
def prepareClosed (mode : CheckMode) (r : CoreFnsA) (fe : IFEnv) (depth : Nat)
    (recName : NIdx) (isK first : Bool) (rules : List IRecRule) (v : MajorView) :
    AM MajorView := do
  if first then prepareWhnfIn mode r fe depth recName isK first rules v.expr
  else if ← proofInLoop r fe depth rules v.expr then pure v
  else prepareWhnfIn mode r fe depth recName isK first rules v.expr

/-- con-leche: ConLeche/Cached/CoreC.lean:1262-1297 prepareInLoopI — a closed major premise's view
`v`, at a recursor that is not K: a constructor application is ready, but for `Nat.succ x`. -/
def prepareAfter (mode : CheckMode) (r : CoreFnsA) (fe : IFEnv) (depth : Nat)
    (recName : NIdx) (isK first : Bool) (rules : List IRecRule) (v : MajorView) :
    AM MajorView := do
  if v.isCtor then
    if ← isNatSuccApp v.expr then prepareClosed mode r fe depth recName isK first rules v
    else pure v
  else prepareClosed mode r fe depth recName isK first rules v

/-- con-leche: ConLeche/Cached/CoreC.lean:1262-1297 prepareInLoopI — **the preparation of a major
premise inside `whnf`'s loop** (`prepareMajor`).  One with loose bound variables is neither rescued nor
asked whether it is a proof, and is head-normalised only where every instance is, before anything
else (`headNormalisedFirst`). -/
def prepareInLoop (mode : CheckMode) (r : CoreFnsA) (fe : IFEnv) (depth : Nat)
    (recName : NIdx) (isK : Bool) (rules : List IRecRule) (major : EIdx) : AM MajorView := do
  let v ← ctorView fe major
  let first := !isK && headNormalisedFirst fe rules
  if ← isOpen major then prepareOpen r fe depth isK first major v
  else if isK then
    if v.isCtor then pure v else rescueInLoop mode r fe depth recName isK rules major
  else if v.isCtor || first then prepareAfter mode r fe depth recName isK first rules v
  else do
    let v1 ← rescueInLoop mode r fe depth recName isK rules major
    prepareAfter mode r fe depth recName isK first rules v1

/-- con-leche: ConLeche/Cached/CoreC.lean:1299-1327 iotaInLoopI — the rule `rl` fires without a
certificate: its body at the redex's prefix node, the leading arguments and the fields. -/
def iotaFireIn (c : NIdx) (us : LsIdx) (cv : IConstantVal) (rP cnP : Nat) (rl : IRecRule)
    (e : EIdx) (args margs : Array EIdx) : AM EIdx := do
  let pn ← dropArgs (args.size - rP) e
  let body ← ruleBodyAt c rl.ctor cv.levelParams rl.rhs rP rl.nfields us
  let vs := iotaValsAt pn args (clampTo rP args.size) margs (clampTo cnP margs.size)
  let o ← isOpen e
  let red ← instRevRangeAt o body vs 0 vs.size
  markHyps c rl.ctor red
  pure red

/-- con-leche: ConLeche/Cached/CoreC.lean:1299-1327 iotaInLoopI — the ι step of the term that the
closed redex, the spine `e` of `n` arguments cut after `mI + 1` of them, stands for. -/
def iotaOutside (mode : CheckMode) (r : CoreFnsA) (fe : IFEnv) (depth mI : Nat) (e : EIdx)
    (n : Nat) : AM (Option EIdx) := do
  let e1 ← dropArgs (n - (mI + 1)) e
  let out ← unspec e1
  let b ← enterBody none
  let x ← iotaRecSpine mode r fe depth out
  leaveBody b
  pure x

/-- con-leche: ConLeche/Cached/CoreC.lean:1299-1327 iotaInLoopI — at the prepared major premise. -/
def iotaInLoopAt (mode : CheckMode) (r : CoreFnsA) (fe : IFEnv) (depth : Nat)
    (c : NIdx) (us : LsIdx) (cv : IConstantVal) (mI rP : Nat) (isK : Bool)
    (rules : List IRecRule) (e : EIdx) (args : Array EIdx) : MajorView → AM (Option EIdx)
  | .ctor major cj _ cvj cnP _ induct =>
    match findRule rules cj with
    | none => pure none
    | some rl => do
      let margs := (← getAppArgs coreWalkFuel major).toArray
      if margs.size ≠ cnP + rl.nfields then pure none
      else if iotaNoCert fe isK induct (recFireLevelCount rl cvj.levelParams) then do
        let red ← iotaFireIn c us cv rP cnP rl e args margs
        pure (some red)
      else if ← isOpen e then pure none
      else iotaOutside mode r fe depth mI e args.size
  | .stuck _ => pure none

/-- con-leche: ConLeche/Cached/CoreC.lean:1299-1327 iotaInLoopI — **the ι step inside `whnf`'s
loop**, once a recursor is specialised: with loose bound variables, only where the rule needs no
certificate; where it needs one, the step of the term that the redex stands for. -/
def iotaInLoop (mode : CheckMode) (r : CoreFnsA) (fe : IFEnv) (depth : Nat)
    (c : NIdx) (us : LsIdx) (cv : IConstantVal) (mI rP : Nat) (isK : Bool)
    (rules : List IRecRule) (e : EIdx) (args : Array EIdx) : AM (Option EIdx) := do
  match ← peelPis (mI + 1) cv.type with
  | none => pure none
  | some _ => do
    let b0 ← internBVarE 0
    let v ← prepareInLoop mode r fe depth c isK rules (args.toList.getD mI b0)
    iotaInLoopAt mode r fe depth c us cv mI rP isK rules e args v

/-- con-leche: ConLeche/Cached/CoreC.lean:1337-1344 normBodyI — head-normalise a body that is stored,
specialise what is stuck in it, and mark what it leaves unevaluated. -/
def normBody (r : CoreFnsA) (fe : IFEnv) (depth : Nat) (v : Option Nat) (body : EIdx) :
    AM EIdx := do
  let b ← enterBody v
  let w ← r.whnfRule depth body
  leaveBody b
  let w1 ← specialise fe coreWalkFuel w
  markStored fe w1

/-- con-leche: ConLeche/Cached/CoreC.lean:1346-1355 normUnderLamsI — the variable `v`, seen from under
one more λ. -/
def underLam (v : Option Nat) : Option Nat := v.map (· + 1)

/-- con-leche: ConLeche/Cached/CoreC.lean:1346-1355 normUnderLamsI — past the λs of the variables:
`ex` more λs will be applied, so what is under each of them is normalised too. -/
def normExtra (r : CoreFnsA) (fe : IFEnv) (depth : Nat) : Nat → Option Nat → EIdx → AM EIdx
  | 0, _, b => pure b
  | ex + 1, v, b => do
    if b.tag == ETag.lam then
      match ← viewBind b with
      | none => failDanglingE
      | some (ty, b1) => do
        let v1 := underLam v
        let b2 ← normBody r fe depth v1 b1
        let b3 ← normExtra r fe depth ex v1 b2
        internLamE ty b3
    else pure b

/-- con-leche: ConLeche/Cached/CoreC.lean:1346-1355 normUnderLamsI — normalise a λ-closed body under
its first `n` λs: the body itself has been, but the λs it begins with have not, and `ex` more of them
will be applied. -/
def normUnderLams (r : CoreFnsA) (fe : IFEnv) (depth : Nat) (v : Option Nat) (ex : Nat) :
    Nat → EIdx → AM EIdx
  | 0, b => normExtra r fe depth ex v b
  | n + 1, b => do
    if b.tag == ETag.lam then
      match ← viewBind b with
      | none => failDanglingE
      | some (ty, b1) => do
        let b2 ← normUnderLams r fe depth v ex n b1
        internLamE ty b2
    else pure b

/-- con-leche: ConLeche/Cached/CoreC.lean:1357-1368 normRuleI — normalise the body `body` of a rule and
store it, λ-closed over `n` variables: head-normalised, and under as many of its own λs as there are
further arguments.  The raw body is stored first: a firing during its own normalisation reads
that. -/
def normRule (r : CoreFnsA) (fe : IFEnv) (depth i : Nat) (ctor : NIdx) (ex : Nat) (v : Option Nat)
    (n : Nat) (body : EIdx) : AM EIdx := do
  let raw ← closeLamsN n body
  ruleCSet (i, ctor, ex) raw
  let w ← normBody r fe depth v body
  let cl ← closeLamsN n w
  let b ← normUnderLams r fe depth v ex n cl
  ruleCSet (i, ctor, ex) b
  pure b

/-- con-leche: ConLeche/Cached/CoreC.lean:1369-1379 specRuleRootI — the rule of the specialised
recursor number `i` (`sr`, without projections) for the constructor of `rl`, λ-closed over its
parameters and the constructor's fields, where its result is applied to `ex` arguments.  Made on
first use. -/
def specRuleRoot (r : CoreFnsA) (fe : IFEnv) (depth : Nat) (i : Nat) (sr : ISpecRec)
    (rl : IRecRule) (ex : Nat) : AM EIdx := do
  match ← ruleCProbe (i, rl.ctor, ex) with
  | some b => pure b
  | none => do
    let body ← specRuleBody fe i sr rl
    let v ← specNatVar fe sr rl
    normRule r fe depth i rl.ctor ex v (sr.k + rl.nfields) body

/-- con-leche: ConLeche/Cached/CoreC.lean:1397-1410 specRuleI — the rule of the recursor `root` that
`sr` stands for projections of, projected. -/
def specRuleProj (r : CoreFnsA) (fe : IFEnv) (depth : Nat) (i : Nat) (sr root : ISpecRec)
    (rl : IRecRule) (ex : Nat) : AM EIdx := do
  let n := sr.k + rl.nfields
  let b ← specRuleRoot r fe depth sr.root root rl 0
  let b1 ← lamBody n b
  let body ← mkProjs b1 sr.projs
  let v ← specNatVar fe sr rl
  normRule r fe depth i rl.ctor ex v n body

/-- con-leche: ConLeche/Cached/CoreC.lean:1381-1395 normSpecRuleI — the normalised rule of a specialised
recursor, which its caller has not found stored: one that stands for projections has the rule of the
recursor without them, projected. -/
def normSpecRule (r : CoreFnsA) (fe : IFEnv) (depth : Nat) (i : Nat) (sr : ISpecRec)
    (rl : IRecRule) (ex : Nat) : AM EIdx := do
  if sr.projs.length = 0 then specRuleRoot r fe depth i sr rl ex
  else
  match ← specAt sr.root with
  | none => specRuleRoot r fe depth i sr rl ex
  | some root => specRuleProj r fe depth i sr root rl ex

/-- con-leche: ConLeche/Cached/CoreC.lean:1397-1410 specRuleI — the rule of a specialised recursor that
fires for the first time, as it is stored; the firing is recorded. -/
def specRuleStored (fe : IFEnv) (sr : ISpecRec) (rl : IRecRule) : AM EIdx := do
  let body ← specRuleBody fe sr.root sr rl
  markFired sr.root rl.ctor
  let b ← mkProjs body sr.projs
  closeLamsN (sr.k + rl.nfields) b

/-- con-leche: ConLeche/Cached/CoreC.lean:1397-1410 specRuleI — **the rule of a specialised recursor
that fires**: normalised (`normSpecRule`) from its second firing on, the first time as it is stored
(`specRuleStored`). -/
def specRule (r : CoreFnsA) (fe : IFEnv) (depth : Nat) (i : Nat) (sr : ISpecRec)
    (rl : IRecRule) (ex : Nat) : AM EIdx := do
  match ← ruleCProbe (i, rl.ctor, ex) with
  | some b => pure b
  | none =>
    if ← hasFired sr.root rl.ctor then normSpecRule r fe depth i sr rl ex
    else specRuleStored fe sr rl

/-- con-leche: ConLeche/Cached/CoreC.lean:1412-1425 ruleAtMajor — **the rule that the major premise
`m` fires**, and the arguments of its constructor. -/
def ruleAtMajor (sr : ISpecRec) (m : EIdx) : AM (Option (IRecRule × Array EIdx)) := do
  let h ← getAppFn coreWalkFuel m
  if h.tag == ETag.const then
    match ← viewConstName h with
    | none => failDanglingE
    | some cj =>
      match findRule sr.rules cj with
      | none => pure none
      | some rl => do
        let margs := (← getAppArgs coreWalkFuel m).toArray
        if margs.size = sr.nP + rl.nfields then do
          let ns ← pinNatSucc
          if cj == ns then
            if ← isNatSuccApp m then
              if rl.nfields = 1 then pure (some (rl, margs)) else pure none
            else pure none
          else pure (some (rl, margs))
        else pure none
  else pure none

/-- con-leche: ConLeche/Cached/CoreC.lean:1427-1433 ruleAtNat — `ruleAtMajor` at the literal `n`,
which is not built as a constructor application where the rules are `Nat`'s. -/
def ruleAtNat (sr : ISpecRec) (n : Nat) : AM (Option (IRecRule × Array EIdx)) := do
  match sr.isNat, sr.rules, n with
  | true, rz :: _, 0 => pure (some (rz, #[]))
  | true, _ :: rs :: _, k + 1 => do
    let l ← internLitE (.natVal k)
    pure (some (rs, #[l]))
  | _, _, _ => do
    let m ← natLitToConstructor n
    ruleAtMajor sr m

/-- con-leche: ConLeche/Cached/CoreC.lean:1435-1444 ruleAtAnswer — `ruleAtMajor` at an answer of
`whnf`'s loop: none at an applied truth value. -/
def ruleAtAnswer (fe : IFEnv) (sr : ISpecRec) (w : EIdx) :
    AM (Option (IRecRule × Array EIdx)) := do
  if w.tag == ETag.lit then
    match ← viewLit w with
    | none => failDanglingE
    | some (.natVal n) => if fe.natLit then ruleAtNat sr n else pure none
    | some _ => pure none
  else
    match ← ruleAtMajor sr w with
    | none => pure none
    | some x =>
      if x.2.size = 0 then pure (some x)
      else if ← isAppliedLit w then pure none
      else pure (some x)

/-- con-leche: ConLeche/Cached/CoreC.lean:1445-1461 loopRuleI — a closed major premise of a recursor
with two rules, head-normalised; a literal over the maximum size is refused before it is a rule's. -/
def loopRuleWhnf (r : CoreFnsA) (fe : IFEnv) (depth : Nat) (sr : ISpecRec) (major : EIdx) :
    AM (Option (IRecRule × Array EIdx)) := do
  let w ← r.whnfIn depth major
  refuseBigMajor fe w
  ruleAtAnswer fe sr w

/-- con-leche: ConLeche/Cached/CoreC.lean:1445-1461 loopRuleI — a closed major premise of a recursor
with two rules: head-normalised, unless it is a constructor application already. -/
def loopRuleTwo (r : CoreFnsA) (fe : IFEnv) (depth : Nat) (sr : ISpecRec) (major : EIdx) :
    AM (Option (IRecRule × Array EIdx)) := do
  if ← isNatSuccApp major then loopRuleWhnf r fe depth sr major
  else
    match ← ruleAtMajor sr major with
    | some x => pure (some x)
    | none => loopRuleWhnf r fe depth sr major

/-- con-leche: ConLeche/Cached/CoreC.lean:1445-1461 loopRuleI — **the rule that a specialised
recursor fires at `major`**, and the arguments of the constructor. -/
def loopRule (mode : CheckMode) (r : CoreFnsA) (fe : IFEnv) (depth : Nat) (sr : ISpecRec)
    (major : EIdx) : AM (Option (IRecRule × Array EIdx)) := do
  let o ← isOpen major
  if !sr.isK && 1 < sr.rules.length && !o then loopRuleTwo r fe depth sr major
  else
    match ← prepareInLoop mode r fe depth sr.recN sr.isK sr.rules major with
    | .ctor m _ _ _ _ _ _ => ruleAtMajor sr m
    | .stuck _ => pure none

/-- con-leche: ConLeche/Cached/CoreC.lean:1463-1480 specIotaI — the rule `rl` at the parameters, the
fields `margs` and the arguments past the major premise, at position `p`. -/
def specIotaFire (r : CoreFnsA) (fe : IFEnv) (depth : Nat) (i : Nat) (sr : ISpecRec)
    (args : Array EIdx) (p : Nat) (rl : IRecRule) (margs : Array EIdx) : AM EIdx := do
  let b ← specRule r fe depth i sr rl (args.size - (p + 1))
  let f1 ← mkAppRange b args 0 (clampTo sr.k args.size)
  let f2 ← mkAppNFrom f1 margs (clampTo sr.nP margs.size)
  mkAppNFrom f2 args (p + 1)

/-- con-leche: ConLeche/Cached/CoreC.lean:1463-1480 specIotaI — **the ι step of a specialised
recursor**, number `i`, on the arguments `args`: the rule at the parameters and the fields.  The
reduct is a β-redex: the memo of the head normalisation then finds the reduct of an equal firing. -/
def specIota (mode : CheckMode) (r : CoreFnsA) (fe : IFEnv) (depth : Nat) (i : Nat)
    (args : Array EIdx) : AM (Option EIdx) := do
  match ← specAt i with
  | none => pure none
  | some sr => do
    if sr.mark.isSome then pure none else
    let p := clampTo sr.majorPos args.size
    if h : p < args.size then do
      match ← loopRule mode r fe depth sr args[p] with
      | none => pure none
      | some (rl, margs) => do
        let x ← specIotaFire r fe depth i sr args p rl margs
        pure (some x)
    else pure none

/-- con-leche: ConLeche/Cached/CoreC.lean:1489-1510 loopIotaI — may a recursor be specialised here?
Asked of the environment once, before the first one. -/
def loopLitsOk (fe : IFEnv) : AM Bool := do
  if ← hasSpecs then pure true else litOpsOk fe

/-- con-leche: ConLeche/Cached/CoreC.lean:1489-1510 loopIotaI — the recursor is specialised to its
prefix `args[:rP]` here, on the second round, where the rule that has produced the redex has fired
once; `tail` are the arguments past the prefix.  In the normalisation of a rule the prefix can have loose
bound variables, which are then the recursor's parameters. -/
def loopIotaNew (mode : CheckMode) (r : CoreFnsA) (fe : IFEnv) (depth : Nat) (c : NIdx) (us : LsIdx)
    (cv : IConstantVal) (mI rP : Nat) (isK : Bool) (rules : List IRecRule) (e : EIdx)
    (args tail : Array EIdx) : AM (Option EIdx) := do
  match ← hypCtor e with
  | none => pure none
  | some cj =>
    if ← loopLitsOk fe then
      if ← specialisable fe cv us mI rP isK rules then do
        let p ← getSpec c us mI rP isK rules (ctorParams fe rules)
          (eidxCopyUpto args (clampTo rP args.size) 0 #[])
        markFired p.1 cj
        let tail1 ← markEntry fe tail
        let vs ← pushBVars p.2 #[]
        specIota mode r fe depth p.1 (eidxCopyUpto tail1 tail1.size 0 vs)
      else pure none
    else pure none

/-- con-leche: ConLeche/Cached/CoreC.lean:1489-1510 loopIotaI — **the second round of a loop**: the
redex `c.{us} args[:mI + 1]`, the prefix of the spine `e` of the arguments `args`, applied to the rest
of them and to `rest[i:]`, fires through the recursor specialised to its prefix, where there is one
already, or where an earlier ι step has produced the redex as an induction hypothesis. -/
def loopIota (mode : CheckMode) (r : CoreFnsA) (fe : IFEnv) (depth : Nat) (c : NIdx) (us : LsIdx)
    (cv : IConstantVal) (mI rP : Nat) (isK : Bool) (rules : List IRecRule) (e : EIdx)
    (args rest : Array EIdx) (i : Nat) : AM (Option EIdx) := do
  if args.size < rP then fail (.internal "loopIota: the prefix is longer than the spine")
  else do
  let pn ← dropArgs (args.size - rP) e
  let tail := eidxCopyUpto rest rest.size i
    (eidxCopyUpto args args.size (clampTo rP args.size) #[])
  match ← specIxProbe (pn, 0) with
  | some j => do
    let tail1 ← markEntry fe tail
    specIota mode r fe depth j tail1
  | none => do
    let e1 ← dropArgs (args.size - (mI + 1)) e
    loopIotaNew mode r fe depth c us cv mI rP isK rules e1 args tail

/-- con-leche: ConLeche/Cached/CoreC.lean:1329-1335 iotaAtI — the ι step at the spine `e` as it
stands: the loop's own once a recursor is specialised. -/
def iotaAt (mode : CheckMode) (r : CoreFnsA) (fe : IFEnv) (depth : Nat) (c : NIdx) (us : LsIdx)
    (cv : IConstantVal) (mI rP : Nat) (isK : Bool) (rules : List IRecRule) (e : EIdx)
    (args : Array EIdx) : AM (Option EIdx) := do
  if ← hasSpecs then iotaInLoop mode r fe depth c us cv mI rP isK rules e args
  else
    iotaRecAt mode r fe depth c us cv mI rP isK rules e args.size
      (takeEidx args (clampTo (mI + 1) args.size))

/-- con-leche: ConLeche/Cached/CoreC.lean:1625-1666 whnfAppI
con-leche: ConLeche/Cached/CoreC.lean:1684-1724 whnfStuckI — the ι step as it stands (`iotaAt`), its
answer applied to all arguments past the major premise. -/
def iotaPlainIn (mode : CheckMode) (r : CoreFnsA) (fe : IFEnv) (depth : Nat) (c : NIdx) (us : LsIdx)
    (cv : IConstantVal) (mI rP : Nat) (isK : Bool) (rules : List IRecRule) (e : EIdx)
    (args rest : Array EIdx) (i : Nat) : AM (Option EIdx) := do
  match ← iotaAt mode r fe depth c us cv mI rP isK rules e args with
  | none => pure none
  | some x => do
    let y ← mkAppNFrom x args (clampTo (mI + 1) args.size)
    let z ← mkAppNFrom y rest i
    pure (some z)

/-- con-leche: ConLeche/Cached/CoreC.lean:1625-1666 whnfAppI
con-leche: ConLeche/Cached/CoreC.lean:1684-1724 whnfStuckI — **the ι step of `whnf`'s loop** at the
stored recursor `c`, on the spine `e` of the arguments `args`, more than `mI` of them, which is applied
to `rest[i:]`: through a specialised recursor (`loopIota`), or as it stands (`iotaPlainIn`). -/
def iotaLoops (mode : CheckMode) (r : CoreFnsA) (fe : IFEnv) (depth : Nat) (c : NIdx) (us : LsIdx)
    (cv : IConstantVal) (mI rP : Nat) (isK : Bool) (rules : List IRecRule) (e : EIdx)
    (args rest : Array EIdx) (i : Nat) : AM (Option EIdx) := do
  if ← hasHyps then
    match ← loopIota mode r fe depth c us cv mI rP isK rules e args rest i with
    | some x => pure (some x)
    | none => iotaPlainIn mode r fe depth c us cv mI rP isK rules e args rest i
  else iotaPlainIn mode r fe depth c us cv mI rP isK rules e args rest i

/-- con-leche: ConLeche/Cached/CoreC.lean:1512-1518 markRuleI — the term `body` behind the marker number `i`
with `k` parameters, where the marker is applied to `ex` arguments beyond these: normalised, and λ-closed
over the parameters.  Made on first use.  `nm` is the anonymous name, the marker's `ISpecRec.recN`. -/
def markRule (r : CoreFnsA) (fe : IFEnv) (depth : Nat) (i : Nat) (nm : NIdx) (k : Nat) (body : EIdx)
    (ex : Nat) : AM EIdx := do
  match ← ruleCProbe (i, nm, ex) with
  | some b => pure b
  | none => normRule r fe depth i nm ex none k body

/-- con-leche: ConLeche/Cached/CoreC.lean:1520-1533 unfoldMarkI — the marker number `i` at the arguments
`args` unfolds to what it stands for, normalised (`none` at a specialised recursor).  `opn`: an argument may
have loose bound variables. -/
def unfoldMark (r : CoreFnsA) (fe : IFEnv) (depth : Nat) (i : Nat) (opn : Bool) (args : Array EIdx) :
    AM (Option EIdx) := do
  match ← specAt i with
  | none => pure none
  | some sr =>
    match sr.mark with
    | none => pure none
    | some body =>
      if sr.k ≤ args.size then do
        let b ← markRule r fe depth i sr.recN sr.k body (args.size - sr.k)
        let b1 ← lamBody sr.k b
        let q := clampTo sr.k args.size
        let x ← instRevRangeAt opn b1 args 0 q
        let y ← mkAppNFrom x args q
        pure (some y)
      else pure none

/-- con-leche: ConLeche/Cached/CoreC.lean:1535-1547 unfoldLoopI — **δ in `whnf`**, once a recursor is
specialised, and at a marker.  An operation the core computes on literals is left alone until its arguments
are there, at the head of a body (`body`) also where they are. -/
def unfoldLoop (r : CoreFnsA) (fe : IFEnv) (depth : Nat) (body : Bool) (e : EIdx) : AM (Option EIdx) := do
  let h ← getAppFn coreWalkFuel e
  if h.tag == ETag.const then
    match ← viewConstName h with
    | none => failDanglingE
    | some n => do
      let o ← isOpen e
      let nargs ← numArgs coreWalkFuel e
      if ← isPendingLitOp body o n nargs then pure none
      else unfoldDefinition fe o e
  else if h.tag == ETag.fvar then
    match ← specNum? h with
    | none => pure none
    | some i => do
      let o ← isOpen e
      let args := (← getAppArgs coreWalkFuel e).toArray
      unfoldMark r fe depth i o args
  else pure none

/-- con-leche: ConLeche/Cached/CoreC.lean:1625-1666 whnfAppI — the ι step of `whnfAppIn`'s loop at the
application `node = hd vargs` it has accumulated, which is applied to `rest[i:]`. -/
def whnfAppIotaIn (mode : CheckMode) (r : CoreFnsA) (fe : IFEnv) (depth : Nat)
    (node hd : EIdx) (vargs rest : Array EIdx) (i : Nat) : AM (Option EIdx) := do
  if hd.tag == ETag.const then
    match ← viewConst hd with
    | none => failDanglingE
    | some (c, us) =>
      match fe.find? c with
      | some (.recInfo cv mI rP isK rules) => do
        if vargs.size ≠ mI + 1 then pure none
        else do
        match ← viewLsLen us with
        | none => failDanglingLs
        | some usl =>
          if usl ≠ cv.levelParams.length then pure none
          else iotaLoops mode r fe depth c us cv mI rP isK rules node vargs rest i
      | _ => pure none
  else pure none

/-- con-leche: ConLeche/Cached/CoreC.lean:1625-1666 whnfAppI — `whnfApp` in `whnf`'s loop: `opn`, a
value may be open; the ι step is `iotaLoops`. -/
def whnfAppIn (mode : CheckMode) (r : CoreFnsA) (fe : IFEnv) (depth : Nat) (opn : Bool)
    (v hd : EIdx) (vargs : Array EIdx) (same : Bool) (args nodes : Array EIdx)
    (i : Nat) : AM WhnfStep := do
  if hi : i < args.size then do
    let a := args[i]
    let node := nodes[i]!
    if v.tag == ETag.lam then
      match ← viewBind v with
      | none => failDanglingE
      | some (_, body) => betaPeel opn body i args (i + 1)
    else do
      let ap ← internAppRebuilt node same v a
      let same2 := ap == node
      let va := vargs.push a
      match ← whnfAppIotaIn mode r fe depth ap hd va args (i + 1) with
      | none => whnfAppIn mode r fe depth opn ap hd va same2 args nodes (i + 1)
      | some e2 => pure (.cont e2)
  else pure (.done v)
termination_by args.size - i

/-- con-leche: ConLeche/Cached/CoreC.lean:1668-1682 keepMajorI — **the answer for the spine
`e = h args` that is stuck on its major premise**, the argument `pos`, in the normalisation of a body:
the premise is stored as it has been reduced, not to be reduced again in every round.  Only where every
instance head-normalises it before anything else, and not where it has come down to a projection, whose
value the memo would not know. -/
def keepMajor (r : CoreFnsA) (fe : IFEnv) (depth : Nat) (isK : Bool) (rules : List IRecRule)
    (pos : Nat) (h : EIdx) (args : Array EIdx) (e : EIdx) : AM EIdx := do
  let p := clampTo pos args.size
  if hp : p < args.size then do
    let o ← isOpen args[p]
    if o && !isK then do
      let v ← ctorView fe args[p]
      if v.isCtor then pure e
      else if headNormalisedFirst fe rules then do
        let w ← r.whnfIn depth args[p]
        if w.tag == ETag.proj then pure e
        else mkAppNFrom h (setEidx args p w) 0
      else pure e
    else pure e
  else pure e

/-- con-leche: ConLeche/Cached/CoreC.lean:1684-1724 whnfStuckI — the spine of the specialised recursor
number `i` that is stuck. -/
def keepMajorSpec (r : CoreFnsA) (fe : IFEnv) (depth : Nat) (i : Nat) (h : EIdx) (args : Array EIdx)
    (e : EIdx) : AM WhnfStep := do
  match ← specAt i with
  | none => pure (.done e)
  | some sr =>
    if sr.mark.isSome then pure (.done e) else do
    let x ← keepMajor r fe depth sr.isK sr.rules sr.majorPos h args e
    pure (.done x)

/-- con-leche: ConLeche/Cached/CoreC.lean:1684-1724 whnfStuckI — a stored recursor's spine that is
stuck: its major premise is kept reduced in a loop's rule, where the recursor will be specialised. -/
def keepMajorRec (r : CoreFnsA) (fe : IFEnv) (depth : Nat) (us : LsIdx) (cv : IConstantVal)
    (mI rP : Nat) (isK : Bool) (rules : List IRecRule) (h : EIdx) (args : Array EIdx) (e : EIdx) :
    AM WhnfStep := do
  if ← isOpen e then
    if ← specialisable fe cv us mI rP isK rules then do
      let x ← keepMajor r fe depth isK rules mI h args e
      pure (.done x)
    else pure (.done e)
  else pure (.done e)

/-- con-leche: ConLeche/Cached/CoreC.lean:1684-1724 whnfStuckI — in `whnf`'s loop, at a specialised
recursor's constant `h`. -/
def whnfStuckSpec (mode : CheckMode) (r : CoreFnsA) (fe : IFEnv) (depth : Nat) (h e : EIdx) :
    AM WhnfStep := do
  match ← specNum? h with
  | none => pure (.done e)
  | some i => do
    let args := (← getAppArgs coreWalkFuel e).toArray
    match ← specIota mode r fe depth i args with
    | none => keepMajorSpec r fe depth i h args e
    | some x => pure (.cont x)

/-- con-leche: ConLeche/Cached/CoreC.lean:1684-1724 whnfStuckI — in `whnf`'s loop, at a stored
recursor `c`. -/
def whnfStuckRec (mode : CheckMode) (r : CoreFnsA) (fe : IFEnv) (depth : Nat) (c : NIdx) (us : LsIdx)
    (cv : IConstantVal) (mI rP : Nat) (isK : Bool) (rules : List IRecRule) (h e : EIdx) :
    AM WhnfStep := do
  match ← viewLsLen us with
  | none => failDanglingLs
  | some usl =>
    if usl ≠ cv.levelParams.length then pure (.done e) else do
    let sargs := (← getAppArgs coreWalkFuel e).toArray
    if mI + 1 ≤ sargs.size then
      match ← iotaLoops mode r fe depth c us cv mI rP isK rules e sargs #[] 0 with
      | none => keepMajorRec r fe depth us cv mI rP isK rules h sargs e
      | some x => pure (.cont x)
    else pure (.done e)

/-- con-leche: ConLeche/Cached/CoreC.lean:1684-1724 whnfStuckI — `whnfStuck` in `whnf`'s loop. -/
def whnfStuckIn (mode : CheckMode) (r : CoreFnsA) (fe : IFEnv) (depth : Nat) (h e : EIdx) :
    AM WhnfStep := do
  if h.tag == ETag.const then
    match ← viewConst h with
    | none => failDanglingE
    | some (c, us) =>
      match fe.find? c with
      | some (.recInfo cv mI rP isK rules) =>
        whnfStuckRec mode r fe depth c us cv mI rP isK rules h e
      | _ => pure (.done e)
  else if h.tag == ETag.fvar then whnfStuckSpec mode r fe depth h e
  else pure (.done e)

/-- con-leche: ConLeche/Cached/CoreC.lean:1726-1740 projInLoopI — the projection of an open scrutinee:
a stuck one keeps the normalised scrutinee `c`. -/
def projOpenIn (mode : CheckMode) (fe : IFEnv) (sn : NIdx) (i : Nat) (c : EIdx) :
    AM WhnfStep := do
  if ← isNatSuccApp c then do
    let x ← internProjE sn i c
    pure (.done x)
  else
    match ← reduceProjCore mode fe sn i c with
    | some m => pure (.cont m)
    | none => do
      let x ← internProjE sn i c
      pure (.done x)

/-- con-leche: ConLeche/Cached/CoreC.lean:1726-1740 projInLoopI — the projection `e` of a closed
scrutinee, whose answer is `c`. -/
def projClosedIn (mode : CheckMode) (fe : IFEnv) (e : EIdx) (sn : NIdx) (i : Nat) (c : EIdx) :
    AM WhnfStep := do
  if ← isWhnfAnswer fe c then
    match ← reduceProjCore mode fe sn i c with
    | some m => pure (.cont m)
    | none => pure (.done e)
  else pure (.done e)

/-- con-leche: ConLeche/Cached/CoreC.lean:1726-1740 projInLoopI — **the projection inside `whnf`'s
loop** `e = pe.i`, once a recursor is specialised: resolved, or fired on the loop's answer
for the scrutinee. -/
def projInLoop (mode : CheckMode) (r : CoreFnsA) (fe : IFEnv) (depth : Nat) (e : EIdx)
    (sn : NIdx) (i : Nat) (pe : EIdx) : AM WhnfStep := do
  match ← resolveProj mode fe sn i pe with
  | some f => pure (.cont f)
  | none => do
    let c ← r.whnfIn depth pe
    if ← isOpen pe then projOpenIn mode fe sn i c
    else projClosedIn mode fe e sn i c

/-- con-leche: ConLeche/Cached/CoreC.lean:1742-1803 whnfCoreStepI — the `.app` clause in `whnf`'s
loop, past the projection that is resolved: the spine's head `hd` normalised; `spd`, a recursor is
specialised. -/
def whnfCoreHeadIn (mode : CheckMode) (r : CoreFnsA) (fe : IFEnv) (depth : Nat) (spd : Bool)
    (e hd : EIdx) (args nodes : Array EIdx) : AM WhnfStep := do
  let v ← r.whnfCoreIn depth hd
  let same := v == hd
  let hv ← headAndArgs v
  if spd then
    match ← specNum? hv.1 with
    | some _ => do
      let x ← mkAppNFrom v args 0
      whnfStuckIn mode r fe depth hv.1 x
    | none => do
      let o ← isOpen e
      whnfAppIn mode r fe depth o v hv.1 hv.2 same args nodes 0
  else whnfAppIn mode r fe depth false v hv.1 hv.2 same args nodes 0

/-- con-leche: ConLeche/Cached/CoreC.lean:1742-1803 whnfCoreStepI — the `.app` clause in `whnf`'s
loop at a head that is not its own head normal form: a projection head that is resolved keeps
its spine; a loop fires on its whole spine. -/
def whnfCoreStepAppIn (mode : CheckMode) (r : CoreFnsA) (fe : IFEnv) (depth : Nat) (e : EIdx) :
    AM WhnfStep := do
  let sp ← getAppSpine coreWalkFuel e
  if ← hasSpecs then
    match ← resolveHead mode fe sp.1 with
    | some f => do
      let x ← mkAppNFrom f sp.2.1 0
      pure (.cont x)
    | none => whnfCoreHeadIn mode r fe depth true e sp.1 sp.2.1 sp.2.2
  else whnfCoreHeadIn mode r fe depth false e sp.1 sp.2.1 sp.2.2

/-- con-leche: ConLeche/Cached/CoreC.lean:1742-1803 whnfCoreStepI — a let-expression in `whnf`'s
loop: in a loop's rule the value can have loose bound variables, and is lifted. -/
def whnfCoreStepLetIn (v b : EIdx) : AM WhnfStep := do
  let spd ← hasSpecs
  let o ← isOpen v
  if spd && o then do
    let x ← instantiateLiftFast coreWalkFuel b #[v] 0
    pure (.cont x)
  else do
    let x ← instantiate1Fast coreWalkFuel b v 0
    pure (.cont x)

/-- con-leche: ConLeche/Cached/CoreC.lean:1742-1803 whnfCoreStepI — **one head-normalization step of
`whnf`'s loop** (`whnfCoreStep`). -/
def whnfCoreStepIn (mode : CheckMode) (r : CoreFnsA) (fe : IFEnv) (depth : Nat) (h e : EIdx) :
    AM WhnfStep := do
  match ← view e with
  | .sort _ | .fvar _ _ | .forallE _ _ | .lam _ _ | .const _ _
  | .lit _ => pure (.done e)
  | .app _ _ =>
    if isStuckHead h then whnfStuckIn mode r fe depth h e
    else whnfCoreStepAppIn mode r fe depth e
  | .proj sn i pe => do
    if ← hasSpecs then projInLoop mode r fe depth e sn i pe
    else whnfCoreStepProj mode r fe false depth e sn i pe
  | .letE _ v b => whnfCoreStepLetIn v b
  | .bvar _ => do
    if ← hasSpecs then pure (.done e)
    else fail (.notImplemented "whnf beyond the supported fragment")

/-- con-leche: ConLeche/Cached/CoreC.lean:525-534 LoopState.storeCore -/
@[noinline] def coreCSet (e r : EIdx) : AM Unit :=
  modify fun s => { s with caches := { s.caches with loops := { s.caches.loops with
    coreC := s.caches.loops.coreC.insert e r } } }

/-- con-leche: ConLeche/Cached/CoreC.lean:525-534 LoopState.storeCore — an open term. -/
@[noinline] def openCoreCSet (e r : EIdx) : AM Unit :=
  modify fun s => { s with caches := { s.caches with loops := { s.caches.loops with
    openCoreC := s.caches.loops.openCoreC.insert e r } } }

/-- con-leche: ConLeche/Cached/CoreC.lean:536-545 LoopState.storeWhnf -/
@[noinline] def loopWhnfCSet (e r : EIdx) : AM Unit :=
  modify fun s => { s with caches := { s.caches with loops := { s.caches.loops with
    whnfC := s.caches.loops.whnfC.insert e r } } }

/-- con-leche: ConLeche/Cached/CoreC.lean:536-545 LoopState.storeWhnf — an open term. -/
@[noinline] def openWhnfCSet (e r : EIdx) : AM Unit :=
  modify fun s => { s with caches := { s.caches with loops := { s.caches.loops with
    openWhnfC := s.caches.loops.openWhnfC.insert e r } } }

/-- con-leche: ConLeche/Cached/StateC.lean:187-226 LoopState.coreC — the entry at a key. -/
def coreCProbe (e : EIdx) : AM (Option EIdx) := do
  pure (← get).caches.loops.coreC[e]?

/-- con-leche: ConLeche/Cached/StateC.lean:187-226 LoopState.openCoreC — the entry at a key. -/
def openCoreCProbe (e : EIdx) : AM (Option EIdx) := do
  pure (← get).caches.loops.openCoreC[e]?

/-- con-leche: ConLeche/Cached/StateC.lean:187-226 LoopState.whnfC — the entry at a key. -/
def loopWhnfCProbe (e : EIdx) : AM (Option EIdx) := do
  pure (← get).caches.loops.whnfC[e]?

/-- con-leche: ConLeche/Cached/StateC.lean:187-226 LoopState.openWhnfC — the entry at a key. -/
def openWhnfCProbe (e : EIdx) : AM (Option EIdx) := do
  pure (← get).caches.loops.openWhnfC[e]?

/-- con-leche: ConLeche/Cached/CoreC.lean:525-534 LoopState.storeCore — store an answer of `whnfCore`
inside `whnf`'s loop. -/
def storeCoreIn (e r : EIdx) : AM Unit := do
  if ← isOpen e then openCoreCSet e r else coreCSet e r

/-- con-leche: ConLeche/Cached/CoreC.lean:548-554 storeChainI — the keys `pend[i:]` map to `v` in the
loops' memos. -/
def storeKeysIn (pend : Array EIdx) (i : Nat) (v : EIdx) : AM Unit := do
  if h : i < pend.size then do
    storeCoreIn pend[i] v
    storeKeysIn pend (i + 1) v
  else pure ()
termination_by pend.size - i

/-- con-leche: ConLeche/Cached/CoreC.lean:548-554 storeChainI — store a finished chain of `whnf`'s
loop: in the loops' memos once a recursor is specialised, else as any other. -/
def storeChainIn (pend pendC : Array EIdx) (v : EIdx) : AM Unit := do
  if pend.size = 0 then pure ()
  else do
    if ← hasSpecs then storeKeysIn pend 0 v
    else whnfCoreStoreChain false pend pendC v

/-- con-leche: ConLeche/Cached/CoreC.lean:1805-1850 whnfCoreLoopI — a finished chain, stored, and its
answer. -/
def storeAnswerIn (pend pendC : Array EIdx) (v : EIdx) : AM EIdx := do
  storeChainIn pend pendC v
  pure v

/-- con-leche: ConLeche/Cached/CoreC.lean:559-571 whnfCoreLookupI — the memo of `whnfCore` in `whnf`'s
loop: the loops' own, and then the plain one, where no term mentions a specialised recursor. -/
def whnfCoreLookupIn (e : EIdx) : AM (Option EIdx) := do
  if ← hasSpecs then
    if ← isOpen e then openCoreCProbe e
    else
      match ← coreCProbe e with
      | some x => pure (some x)
      | none => if ← mentionsSpec e then pure none else whnfCoreLookup false e
  else whnfCoreLookup false e

/-- con-leche: ConLeche/Cached/CoreC.lean:1805-1850 whnfCoreLoopI — the loop's lookup. -/
def whnfCoreLookupInAt (key : Bool) (e : EIdx) : AM (Option EIdx) :=
  if key then whnfCoreLookupIn e else pure none

/-- con-leche: ConLeche/Cached/CoreC.lean:1805-1850 whnfCoreLoopI — `whnfCoreLoop` in `whnf`'s loop. -/
def whnfCoreLoopIn (mode : CheckMode) (r : CoreFnsA) (fe : IFEnv) (depth : Nat) :
    Nat → EIdx → Array EIdx → Array EIdx → AM EIdx
  | 0, _, _, _ => fail (.internal "fuel exhausted: whnfCore loop")
  | n + 1, e, pend, pendC => do
    if whnfCoreStuckTag e then storeAnswerIn pend pendC e
    else do
      let h ← getAppFn coreWalkFuel e
      let key := whnfCoreKey h e
      match ← whnfCoreLookupInAt key e with
      | some x => storeAnswerIn pend #[] x
      | none => do
        let safe := whnfCoreCheapSafe h e
        match ← whnfCoreStepIn mode r fe depth h e with
        | .done v => do
          let stb := whnfCoreStoresDone key e v
          let pend2 ← pure (pushKey stb e pend)
          let pendC2 ← pure (pushCheapKey safe stb e pendC)
          storeAnswerIn pend2 pendC2 v
        | .cont e' => do
          let pend1 ← pure (pushKey key e pend)
          let pendC1 ← pure (pushCheapKey safe key e pendC)
          whnfCoreLoopIn mode r fe depth n e' pend1 pendC1

/-- con-leche: none — con-leche's loop is a `partial_fixpoint` without a budget (its task #684).  The step budget
of the `whnf` reduction loop.  Literal-acceleration and delta steps are
*iteration*, not recursion.  Effectively unbounded since con-leche task #330:
`2^62`, con-leche's value (exhaustion is an internal error, never an accept).
`@[noinline]` for con-leche's reason: a literal at or above `2^32` is parsed
from its decimal string at every use otherwise. -/
@[noinline] def whnfLoopFuel : Nat := 4611686018427387904  -- 2^62

/-- con-leche: ConLeche/Kernel/Core.lean:1109-1127 whnfStep
con-leche: ConLeche/Cached/CoreC.lean:1914-1932 whnfLoopI — one iteration of
the reduction loop: head-normalize, try literal acceleration, unfold one
definition.  A literal the acceleration computed is the answer at once
(`.done`), as the official kernel's `whnf` returns `reduce_nat`'s value; any
other reduct — a `Bool` constructor from `Nat.beq`/`Nat.ble`, which an
environment may store as a definition — continues.  **The continuation is
returned, not called**: con-leche's `k e'` is `.cont e'` (con-leche folds the
step into its loop, `whnfLoopI`, so that its continuation call is the loop's
own tail call; the twin returns the step, as the Rust does). -/
def whnfStep (r : CoreFnsA) (fe : IFEnv) (depth : Nat) (e : EIdx) :
    AM WhnfStep := do
  let e₁ ← r.whnfCore false depth e
  match ← reduceNat r fe false depth e₁ with
  | some e₂ => if e₂.tag == ETag.lit then pure (.done e₂) else pure (.cont e₂)
  | none =>
    match ← unfoldDefinition fe false e₁ with
    | some e₂ => pure (.cont e₂)
    | none => pure (.done e₁)

/-- con-leche: ConLeche/Kernel/Core.lean:1129-1135 whnfBody
con-leche: ConLeche/Cached/CoreC.lean:1914-1932 whnfLoopI — the reduction loop:
iterate `whnfStep` on its own step budget, so the whole chain costs one knot
level however many steps it takes, in constant native stack. -/
def whnfLoop (r : CoreFnsA) (fe : IFEnv) (depth : Nat) : Nat → EIdx → AM EIdx
  | 0, _ => fail (.internal "fuel exhausted: whnf loop")
  | n + 1, e => do
    match ← whnfStep r fe depth e with
    | .done v => pure v
    | .cont e' => whnfLoop r fe depth n e'

/-- con-leche: ConLeche/Kernel/Core.lean:1129-1135 whnfBody — the reduction
loop's body: run `whnfLoop` at its own step budget. -/
def whnfBody (r : CoreFnsA) (fe : IFEnv) : Nat → EIdx → AM EIdx :=
  fun depth e => whnfLoop r fe depth whnfLoopFuel e

/-- con-leche: ConLeche/Cached/CoreC.lean:1914-1932 whnfLoopI — δ in the loop that looks for loops (an
operation's argument can have specialised the first recursor). -/
def deltaIn (r : CoreFnsA) (fe : IFEnv) (depth : Nat) (e : EIdx) : AM (Option EIdx) := do
  if ← hasSpecs then unfoldLoop r fe depth false e else unfoldDefinition fe false e

/-- con-leche: ConLeche/Cached/CoreC.lean:1914-1932 whnfLoopI — one iteration of the reduction loop
that looks for loops and runs them specialised. -/
def whnfStepIn (r : CoreFnsA) (fe : IFEnv) (depth : Nat) (e : EIdx) : AM WhnfStep := do
  let e₁ ← r.whnfCoreIn depth e
  let spd ← hasSpecs
  match ← reduceNat r fe spd depth e₁ with
  | some e₂ => if e₂.tag == ETag.lit then pure (.done e₂) else pure (.cont e₂)
  | none =>
    match ← deltaIn r fe depth e₁ with
    | some e₂ => pure (.cont e₂)
    | none => pure (.done e₁)

/-- con-leche: ConLeche/Cached/CoreC.lean:1914-1932 whnfLoopI — the reduction loop that runs loops
specialised. -/
def whnfLoopIn (r : CoreFnsA) (fe : IFEnv) (depth : Nat) : Nat → EIdx → AM EIdx
  | 0, _ => fail (.internal "fuel exhausted: whnf loop")
  | n + 1, e => do
    match ← whnfStepIn r fe depth e with
    | .done v => pure v
    | .cont e' => whnfLoopIn r fe depth n e'

/-- con-leche: ConLeche/Cached/CoreC.lean:1948-1950 whnfBodyI — in the loop. -/
def whnfBodyIn (r : CoreFnsA) (fe : IFEnv) (depth : Nat) (e : EIdx) : AM EIdx :=
  whnfLoopIn r fe depth whnfLoopFuel e

/-- con-leche: ConLeche/Cached/CoreC.lean:2849-2868 whnfInI — `whnf` inside its loop, past the memo: a term
that has left the loop before is asked for under the name it had there (`knownAs`), which the memo
knows. -/
def whnfInMiss (r : CoreFnsA) (fe : IFEnv) (depth : Nat) (e : EIdx) : AM EIdx := do
  match ← knownAs e with
  | some e' => r.whnfIn depth e'
  | none => whnfBodyIn r fe depth e

/-- con-leche: ConLeche/Cached/CoreC.lean:1934-1945 whnfRuleLoopI — **`whnf`'s loop on a body** that is
stored: the rule of a specialised recursor or the value of a marker, reached with any number of
further arguments, which the loop cannot see.  Its steps are those that do not depend on them: an operation
on literals at the head is left alone (its instance is computed, or unfolded). -/
def whnfRuleLoop (r : CoreFnsA) (fe : IFEnv) (depth : Nat) : Nat → EIdx → AM EIdx
  | 0, _ => fail (.internal "fuel exhausted: whnf loop")
  | n + 1, e => do
    let e₁ ← r.whnfCoreIn depth e
    match ← unfoldLoop r fe depth true e₁ with
    | some e₂ => whnfRuleLoop r fe depth n e₂
    | none => pure e₁

/-- con-leche: ConLeche/Cached/CoreC.lean:1934-1945 whnfRuleLoopI — at the loop's budget. -/
def whnfRuleBody (r : CoreFnsA) (fe : IFEnv) (depth : Nat) (e : EIdx) : AM EIdx :=
  whnfRuleLoop r fe depth whnfLoopFuel e

/-- con-leche: ConLeche/Cached/CoreC.lean:1952-1961 whnfEnterI — the loop's answer for a term from
outside: as the loop knows it, if it came from there. -/
def whnfEnter (r : CoreFnsA) (fe : IFEnv) (depth : Nat) (e : EIdx) : AM EIdx := do
  if ← hasSpecs then do
    let e' ← enterLoop e
    match ← loopWhnfCProbe e' with
    | some x => pure x
    | none => whnfBodyIn r fe depth e'
  else whnfBodyIn r fe depth e

/-- con-leche: ConLeche/Cached/CoreC.lean:1960-1971 whnfTopI — `whnf` through the loop: an answer that
is not `whnf`'s is computed again without specialisation; one that is leaves the loop. -/
def whnfThrough (r : CoreFnsA) (fe : IFEnv) (depth : Nat) (e : EIdx) : AM EIdx := do
  let w ← whnfEnter r fe depth e
  if ← hasSpecs then
    if ← isWhnfAnswer fe w then unspec w
    else whnfBody r fe depth e
  else pure w

/-- con-leche: ConLeche/Cached/CoreC.lean:1960-1971 whnfTopI — **`whnf` of a term outside the loop**.
A term with a loose bound variable (none that the checker builds) does not enter the loop, nor does
any where the configuration does not evaluate loops partially. -/
def whnfTop (r : CoreFnsA) (fe : IFEnv) (depth : Nat) (e : EIdx) : AM EIdx := do
  if (← get).pins.loopPartialEval then
    if ← isOpen e then whnfBody r fe depth e else whnfThrough r fe depth e
  else whnfBody r fe depth e

/-- con-leche: ConLeche/Cached/CoreC.lean:579-586 lookupInM — the memo of `whnf` inside its loop. -/
def whnfLookupIn (e : EIdx) : AM (Option EIdx) := do
  if ← isOpen e then openWhnfCProbe e
  else
    match ← loopWhnfCProbe e with
    | some x => pure (some x)
    | none => if ← mentionsSpec e then pure none else pure (← get).caches.whnfC[e]?

/-- con-leche: ConLeche/Cached/CoreC.lean:588-591 storeInM -/
def whnfStoreIn (e r : EIdx) : AM Unit := do
  if ← isOpen e then openWhnfCSet e r else loopWhnfCSet e r

/-- con-leche: ConLeche/Kernel/Core.lean:1137-1143 ensureSort — ensure `e`
(the type of some expression) is a sort, returning its level. -/
def ensureSort (r : CoreFnsA) (_fe : IFEnv) (depth : Nat) (e : EIdx) :
    AM LIdx := do
  let hh ← r.whnf depth e
  if hh.tag == ETag.sort then
    match ← view hh with
    | .sort u => pure u
    | _ => fail (.invalid "expected a sort")
  else fail (.invalid "expected a sort")

/-- con-leche: ConLeche/Kernel/Core.lean:1145-1159 checkGuardRows
con-leche: ConLeche/Cached/CoreC.lean:1980-1992 checkGuardRowsI
**The rows of a projection's guard** (official `infer_proj`'s `is_prop`
tests): each row's term, inferred at the io grade at its own depth and
head-normalized, has a sort that is zero wherever `guardSort` is
(`Level.zeroWhereZero`, on the levels read back).  The list recursion is an
index recursion over the push-order rows. -/
def checkGuardRows (r : CoreFnsA) (guardSort : Level) (rows : Array (Nat × EIdx))
    (i : Nat) : AM Unit := do
  if hi : i < rows.size then do
    let (d, dom) := rows[i]
    let t ← r.inferIO d dom
    let w ← r.whnf d t
    if w.tag == ETag.sort then
      match ← viewSort w with
      | none => failDanglingE
      | some u => do
        let ul ← readLevelM u
        if Level.zeroWhereZero guardSort ul then checkGuardRows r guardSort rows (i + 1)
        else fail (.invalid "projection from a propositional structure must be a proposition")
    else fail (.invalid "expected a sort")
  else pure ()
termination_by rows.size - i

/-- con-leche: ConLeche/Kernel/Core.lean:1161-1177 projGuardSort
con-leche: ConLeche/Cached/CoreC.lean:1994-2004 projGuardSortI
**The sort a projection's rows answer to**, at this use: `none` where the
guard has nothing to ask.  A stored type that ends in a sort answers at once
(`Prop` asks for propositions, any other sort nothing); otherwise the sort is
walked to at the use's levels (`formerSortLoop`): never zero asks nothing, a
sort that may be zero is the guard sort, and no sort at all is a reject.  The
level is read back (deviation 4). -/
def projGuardSort (r : CoreFnsA) (cvT : IConstantVal) (caps : IIndCaps)
    (us : LsIdx) : AM (Option Level) := do
  match ← formerResSort cvT.type with
  | some s => do
    let sl ← readLevelM s
    pure (if sl.isAlwaysZero then some .zero else none)
  | none => do
    let ty ← instLPFast coreWalkFuel cvT.levelParams us cvT.type
    match ← formerSortLoop r 0 (caps.nparams + caps.nIdx) ty with
    | some s => do
      let sl ← readLevelM s
      pure (if (Level.zeronessOf sl).isNever then none else some sl)
    | none => fail (.invalid "projection from a structure whose type reaches no sort")

/-- con-leche: ConLeche/Kernel/CoreDefs.lean:1399-1409 openPisAtFvars — open
the first `n` `∀`-binders at fresh free variables `0..n-1` (each fvar's type
is the binder domain, instantiated with the earlier fvars).  Structural on
`n`, so no fuel of its own. -/
def openPisAtFvars : Nat → EIdx → Nat → AM (Option (List EIdx × EIdx))
  | 0, e, _ => pure (some ([], e))
  | n + 1, h, i => do
    if h.tag == ETag.forallE then
      match ← view h with
      | .forallE dom body => do
        let fv ← internE (.fvar i dom)
        let b ← instantiate1Fast coreWalkFuel body fv 0
        match ← openPisAtFvars n b (i + 1) with
        | some (fvs, e) => pure (some (fv :: fvs, e))
        | none => pure none
      | _ => pure none
    else pure none

/-- con-leche: ConLeche/Cached/ExprOpsC.lean:2365-2380 openPisRawGoC — the
one-pass opening loop, the residual left raw: `acc` holds the already-created
fvars, innermost binder LAST (the push order `instantiateListFast` reads), and
each domain is instantiated by them in one `instantiateList` pass, where
`openPisAtFvars` re-instantiates the whole remaining body at every binder.
Returns the fvars, the substitution they make and the raw residual. -/
def openPisRawGo (acc : Array EIdx) :
    Nat → EIdx → Nat → AM (Option (List EIdx × Array EIdx × EIdx))
  | 0, e, _ => pure (some ([], acc, e))
  | n + 1, h, i => do
    if h.tag == ETag.forallE then
      match ← view h with
      | .forallE dom body => do
        let d ← instantiateListFast coreWalkFuel dom acc 0
        let fv ← internE (.fvar i d)
        match ← openPisRawGo (acc.push fv) n body (i + 1) with
        | some (fvs, acc', e) => pure (some (fv :: fvs, acc', e))
        | none => pure none
      | _ => pure none
    else pure none

/-- con-leche: ConLeche/Cached/ExprOpsC.lean:2382-2389 openPisAtFvarsGoC
con-leche: ConLeche/Cached/ExprOpsC.lean:2391-2399 openPisAtFvarsC
The one-pass `openPisAtFvars`: the raw opening, then the residual in one
`instantiateList` pass.  No fallback: instantiating at free variables never
makes a binder appear, so where the one pass finds no `∀` the sequential
opening finds none either. -/
def openPisAtFvarsF (n : Nat) (e : EIdx) (i : Nat) :
    AM (Option (List EIdx × EIdx)) := do
  match ← openPisRawGo #[] n e i with
  | some (fvs, acc, r) => pure (some (fvs, ← instantiateListFast coreWalkFuel r acc 0))
  | none => pure none

/-- con-leche: ConLeche/Cached/ExprOpsC.lean:1800-1813 hasLooseBVarInP
con-leche: ConLeche/Cached/ExprOpsC.lean:1829-1882 hasLooseBVarInXP
Does a loose bound variable of index `d ..< d + w` occur in `e`?  Read only:
no node is built.  The packed-bound cutoff (`bvarB ≤ d`: no loose variable at
or above `d`) at every node; under a binder the window moves up by one.  The
memo is `hasLooseBVarBGo`'s, keyed by the node and the window's base (`w` is
fixed for the walk). -/
def hasLooseBVarInGo (memo : Std.HashMap (EIdx × Nat) Bool) (w d : Nat) :
    Nat → EIdx → AM (Bool × Std.HashMap (EIdx × Nat) Bool)
  | 0, _ => fail (.internal "fuel exhausted: hasLooseBVarIn")
  | fuel + 1, h => do
    let bb ← bvarB fuel h
    if bb ≤ d then pure (false, memo) else
    match ← view h with
    | .bvar j => pure (decide (d ≤ j) && decide (j - d < w), memo)
    | .fvar _ _ => pure (false, memo)
    | .sort _ => pure (false, memo)
    | .const _ _ => pure (false, memo)
    | .lit _ => pure (false, memo)
    | v =>
      match memo[(h, d)]? with
      | some r => pure (r, memo)
      | none => do
        let r ← match v with
          | .app f a => do
            match ← hasLooseBVarInGo memo w d fuel f with
            | (true, memo) => pure (true, memo)
            | (false, memo) => hasLooseBVarInGo memo w d fuel a
          | .lam ty b => do
            match ← hasLooseBVarInGo memo w d fuel ty with
            | (true, memo) => pure (true, memo)
            | (false, memo) => hasLooseBVarInGo memo w (d + 1) fuel b
          | .forallE ty b => do
            match ← hasLooseBVarInGo memo w d fuel ty with
            | (true, memo) => pure (true, memo)
            | (false, memo) => hasLooseBVarInGo memo w (d + 1) fuel b
          | .letE t v b => do
            match ← hasLooseBVarInGo memo w d fuel t with
            | (true, memo) => pure (true, memo)
            | (false, memo) => do
              match ← hasLooseBVarInGo memo w d fuel v with
              | (true, memo) => pure (true, memo)
              | (false, memo) => hasLooseBVarInGo memo w (d + 1) fuel b
          | .proj _ _ sub => hasLooseBVarInGo memo w d fuel sub
          | _ => pure (false, memo)
        pure (hasLooseBVarBIns h d r)

/-- con-leche: ConLeche/Cached/ExprOpsC.lean:1884-1888 hasLooseBVarInC
The window query (one memoized DAG walk); an empty window asks nothing. -/
def hasLooseBVarIn (d w : Nat) (e : EIdx) : AM Bool := do
  if w == 0 then pure false
  else pure (← hasLooseBVarInGo ∅ w d coreWalkFuel e).1

/-- con-leche: ConLeche/Kernel/CoreDefs.lean:1446-1453 structUsedLater
**Field `j` is used by a later field** — the official `infer_proj`'s
`has_loose_bvars(binding_body(r))` at step `j`. -/
def structUsedLater (cty : EIdx) (nP j : Nat) : AM Bool := do
  match ← stripPis (nP + j + 1) cty with
  | some (_, rest) => hasLooseBVarBFast 0 rest
  | none => pure false


/-- con-leche: ConLeche/Kernel/CoreDefs.lean:1455-1473 projGuardRowsGo
con-leche: ConLeche/Cached/ExprOpsC.lean:2450-2461 projGuardRowsGoC — **the
rows of a projection's guard: the field loop of the official `infer_proj`.**
`h` is the constructor telescope with its parameters and every field before the
current one opened, the current field's variable at depth `d`; `k` fields
remain before the projected one.  A field the rest of the telescope uses is a
row (its domain at depth `d`) and is opened at its variable; one it does not
use is stepped over.  The projected field's domain is the last row.  `none`
where the telescope binds too few fields.  The cited list is built front to
back, here as an accumulator in push order. -/
def projGuardRowsGo : Nat → Nat → EIdx → Array (Nat × EIdx) → AM (Option (Array (Nat × EIdx)))
  | k, d, h, out => do
    if h.tag == ETag.forallE then
      match ← view h with
      | .forallE dom body =>
        match k with
        | 0 => pure (some (out.push (d, dom)))
        | k + 1 =>
          if ← hasLooseBVarBFast 0 body then do
            let fv ← internE (.fvar d dom)
            let b2 ← instantiate1Fast coreWalkFuel body fv 0
            projGuardRowsGo k (d + 1) b2 (out.push (d, dom))
          else projGuardRowsGo k (d + 1) body out
      | _ => pure none
    else pure none

/-- con-leche: ConLeche/Cached/ExprOpsC.lean:2463-2475 projGuardFastC —
**the projection guard's fast case**, on the RAW field telescope (the
parameters not substituted): `some` the projected field's raw domain where no
field's type up to the projected one, and nothing after it, mentions a field
before it — then no earlier field is used and the projected field's domain is
the one row.  `none` otherwise, and where the telescope binds too few fields.
`j` counts the fields passed; every query is the read-only window query
`hasLooseBVarIn` over the fields, the parameters above it. -/
def projGuardFast : Nat → Nat → EIdx → AM (Option EIdx)
  | k, j, h => do
    if h.tag == ETag.forallE then
      match ← view h with
      | .forallE dom body =>
        match k with
        | 0 => if ← hasLooseBVarIn 0 j h then pure none else pure (some dom)
        | k + 1 =>
          if ← hasLooseBVarIn 0 j dom then pure none
          else projGuardFast k (j + 1) body
      | _ => pure none
    else pure none

/-- con-leche: ConLeche/Cached/ExprOpsC.lean:2477-2492 projGuardRowsC — the
rows past the parameters' raw opening: the fast case, its one domain
substituted, else the substituted residual stepped. -/
def projGuardRowsAt (entry : IProjEntry) (acc : Array EIdx) (r : EIdx) :
    AM (Option (Array (Nat × EIdx))) := do
  match ← projGuardFast entry.idx 0 r with
  | some dom => do
    let d ← instantiateListFast coreWalkFuel dom acc entry.idx
    pure (some (#[] |>.push (entry.numParams + entry.idx, d)))
  | none => do
    let r2 ← instantiateListFast coreWalkFuel r acc 0
    projGuardRowsGo entry.idx entry.numParams r2 #[]

/-- con-leche: ConLeche/Kernel/CoreDefs.lean:1475-1493 projGuardRows
con-leche: ConLeche/Cached/ExprOpsC.lean:2477-2492 projGuardRowsC
con-leche: ConLeche/Cached/CoreC.lean:2006-2017 checkProjRowsI
**What a `.proj` use on a structure that may be a proposition must show**:
the domains, at the use's level instantiation and at the constructor
telescope's own variables, that must be propositions.  `none` where the
stored constructor does not bind what the entry says.  The executed shape is
the cached twin's: the constructor's type at the use's levels through the
per-declaration memo (`constTyAt`), its parameters opened with the residual
left raw (`openPisRawGo`).  Where no field before the projected one is
mentioned after it (`projGuardFast`), the one row is the projected field's
domain, its parameters substituted — the rest of the telescope is read, not
rebuilt.  Otherwise the residual is substituted and its fields stepped
(`projGuardRowsGo`). -/
def projGuardRows (fe : IFEnv) (entry : IProjEntry) (us : LsIdx) :
    AM (Option (Array (Nat × EIdx))) := do
  match fe.find? entry.ctor with
  | some ci => do
    let cv := ci.toConstantVal
    let cty ← constTyAt cv us
    match ← openPisRawGo #[] entry.numParams cty 0 with
    | some (_, acc, r) => projGuardRowsAt entry acc r
    | none => pure none
  | none => pure none

/-- con-leche: ConLeche/Kernel/Core.lean:1179-1192 checkProjGuard
con-leche: ConLeche/Cached/CoreC.lean:2019-2031 checkProjGuardI
con-leche: ConLeche/Cached/CoreC.lean:2006-2017 checkProjRowsI
**The official `infer_proj` restriction** at this use (con-leche task #480),
computed here from the stored structure and constructor types; nothing about
it is stored.  The rows are inferred at the io grade in every body, as
official's `infer_type` inside `is_prop`. -/
def checkProjGuard (r : CoreFnsA) (fe : IFEnv) (entry : IProjEntry) (us : LsIdx) :
    AM Unit := do
  match fe.find? entry.structName with
  | some (.indInfo cvT caps) => do
    match ← projGuardSort r cvT caps us with
    | none => pure ()
    | some gs =>
      match ← projGuardRows fe entry us with
      | some rows => checkGuardRows r gs rows 0
      | none => fail (.invalid "projection from a propositional structure must be a proposition")
  | _ => fail (.invalid "projection from a propositional structure must be a proposition")

/-- con-leche: ConLeche/Kernel/Core.lean:1202-1313 inferBody — the λ clause's
result, `.forallE ty (bt.abstract1 depth)`.  con-leche writes it once at
the end of a clause with three exits; the arena names it, so the three exits
share one spelling and no arm is duplicated (DESIGN §8.4's Rust shape). -/
def inferLamResult (ty bt : EIdx) (depth : Nat) : AM EIdx := do
  let ab ← abstract1Fast coreWalkFuel bt depth 0
  internForallEE ty ab

/-! ### The binder telescopes

DESIGN §8.6 items 11 and 12.  con-leche's cached tier keeps four
binder-telescope loops that its PURE tier writes as per-binder chains, and
`ConLeche/Verify/BinderLoop.lean` proves all four sound against the chained
bodies; `Verify/Cached/BinderLoopC.lean` relates the cached spelling to those
pure mirrors walk by walk.  A loop peels the whole chain, opens every domain
against the free variables it has introduced in ONE `instantiateList`, and
rebuilds outward with `abstractRange` — where the chain paid one
`instantiate1` per binder per domain and one `abstract1` per binder on the way
out.

The stack is an `Array` pushed outermost-first and consumed by a count
counting down, where con-leche conses a `List` innermost-first and consumes
its head: the same entries in the same order, and `stk[j]`'s index IS
con-leche's `j`.  `fvs` is a push-order `Array` read by `instantiateList` from
the end, which is the same convention the batched β already uses. -/

/-- con-leche: ConLeche/Cached/StateC.lean:411-415 peelFuel — the telescope
loops' own step budget.  con-leche's note says the peel fuel is semantically
transparent: on exhaustion the leaf phase hands the residual chain back to the
knot, which is the chained spec's next step. -/
def peelFuel : Nat := 16777216

/-- con-leche: ConLeche/Cached/CoreC.lean:429-440 inferLamsOutI — the λ
loop's OUTWARD rebuild: `abstractRange` closes each stored domain over the `j`
free variables below it and the ∀ node is rebuilt, innermost binder first. -/
def inferLamsOut (d : Nat) (stk : Array EIdx) (n : Nat) (cur : EIdx) :
    AM EIdx := do
  if n = 0 then pure cur
  else do
    let j := n - 1
    let tyAbs ← abstractRangeFast coreWalkFuel stk[j]! d j 0
    let nd ← internForallEE tyAbs cur
    inferLamsOut d stk j nd
termination_by n

/-- con-leche: ConLeche/Cached/CoreC.lean:2051-2064 inferLamsLeafI — the λ
loop's LEAF: open the residual body against every free variable at once,
infer it, and hand the outward rebuild its starting point. The cited function's `io` flag is
which slot `r.infer` is here (`CoreFnsA.ioView`). -/
def inferLamsLeaf (r : CoreFnsA) (d : Nat) (t : EIdx) (k : Nat)
    (fvs : Array EIdx) (stk : Array EIdx) : AM EIdx := do
  let ob ← instantiateListFast coreWalkFuel t fvs 0
  let bt ← r.infer (d + k) ob
  let cur ← abstractRangeFast coreWalkFuel bt d k 0
  inferLamsOut d stk stk.size cur

/-- con-leche: ConLeche/Cached/CoreC.lean:2066-2086 inferLamsI — the
λ-telescope inference loop: peel a consecutive run of λ binders, opening each
domain against the free variables introduced so far and checking that it is a
type, then hand the residual to the leaf. The cited function's `io` flag is
which slot `r.infer` is here (`CoreFnsA.ioView`). -/
def inferLams (r : CoreFnsA) (d : Nat) :
    Nat → EIdx → Nat → Array EIdx → Array EIdx → AM EIdx
  | 0, t, k, fvs, stk => inferLamsLeaf r d t k fvs stk
  | peel + 1, t, k, fvs, stk => do
    -- The peel's test is a tag read off the handle word and the binder
    -- PROJECTION (task #97-P6-10).
    if t.tag != ETag.lam then inferLamsLeaf r d t k fvs stk
    else
      match ← viewBind t with
      | none => failDanglingE
      | some (ty, body) => do
        let tyo ← instantiateListFast coreWalkFuel ty fvs 0
        let tty ← r.infer (d + k) tyo
        let w ← r.whnf (d + k) tty
        -- The codomain sort's LEVEL is not used — the `.lam` case wants only
        -- that the type's whnf IS a sort, which the handle's own tag says;
        -- the node is not read (as the port's `infer_lams`, task #119).
        if w.tag == ETag.sort then do
          let fv ← internFVarE (d + k) tyo
          inferLams r d peel body (k + 1) (fvs.push fv) (stk.push tyo)
        else fail (.invalid "expected a sort")

/-- con-leche: ConLeche/Cached/CoreC.lean:442-453 inferPisOutI — the ∀
loop's outward `imax` fold, innermost binder first (con-leche's task #272:
the fold reads no per-node datum). -/
def inferPisOut (stk : Array LIdx) (n : Nat) (v : LIdx) : AM LIdx := do
  if n = 0 then pure v
  else do
    let j := n - 1
    let v2 ← internLNode (.imax stk[j]! v)
    inferPisOut stk j v2
termination_by n

/-- con-leche: ConLeche/Cached/CoreC.lean:2088-2099 inferPisLeafI — the ∀
loop's LEAF: open the residual codomain against every free variable at once,
infer its sort and fold `imax` outward. The cited function's `io` flag is
which slot `r.infer` is here (`CoreFnsA.ioView`). -/
def inferPisLeaf (r : CoreFnsA) (fe : IFEnv) (d : Nat)
    (t : EIdx) (k : Nat) (fvs : Array EIdx) (stk : Array LIdx) :
    AM EIdx := do
  let ob ← instantiateListFast coreWalkFuel t fvs 0
  let bt ← r.infer (d + k) ob
  let v ← ensureSort r fe (d + k) bt
  let iv ← inferPisOut stk stk.size v
  internSortE iv

/-- con-leche: ConLeche/Cached/CoreC.lean:2101-2122 inferPisI — the
∀-telescope inference loop, `inferLams`' twin: peel the chain, open each
domain in bulk, and stack the binder's SORT (for the `imax` fold). The cited function's `io` flag is
which slot `r.infer` is here (`CoreFnsA.ioView`). -/
def inferPis (r : CoreFnsA) (fe : IFEnv) (d : Nat) :
    Nat → EIdx → Nat → Array EIdx → Array LIdx → AM EIdx
  | 0, t, k, fvs, stk => inferPisLeaf r fe d t k fvs stk
  | peel + 1, t, k, fvs, stk => do
    if t.tag != ETag.forallE then inferPisLeaf r fe d t k fvs stk
    else
      match ← viewBind t with
      | none => failDanglingE
      | some (ty, body) => do
        let tyo ← instantiateListFast coreWalkFuel ty fvs 0
        let tty ← r.infer (d + k) tyo
        let w ← r.whnf (d + k) tty
        if w.tag == ETag.sort then
          match ← viewSort w with
          | none => failDanglingE
          | some u => do
            let fv ← internFVarE (d + k) tyo
            inferPis r fe d peel body (k + 1) (fvs.push fv) (stk.push u)
        else fail (.invalid "expected a sort")

/-- con-leche: ConLeche/Cached/CoreC.lean:2124-2236 inferBodyI — the `.lam`
clause: the binder's own domain is checked to be a type here (which is why the
loop starts at `k = 1` with one free variable and a one-entry stack), and the
rest of the λ-chain is peeled by `inferLams`. -/
def inferLam (r : CoreFnsA) (depth : Nat) (ty body : EIdx) : AM EIdx := do
  let tty ← r.infer depth ty
  let w ← r.whnf depth tty
  if w.tag == ETag.sort then do
    let fv ← internFVarE depth ty
    inferLams r depth peelFuel body 1 #[fv] #[ty]
  else fail (.invalid "expected a sort")

/-- con-leche: ConLeche/Cached/CoreC.lean:2124-2236 inferBodyI — the
`.forallE` clause, `inferLam`'s twin. -/
def inferForall (r : CoreFnsA) (fe : IFEnv) (depth : Nat)
    (ty body : EIdx) : AM EIdx := do
  let tty ← r.infer depth ty
  let w ← r.whnf depth tty
  if w.tag == ETag.sort then
    match ← viewSort w with
    | none => failDanglingE
    | some u => do
      let fv ← internFVarE depth ty
      inferPis r fe depth peelFuel body 1 #[fv] #[u]
  else fail (.invalid "expected a sort")

/-! ### The application spine's inference

con-leche's own CACHED-tier clauses `Cached/CoreC.lean` `inferSpineI`
and `inferSpineIOI` (task #97-P6-9).  The spec-shaped `.app` clause
infers the type of every PREFIX of the spine and `whnf`s it, which is `O(n²)`
node work down a long application; these walk the head's type once and carry
the pending substitutions in an accumulator, opening each domain in ONE
`instantiateList`.  The bridge cites `Verify/BetaSpine.lean:1566
inferSpine_sound` and `:1576 inferSpine_sound_body`.

The `whnf` re-entry at a non-∀ head is where the chained clause's own `whnf`
sits, and it RESETS the accumulator, because the reduct is already the opened
type. -/

/-- con-leche: ConLeche/Kernel/Core.lean:1194-1200 defeqArg
con-leche: ConLeche/Cached/CoreC.lean:1857-1860 defeqArgI — **the argument check
of a full-grade application** (official `infer_app`): the type of an
`eagerReduce _ _` argument is compared with the domain in the eager tower
(`CoreFnsA.defeqE`), every other argument's in the knot's own. -/
def defeqArg (r : CoreFnsA) (depth : Nat) (a ta ty : EIdx) : AM Bool := do
  if ← isEagerReduce a then r.defeqE depth ta ty else r.defeq depth ta ty

/-- con-leche: ConLeche/Cached/CoreC.lean:1862-1891 inferSpineI — walk the
head's type down the argument vector at the FULL grade. The cited function's `io` flag is
which slot `r.infer` is here (`CoreFnsA.ioView`). -/
def inferSpine (r : CoreFnsA) (fe : IFEnv) (depth : Nat)
    (ty : EIdx) (acc : Array EIdx) (args : Array EIdx) (i : Nat) : AM EIdx := do
  if hi : i < args.size then do
    let a := args[i]
    if ty.tag == ETag.forallE then
      match ← viewBind ty with
      | none => failDanglingE
      | some (dom, body) => do
        let dom2 ← instantiateListFast coreWalkFuel dom acc 0
        let ta ← r.infer depth a
        if !(← defeqArg r depth a ta dom2) then
          fail (.invalid "application type mismatch")
        else inferSpine r fe depth body (acc.push a) args (i + 1)
    else do
      let ty2 ← instantiateListFast coreWalkFuel ty acc 0
      let w ← r.whnf depth ty2
      if w.tag == ETag.forallE then
        match ← viewBind w with
        | none => failDanglingE
        | some (dom, body) => do
          let ta ← r.infer depth a
          if !(← defeqArg r depth a ta dom) then
            fail (.invalid "application type mismatch")
          else inferSpine r fe depth body #[a] args (i + 1)
      else fail (.invalid "function expected")
  else instantiateListFast coreWalkFuel ty acc 0
termination_by args.size - i

/-- con-leche: ConLeche/Cached/CoreC.lean:2124-2236 inferBodyI — the `.app`
clause: the head is inferred ONCE and the whole argument vector is run through
`inferSpine`. -/
def inferApp (r : CoreFnsA) (fe : IFEnv) (depth : Nat)
    (e : EIdx) : AM EIdx := do
  let hv ← headAndArgs e
  let tf ← r.infer depth hv.1
  inferSpine r fe depth tf #[] hv.2 0

/-- con-leche: ConLeche/Cached/CoreC.lean:1893-1912 inferSpineIOI — the io
lane's spine walk, official's `infer_only`: the head's type is walked through
the arguments with no argument inference and no domain comparison
(con-leche's tasks #342, #346). -/
def inferSpineIO (r : CoreFnsA) (fe : IFEnv) (depth : Nat)
    (ty : EIdx) (acc : Array EIdx) (args : Array EIdx) (i : Nat) : AM EIdx := do
  if hi : i < args.size then do
    let a := args[i]
    if ty.tag == ETag.forallE then
      match ← viewBind ty with
      | none => failDanglingE
      | some (_, body) => inferSpineIO r fe depth body (acc.push a) args (i + 1)
    else do
      let ty2 ← instantiateListFast coreWalkFuel ty acc 0
      let w ← r.whnf depth ty2
      if w.tag == ETag.forallE then
        match ← viewBind w with
        | none => failDanglingE
        | some (_, body) => inferSpineIO r fe depth body #[a] args (i + 1)
      else fail (.invalid "function expected")
  else instantiateListFast coreWalkFuel ty acc 0
termination_by args.size - i

/-- con-leche: ConLeche/Cached/CoreC.lean:2238-2287 inferBodyIOI — the io
lane's `.app` clause. -/
def inferAppIOAt (r : CoreFnsA) (fe : IFEnv) (depth : Nat)
    (e : EIdx) : AM EIdx := do
  let hv ← headAndArgs e
  let tf ← r.infer depth hv.1
  inferSpineIO r fe depth tf #[] hv.2 0

/-- con-leche: ConLeche/Cached/CoreC.lean:2124-2236 inferBodyI — the `.proj`
clause, shared by `inferBody` and `inferBodyIO` (con-leche's `inferBodyIOI`
dispatches its `.proj` to `inferBodyI`'s): the subject type's head must be the
node's structure at the table's arity (official `infer_proj`; these guards are
the retired annotate pass's, con-leche's task #342 L-CK), the projection's
guard holds at this use (`checkProjGuard`), and a miss is `projMissError`'s
verdict. -/
def inferProj (r : CoreFnsA) (fe : IFEnv) (depth : Nat) (sn : NIdx) (i : Nat)
    (pe : EIdx) : AM EIdx := do
  let te ← r.whnf depth (← r.infer depth pe)
  let hh ← getAppFn coreWalkFuel te
  if hh.tag == ETag.const then
    match ← view hh with
    | .const T us => do
      match fe.findProj? T i with
      | some entry => do
        let targs ← getAppArgs coreWalkFuel te
        if T != sn then
          fail (.invalid "invalid projection: the node names another structure")
        else if targs.length != entry.numParams then
          fail (.invalid "projection parameter mismatch")
        else
          match ← viewLsLen us with
          | none => failDanglingLs
          | some usl =>
          if usl = entry.levelParams.length then do
            checkProjGuard r fe entry us
            entry.typeAt us targs pe
          else fail (.notImplemented "projection without a native entry")
      | none => do
        let hasTable := (fe.findTable? T).isSome
        let targs ← getAppArgs coreWalkFuel te
        fail (projMissError fe hasTable T sn i targs.length)
    | _ => failDanglingE
  else fail (.invalid "invalid projection: not a structure-like type, or no such field")

/-- con-leche: ConLeche/Kernel/Core.lean:1202-1313 inferBody — the inference
body.  The `.const` clause reads the stored type through `constTyAt`, so a
constant inferred twice at the same levels pays the level substitution
once. -/
def inferBody (r : CoreFnsA) (fe : IFEnv) :
    Nat → EIdx → AM EIdx :=
  fun depth e => do
    match ← view e with
    | .sort u => do
      let su ← internLNode (.succ u)
      internE (.sort su)
    | .fvar idx ty =>
      -- scope check at the leaf of a traversal that happens anyway
      if idx < depth then pure ty
      else fail (.invalid "free variable out of scope")
    | .const n us => do
      match fe.find? n with
      | none => do
        let err ← unknownConstError n
        fail err
      | some ci => do
        let cv := ci.toConstantVal
        let usl ← viewLs us
        if usl.length != cv.levelParams.length then do
          fail (.invalid "incorrect number of universe levels")
        else constTyAt cv us
    | .lit (.natVal n) => do
      if fe.natLit then do
        -- a numeral entering the checker is bounded by the run's maximum
        -- `Nat` size (con-leche's cached `inferBodyI`, official `infer_lit`)
        if ← natSizeRefused n then
          fail (.invalid "the kernel refused a `Nat` numeral because its size exceeds the maximum; raise it with --max-nat-size")
        else do
          let nn ← pinNat
          constE nn
      else fail (.invalid "Nat literal without the Nat basis declarations")
    -- `String` where the literal's constants are stored and `String` is the
    -- structure it is a value of (`strTableOk`), else a decline
    | .lit (.strVal _) => do
      let ok ← if fe.strLit then strTableOk fe else pure false
      if ok then do
        let sn ← pinString
        constE sn
      else fail (.notImplemented
        "string literals before the String support declarations")
    -- (lean4#16917) `ByteArray` where the literal's constants are stored
    -- (`byteLitStoredBy`) and `ByteArray` is the structure its projection
    -- reads (`byteTableOk`), else a decline
    | .lit (.byteArrayVal _) => do
      let ok ← if fe.byteLitStoredBy then byteTableOk fe else pure false
      if ok then do
        let bn ← pinByteArray
        constE bn
      else fail (.notImplemented
        "byte array literals before the ByteArray support declarations, or with a ByteArray that is not the structure ByteArray.mk (data : Array UInt8)")
    -- **The binder-telescope loops** (task #97-P6-12), con-leche's own
    -- `Cached/CoreC.lean` `inferBodyI`: the whole chain is peeled and
    -- opened in bulk rather than one binder at a time through the knot.
    | .forallE ty body => inferForall r fe depth ty body
    | .lam ty body => inferLam r depth ty body
    -- **The batched spine** (task #97-P6-9), con-leche's own
    -- `Cached/CoreC.lean` `inferBodyI`.
    | .app _ _ => inferApp r fe depth e
    | .proj sn i pe => inferProj r fe depth sn i pe
    | .letE ty v b => do
      -- official `infer_let` (con-leche's task #342): the `let`'s type is a
      -- type, the value's type matches it, then the body at the value
      let tty ← r.infer depth ty
      let _ ← ensureSort r fe depth tty
      let tv ← r.infer depth v
      if !(← r.defeq depth tv ty) then
        fail (.invalid "let value type mismatch")
      else do
        let ob ← instantiate1Fast coreWalkFuel b v 0
        r.infer depth ob
    | .bvar _ =>
      fail (.notImplemented "inferType beyond the supported fragment")

/-- con-leche: ConLeche/Kernel/Core.lean:1315-1412 inferBodyIO — **the io
inference body**, official's `infer_only`: `inferBody` with the application,
∀, λ and `let` clauses changed — no argument check (`inferSpineIO`), the
binder clauses chained, no domain-sort run at the λ, and a `let` infers its
body at its value with no check of the type or the value. -/
def inferBodyIO (r : CoreFnsA) (fe : IFEnv) :
    Nat → EIdx → AM EIdx :=
  fun depth e => do
    match ← view e with
    | .sort u => do
      let su ← internLNode (.succ u)
      internE (.sort su)
    | .fvar idx ty =>
      if idx < depth then pure ty
      else fail (.invalid "free variable out of scope")
    | .const n us => do
      match fe.find? n with
      | none => do
        let err ← unknownConstError n
        fail err
      | some ci => do
        let cv := ci.toConstantVal
        match ← viewLsLen us with
        | none => failDanglingLs
        | some usl =>
        if usl != cv.levelParams.length then do
          fail (.invalid "incorrect number of universe levels")
        else constTyAt cv us
    | .lit (.natVal n) => do
      if fe.natLit then do
        -- a numeral entering the checker is bounded by the run's maximum
        -- `Nat` size (con-leche's cached `inferBodyI`, official `infer_lit`)
        if ← natSizeRefused n then
          fail (.invalid "the kernel refused a `Nat` numeral because its size exceeds the maximum; raise it with --max-nat-size")
        else do
          let nn ← pinNat
          constE nn
      else fail (.invalid "Nat literal without the Nat basis declarations")
    -- `String` where the literal's constants are stored and `String` is the
    -- structure it is a value of (`strTableOk`), else a decline
    | .lit (.strVal _) => do
      let ok ← if fe.strLit then strTableOk fe else pure false
      if ok then do
        let sn ← pinString
        constE sn
      else fail (.notImplemented
        "string literals before the String support declarations")
    -- (lean4#16917) `ByteArray` where the literal's constants are stored
    -- (`byteLitStoredBy`) and `ByteArray` is the structure its projection
    -- reads (`byteTableOk`), else a decline
    | .lit (.byteArrayVal _) => do
      let ok ← if fe.byteLitStoredBy then byteTableOk fe else pure false
      if ok then do
        let bn ← pinByteArray
        constE bn
      else fail (.notImplemented
        "byte array literals before the ByteArray support declarations, or with a ByteArray that is not the structure ByteArray.mk (data : Array UInt8)")
    | .forallE ty body => do
      let hh ← r.whnf depth (← r.infer depth ty)
      if hh.tag == ETag.sort then
        match ← view hh with
        | .sort u => do
          let fv ← internE (.fvar depth ty)
          let ob ← instantiate1Fast coreWalkFuel body fv 0
          let v ← ensureSort r fe (depth + 1) (← r.infer (depth + 1) ob)
          let iu ← internLNode (.imax u v)
          internE (.sort iu)
        | _ => fail (.invalid "expected a sort")
      else fail (.invalid "expected a sort")
    | .lam ty body => do
      -- con-leche's task #168 stage 2: no domain-sort run at the io grade
      let fv ← internE (.fvar depth ty)
      let ob ← instantiate1Fast coreWalkFuel body fv 0
      let bt ← r.infer (depth + 1) ob
      inferLamResult ty bt depth
    -- **The batched spine at the io grade** (task #97-P6-9), con-leche's own
    -- `Cached/CoreC.lean` `inferBodyIOI`: no argument check
    -- (official's `infer_only`, con-leche's task #346).
    | .app _ _ => inferAppIOAt r fe depth e
    | .proj sn i pe => inferProj r fe depth sn i pe
    | .letE _ v b => do
      -- official `infer_let` at `infer_only`: the body at its value, no check
      -- of the type or the value (con-leche's task #342 R-C)
      let ob ← instantiate1Fast coreWalkFuel b v 0
      r.infer depth ob
    | .bvar _ =>
      fail (.notImplemented "inferType beyond the supported fragment")

/-! ## Definitional equality

con-leche's `Core.lean`:2373-2697. -/

/-- con-leche: ConLeche/Kernel/Core.lean:1414-1442 defeqSpine —
levels-and-spine congruence for two applications of the *same* stored
constant (the lazy delta same-head short-circuit, official's
`try_eq_const_app`).  The arguments are compared **last to first**, as
official `is_def_eq_args` walks `app_arg`/`app_fn` from the outermost
application inwards. -/
def defeqSpine (r : CoreFnsA) (fe : IFEnv) (depth : Nat) (a b : EIdx) :
    AM Bool := do
  let hh ← getAppFn coreWalkFuel a
  if hh.tag == ETag.const then
    match ← view hh with
    | .const n us =>
      let hh ← getAppFn coreWalkFuel b
      if hh.tag == ETag.const then
        match ← view hh with
        | .const n' us' => do
          let aa ← getAppArgs coreWalkFuel a
          let bb ← getAppArgs coreWalkFuel b
          if n = n' ∧ aa.length = bb.length then
            if ← lvlsEq? us us' then defEqList r fe depth aa.reverse bb.reverse
            else pure false
          else pure false
        | _ => pure false
      else pure false
    | _ => pure false
  else pure false

/-- con-leche: ConLeche/Kernel/Core.lean:1650-1683 lazyDeltaReduction — the
literal-acceleration guard: *both* sides free of free variables, mirroring
the official kernel's `lazy_delta_reduction`.  The arena reads the `O(1)`
eager per-node fvar range where the specification walks. -/
def defeqNoFvars (a b : EIdx) : AM Bool := do
  if ← hasFvarFast coreWalkFuel a then pure false
  else do
    let y ← hasFvarFast coreWalkFuel b
    pure !y

/-- con-leche: ConLeche/Kernel/Core.lean:1650-1683 lazyDeltaReduction — **the
literal fold's guard**: the eager flag (official
`m_eager_reduce`) or both sides free of free variables — official's
`(!has_fvar(t_n) && !has_fvar(s_n)) || m_eager_reduce`.  Under the flag the
sides are not walked. -/
def lazyFoldOk (eager : Bool) (a b : EIdx) : AM Bool := do
  if eager then pure true else defeqNoFvars a b

/-! ### The binder-telescope congruence -/

/-- con-leche: ConLeche/Kernel/Core.lean:1444-1447 bindersFuel — the
binder-telescope descent's own budget (`2^62`; `@[noinline]` for con-leche's
reason: a literal at or above `2^32` is parsed from its decimal string at
every use otherwise). -/
@[noinline] def bindersFuel : Nat := 4611686018427387904  -- 2^62

/-- con-leche: ConLeche/Kernel/Core.lean:1449-1456 defeqBindersInner
con-leche: ConLeche/Cached/CoreC.lean:2289-2298 defeqBindersInnerI — the
innermost level of `defeqBinders`: the opened bodies, and for two
λ-telescopes at the verified mode their FULL-grade types (the λ check). -/
def defeqBindersInner (mode : CheckMode) (r : CoreFnsA) (lam : Bool) (depth : Nat)
    (b₁ b₂ : EIdx) : AM Bool := do
  if !(← r.defeq (depth + 1) b₁ b₂) then pure false
  else if lam && mode.verifiedChecks then do
    let t₁ ← r.infer (depth + 1) b₁
    let t₂ ← r.infer (depth + 1) b₂
    r.defeq (depth + 1) t₁ t₂
  else pure true

/-- con-leche: ConLeche/Kernel/Core.lean:1458-1462 defeqDomain
con-leche: ConLeche/Cached/CoreC.lean:2300-2306 defeqDomainI — one level's
domains in `defeqBinders`: the same RAW domain handle is `true`; otherwise the
left domain, opened over the variables so far (`fvs`, push order) in one
`instantiateList`, against the opened right one `dom₂`. -/
def defeqDomain (r : CoreFnsA) (depth : Nat) (fvs : Array EIdx) (ty₁ ty₂ dom₂ : EIdx) :
    AM Bool := do
  if ty₁ == ty₂ then pure true
  else do
    let dom₁ ← instantiateListFast coreWalkFuel ty₁ fvs 0
    r.defeq depth dom₁ dom₂

/-- con-leche: ConLeche/Kernel/Core.lean:1464-1487 defeqBinders
con-leche: ConLeche/Cached/CoreC.lean:2308-2323 defeqBindersI —
**binder-telescope congruence** (the official kernel's `is_def_eq_binding`):
two ∀-telescopes (`lam = false`) or two λ-telescopes (`lam = true`) are peeled
together while both bodies are binders of that kind (`binderPair?`).  The
bodies stay RAW: `fvs` holds the variables of the levels above in push order
(outermost first, the specification's list reversed), and every opening is
one `instantiateList` over it.  Per level the right domain is opened (`dom₂`),
the domains are compared by `defeqDomain`, and the variable
`fvar depth dom₂` is pushed; at the innermost level both bodies are opened
once and compared by `defeqBindersInner`. -/
def defeqBinders (mode : CheckMode) (r : CoreFnsA) (lam : Bool) :
    Nat → Nat → Array EIdx → EIdx → EIdx → EIdx → EIdx → AM Bool
  | fuel, depth, fvs, ty₁, body₁, ty₂, body₂ => do
    let dom₂ ← instantiateListFast coreWalkFuel ty₂ fvs 0
    if !(← defeqDomain r depth fvs ty₁ ty₂ dom₂) then pure false
    else do
    let fv ← internFVarE depth dom₂
    match fuel with
    | 0 => do
      let b₁ ← instantiateListFast coreWalkFuel body₁ (fvs.push fv) 0
      let b₂ ← instantiateListFast coreWalkFuel body₂ (fvs.push fv) 0
      defeqBindersInner mode r lam depth b₁ b₂
    | fuel + 1 =>
      match ← binderPair? lam body₁ body₂ with
      | some (ty₁', body₁', ty₂', body₂') =>
        defeqBinders mode r lam fuel (depth + 1) (fvs.push fv) ty₁' body₁' ty₂' body₂'
      | none => do
        let b₁ ← instantiateListFast coreWalkFuel body₁ (fvs.push fv) 0
        let b₂ ← instantiateListFast coreWalkFuel body₂ (fvs.push fv) 0
        defeqBindersInner mode r lam depth b₁ b₂

/-- con-leche: ConLeche/Kernel/Core.lean:1489-1511 quickDefEq
con-leche: ConLeche/Cached/CoreC.lean:2325-2340 quickDefEqI — **the easy
cases** (the official kernel's `quick_is_def_eq`): the syntactic fast path,
and the pairs decided on the spot — two sorts, two literals, two `∀`s and two
`λ`s (binder-telescope congruence, `defeqBinders`).  `none` is
"not an easy case".  The pair match is on the two handles' TAGS first: only a
pair of equal tags among the four kinds is viewed. -/
def quickDefEq (mode : CheckMode) (r : CoreFnsA) (depth : Nat) (a b : EIdx) :
    AM (Option Bool) := do
  if a == b then pure (some true) else do
  let ta := a.tag
  if ta != b.tag then pure none
  else if ta == ETag.sort || ta == ETag.lit || ta == ETag.forallE ||
      ta == ETag.lam then
    match ← view a, ← view b with
    | .sort u, .sort v => do
      let ok ← lvlEq? u v
      pure (some ok)
    | .lit l₁, .lit l₂ => pure (some (l₁ == l₂))
    | .forallE ty₁ body₁, .forallE ty₂ body₂ => do
      let ok ← defeqBinders mode r false bindersFuel depth #[] ty₁ body₁ ty₂ body₂
      pure (some ok)
    | .lam ty₁ body₁, .lam ty₂ body₂ => do
      let ok ← defeqBinders mode r true bindersFuel depth #[] ty₁ body₁ ty₂ body₂
      pure (some ok)
    | _, _ => pure none
  else pure none

/-- con-leche: ConLeche/Kernel/Core.lean:1513-1517 Expr.isNatZero — `Nat.zero`
or the literal `0` (official `is_nat_zero`). -/
def isNatZero (e : EIdx) : AM Bool := do
  if e.tag == ETag.lit then
    match ← view e with
    | .lit (.natVal n) => pure (n == 0)
    | _ => pure false
  else if e.tag == ETag.const then
    match ← view e with
    | .const c us => do
      let el ← emptyLevels
      let nz ← pinNatZero
      pure (c == nz && us == el)
    | _ => pure false
  else pure false

/-- con-leche: ConLeche/Kernel/Core.lean:1519-1524 Expr.natPred? — the
predecessor of a successor form (official `is_nat_succ`): a nonzero literal
(its predecessor literal interned), or `Nat.succ x`. -/
def natPred? (e : EIdx) : AM (Option EIdx) := do
  if e.tag == ETag.lit then
    match ← view e with
    | .lit (.natVal (n + 1)) => do
      let l ← internE (.lit (.natVal n))
      pure (some l)
    | _ => pure none
  else if e.tag == ETag.app then
    match ← viewApp e with
    | none => failDanglingE
    | some (f, x) =>
      if f.tag == ETag.const then
        match ← view f with
        | .const c us => do
          let el ← emptyLevels
          let ns ← pinNatSucc
          if c == ns && us == el then pure (some x) else pure none
        | _ => pure none
      else pure none
  else pure none

/-- con-leche: ConLeche/Kernel/Core.lean:1526-1538 defeqOffset
con-leche: ConLeche/Cached/CoreC.lean:2342-2351 defeqOffsetI — **offsets**
(the official kernel's `is_def_eq_offset`): two zeros are equal, two
successor forms compare their predecessors; two literals are left to
`quickDefEq`.  (`Expr.isLit` is the tag test.)  The second side's
predecessor is only computed when the first has one, which is the pure
`match`'s verdict. -/
def defeqOffset (r : CoreFnsA) (depth : Nat) (a b : EIdx) : AM (Option Bool) := do
  if (← isNatZero a) && (← isNatZero b) then pure (some true)
  else if a.tag == ETag.lit && b.tag == ETag.lit then pure none
  else
    match ← natPred? a with
    | none => pure none
    | some x =>
      match ← natPred? b with
      | none => pure none
      | some y => do
        let ok ← r.defeq depth x y
        pure (some ok)

/-- con-leche: ConLeche/Kernel/Core.lean:1540-1544 Expr.headIsProj — is the
head of the application spine a projection? -/
def headIsProj (e : EIdx) : AM Bool := do
  let h ← getAppFn coreWalkFuel e
  pure (h.tag == ETag.proj)

/-- con-leche: ConLeche/Kernel/Core.lean:1546-1554 tryUnfoldProjApp
con-leche: ConLeche/Cached/CoreC.lean:2353-2359 tryUnfoldProjAppI — official
`try_unfold_proj_app`: a projection-headed term through the FULL `whnfCore`;
`some` whenever that changed it. -/
def tryUnfoldProjApp (r : CoreFnsA) (depth : Nat) (e : EIdx) :
    AM (Option EIdx) := do
  if ← headIsProj e then do
    let e' ← r.whnfCore false depth e
    if e' == e then pure none else pure (some e')
  else pure none

/-- con-leche: ConLeche/Kernel/Core.lean:1556-1563 DeltaStep — the outcome of
one lazy-delta step (official `reduction_status`), over handles. -/
inductive DeltaStepA where
  | cont (a b : EIdx)
  | eq
  | diff
  | unknown

/-- con-leche: ConLeche/Kernel/Core.lean:1565-1570 deltaQuick
con-leche: ConLeche/Cached/CoreC.lean:2361-2367 deltaQuickI — the end of a
lazy-delta step: `quickDefEq` on the new pair. -/
def deltaQuick (mode : CheckMode) (r : CoreFnsA) (depth : Nat) (a b : EIdx) :
    AM DeltaStepA := do
  match ← quickDefEq mode r depth a b with
  | some true => pure .eq
  | some false => pure .diff
  | none => pure (.cont a b)

/-- con-leche: ConLeche/Kernel/Core.lean:1572-1641 lazyDeltaStep
con-leche: ConLeche/Cached/CoreC.lean:2369-2423 lazyDeltaStepI — **one
lazy-delta step** (the official kernel's `lazy_delta_reduction_step`): unfold
the side with the greater height (both at equal hints, after the same-head
spine shortcut at equal *regular* hints), put the unfolded side through the
CHEAP `whnfCore`, and finish with `quickDefEq`; with one side unfoldable, a
string literal on the other side against a `String.ofList` application
expands to its old constructor form (`strOfListExpand`, task #662), else a
projection application on the other side is reduced instead.  (The Rust's
`lazy_delta_side` and `lazy_delta_side_proj` are the two one-sided arms'
rungs.) -/
def lazyDeltaStep (mode : CheckMode) (r : CoreFnsA) (fe : IFEnv) (depth : Nat)
    (a b : EIdx) : AM DeltaStepA := do
  let ua ← unfoldableHead fe a
  let ub ← unfoldableHead fe b
  match ua, ub with
  | false, false => pure .unknown
  | true, false =>
    match ← strOfListExpand fe b a with
    | some b₂ => deltaQuick mode r depth a b₂
    | none =>
    match ← tryUnfoldProjApp r depth b with
    | some b₂ => deltaQuick mode r depth a b₂
    | none =>
      match ← unfoldDefinition fe false a with
      | some a₂ => do
        let a₃ ← r.whnfCore true depth a₂
        deltaQuick mode r depth a₃ b
      | none => pure .unknown
  | false, true =>
    match ← strOfListExpand fe a b with
    | some a₂ => deltaQuick mode r depth a₂ b
    | none =>
    match ← tryUnfoldProjApp r depth a with
    | some a₂ => deltaQuick mode r depth a₂ b
    | none =>
      match ← unfoldDefinition fe false b with
      | some b₂ => do
        let b₃ ← r.whnfCore true depth b₂
        deltaQuick mode r depth a b₃
      | none => pure .unknown
  | true, true => do
    let ha ← headHint fe a
    let hb ← headHint fe b
    if ReducibilityHint.lt hb ha then
      match ← unfoldDefinition fe false a with
      | some a₂ => do
        let a₃ ← r.whnfCore true depth a₂
        deltaQuick mode r depth a₃ b
      | none => pure .unknown
    else if ReducibilityHint.lt ha hb then
      match ← unfoldDefinition fe false b with
      | some b₂ => do
        let b₃ ← r.whnfCore true depth b₂
        deltaQuick mode r depth a b₃
      | none => pure .unknown
    else do
      let sch ← sameConstHeads a b
      let sp ← if ReducibilityHint.sameRegular ha hb && sch then
          defeqSpine r fe depth a b else pure false
      if sp then pure .eq
      else
        match ← unfoldDefinition fe false a, ← unfoldDefinition fe false b with
        | some a₂, some b₂ => do
          let a₃ ← r.whnfCore true depth a₂
          let b₃ ← r.whnfCore true depth b₂
          deltaQuick mode r depth a₃ b₃
        | _, _ => pure .unknown

/-- con-leche: ConLeche/Kernel/Core.lean:1643-1648 LazyRes — the outcome of the
lazy-delta loop, over handles: a verdict, or the pair it got stuck on. -/
inductive LazyResA where
  | verdict (v : Bool)
  | unknown (a b : EIdx)

/-- con-leche: none — con-leche's loop is a `partial_fixpoint` without a budget (its task #684).  The step
budget of the two lazy-delta loops.  Exhaustion is an internal error, never a
verdict.  Effectively unbounded since con-leche task #330: `2^62`. -/
@[noinline] def defeqLoopFuel : Nat := 4611686018427387904  -- 2^62

/-- con-leche: ConLeche/Kernel/Core.lean:1650-1683 lazyDeltaReduction
con-leche: ConLeche/Cached/CoreC.lean:2425-2449 lazyDeltaReductionI — **the
lazy-delta loop** (the official kernel's `lazy_delta_reduction`): per
iteration the offset check, the fvar-guarded literal acceleration — whose
reduct restarts the comparison (`defeq`) — then one `lazyDeltaStep`, each
unfolding one iteration on the loop's own budget. -/
def lazyDeltaReduction (mode : CheckMode) (eager : Bool) (r : CoreFnsA) (fe : IFEnv)
    (depth : Nat) : Nat → EIdx → EIdx → AM LazyResA
  | 0, _, _ => fail (.internal "fuel exhausted: defeq loop")
  | n + 1, a, b => do
    match ← defeqOffset r depth a b with
    | some v => pure (.verdict v)
    | none =>
    let nf ← lazyFoldOk eager a b
    match ← (if nf then reduceNat r fe false depth a else pure none) with
    | some a₂ => do
      let v ← r.defeq depth a₂ b
      pure (.verdict v)
    | none =>
    match ← (if nf then reduceNat r fe false depth b else pure none) with
    | some b₂ => do
      let v ← r.defeq depth a b₂
      pure (.verdict v)
    | none =>
    match ← lazyDeltaStep mode r fe depth a b with
    | .cont a' b' => lazyDeltaReduction mode eager r fe depth n a' b'
    | .eq => pure (.verdict true)
    | .diff => pure (.verdict false)
    | .unknown => pure (.unknown a b)

/-- con-leche: ConLeche/Kernel/Core.lean:1685-1703 lazyDeltaProjReduction
con-leche: ConLeche/Cached/CoreC.lean:2451-2465 lazyDeltaProjReductionI —
**`a.i =?= b.i` by its scrutinees** (the official kernel's
`lazy_delta_proj_reduction`): lazy-delta steps on the two scrutinees; when
neither unfolds any more (or the step found them different), the projection
is tried on both and only the projected fields are compared; failing that,
the scrutinees themselves. -/
def lazyDeltaProjReduction (mode : CheckMode) (r : CoreFnsA) (fe : IFEnv)
    (depth : Nat) (sn : NIdx) (i : Nat) : Nat → EIdx → EIdx → AM Bool
  | 0, _, _ => fail (.internal "fuel exhausted: lazy delta projection loop")
  | n + 1, a, b => do
    match ← lazyDeltaStep mode r fe depth a b with
    | .cont a' b' => lazyDeltaProjReduction mode r fe depth sn i n a' b'
    | .eq => pure true
    | .diff | .unknown =>
      match ← reduceProjCore mode fe sn i a with
      | some x =>
        match ← reduceProjCore mode fe sn i b with
        | some y => r.defeq depth x y
        | none => r.defeq depth a b
      | none => r.defeq depth a b

/-- con-leche: ConLeche/Kernel/Core.lean:1705-1714 defeqProjPair
con-leche: ConLeche/Cached/CoreC.lean:2467-2476 defeqProjPairI — the
proj/proj check of `is_def_eq_core`: two projections at the same slot go
through `lazyDeltaProjReduction` on their scrutinees. -/
def defeqProjPair (mode : CheckMode) (r : CoreFnsA) (fe : IFEnv) (depth : Nat)
    (a b : EIdx) : AM Bool := do
  if a.tag == ETag.proj && b.tag == ETag.proj then
    match ← view a, ← view b with
    | .proj s₁ i₁ e₁, .proj s₂ i₂ e₂ =>
      if s₁ == s₂ && i₁ == i₂ then
        lazyDeltaProjReduction mode r fe depth s₁ i₁ defeqLoopFuel e₁ e₂
      else pure false
    | _, _ => pure false
  else pure false

/-- con-leche: ConLeche/Kernel/Core.lean:1716-1762 defeqStuck
con-leche: ConLeche/Cached/CoreC.lean:2478-2510 defeqStuckI — **the stuck
comparison** (the tail of the official kernel's `is_def_eq_core`): the same
free variable, the same constant at equivalent levels, the application spine,
η on a one-sided λ; every failing arm ends in `stuckIrrel`.  (lean4#16917
dropped `try_string_lit_expansion`; its task-#662 bolt-on is in
`lazyDeltaStep`.) -/
def defeqStuck (mode : CheckMode) (r : CoreFnsA) (fe : IFEnv) (depth : Nat)
    (a b : EIdx) : AM Bool := do
  match ← view a, ← view b with
  | .fvar i _, .fvar j _ =>
    if i == j then pure true else stuckIrrel mode r fe depth a b
  | .const n us, .const n' us' => do
    if n = n' then do
      if ← lvlsEq? us us' then pure true
      else stuckIrrel mode r fe depth a b
    else stuckIrrel mode r fe depth a b
  | .app _ _, .app _ _ => do
    -- stuck applications: **spine-wise** congruence (official's
    -- `is_def_eq_app`), never a recursion on the partial applications
    let aa ← getAppArgs coreWalkFuel a
    let bb ← getAppArgs coreWalkFuel b
    if aa.length = bb.length then do
      let fa ← getAppFn coreWalkFuel a
      let fb ← getAppFn coreWalkFuel b
      if ← r.defeq depth fa fb then do
        if ← defEqList r fe depth aa bb then pure true
        else stuckIrrel mode r fe depth a b
      else stuckIrrel mode r fe depth a b
    else stuckIrrel mode r fe depth a b
  -- one-sided λ: eta, else the stuck fallbacks (two λs never get here:
  -- `quickDefEq` decides them)
  | .lam ty₁ body₁, _ => do
    if ← etaCert mode r fe depth ty₁ body₁ b then pure true
    else stuckIrrel mode r fe depth a b
  | _, .lam ty₂ body₂ => do
    if ← etaCert mode r fe depth ty₂ body₂ a then pure true
    else stuckIrrel mode r fe depth a b
  -- distinct whnf-stuck head symbols
  | _, _ => stuckIrrel mode r fe depth a b

/-- con-leche: ConLeche/Kernel/Core.lean:1764-1815 defeqLazy
con-leche: ConLeche/Cached/CoreC.lean:2512-2534 defeqLazyI — **the lazy
comparison**, the official kernel's `is_def_eq_core` past its syntactic fast
path and its eq-true clause, clause for clause except con-leche task #333's
reordering: `quickDefEq` and proof irrelevance on the UNREDUCED pair (so that a
proof is never head-normalized to be compared); the CHEAP head normalization of
both sides; `quickDefEq` again; the lazy-delta loop; the proj/proj check; the
FULL `whnfCore` of both sides (only when one of them is projection-headed —
elsewhere the two modes agree) and, if either changed, a restart; and the
stuck comparison. -/
def defeqLazy (mode : CheckMode) (eager : Bool) (r : CoreFnsA) (fe : IFEnv)
    (depth : Nat) (a b : EIdx) : AM Bool := do
  match ← quickDefEq mode r depth a b with
  | some v => pure v
  | none =>
  if ← propIrrel r fe depth a b then pure true else do
  let a' ← r.whnfCore true depth a
  let b' ← r.whnfCore true depth b
  match ← quickDefEq mode r depth a' b' with
  | some v => pure v
  | none =>
  match ← lazyDeltaReduction mode eager r fe depth defeqLoopFuel a' b' with
  | .verdict v => pure v
  | .unknown a₁ b₁ =>
  if ← defeqProjPair mode r fe depth a₁ b₁ then pure true else do
  let pa ← headIsProj a₁
  let pb ← headIsProj b₁
  if !pa && !pb then defeqStuck mode r fe depth a₁ b₁ else do
  let a₂ ← r.whnfCore false depth a₁
  let b₂ ← r.whnfCore false depth b₁
  if a₂ == a₁ && b₂ == b₁ then defeqStuck mode r fe depth a₁ b₁
  else r.defeq depth a₂ b₂

/-- con-leche: ConLeche/Kernel/Core.lean:1817-1859 defeqBody
con-leche: ConLeche/Cached/CoreC.lean:2536-2556 defeqBodyI — **the
definitional-equality body** (the official kernel's `is_def_eq_core`): the
syntactic fast path, the constructor shortcut, then the lazy comparison
(`defeqLazy`).  The constructor shortcut generalises official's eq-true
clause: when one side is a closed, fully applied constructor application `C bs`
of a family that is never a proposition, has no η law and is not `Nat`
(`ctorTargetFor`, the right side tried first), the other side is fully
head-normalised (`whnf`) and its head read (`ctorHeadAgainst`): the head `C`
continues with the lazy comparison of the normal form against `C bs`, another
constructor is `false`, and any other head leaves the comparison to the lazy
path on the original pair. -/
def defeqBody (mode : CheckMode) (eager : Bool) (r : CoreFnsA) (fe : IFEnv) :
    Nat → EIdx → EIdx → AM Bool :=
  fun depth a b => do
  if a == b then pure true else do
  match ← ctorTargetFor fe eager a b with
  | some c => do
    let w ← r.whnf depth a
    match ← ctorHeadAgainst fe c w with
    | some true => defeqLazy mode eager r fe depth w b
    | some false => pure false
    | none => defeqLazy mode eager r fe depth a b
  | none =>
  match ← ctorTargetFor fe eager b a with
  | some c => do
    let w ← r.whnf depth b
    match ← ctorHeadAgainst fe c w with
    | some true => defeqLazy mode eager r fe depth a w
    | some false => pure false
    | none => defeqLazy mode eager r fe depth a b
  | none => defeqLazy mode eager r fe depth a b

/-! ## The knot

con-leche's `Core.lean`:2897-2936 with the memo probes of
`ConLeche/Cached/CoreC.lean`:1877-1906 inlined in the slots (deviation 6):
`memoEI` passes a getter and a setter lambda per table, and two closures per
slot is what DESIGN §3.4 rules out.  The bodies above are pure of memo
logic, which is the property that matters. -/

/-- con-leche: ConLeche/Cached/CoreC.lean:593-611 memoEI — record a `whnf`
answer. -/
@[noinline] def whnfSet (e r : EIdx) : AM Unit := do
  let s ← get
  let mp := s.caches.whnfC
  let s := { s with caches := { s.caches with whnfC := ∅ } }
  set { s with caches := { s.caches with whnfC := mp.insert e r } }

/-- con-leche: ConLeche/Cached/CoreC.lean:593-611 memoEI — record a
full-grade `infer` answer. -/
@[noinline] def inferSet (e r : EIdx) : AM Unit := do
  let s ← get
  let mp := s.caches.inferC
  let s := { s with caches := { s.caches with inferC := ∅ } }
  set { s with caches := { s.caches with inferC := mp.insert e r } }

/-- con-leche: ConLeche/Cached/CoreC.lean:593-611 memoEI — record an
io-grade `infer` answer, in the io grade's OWN table (con-leche's task #170
memo ruling). -/
@[noinline] def inferIOSet (e r : EIdx) : AM Unit := do
  let s ← get
  let mp := s.caches.inferIOC
  let s := { s with caches := { s.caches with inferIOC := ∅ } }
  set { s with caches := { s.caches with inferIOC := mp.insert e r } }

/-- con-leche: ConLeche/Cached/CoreC.lean:613-626 memoBI — record a `defeq`
verdict at the ORDERED pair, both signs (con-leche's `defeqC` stores the
`Bool` result `r`, which is what makes a negative memo sound). -/
@[noinline] def defeqSet (a b : EIdx) (r : Bool) : AM Unit := do
  let s ← get
  let mp := s.caches.defeqC
  let s := { s with caches := { s.caches with defeqC := ∅ } }
  set { s with caches := { s.caches with defeqC := mp.insert (a, b) r } }

/-- con-leche: ConLeche/Cached/StateC.lean:633-646 CState.enterEager — enter
the eager tower.  From a plain mode (`eager = false`): the plain memos move out
(returned), the stored eager ones move into the six fields, and the eager slot
is left empty.  From an eager mode the six fields already hold the eager set:
nothing moves. -/
@[noinline] def enterEager (eager : Bool) : AM (Option ModeMemos) := do
  if eager then pure none
  else
    let s ← get
    let c := s.caches
    let em := c.eagerMemos
    set { s with caches :=
      { c with whnfCoreC := em.whnfCoreC, whnfCoreCheapC := em.whnfCoreCheapC,
               whnfC := em.whnfC, inferC := em.inferC, inferIOC := em.inferIOC,
               defeqC := em.defeqC, loops := em.loops, eagerMemos := ModeMemos.empty } }
    pure (some c.modeMemos)

/-- con-leche: ConLeche/Cached/StateC.lean:648-658 CState.leaveEager — leave
the eager tower: the six fields (now the eager tower's, with what the run
added) are stored back as the eager set, and the plain memos `saved` return to
the six fields; nothing moves when `enterEager` moved nothing. -/
@[noinline] def leaveEager (saved : Option ModeMemos) : AM Unit := do
  match saved with
  | none => pure ()
  | some mm =>
    let s ← get
    let c := s.caches
    set { s with caches :=
      { c with eagerMemos := c.modeMemos,
               whnfCoreC := mm.whnfCoreC, whnfCoreCheapC := mm.whnfCoreCheapC,
               whnfC := mm.whnfC, inferC := mm.inferC, inferIOC := mm.inferIOC,
               defeqC := mm.defeqC, loops := mm.loops } }

/-- con-leche: ConLeche/Kernel/TypeChecker.lean:55-63 whnfCore
con-leche: ConLeche/Kernel/TypeChecker.lean:65-71 whnf
con-leche: ConLeche/Kernel/TypeChecker.lean:73-80 inferTypeCore
con-leche: ConLeche/Kernel/TypeChecker.lean:82-89 inferTypeIO
con-leche: ConLeche/Kernel/TypeChecker.lean:91-97 isDefEqCore
con-leche: ConLeche/Cached/CoreC.lean:2828-2835 whnfCoreI
con-leche: ConLeche/Cached/CoreC.lean:2837-2847 whnfI
con-leche: ConLeche/Cached/CoreC.lean:2881-2898 inferI
con-leche: ConLeche/Cached/CoreC.lean:2900-2906 defeqI
con-leche: ConLeche/Cached/CoreC.lean:2908-2914 defeqEI
Tie the bodies together: the record whose entry points are the bodies applied
to the record one fuel level down, each under its own memo.  The cached
tier's knot is the five entry points of one mutual block at a level `lv`
(`inferI`'s `io` flag is this record's `inferIO` slot); the twin keeps the
specification's record (`CoreFns`), with the level as the fuel.  Fuel is *only*
here — exhaustion is an internal error, never a verdict — and the next level
is constructed lazily inside each entry point's closure.  (con-leche's pure
knot has had no fuel since its fuel-free tier: it is a least fixed point,
`partial_fixpoint`, of the same five bodies.  The twin keeps its level, as the
Rust and the cached tier do; Theorem 1 relates a success at any level to the
fixed point's answer, `Bridge/Core/Knot.lean`.)

The io slot is the io body at both modes (con-leche's task #346: official's
`infer_only`), tied to the io-grade view of the previous level.  The io body runs under its own table (`inferIOC`), the full body under
`inferC`: a hit in one grade never serves the other (DESIGN §8.3, lesson 9).
The same holds of `whnfCore`'s two modes (official `cheap_proj`): the cheap
mode runs under `whnfCoreCheapC`, the full mode under `whnfCoreC`. -/
def coreKnot (mode : CheckMode) (eager : Bool) (fe : IFEnv) (wrap : CoreFnsA → CoreFnsA) :
    Nat → CoreFnsA
  | 0 =>
    { whnfCore := fun _ _ _ => fail (.internal "fuel exhausted: whnfCore")
      whnfCoreIn := fun _ _ => fail (.internal "fuel exhausted: whnfCore")
      whnf := fun _ _ => fail (.internal "fuel exhausted: whnf")
      whnfIn := fun _ _ => fail (.internal "fuel exhausted: whnf")
      whnfRule := fun _ _ => fail (.internal "fuel exhausted: whnf")
      infer := fun _ _ => fail (.internal "fuel exhausted: infer")
      defeq := fun _ _ _ => fail (.internal "fuel exhausted: defeq")
      defeqE := fun _ _ _ => fail (.internal "fuel exhausted: defeq")
      inferIO := fun _ _ => fail (.internal "fuel exhausted: infer") }
  | fuel + 1 =>
    wrap
      { -- the loop itself (con-leche's `whnfCoreI`): it answers an easy case
        -- off the tag and looks its terms up in the mode's memo
        whnfCore := fun c d e => whnfCoreBody mode (coreKnot mode eager fe wrap fuel) fe c d e
        whnfCoreIn := fun d e =>
          whnfCoreLoopIn mode (coreKnot mode eager fe wrap fuel) fe d whnfCoreLoopFuel e #[] #[]
        whnf := fun d e => do
          if whnfStuckTag e then pure e
          else
          match (← get).caches.whnfC[e]? with
          | some x => pure x
          | none => do
            let x ← whnfTop (coreKnot mode eager fe wrap fuel) fe d e
            whnfSet e x
            pure x
        -- `whnf`'s own loop, once a recursor is specialised, on the loops' memos
        whnfIn := fun d e => do
          if whnfStuckTag e then pure e
          else
          match ← whnfLookupIn e with
          | some x => pure x
          | none => do
            let x ← whnfInMiss (coreKnot mode eager fe wrap fuel) fe d e
            whnfStoreIn e x
            pure x
        whnfRule := fun d e => whnfRuleBody (coreKnot mode eager fe wrap fuel) fe d e
        infer := fun d e => do
          match (← get).caches.inferC[e]? with
          | some x => pure x
          | none => do
            let x ← inferBody (coreKnot mode eager fe wrap fuel) fe d e
            inferSet e x
            pure x
        defeq := fun d a b => do
          match (← get).caches.defeqC[(a, b)]? with
          | some x => pure x
          | none => do
            let x ← defeqBody mode eager (coreKnot mode eager fe wrap fuel) fe d a b
            defeqSet a b x
            pure x
        -- **The eager slot**: the eager tower — the knot at `eager := true`
        -- one level down — memoized at the ordered pair on the eager tower's
        -- own memos, kept in the state between eager comparisons
        -- (con-leche's `withEagerMemos mode (memoBI …)`, the bind pushed into
        -- the probe's two branches): an eager entry never serves a plain
        -- query.
        defeqE := fun d a b => do
          let saved ← enterEager eager
          match (← get).caches.defeqC[(a, b)]? with
          | some x => do
            leaveEager saved
            pure x
          | none => do
            let x ← defeqBody mode true (coreKnot mode true fe wrap fuel) fe d a b
            defeqSet a b x
            leaveEager saved
            pure x
        inferIO := fun d e => do
          match (← get).caches.inferIOC[e]? with
          | some x => pure x
          | none => do
            let x ← inferBodyIO (CoreFnsA.ioView (coreKnot mode eager fe wrap fuel)) fe d e
            inferIOSet e x
            pure x }

/-- con-leche: none — con-leche's knot is a `partial_fixpoint` without fuel (its task #684).  The shared
fuel for the checker core, counted in knot levels.  **Effectively
unbounded** (`2^62`, as `whnfCoreLoopFuel`): the fuel exists so that the knot
is a structural recursion the proofs can induct over, and running out of it
is an internal error, never an accept.  What bounds the depth of the executed
checker is its native stack (`arena::core::CHECK_FUEL`'s note). -/
@[noinline] def checkFuel : Nat := 4611686018427387904  -- 2^62

/-! ## The fueled entry points

`ConLeche/Kernel/TypeChecker.lean`, whose seven (T) declarations live here
because the arena has ONE knot (deviation 5): con-leche's `pureFns` is
`coreKnot mode env id` at `CheckM` with no memo, and the arena's
`coreKnot` already carries the memos, so `pureFnsA` is the same expression
over handles and the seven entries call it. -/

/-- con-leche: ConLeche/Kernel/TypeChecker.lean:101-105 pureFns — the core, tied
at `AM`, fuel in the knot.  Named `pureFnsA` because the arena's is the
MEMOIZED knot; con-leche's `pureFns` is its unmemoized specification, whose
verdicts the memo does not change (DESIGN §8.3: the memo answers what the
body would have answered). -/
def pureFnsA (mode : CheckMode) (eager : Bool) (fe : IFEnv) : Nat → CoreFnsA :=
  coreKnot mode eager fe id

/-- con-leche: ConLeche/Kernel/TypeChecker.lean:65-71 whnf
con-leche: ConLeche/Cached/CheckerC.lean:162-164 opW — the full
reduction loop (fueled; the cited `opW` is this at `checkFuel`). -/
def whnf (mode : CheckMode) (fe : IFEnv) (fuel depth : Nat) (e : EIdx) :
    AM EIdx :=
  (pureFnsA mode false fe fuel).whnf depth e

/-- con-leche: ConLeche/Kernel/TypeChecker.lean:73-80 inferTypeCore
con-leche: ConLeche/Cached/CheckerC.lean:157-160 opI —
full-grade type inference (fueled): the declaration front door's entry (the
cited `opI` is this at `checkFuel`). -/
def inferTypeCore (mode : CheckMode) (fe : IFEnv) (fuel depth : Nat)
    (e : EIdx) : AM EIdx :=
  (pureFnsA mode false fe fuel).infer depth e

/-- con-leche: ConLeche/Kernel/TypeChecker.lean:91-97 isDefEqCore —
definitional equality (fueled). -/
def isDefEqCore (mode : CheckMode) (fe : IFEnv) (fuel depth : Nat)
    (a b : EIdx) : AM Bool :=
  (pureFnsA mode false fe fuel).defeq depth a b

/-- con-leche: ConLeche/Kernel/TypeChecker.lean:107-109 ensureSortCore —
`ensureSort` over the knot (fueled). -/
def ensureSortCore (mode : CheckMode) (fe : IFEnv) (fuel depth : Nat)
    (e : EIdx) : AM LIdx :=
  ensureSort (pureFnsA mode false fe fuel) fe depth e

/-! ## The per-declaration bracket

DESIGN §8.3, "Drop".  P2d calls these at each declaration boundary: the
store's scratch tier goes with `EStore.dropScratch`, and the caches lose
exactly the entries that name a handle of that tier. -/

/-- con-leche: none — **the per-declaration cache drop** (DESIGN §8.3): every
memo entry whose key or value names a scratch handle goes with the tier,
everything persistent stays (con-leche's arena #51).  P2d calls this beside
`EStore.dropScratch`, which is why it is a state operation of its own. -/
@[noinline] def flushCaches : AM Unit := do
  let s ← get
  set { s with caches := Caches.empty }

/-- con-leche: none — **the per-declaration bracket, closed**: drop the
scratch tier of the store and the cache entries that name it, in one
operation, so the two halves cannot drift apart. -/
@[noinline] def dropScratch : AM Unit := do
  flushCaches
  let s ← get
  let st := s.store
  let s := { s with store := EStore.empty }
  set { s with store := st.dropScratch }

/-- con-leche: none — **the per-declaration bracket, opened**: turn the
scratch tier on, and clear the per-call memo tables of `Memos`, which belong
to no tier and whose keys the new tier may reuse. -/
@[noinline] def enterScratch : AM Unit := do
  let s ← get
  let st := s.store
  let s := { s with store := EStore.empty, memos := Memos.empty }
  set { s with store := st.enableScratch }

end ConRon.Arena
