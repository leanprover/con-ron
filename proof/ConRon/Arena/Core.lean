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

public import ConRon.Arena.PropRead
public import ConRon.Arena.Pins
public import ConLeche.Kernel.Basis.Names

@[expose] public section

namespace ConRon.Arena

open ConLeche

/-! ## Fuel for the store walks

DESIGN §8.4 asks for fuel as an explicit `Nat`.  The walks below are over
the handle DAG, so any bound above the store's node count is unreachable;
one top-level `def` (lesson 7: `Nat` literals behind a `def`) keeps the
Rust a `const u64` and keeps the elaborator from unfolding a literal into
every comparison.  `4 000 000 000` is above the representable
expression-node count (per tier, 2^30 `app` nodes and 2^26 of each of the
nine other constructors; two tiers: 3 355 443 200) and below `2^63`, so it
is one machine word. -/

/-- con-leche: none — the fuel every store walk in this module runs at;
see the section note. -/
def coreWalkFuel : Nat := 4000000000

/-! ## Reserved names, interned

DESIGN §8.3, "Exactness": names are compared for INEQUALITY throughout the
checker, and a handle comparison is that comparison because `denoteN` is
injective.  So a reserved name is interned once and compared by word.
Interning a name already in the store is a cons-table probe and appends
nothing; a reserved name absent from the store interns into whatever tier
is live and compares equal to nothing, which is the right answer and goes
with the tier.

**The `Pins` record is in the state since task #97-P6-4a** (`Arena/Pins.lean`,
`Arena/CoreState.lean`'s `Pins`): every reserved name is interned ONCE at the
driver and each of these clauses is now a field read.  Task #97c's
initialisation-order hazard — a pin read before it is filled compares against
the zero word — is killed by the table being an `Array` rather than a record
of fields: an unfilled table is EMPTY, so `pinAt` takes its bounds branch and
stops.  `pin` itself survives for the names that are NOT reserved (the
recursor and projection-function names the modeller builds). -/

/-- con-leche: none — the empty universe-argument list, off the pin table.
`us == emptyLevels` is con-leche's pattern `.const _ []`. -/
def emptyLevels : AM LsIdx := pinEmptyLevels

/-- con-leche: ConLeche/Kernel/FEnv.lean:54-55 natLitNames — the names a `Nat`
literal's expansion needs, `Nat`, `Nat.zero` and `Nat.succ`, as handles off the pin
table. -/
def natLitNames : AM (List NIdx) := do
  let a0 ← pinNat
  let a1 ← pinNatZero
  let a2 ← pinNatSucc
  pure [a0, a1, a2]

/-- con-leche: ConLeche/Kernel/FEnv.lean:57-61 strLitNames — the names a string
literal's meaning reads, as handles off the pin table: the `Nat` ones, then the
byte array literal's (`ByteArray`, `ByteArray.mk`, `Array`, `Array.mk`, `UInt8`,
`UInt8.ofNat`, `List`, `List.nil`, `List.cons`), then `String` and
`String.ofByteArray` (`strLitStoredBy`'s order: the first `BYTE_LIT_COUNT` are
`byteLitStoredBy`'s).  The Rust splits the last five off (`str_lit_names_rest`)
for its nesting only. -/
def strLitNames : AM (List NIdx) := do
  let o ← natLitNames
  let a3 ← pinByteArray
  let a4 ← pinByteArrayMk
  let a5 ← pinArray
  let a6 ← pinArrayMk
  let a7 ← pinUInt8
  let a8 ← pinUInt8OfNat
  let a9 ← pinList
  let a10 ← pinListNil
  let a11 ← pinListCons
  let a12 ← pinString
  let a13 ← pinStringOfByteArray
  pure (o ++ [a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13])

/-- con-leche: ConLeche/Kernel/FEnv.lean:264-266 mkFEnv — the indexes of `env` over a
base that holds nothing but the literal names (`strLitNames`), so that its pushes keep
the literal flags as a frozen stream index's views do.  The starting environment of
the spec fold (`checkDeclsPure`) and of the twin's tests. -/
def mkIFEnvLits (env : IEnv) : AM IFEnv := do
  let lits ← strLitNames
  pure (IFEnv.ofParts env (mkIFEnvGo env.consts) { lits } (mkIFEnvTblsGo env.tables))

/-- con-leche: none — the level `0`, off the pin table: the comparand of every
`Level.isEquiv u .zero` in this module. -/
def zeroLevel : AM LIdx := pinZeroLevel

/-- con-leche: none — the expression `Sort 1` (`.sort (.succ .zero)`), off the
pin table: the pinned type of `Nat`, `String`, `Char` and `Bool`. -/
def sortOne : AM EIdx := pinSortOne

/-- con-leche: none — a level-monomorphic constant `.const n []`,
interned. -/
def constE (n : NIdx) : AM EIdx := do
  let us ← emptyLevels
  internE (.const n us)

/-! ## The level verdicts, cached

DESIGN §8.3: the level ALGORITHM runs on transient trees; what is cached
is the VERDICT, keyed on the handles.  Both tables are per-declaration and
both are dropped by `Caches.dropScratchEntries`. -/

/-- con-leche: ConLeche/Kernel/Level.lean:418-424 isEquiv — `Level.isEquiv`
at two level HANDLES, with the verdict cached on the pair. -/
def lvlEq? (u v : LIdx) : AM Bool := do
  let s ← get
  match s.caches.lvlEqC[(u, v)]? with
  | some r => pure r
  | none => do
    let lu ← readLevelM u
    let lv ← readLevelM v
    let r := Level.isEquiv lu lv
    let s ← get
    let mp := s.caches.lvlEqC
    let s := { s with caches := { s.caches with lvlEqC := ∅ } }
    set { s with caches := { s.caches with lvlEqC := mp.insert (u, v) r } }
    pure r

/-- con-leche: ConLeche/Kernel/Level.lean:426-431 isEquivList — pairwise
`Level.isEquiv` at two universe-argument LIST handles, cached on the
pair. -/
def lvlsEq? (us vs : LsIdx) : AM Bool := do
  let s ← get
  match s.caches.lvlsEqC[(us, vs)]? with
  | some r => pure r
  | none => do
    let lu ← readLevelsM us
    let lv ← readLevelsM vs
    let r := Level.isEquivList lu lv
    let s ← get
    let mp := s.caches.lvlsEqC
    let s := { s with caches := { s.caches with lvlsEqC := ∅ } }
    set { s with caches := { s.caches with lvlsEqC := mp.insert (us, vs) r } }
    pure r

/-! ## The lazy instantiated-constant caches (DESIGN §8.3, con-leche's
arena task #26)

Every `cv.type.instantiateLevelParams cv.levelParams us` in the checker is
one of the three below.  The key is the name and the universe-argument
list — never the instantiated term, which is the point: the instantiation
is what the cache avoids computing. -/

/-- con-leche: none — a stored constant's TYPE at a universe
instantiation, memoized on `(name, levels)`.  DESIGN §8.3's
"instantiated-constant cache", `constTyAt`. -/
def constTyAt (cv : IConstantVal) (us : LsIdx) : AM EIdx := do
  let s ← get
  match s.caches.constTyC[(cv.name, us)]? with
  | some r => pure r
  | none => do
    let r ← instLPFast coreWalkFuel cv.levelParams us cv.type
    let s ← get
    let mp := s.caches.constTyC
    let s := { s with caches := { s.caches with constTyC := ∅ } }
    set { s with caches := { s.caches with constTyC := mp.insert (cv.name, us) r } }
    pure r

/-- con-leche: none — a stored definition's VALUE at a universe
instantiation, memoized on `(name, levels)` (DESIGN §8.3, `constValAt`).
The delta step's only expensive half. -/
def constValAt (n : NIdx) (lps : List NIdx) (value : EIdx) (us : LsIdx) :
    AM EIdx := do
  let s ← get
  match s.caches.constValC[(n, us)]? with
  | some r => pure r
  | none => do
    let r ← instLPFast coreWalkFuel lps us value
    let s ← get
    let mp := s.caches.constValC
    let s := { s with caches := { s.caches with constValC := ∅ } }
    set { s with caches := { s.caches with constValC := mp.insert (n, us) r } }
    pure r

/-- con-leche: ConLeche/Cached/StateC.lean:581-605 ruleBodyAtM — **the rule
read for its ι step**: the right-hand side's body under its `rP + nf` λs
(`lamBody`; the install checks it has them), at the recursor's universe
instantiation, with its induction hypotheses' prefix `recName.{us} #p₁ …
#p_rP` folded into one variable bound outside the prefix (`foldPrefixFast`,
con-leche task #670: the ι step substitutes the redex's own prefix node
there), memoized on `(recursor, rule constructor, levels)` — the three data
that determine it.  The caller passes the record it has already looked up. -/
def ruleBodyAt (recName ctor : NIdx) (lps : List NIdx) (rhs : EIdx) (rP nf : Nat)
    (us : LsIdx) : AM EIdx := do
  let s ← get
  match s.caches.ruleBodyC[(recName, ctor, us)]? with
  | some r => pure r
  | none => do
    let body ← lamBody (rP + nf) rhs
    let b ← instLPFast coreWalkFuel lps us body
    let r ← foldPrefixFast coreWalkFuel recName us rP b nf
    let s ← get
    let mp := s.caches.ruleBodyC
    let s := { s with caches := { s.caches with ruleBodyC := ∅ } }
    set { s with caches :=
      { s.caches with ruleBodyC := mp.insert (recName, ctor, us) r } }
    pure r

/-! ## The error -/

/-- con-leche: ConLeche/Kernel/Core.lean:53-73 unknownConstError — **the
verdict at a constant the environment does not know**: `sorryAx` is a
positively detected unsupported feature and DECLINES, every other
unresolved name is a malformed stream and REJECTS.

**No readback for the message** (task #97-P5-Core round 4's audit): the name
used to be read back with `readNameM` for the text, which the port does not do
— its message drops the interpolation (§3.1) — so at a dangling name handle
the twin failed `internal` where the port answers `Invalid`, and on a live one
it wrote `readNC`, a cache the port's run leaves alone.  Messages are never
compared (DESIGN §3.1), so the text is constant. -/
def unknownConstError (n : NIdx) : AM CheckError := do
  let sa ← pinSorryAx
  if n == sa then pure (.notImplemented "use of the sorryAx axiom")
  else pure (.invalid "unknown constant")

/-! ## The record of mutually recursive entry points -/

/-- con-leche: ConLeche/Kernel/Core.lean:117-141 CoreFns — the record of
mutually recursive core entry points, over handles.  con-leche is
polymorphic in the monad; the arena is at `AM` and nothing else (DESIGN
§8.4), so the `m` parameter is gone and the name carries an `A`. -/
structure CoreFnsA where
  /-- Head normalization without delta; the `Bool` is the official kernel's
  `cheap_proj` (`whnfCoreBody`). -/
  whnfCore : Bool → Nat → EIdx → AM EIdx
  whnf : Nat → EIdx → AM EIdx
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

/-- con-leche: ConLeche/Kernel/Core.lean:143-149 CoreFns.ioView — the
**io-grade view** of a core record: the record whose full-grade `infer`
slot is the io slot, so a body written against `r.infer` recurses at the io
grade when handed `r.ioView`. -/
def CoreFnsA.ioView (r : CoreFnsA) : CoreFnsA :=
  { r with infer := r.inferIO }

/-! ## The bodies' small helpers -/

/-- con-leche: ConLeche/Kernel/Core.lean:75-100 projIndexedStructLike — **could
official's `infer_proj` type `.proj sn i _` at a subject of type `T a⃗` where
we store no projection table for `T`?**  Only at a single-constructor
inductive `T` named by the node, applied to MORE arguments than its
parameters, at a field index below the constructor's field count: an INDEXED
structure-like type.  The cited `&&` chain, left to right. -/
def projIndexedStructLike (fe : IFEnv) (T sn : NIdx) (i nArgs : Nat) : Bool :=
  if T != sn then false
  else
    match fe.find? T with
    | some (.indInfo _ caps) =>
      match caps.ctors with
      | [c] =>
        if caps.nparams < nArgs then
          match fe.find? c with
          | some (.ctorInfo _ _ nF _) => decide (i < nF)
          | _ => false
        else false
      | _ => false
    | _ => false

/-- con-leche: ConLeche/Kernel/Core.lean:102-115 projMissError — **the verdict
at a `.proj sn i _` whose subject type is headed by `T` (applied to `nArgs`
arguments) with no table entry at field `i`**: an out-of-range index at a
table; a positively detected indexed structure-like type DECLINES
(`lean4#14977`); everything else is official's reject.  `hasTable` is the
cited `(findTable? T).isSome`, read by the caller. -/
def projMissError (fe : IFEnv) (hasTable : Bool) (T sn : NIdx) (i nArgs : Nat) :
    CheckError :=
  if hasTable then .invalid "projection index out of range"
  else if projIndexedStructLike fe T sn i nArgs then
    .notImplemented "projection on an indexed structure-like type"
  else .invalid "invalid projection: not a structure-like type, or no such field"

/-- con-leche: ConLeche/Kernel/CoreDefs.lean:37-45 Expr.ioNeutral — **is the
spine's head neither a λ nor a `let` (nor a loose bound variable)?**  The η
check's guard (`etaCert`): the head's TAG, off the handle word. -/
def ioNeutral (e : EIdx) : AM Bool := do
  let h ← getAppFn coreWalkFuel e
  let t := h.tag
  if t == ETag.lam then pure false
  else if t == ETag.letE then pure false
  else if t == ETag.bvar then pure false
  else pure true

/-- con-leche: ConLeche/Kernel/CoreDefs.lean:48-56 Expr.isNatSuccApp — is the
expression `Nat.succ x`, an application of the level-free constant `Nat.succ`?
The one constructor application whose whnf is not itself: the whnf folds it to a
literal when `x` reduces to one, so the ι step's major takes that whnf
(`prepareMajor`). -/
def isNatSuccApp (e : EIdx) : AM Bool := do
  if e.tag == ETag.app then
    match ← view e with
    | .app f _ =>
      if f.tag == ETag.const then
        match ← view f with
        | .const c us => do
          let el ← emptyLevels
          let ns ← pinNatSucc
          pure (us == el && c == ns)
        | _ => pure false
      else pure false
    | _ => pure false
  else pure false

/-- con-leche: ConLeche/Cached/CoreC.lean:200-207 MajorView — **a major
premise as the ι step reads it**: a spine headed by a stored constructor, with
the constructor's name, levels and record (its value, parameter and field
counts and family), found once where the major is classified and handed down
to the rule's firing; or any other term. -/
inductive MajorView where
  | ctor (e : EIdx) (cj : NIdx) (usj : LsIdx) (cvj : IConstantVal) (nP nF : Nat)
      (induct : NIdx)
  | stuck (e : EIdx)
  deriving Inhabited

/-- con-leche: ConLeche/Cached/CoreC.lean:209-212 MajorView.expr — the
classified term. -/
def MajorView.expr : MajorView → EIdx
  | .ctor e .. => e
  | .stuck e => e

/-- con-leche: ConLeche/Cached/CoreC.lean:214-217 MajorView.isCtor — is the
term headed by a stored constructor? -/
def MajorView.isCtor : MajorView → Bool
  | .ctor .. => true
  | .stuck _ => false

/-- con-leche: ConLeche/Kernel/CoreDefs.lean:58-65 isCtorApp
con-leche: ConLeche/Cached/CoreC.lean:219-226 ctorViewC — `isCtorApp` through
the index, keeping what the lookup found. -/
def ctorView (fe : IFEnv) (e : EIdx) : AM MajorView := do
  let h ← getAppFn coreWalkFuel e
  if h.tag == ETag.const then
    match ← viewConst h with
    | none => failDanglingE
    | some (cj, usj) =>
      match fe.find? cj with
      | some (.ctorInfo cvj nP nF induct) => pure (.ctor e cj usj cvj nP nF induct)
      | _ => pure (.stuck e)
  else pure (.stuck e)

/-- con-leche: ConLeche/Kernel/CoreDefs.lean:67-73 formerResSort — **a stored
inductive's result sort, read where it is needed**: the sort its stored type
ends in, `none` where the type does not end in one. -/
def formerResSort (ty : EIdx) : AM (Option LIdx) := do
  let pr ← piResult coreWalkFuel ty
  if pr.tag == ETag.sort then
    match ← viewSort pr with
    | none => failDanglingE
    | some s => pure (some s)
  else pure none

/-- con-leche: ConLeche/Kernel/CoreDefs.lean:75-77 formerDefHeaded — a stored
former that does not show its telescope. -/
def formerDefHeaded (cv : IConstantVal) : AM Bool := do
  match ← formerResSort cv.type with
  | some _ => pure false
  | none => pure true

/-- con-leche: ConLeche/Kernel/CoreDefs.lean:79-85 formerZ — **the family's
result-sort zero-ness datum**, read off its type (the level read back,
deviation 4); where the sort is not read, `ifAllZero []`. -/
def formerZ (cvT : IConstantVal) : AM PropWhen := do
  match ← formerResSort cvT.type with
  | some s => do
    let l ← readLevelM s
    pure (Level.zeronessOf l)
  | none => pure (.ifAllZero [])

/-- con-leche: ConLeche/Kernel/CoreDefs.lean:87-95 formerNeverZero — is a
stored inductive's result sort, at the level instantiation `us`, provably
nonzero (official `is_never_zero`)?  The instantiated zero-ness datum is
unsatisfiable exactly where the instantiated sort is never zero. -/
def formerNeverZero (cvT : IConstantVal) (us : LsIdx) : AM Bool := do
  let z ← formerZ cvT
  let ks ← readNamesM cvT.levelParams
  let vs ← readLevelsM us
  pure (Level.substPW ks vs z).isNever

/-- con-leche: ConLeche/Kernel/CoreDefs.lean:97-104 ctorFamily — **the family a
constructor's family**: the former and the capabilities stored at the
constructor's `induct`, `none` where no inductive is stored there.  One lookup,
no walk. -/
def ctorFamily (fe : IFEnv) (induct : NIdx) : Option (IConstantVal × IIndCaps) :=
  match fe.find? induct with
  | some (.indInfo cvT caps) => some (cvT, caps)
  | _ => none

/-- con-leche: ConLeche/Kernel/CoreDefs.lean:106-118 rulesNeverZero — **a
recursor's majors are never proofs**: the family of its first rule's
constructor records a sort that is never zero (`IIndCaps.neverZero`).
`false` claims nothing. -/
def rulesNeverZero (fe : IFEnv) : List IRecRule → Bool
  | rl :: _ =>
    match fe.find? rl.ctor with
    | some (.ctorInfo _ _ _ T) =>
      match ctorFamily fe T with
      | some (_, caps) => caps.neverZero
      | none => false
    | _ => false
  | [] => false

/-- con-leche: ConLeche/Kernel/CoreDefs.lean:120-139 unfoldDefinition — unfold
the (application of a) definition at the head, one step.  The stored value
is instantiated through `constValAt`, so a constant unfolded twice at the
same levels pays the substitution once. -/
def unfoldDefinition (fe : IFEnv) (e : EIdx) : AM (Option EIdx) := do
  let hh ← getAppFn coreWalkFuel e
  if hh.tag == ETag.const then
    match ← view hh with
    | .const n us =>
      match fe.find? n with
      | some (.defnInfo cv value _) => do
        let usl ← viewLs us
        if usl.length = cv.levelParams.length then do
          let v ← constValAt n cv.levelParams value us
          let args ← getAppArgs coreWalkFuel e
          let r ← mkAppN v args
          pure (some r)
        else pure none
      | _ => pure none
    | _ => pure none
  else pure none

/-- con-leche: ConLeche/Kernel/CoreDefs.lean:141-154 unfoldableHead — may the
delta step unfold `e`'s head (the official kernel's `is_delta`)?  The
DECISION, taken before the unfolding is materialized. -/
def unfoldableHead (fe : IFEnv) (e : EIdx) : AM Bool := do
  let hh ← getAppFn coreWalkFuel e
  if hh.tag == ETag.const then
    match ← view hh with
    | .const n us =>
      match fe.find? n with
      | some (.defnInfo cv _ _) => do
        match ← viewLsLen us with
        | none => failDanglingLs
        | some usl =>
        pure (usl == cv.levelParams.length)
      | _ => pure false
    | _ => pure false
  else pure false

/-- con-leche: ConLeche/Kernel/CoreDefs.lean:156-165 headHint — the
reducibility hint of the constant at the head of `e`. -/
def headHint (fe : IFEnv) (e : EIdx) : AM ReducibilityHint := do
  let hh ← getAppFn coreWalkFuel e
  if hh.tag == ETag.const then
    match ← view hh with
    | .const n _ =>
      match fe.find? n with
      | some (.defnInfo _ _ hint) => pure hint
      | _ => pure .opaque
    | _ => pure .opaque
  else pure .opaque

/-- con-leche: ConLeche/Kernel/CoreDefs.lean:167-176 sameConstHeads — are `a`
and `b` applications of the *same* constant (the lazy delta same-head
short-circuit)?  Both sides must actually be applications. -/
def sameConstHeads (a b : EIdx) : AM Bool := do
  if a.tag == ETag.app then
    match ← view a with
    | .app f₁ _ =>
      if b.tag == ETag.app then
        match ← view b with
        | .app f₂ _ => do
          let hh ← getAppFn coreWalkFuel f₁
          if hh.tag == ETag.const then
            match ← view hh with
            | .const n₁ _ =>
              let hh ← getAppFn coreWalkFuel f₂
              if hh.tag == ETag.const then
                match ← view hh with
                | .const n₂ _ => pure (n₁ == n₂)
                | _ => pure false
              else pure false
            | _ => pure false
          else pure false
        | _ => pure false
      else pure false
    | _ => pure false
  else pure false

/-- con-leche: ConLeche/Kernel/CoreDefs.lean:178-184 natLitToConstructor — the
constructor form of a `Nat` literal, one layer. -/
def natLitToConstructor (n : Nat) : AM EIdx := do
  match n with
  | 0 => do
    let z ← pinNatZero
    constE z
  | k + 1 => do
    let s ← pinNatSucc
    let sc ← constE s
    let l ← internE (.lit (.natVal k))
    internE (.app sc l)

/-- con-leche: ConLeche/Kernel/CoreDefs.lean:186-190 natIndOk — the stored `Nat`
declaration has the expected shape. -/
def natIndOk : Option IConstantInfo → AM Bool
  | some (.indInfo cv _) => do
    let s1 ← sortOne
    pure (cv.levelParams.isEmpty && cv.type == s1)
  | _ => pure false

/-- con-leche: ConLeche/Kernel/CoreDefs.lean:192-196 natZeroOk — the stored
`Nat.zero` declaration has the expected shape. -/
def natZeroOk : Option IConstantInfo → AM Bool
  | some (.ctorInfo cv _ _ _) => do
    let nt ← pinNat
    let nc ← constE nt
    pure (cv.levelParams.isEmpty && cv.type == nc)
  | _ => pure false

/-- con-leche: ConLeche/Kernel/CoreDefs.lean:198-206 natSuccOk — the stored
`Nat.succ` declaration has the expected (annotated) shape. -/
def natSuccOk : Option IConstantInfo → AM Bool
  | some (.ctorInfo cv _ _ _) => do
    if !cv.levelParams.isEmpty then pure false else do
      let nt ← pinNat
      let nc ← constE nt
      if cv.type.tag == ETag.forallE then
        match ← view cv.type with
        | .forallE dom body => pure (dom == nc && body == nc)
        | _ => pure false
      else pure false
  | _ => pure false

/-- con-leche: ConLeche/Kernel/CoreDefs.lean:208-213 natLitSupported
con-leche: ConLeche/Kernel/FEnv.lean:483-486 natLitSupportedF
Whether the environment supports `Nat` literals.  One twin for con-leche's
two spellings (deviation 1). -/
def natLitSupported (fe : IFEnv) : AM Bool := do
  let nt ← pinNat
  if !(← natIndOk (fe.find? nt)) then pure false else do
    let nz ← pinNatZero
    if !(← natZeroOk (fe.find? nz)) then pure false else do
      let ns ← pinNatSucc
      natSuccOk (fe.find? ns)

/-- con-leche: ConLeche/Kernel/CoreDefs.lean:268-293 Expr.constsResolve
con-leche: ConLeche/Kernel/DeclCheck.lean:30-47 Expr.constsResolveF — do all
constants referenced in `e` (including inside `fvar` type annotations)
resolve in `fe`?  A full walk over the term, hence fuel; unlike the
checker's hot walks it is run once per declaration and carries no memo, as
con-leche's does not. -/
def constsResolve (fe : IFEnv) : Nat → EIdx → AM Bool
  | 0, _ => fail (.internal "fuel exhausted: constsResolve")
  | fuel + 1, h => do
    match ← view h with
    | .bvar _ | .sort _ => pure true
    | .lit (.natVal _) => do
      let nt ← pinNat
      let nz ← pinNatZero
      let ns ← pinNatSucc
      pure ((fe.find? nt).isSome && (fe.find? nz).isSome &&
        (fe.find? ns).isSome)
    -- a string literal reads its meaning's constants: the byte array literal's,
    -- `String` and `String.ofByteArray` (`strLitStored`, read through the
    -- layer's lookups as `constsResolveF` does)
    | .lit (.strVal _) => pure fe.strLitStoredBy
    -- a byte array literal reads the `Nat` trio and its support constants
    | .lit (.byteArrayVal _) => pure fe.byteLitStoredBy
    | .const n _ => pure (fe.find? n).isSome
    | .fvar _ ty => constsResolve fe fuel ty
    | .app f a => do
      let x ← constsResolve fe fuel f
      if x then constsResolve fe fuel a else pure false
    | .lam ty body | .forallE ty body => do
      let x ← constsResolve fe fuel ty
      if x then constsResolve fe fuel body else pure false
    | .letE ty val body => do
      let x ← constsResolve fe fuel ty
      if !x then pure false else do
        let y ← constsResolve fe fuel val
        if y then constsResolve fe fuel body else pure false
    | .proj s _ sub => do
      if (fe.find? s).isSome then constsResolve fe fuel sub else pure false

/-- con-leche: ConLeche/Kernel/CoreDefs.lean:295-300 litToCtorIfNat — convert a
`Nat`-literal major premise to constructor form, one layer. -/
def litToCtorIfNat (fe : IFEnv) (h : EIdx) : AM EIdx := do
  if h.tag == ETag.lit then
    match ← view h with
    | .lit (.natVal n) => do
      if fe.natLit then natLitToConstructor n else pure h
    | _ => pure h
  else pure h

/-- con-leche: ConLeche/Kernel/CoreDefs.lean:302-307 rawNatLit? — a `Nat`
literal reading of a whnf'd expression (the official kernel's
`rawNatLitExt?`). -/
def rawNatLit? (h : EIdx) : AM (Option Nat) := do
  match ← view h with
  | .lit (.natVal n) => pure (some n)
  | .const c us => do
    let e ← emptyLevels
    let nz ← pinNatZero
    pure (if c == nz && us == e then some 0 else none)
  | _ => pure none

/-! ## String and byte array literals (lean4#16917)

A string literal means `String.ofByteArray b"…" pt` and a byte array literal
`ByteArray.mk (Array.mk.{0} UInt8 [UInt8.ofNat (lit b₁), …])`; nothing builds
either form.  Only a literal's projection reduces (`litProj?`); what makes the
literal a value of its structure is checked once, at the declaration that stores
`String` (`strGateOk`, `Arena/DeclCheck.lean`'s gates). -/

/-- con-leche: ConLeche/Kernel/CoreDefs.lean:329-335 stringTyOk — the stored
`String` declaration has the expected shape. -/
def stringTyOk : Option IConstantInfo → AM Bool
  | some ci => do
    let cv := ci.toConstantVal
    let s1 ← sortOne
    pure (cv.levelParams.isEmpty && cv.type == s1)
  | none => pure false


/-- con-leche: ConLeche/Kernel/CoreDefs.lean:337-348 listTyOk — the stored
`List` declaration has the expected (annotated) shape `List.{p} : Type p →
Type p`. -/
def listTyOk : Option IConstantInfo → AM Bool
  | some ci => do
    let cv := ci.toConstantVal
    match cv.levelParams with
    | [p] => do
      let pl ← internLNode (.param p)
      let sp ← internLNode (.succ pl)
      let sort ← internE (.sort sp)
      if cv.type.tag == ETag.forallE then
        match ← view cv.type with
        | .forallE d b => pure (d == sort && b == sort)
        | _ => pure false
      else pure false
    | _ => pure false
  | none => pure false

/-- con-leche: ConLeche/Kernel/CoreDefs.lean:350-361 listNilTyOk — the stored
`List.nil` declaration has the expected (annotated) shape. -/
def listNilTyOk : Option IConstantInfo → AM Bool
  | some ci => do
    let cv := ci.toConstantVal
    match cv.levelParams with
    | [p] => do
      let pl ← internLNode (.param p)
      let sp ← internLNode (.succ pl)
      let sort ← internE (.sort sp)
      let ps ← internLsNode [pl]
      let li ← pinList
      if cv.type.tag == ETag.forallE then
        match ← view cv.type with
        | .forallE d b => do
          if d != sort then pure false else
          if b.tag == ETag.app then
            match ← view b with
            | .app f a =>
              if f.tag == ETag.const then
                match ← view f with
                | .const l1 us1 =>
                  if a.tag == ETag.bvar then
                    match ← view a with
                    | .bvar 0 => pure (l1 == li && us1 == ps)
                    | _ => pure false
                  else pure false
                | _ => pure false
              else pure false
            | _ => pure false
          else pure false
        | _ => pure false
      else pure false
    | _ => pure false
  | none => pure false

/-- con-leche: ConLeche/Kernel/CoreDefs.lean:363-379 listConsTyOk — the stored
`List.cons` declaration has the expected (annotated) shape. -/
def listConsTyOk : Option IConstantInfo → AM Bool
  | some ci => do
    let cv := ci.toConstantVal
    match cv.levelParams with
    | [p] => do
      let pl ← internLNode (.param p)
      let sp ← internLNode (.succ pl)
      let sort ← internE (.sort sp)
      let ps ← internLsNode [pl]
      let li ← pinList
      let b0 ← internE (.bvar 0)
      let b1 ← internE (.bvar 1)
      let b2 ← internE (.bvar 2)
      let l1 ← internE (.const li ps)
      let dom3 ← internE (.app l1 b1)
      let cod3 ← internE (.app l1 b2)
      if cv.type.tag == ETag.forallE then
        match ← view cv.type with
        | .forallE d1 r1 => do
          if d1 != sort then pure false else
          if r1.tag == ETag.forallE then
            match ← view r1 with
            | .forallE d2 r2 => do
              if d2 != b0 then pure false else
              if r2.tag == ETag.forallE then
                match ← view r2 with
                | .forallE d3 c3 => pure (d3 == dom3 && c3 == cod3)
                | _ => pure false
              else pure false
            | _ => pure false
          else pure false
        | _ => pure false
      else pure false
    | _ => pure false
  | none => pure false


/-- con-leche: ConLeche/Kernel/CoreDefs.lean:381-387 isValidUTF8TyOk
con-leche: ConLeche/Kernel/CoreDefs.lean:389-397 stringOfByteArrayTyOk
con-leche: ConLeche/Kernel/CoreDefs.lean:581-590 byteArrayMkTyOk
con-leche: ConLeche/Kernel/CoreDefs.lean:592-600 uint8OfNatTyOk
The shape test of a level-free pinned name: `ci.levelParams.isEmpty && ci.type
== t`, `t` interned by the caller (the arena compares terms by handle).
`false` where nothing is stored. -/
def lpFreeTyIs (ci : Option IConstantInfo) (t : EIdx) : Bool :=
  match ci with
  | some c =>
    let cv := c.toConstantVal
    cv.levelParams.isEmpty && cv.type == t
  | none => false

/-- con-leche: ConLeche/Kernel/CoreDefs.lean:452-457 charOfNatOk
con-leche: ConLeche/Kernel/CoreDefs.lean:459-464 stringOfListOk
con-leche: ConLeche/Kernel/CoreDefs.lean:1079-1083 byteOpStoredOk
con-leche: ConLeche/Kernel/DeclCheck.lean:140-144 byteOpStoredOkF
`lpFreeTyIs` of a stored DEFINITION: `some (.defnInfo cv _ _)` with
`cv.levelParams.isEmpty && cv.type == t`; any other kind is `false`. -/
def defnLpFreeTyIs (ci : Option IConstantInfo) (t : EIdx) : Bool :=
  match ci with
  | some (.defnInfo cv _ _) => cv.levelParams.isEmpty && cv.type == t
  | some _ => false
  | none => false

/-- con-leche: ConLeche/Kernel/CoreDefs.lean:592-600 uint8OfNatTyOk
con-leche: ConLeche/Kernel/CoreDefs.lean:452-457 charOfNatOk
con-leche: ConLeche/Kernel/CoreDefs.lean:1031-1038 byteOpTy
`.forallE (.const a []) (.const b [])`, interned: the pinned types `Nat →
UInt8`, `Nat → Char`, `ByteArray → Nat`. -/
def arrowConsts (a b : NIdx) : AM EIdx := do
  let ac ← constE a
  let bc ← constE b
  internE (.forallE ac bc)

/-- con-leche: ConLeche/Kernel/CoreDefs.lean:449-450 listCharTy
con-leche: ConLeche/Kernel/CoreDefs.lean:496-505 byteLitData
con-leche: ConLeche/Kernel/CoreDefs.lean:432-440 strLitOfList
`.const n [.zero]`, interned: the `List.{0}`, `List.nil.{0}`, `List.cons.{0}`
and `Array.mk.{0}` heads. -/
def constEZero (n : NIdx) : AM EIdx := do
  let z ← zeroLevel
  let zs ← internLsNode [z]
  internE (.const n zs)

/-- con-leche: ConLeche/Kernel/CoreDefs.lean:381-387 isValidUTF8TyOk — the stored
`ByteArray.IsValidUTF8` declaration has the expected shape
`ByteArray.IsValidUTF8 : ByteArray → Prop`. -/
def isValidUTF8TyOk (ci : Option IConstantInfo) : AM Bool := do
  let ba ← pinByteArray
  let bc ← constE ba
  let z ← zeroLevel
  let p ← internE (.sort z)
  let t ← internE (.forallE bc p)
  pure (lpFreeTyIs ci t)

/-- con-leche: ConLeche/Kernel/CoreDefs.lean:389-397 stringOfByteArrayTyOk — the
stored `String.ofByteArray` declaration has the expected shape
`String.ofByteArray : (b : ByteArray) → ByteArray.IsValidUTF8 b → String`. -/
def stringOfByteArrayTyOk (ci : Option IConstantInfo) : AM Bool := do
  let ba ← pinByteArray
  let bc ← constE ba
  let vn ← pinByteArrayIsValidUtf8
  let vc ← constE vn
  let b0 ← internE (.bvar 0)
  let valid ← internE (.app vc b0)
  let sn ← pinString
  let sc ← constE sn
  let inner ← internE (.forallE valid sc)
  let t ← internE (.forallE bc inner)
  pure (lpFreeTyIs ci t)

/-- con-leche: ConLeche/Kernel/CoreDefs.lean:399-406 strTableOk
con-leche: ConLeche/Kernel/FEnv.lean:441-446 strTableOkF
con-leche: ConLeche/Kernel/CoreDefs.lean:513-520 byteTableOk
con-leche: ConLeche/Kernel/FEnv.lean:462-467 byteTableOkF
The projection table of `t` at field `i` names `ctor` as the level-free
constructor of `np` parameters and `nf` fields: the cited `match env.findProj?
t i with | some e => e.ctor == ctor && e.numParams == np && e.numFields == nf &&
e.levelParams.isEmpty | none => false`. -/
def projTableOk (fe : IFEnv) (t : NIdx) (i : Nat) (ctor : NIdx) (np nf : Nat) : Bool :=
  match fe.findProj? t i with
  | some e => e.ctor == ctor && e.numParams == np && e.numFields == nf &&
      e.levelParams.isEmpty
  | none => false

/-- con-leche: ConLeche/Kernel/CoreDefs.lean:399-406 strTableOk
con-leche: ConLeche/Kernel/FEnv.lean:441-446 strTableOkF
**`String` is the structure a string literal is a value of**: the projection
table of `String` at field 1 names `String.ofByteArray` as the level-free
constructor of no parameters and two fields.  One twin of the two spellings. -/
def strTableOk (fe : IFEnv) : AM Bool := do
  let sn ← pinString
  let ob ← pinStringOfByteArray
  pure (projTableOk fe sn 1 ob 0 2)

/-- con-leche: ConLeche/Kernel/CoreDefs.lean:408-410 strGateOk
con-leche: ConLeche/Kernel/FEnv.lean:459-460 strGateOkF
**The check after the declaration storing `String`**: `String` is the structure
a string literal is a value of (`strTableOk`), and the literal's constants are
stored (the layer's `strLit` flag, `strGateOkF`'s `fe.strLit`). -/
def strGateOk (fe : IFEnv) : AM Bool := do
  let t ← strTableOk fe
  pure (t && fe.strLit)

/-- con-leche: ConLeche/Kernel/CoreDefs.lean:412-418 declStoresString —
`block.any (·.name == n)`, as a named recursion over the block's records. -/
def blockHasName : List IConstantInfo → NIdx → Bool
  | [], _ => false
  | c :: cs, n => if c.name == n then true else blockHasName cs n

/-- con-leche: ConLeche/Kernel/CoreDefs.lean:412-418 declStoresString — does the
declaration store a constant named `String`?  (The installer stores a record
under its own name; a quotient record stores a pinned quotient name.) -/
def declStoresString (d : IDeclaration) : AM Bool := do
  let sn ← pinString
  match d with
  | .indDecl block _ => pure (blockHasName block sn)
  | .quotDecl _ _ => pure false
  | .axiomDecl cv => pure (cv.name == sn)
  | .defnDecl cv _ _ => pure (cv.name == sn)
  | .thmDecl cv _ => pure (cv.name == sn)
  | .opaqueDecl cv _ => pure (cv.name == sn)

/-! ### The old string-literal rule (task #662)

Official v4.36's `try_string_lit_expansion`, dropped by lean4#16917 and kept
upstream as a bolt-on for the proofs older toolchains produce: a string literal
against an application of the constant `String.ofList` is compared as
`String.ofList [Char.ofNat c₁, …]` (`strLitOfList`). -/

/-- con-leche: ConLeche/Kernel/CoreDefs.lean:432-440 strLitOfList — the
`List.cons` spine of a string literal's old constructor form.  con-leche writes
`s.toList.foldr (init := nil) fun c e => …`; DESIGN §3.4 turns the closure
into this explicit recursion over the character list (P2b's closure audit,
same rule). -/
def strLitConsSpine (cons ofNat nilE : EIdx) : List Char → AM EIdx
  | [] => pure nilE
  | c :: cs => do
    let rest ← strLitConsSpine cons ofNat nilE cs
    let lit ← internE (.lit (.natVal c.toNat))
    let ch ← internE (.app ofNat lit)
    let f ← internE (.app cons ch)
    internE (.app f rest)

/-- con-leche: ConLeche/Kernel/CoreDefs.lean:432-440 strLitOfList — **the
literal's old constructor form** (task #662): `String.ofList (List.cons.{0} Char
(Char.ofNat (lit c₁)) (… (List.nil.{0} Char)))`, official v4.36's
`string_lit_to_constructor`, which the old rule (`strOfListExpand`) compares
against.  The Rust splits the tail off (`str_lit_of_list_rest`) for its nesting
only. -/
def strLitOfList (s : String) : AM EIdx := do
  let z ← zeroLevel
  let zs ← internLsNode [z]
  let chN ← pinChar
  let chC ← constE chN
  let lnN ← pinListNil
  let ln ← internE (.const lnN zs)
  let nilE ← internE (.app ln chC)
  let lcN ← pinListCons
  let lc ← internE (.const lcN zs)
  let cons ← internE (.app lc chC)
  let coN ← pinCharOfNat
  let ofNat ← constE coN
  let spine ← strLitConsSpine cons ofNat nilE s.toList
  let slN ← pinStringOfList
  let sl ← constE slN
  internE (.app sl spine)

/-- con-leche: ConLeche/Kernel/CoreDefs.lean:442-447 charTyOk — the stored
`Char` declaration has the expected shape (`Char : Type`, no level
parameters): `stringTyOk`'s test. -/
def charTyOk (ci : Option IConstantInfo) : AM Bool := stringTyOk ci

/-- con-leche: ConLeche/Kernel/CoreDefs.lean:449-450 listCharTy — `List.{0}
Char`, interned. -/
def listCharTy : AM EIdx := do
  let ln ← pinList
  let lc ← constEZero ln
  let ch ← pinChar
  let cc ← constE ch
  internE (.app lc cc)

/-- con-leche: ConLeche/Kernel/CoreDefs.lean:452-457 charOfNatOk — the stored
`Char.ofNat` is a level-free definition `Char.ofNat : Nat → Char` (its value is
the certificates' business). -/
def charOfNatOk (ci : Option IConstantInfo) : AM Bool := do
  let nt ← pinNat
  let ch ← pinChar
  let t ← arrowConsts nt ch
  pure (defnLpFreeTyIs ci t)

/-- con-leche: ConLeche/Kernel/CoreDefs.lean:459-464 stringOfListOk — the stored
`String.ofList` is a level-free definition `String.ofList : List.{0} Char →
String` (its value is the certificates' business). -/
def stringOfListOk (ci : Option IConstantInfo) : AM Bool := do
  let lct ← listCharTy
  let sn ← pinString
  let sc ← constE sn
  let t ← internE (.forallE lct sc)
  pure (defnLpFreeTyIs ci t)

/-- con-leche: ConLeche/Kernel/CoreDefs.lean:466-471 ofListOn
con-leche: ConLeche/Kernel/FEnv.lean:448-451 ofListOnF
**The old string-literal rule's guard**: `String` is the literal's structure,
`String.ofList : List Char → String` and `Char.ofNat : Nat → Char` definitions,
`Char : Type`.  The cited `&&` chain, short-circuiting. -/
def ofListOn (fe : IFEnv) : AM Bool := do
  if !(← strTableOk fe) then pure false else do
    let sl ← pinStringOfList
    if !(← stringOfListOk (fe.find? sl)) then pure false else do
      let co ← pinCharOfNat
      if !(← charOfNatOk (fe.find? co)) then pure false else do
        let ch ← pinChar
        charTyOk (fe.find? ch)

/-- con-leche: ConLeche/Kernel/CoreDefs.lean:473-480 strOfListExpand
con-leche: ConLeche/Kernel/FEnv.lean:453-457 strOfListExpandF
**The old rule's expansion** (`lazyDeltaStep`): a string literal `a` against an
application `b` of the level-free constant `String.ofList` expands to
`strLitOfList`, where `ofListOn` holds; `none` otherwise. -/
def strOfListExpand (fe : IFEnv) (a b : EIdx) : AM (Option EIdx) := do
  if a.tag == ETag.lit && b.tag == ETag.app then
    match ← viewLit a with
    | none => failDanglingE
    | some (.strVal s) =>
      match ← viewApp b with
      | none => failDanglingE
      | some (f, _) =>
        if f.tag == ETag.const then
          match ← viewConst f with
          | none => failDanglingE
          | some (c, us) => do
            let el ← emptyLevels
            let sl ← pinStringOfList
            if us == el && c == sl then
              if (← ofListOn fe) then
                let x ← strLitOfList s
                pure (some x)
              else pure none
            else pure none
        else pure none
    | some _ => pure none
  else pure none

/-- con-leche: ConLeche/Kernel/CoreDefs.lean:482-484 ofListGateNames — **the
names certified for the old string-literal rule**: `String.ofList` and
`Char.ofNat`, off the pin table. -/
def ofListGateNames : AM (List NIdx) := do
  let a ← pinStringOfList
  let b ← pinCharOfNat
  pure [a, b]

/-! ### Byte array literals -/

/-- con-leche: ConLeche/Kernel/CoreDefs.lean:496-505 byteLitData — the
`List.cons` spine of a byte array literal's field: con-leche's
`b.data.toList.foldr (init := nil) fun x e => …` as an explicit recursion over
the byte list (DESIGN §3.4), the innermost cell first, as `strLitConsSpine`. -/
def byteLitConsSpine (cons ofNat nilE : EIdx) : List UInt8 → AM EIdx
  | [] => pure nilE
  | x :: xs => do
    let rest ← byteLitConsSpine cons ofNat nilE xs
    let lit ← internE (.lit (.natVal x.toNat))
    let byte ← internE (.app ofNat lit)
    let f ← internE (.app cons byte)
    internE (.app f rest)

/-- con-leche: ConLeche/Kernel/CoreDefs.lean:496-505 byteLitData — the field of a
byte array literal: `Array.mk.{0} UInt8 (List.cons.{0} UInt8 (UInt8.ofNat (lit
b₁)) (… (List.nil.{0} UInt8)))`, official's `byte_array_lit_data`, the reduct
of the literal's projection at `ByteArray`'s field 0.  The Rust splits the tail
off (`byte_lit_data_rest`) for its nesting only. -/
def byteLitData (b : ByteArray) : AM EIdx := do
  let un ← pinUInt8
  let uc ← constE un
  let ln ← pinListNil
  let lnc ← constEZero ln
  let nilE ← internE (.app lnc uc)
  let lcn ← pinListCons
  let lcc ← constEZero lcn
  let cons ← internE (.app lcc uc)
  let on ← pinUInt8OfNat
  let ofNat ← constE on
  let spine ← byteLitConsSpine cons ofNat nilE b.data.toList
  let amn ← pinArrayMk
  let amc ← constEZero amn
  let am ← internE (.app amc uc)
  internE (.app am spine)

/-- con-leche: ConLeche/Kernel/CoreDefs.lean:513-520 byteTableOk
con-leche: ConLeche/Kernel/FEnv.lean:462-467 byteTableOkF
**`ByteArray` is the structure a byte array literal's projection reads**: the
projection table of `ByteArray` at field 0 names `ByteArray.mk` as the
level-free constructor of no parameters and one field. -/
def byteTableOk (fe : IFEnv) : AM Bool := do
  let ba ← pinByteArray
  let mk ← pinByteArrayMk
  pure (projTableOk fe ba 0 mk 0 1)

/-- con-leche: ConLeche/Kernel/CoreDefs.lean:522-537 litProj?
con-leche: ConLeche/Kernel/FEnv.lean:469-479 litProjF?
**The projection of a literal** (lean4#16917, official's `reduce_proj_core`):
field 0 of `String` at a string literal is the byte array literal of its UTF-8
bytes; field 0 of `ByteArray` at a byte array literal is `byteLitData`.  Each
where the literal's constants are stored (the `strLit` flag;
`byteLitStoredBy`) and its structure's table is the expected one.  `none`
everywhere else.  The cached spelling (`litProjF?`). -/
def litProj? (fe : IFEnv) (sn : NIdx) (i : Nat) (c : EIdx) : AM (Option EIdx) := do
  if c.tag == ETag.lit then
    match ← viewLit c with
    | none => failDanglingE
    | some (.strVal s) => do
      let stn ← pinString
      if sn == stn && i == 0 && fe.strLit then
        if (← strTableOk fe) then
          let x ← internE (.lit (.byteArrayVal s.toUTF8))
          pure (some x)
        else pure none
      else pure none
    | some (.byteArrayVal b) => do
      let ban ← pinByteArray
      if sn == ban && i == 0 && fe.byteLitStoredBy then
        if (← byteTableOk fe) then
          let x ← byteLitData b
          pure (some x)
        else pure none
      else pure none
    | some (.natVal _) => pure none
  else pure none

/-- con-leche: ConLeche/Kernel/CoreDefs.lean:539-544 byteArrayTyOk — the stored
`ByteArray` declaration has the expected shape (`ByteArray : Type`):
`stringTyOk`'s test. -/
def byteArrayTyOk (ci : Option IConstantInfo) : AM Bool := stringTyOk ci

/-- con-leche: ConLeche/Kernel/CoreDefs.lean:546-551 uint8TyOk — the stored
`UInt8` declaration has the expected shape (`UInt8 : Type`): `stringTyOk`'s
test. -/
def uint8TyOk (ci : Option IConstantInfo) : AM Bool := stringTyOk ci

/-- con-leche: ConLeche/Kernel/CoreDefs.lean:553-564 arrayTyOk — the stored
`Array` declaration has the expected shape `Array.{p} : Type p → Type p`:
`listTyOk`'s test. -/
def arrayTyOk (ci : Option IConstantInfo) : AM Bool := listTyOk ci

/-- con-leche: ConLeche/Kernel/CoreDefs.lean:566-579 arrayMkTyOk — the stored
`Array.mk` declaration has the expected shape `Array.mk.{p} : ∀ (α : Type p)
(toList : List.{p} α), Array.{p} α`.  The cited pattern match is an equality
with the one term it accepts, so the twin interns that term and compares
handles.  The Rust splits the `[p]` arm off (`array_mk_ty_at`,
`array_mk_ty_body`) for its nesting only. -/
def arrayMkTyOk : Option IConstantInfo → AM Bool
  | some ci => do
    let cv := ci.toConstantVal
    match cv.levelParams with
    | [p] => do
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
      let t ← internE (.forallE sort inner)
      pure (cv.type == t)
    | _ => pure false
  | none => pure false

/-- con-leche: ConLeche/Kernel/CoreDefs.lean:581-590 byteArrayMkTyOk — the stored
`ByteArray.mk` declaration has the expected shape `ByteArray.mk : Array.{0}
UInt8 → ByteArray`. -/
def byteArrayMkTyOk (ci : Option IConstantInfo) : AM Bool := do
  let an ← pinArray
  let ac ← constEZero an
  let un ← pinUInt8
  let uc ← constE un
  let dom ← internE (.app ac uc)
  let bn ← pinByteArray
  let bc ← constE bn
  let t ← internE (.forallE dom bc)
  pure (lpFreeTyIs ci t)

/-- con-leche: ConLeche/Kernel/CoreDefs.lean:592-600 uint8OfNatTyOk — the stored
`UInt8.ofNat` declaration has the expected shape `UInt8.ofNat : Nat → UInt8`. -/
def uint8OfNatTyOk (ci : Option IConstantInfo) : AM Bool := do
  let nt ← pinNat
  let un ← pinUInt8
  let t ← arrowConsts nt un
  pure (lpFreeTyIs ci t)

/-- con-leche: ConLeche/Kernel/CoreDefs.lean:626-646 litShapeOk — **the shape a
declaration at a literal's name must have**, its level parameters and type,
checked at the declaration; any other name passes.  A declaration check cannot
show a kind, so the three `Nat` names are read at the kinds their guards ask
for.  The cited `if`-chain, each name pinned only when the chain reaches it
(the Rust splits it into `lit_shape_ok`, `…_str`, `…_rest`, `…_bytes` for its
nesting only). -/
def litShapeOk (c : IConstantInfo) : AM Bool := do
  let n := c.name
  let a0 ← pinNat
  if n == a0 then natIndOk (some (.indInfo c.toConstantVal {}))
  else if n == (← pinNatZero) then natZeroOk (some (.ctorInfo c.toConstantVal 0 0 a0))
  else if n == (← pinNatSucc) then natSuccOk (some (.ctorInfo c.toConstantVal 0 1 a0))
  else if n == (← pinString) then stringTyOk (some c)
  else if n == (← pinStringOfByteArray) then stringOfByteArrayTyOk (some c)
  else if n == (← pinList) then listTyOk (some c)
  else if n == (← pinListNil) then listNilTyOk (some c)
  else if n == (← pinListCons) then listConsTyOk (some c)
  else if n == (← pinByteArray) then byteArrayTyOk (some c)
  else if n == (← pinByteArrayMk) then byteArrayMkTyOk (some c)
  else if n == (← pinArray) then arrayTyOk (some c)
  else if n == (← pinArrayMk) then arrayMkTyOk (some c)
  else if n == (← pinUInt8) then uint8TyOk (some c)
  else if n == (← pinUInt8OfNat) then uint8OfNatTyOk (some c)
  else pure true

/-! ## Structural-`Nat` literal acceleration

con-leche's certified fast path (`Core.lean:514-863`): an operation
participates only when its defining recurrence equations hold by
definitional equality — checked once, at its check, so *presence in the store
is the certificate*.  The sixteen reserved names are interned here exactly
as the literal guards' are. -/

/-- con-leche: ConLeche/Kernel/CoreDefs.lean:678 natPredName -/
def natPredName : AM NIdx := pinNatPred
/-- con-leche: ConLeche/Kernel/CoreDefs.lean:679 natAddName -/
def natAddName : AM NIdx := pinNatAdd
/-- con-leche: ConLeche/Kernel/CoreDefs.lean:680 natSubName -/
def natSubName : AM NIdx := pinNatSub
/-- con-leche: ConLeche/Kernel/CoreDefs.lean:681 natMulName -/
def natMulName : AM NIdx := pinNatMul
/-- con-leche: ConLeche/Kernel/CoreDefs.lean:682 natPowName -/
def natPowName : AM NIdx := pinNatPow
/-- con-leche: ConLeche/Kernel/CoreDefs.lean:683 natBeqName -/
def natBeqName : AM NIdx := pinNatBeq
/-- con-leche: ConLeche/Kernel/CoreDefs.lean:684 natBleName -/
def natBleName : AM NIdx := pinNatBle
/-- con-leche: ConLeche/Kernel/CoreDefs.lean:685 natDivName -/
def natDivName : AM NIdx := pinNatDiv
/-- con-leche: ConLeche/Kernel/CoreDefs.lean:686 natModName -/
def natModName : AM NIdx := pinNatMod
/-- con-leche: ConLeche/Kernel/CoreDefs.lean:687 natGcdName -/
def natGcdName : AM NIdx := pinNatGcd
/-- con-leche: ConLeche/Kernel/CoreDefs.lean:688 natLandName -/
def natLandName : AM NIdx := pinNatLand
/-- con-leche: ConLeche/Kernel/CoreDefs.lean:689 natLorName -/
def natLorName : AM NIdx := pinNatLor
/-- con-leche: ConLeche/Kernel/CoreDefs.lean:690 natXorName -/
def natXorName : AM NIdx := pinNatXor
/-- con-leche: ConLeche/Kernel/CoreDefs.lean:691 natShiftLeftName -/
def natShiftLeftName : AM NIdx := pinNatShiftLeft
/-- con-leche: ConLeche/Kernel/CoreDefs.lean:692 natShiftRightName -/
def natShiftRightName : AM NIdx := pinNatShiftRight
/-- con-leche: ConLeche/Kernel/CoreDefs.lean:693 boolName -/
def boolName : AM NIdx := pinBool
/-- con-leche: ConLeche/Kernel/CoreDefs.lean:705 boolTrueName -/
def boolTrueName : AM NIdx := pinBoolTrue
/-- con-leche: ConLeche/Kernel/CoreDefs.lean:706 boolFalseName -/
def boolFalseName : AM NIdx := pinBoolFalse
/-- con-leche: ConLeche/Kernel/CoreDefs.lean:695-697 eagerReduceName -/
def eagerReduceName : AM NIdx := pinEagerReduce

/-- con-leche: ConLeche/Kernel/CoreDefs.lean:699-704 Expr.isEagerReduce — is
`e` of the form `eagerReduce _ _` (official `is_eager_reduce`): the head
constant `eagerReduce`, exactly two arguments, any universe levels. -/
def isEagerReduce (h : EIdx) : AM Bool := do
  if h.tag == ETag.app then
    match ← viewApp h with
    | none => failDanglingE
    | some (f, _) =>
      if f.tag == ETag.app then
        match ← viewApp f with
        | none => failDanglingE
        | some (g, _) =>
          if g.tag == ETag.const then
            match ← viewConst g with
            | none => failDanglingE
            | some (c, _) => do
              let er ← eagerReduceName
              pure (c == er)
          else pure false
      else pure false
  else pure false

/-- con-leche: ConLeche/Kernel/CoreDefs.lean:709-717 natOpNames — the certified
structural-`Nat` operations. -/
def natOpNames : AM (List NIdx) := do
  let a ← natPredName; let b ← natAddName; let c ← natSubName
  let d ← natMulName; let e ← natPowName; let f ← natBeqName
  let g ← natBleName
  pure [a, b, c, d, e, f, g]

/-- con-leche: ConLeche/Kernel/CoreDefs.lean:719-732 natDivModNames — the
WF-recursive operations with a *pinned-declaration* certified fast path. -/
def natDivModNames : AM (List NIdx) := do
  let a ← natDivName; let b ← natModName; let c ← natGcdName
  let d ← natLandName; let e ← natLorName; let f ← natXorName
  let g ← natShiftLeftName; let h ← natShiftRightName
  pure [a, b, c, d, e, f, g, h]

/-- con-leche: ConLeche/Kernel/CoreDefs.lean:734-735 byteArraySizeName —
`ByteArray.size`, off the pin table. -/
def byteArraySizeName : AM NIdx := pinByteArraySize

/-- con-leche: ConLeche/Kernel/CoreDefs.lean:737-738 byteArrayGetAsNatName —
`ByteArray.getAsNat!`, off the pin table. -/
def byteArrayGetAsNatName : AM NIdx := pinByteArrayGetAsNat

/-- con-leche: ConLeche/Kernel/CoreDefs.lean:740-745 byteOpNames — **the
certified byte array operations** (lean4#16917): `ByteArray.size`,
`ByteArray.getAsNat!` and `UInt8.ofNat`. -/
def byteOpNames : AM (List NIdx) := do
  let a ← byteArraySizeName
  let b ← byteArrayGetAsNatName
  let c ← pinUInt8OfNat
  pure [a, b, c]

/-- con-leche: ConLeche/Kernel/CoreDefs.lean:747-752 natOpName — **the
certified operations' names**: the fast path fires on them by name, so only a
definition may take one (`checkConstantVal`, `reservedRecName`): the structural
`Nat` operations, the WF-recursive ones, the byte array operations and the old
string-literal rule's two names. -/
def natOpName (n : NIdx) : AM Bool := do
  let ops ← natOpNames
  if ops.contains n then pure true else do
    let dms ← natDivModNames
    if dms.contains n then pure true else do
      let bs ← byteOpNames
      if bs.contains n then pure true else do
        let gs ← ofListGateNames
        pure (gs.contains n)

/-- con-leche: ConLeche/Kernel/CoreDefs.lean:801-824 natOpDeps — the operations
(transitively) involved in `c`'s recurrences. -/
def natOpDeps (c : NIdx) : AM (List NIdx) := do
  let pr ← natPredName; let ad ← natAddName; let su ← natSubName
  let mu ← natMulName; let po ← natPowName; let be ← natBeqName
  let bl ← natBleName; let di ← natDivName; let mo ← natModName
  let gc ← natGcdName; let la ← natLandName; let lo ← natLorName
  let xo ← natXorName; let sl ← natShiftLeftName; let sr ← natShiftRightName
  if c == pr then pure [pr]
  else if c == ad then pure [ad]
  else if c == su then pure [pr, su]
  else if c == mu then pure [ad, mu]
  else if c == po then pure [ad, mu, po]
  else if c == be then pure [be]
  else if c == bl then pure [bl]
  else if c == di then pure [pr, su, bl, di]
  else if c == mo then pure [pr, su, bl, mo]
  else if c == gc then pure [bl, mo, gc]
  else if c == la then pure [ad, mu, bl, di, mo, la]
  else if c == lo then pure [ad, su, mu, bl, di, mo, lo]
  else if c == xo then pure [ad, mu, bl, di, mo, xo]
  else if c == sl then pure [su, mu, bl, sl]
  else if c == sr then pure [su, bl, di, sr]
  else pure []

/-- con-leche: ConLeche/Kernel/CoreDefs.lean:826-855 natOpEquations — `ap1 n a`,
one of the equation builder's three local lambdas.  DESIGN §3.4 forbids the
closure, so each is a named `def`. -/
def natAp1 (n : NIdx) (a : EIdx) : AM EIdx := do
  let f ← constE n
  internE (.app f a)

/-- con-leche: ConLeche/Kernel/CoreDefs.lean:826-855 natOpEquations — `ap2 n a b`. -/
def natAp2 (n : NIdx) (a b : EIdx) : AM EIdx := do
  let f ← natAp1 n a
  internE (.app f b)

/-- con-leche: ConLeche/Kernel/CoreDefs.lean:826-855 natOpEquations — the
defining recurrence equations of a structural-`Nat` operation, over
constructor forms with free variables `d`, `d + 1` (binder-free, so the
equation sides carry no annotations). -/
def natOpEquations (d : Nat) (c : NIdx) : AM (List (EIdx × EIdx)) := do
  let nN ← pinNat
  let natTy ← constE nN
  let x ← internE (.fvar d natTy)
  let y ← internE (.fvar (d + 1) natTy)
  let zN ← pinNatZero
  let z ← constE zN
  let sN ← pinNatSucc
  let sx ← natAp1 sN x
  let sy ← natAp1 sN y
  let bT ← constE (← boolTrueName)
  let bF ← constE (← boolFalseName)
  let pr ← natPredName; let ad ← natAddName; let su ← natSubName
  let mu ← natMulName; let po ← natPowName; let be ← natBeqName
  let bl ← natBleName
  -- the Rust reads all fifteen operation pins at once (`nat_op_pins`), so the
  -- twin does too: a pin read can fail (task #97-T2-LOCKSTEP lane Checker
  -- DeclCheck)
  let _di ← natDivName; let _mo ← natModName; let _gc ← natGcdName
  let _la ← natLandName; let _lo ← natLorName; let _xo ← natXorName
  let _sl ← natShiftLeftName; let _sr ← natShiftRightName
  if c == pr then do
    let l1 ← natAp1 c z
    let l2 ← natAp1 c sx
    pure [(l1, z), (l2, x)]
  else if c == ad then do
    let l1 ← natAp2 c x z
    let l2 ← natAp2 c x sy
    let r2 ← natAp1 sN (← natAp2 c x y)
    pure [(l1, x), (l2, r2)]
  else if c == su then do
    let l1 ← natAp2 c x z
    let l2 ← natAp2 c x sy
    let r2 ← natAp1 pr (← natAp2 c x y)
    pure [(l1, x), (l2, r2)]
  else if c == mu then do
    let l1 ← natAp2 c x z
    let l2 ← natAp2 c x sy
    let r2 ← natAp2 ad (← natAp2 c x y) x
    pure [(l1, z), (l2, r2)]
  else if c == po then do
    let l1 ← natAp2 c x z
    let sz ← natAp1 sN z
    let l2 ← natAp2 c x sy
    let r2 ← natAp2 mu (← natAp2 c x y) x
    pure [(l1, sz), (l2, r2)]
  else if c == be then do
    let l1 ← natAp2 c z z
    let l2 ← natAp2 c z sy
    let l3 ← natAp2 c sx z
    let l4 ← natAp2 c sx sy
    let r4 ← natAp2 c x y
    pure [(l1, bT), (l2, bF), (l3, bF), (l4, r4)]
  else if c == bl then do
    let l1 ← natAp2 c z y
    let l2 ← natAp2 c sx z
    let l3 ← natAp2 c sx sy
    let r3 ← natAp2 c x y
    pure [(l1, bT), (l2, bF), (l3, r3)]
  else pure []

/-- con-leche: ConLeche/Cached/StateC.lean:251-254 natSizeBytes — the official
kernel's size of a numeral in bytes (`lean_nat_size_in_bytes`): 8 bytes per
started 64 bits, and at least 8. -/
def natSizeBytes (n : Nat) : Nat := 8 * (n.log2 / 64 + 1)

/-- con-leche: ConLeche/Cached/StateC.lean:251-254 natSizeBytes
con-leche: ConLeche/Cached/StateC.lean:426-430 maxNatSizeM — whether the numeral
`n` is above the run's maximum `Nat` size, `natSizeBytes n > maxNatSize`. -/
def natSizeRefused (n : Nat) : AM Bool := do
  let m ← maxNatSizeM
  pure (decide (natSizeBytes n > m))

/-- con-leche: ConLeche/Cached/StateC.lean:349-358 natResultRefused
con-leche: ConLeche/Cached/StateC.lean:260-263 natNumeralTooBig
con-leche: ConLeche/Cached/CoreC.lean:550-621 reduceNatI — a computed numeral,
-- con-leche: CHANGED since 2605918c — re-port, re-test, re-prove Core.litNatSized_bridge, then delete this line
refused above the run's maximum `Nat` size (the cited `natNumeralTooBig`),
otherwise interned. -/
def litNatSized (n : Nat) : AM (Option EIdx) := do
  if ← natSizeRefused n then
    fail (.invalid "the kernel refused a `Nat` numeral because its size exceeds the maximum; raise it with --max-nat-size")
  else do
    let x ← internE (.lit (.natVal n))
    pure (some x)

/-- con-leche: ConLeche/Cached/StateC.lean:329-347 natOpRefusal — `a ^ b` has
at most `natSizeBytes a * b` bytes, and a base `≤ 1` gives `0` or `1`. -/
def powRefused (a b : Nat) : AM Bool := do
  if a ≤ 1 then pure false
  else if b = 0 then pure false
  else do
    let m ← maxNatSizeM
    pure (decide (natSizeBytes a > m / b))

/-- con-leche: ConLeche/Cached/StateC.lean:329-347 natOpRefusal
con-leche: ConLeche/Cached/StateC.lean:256-258 natCountMax
con-leche: ConLeche/Cached/StateC.lean:265-268 natCountTooBig — the cited
`Nat.pow` clause: an exponent above `natCountMax` is refused whatever the base,
and so is a result above the maximum size (`powRefused`). -/
def powGuard (a b : Nat) : AM Unit := do
  if b > 4294967295 then
    fail (.invalid "the kernel refused to evaluate `Nat.pow` because its second argument does not fit in a 32-bit unsigned integer")
  else if ← powRefused a b then
    fail (.invalid "the kernel refused to evaluate `Nat.pow` because the result would exceed the maximum numeral size; raise it with --max-nat-size")
  else pure ()

/-- con-leche: ConLeche/Cached/StateC.lean:329-347 natOpRefusal —
`natSizeBytes a + b / 8 + 1 > maxNatSize`, the `/ 8` a shift. -/
def shiftLeftRefused (a b : Nat) : AM Bool := do
  let m ← maxNatSizeM
  pure (decide (m < natSizeBytes a + Nat.shiftRight b 3 + 1))

/-- con-leche: ConLeche/Cached/StateC.lean:329-347 natOpRefusal — the cited
`Nat.shiftLeft` clause: `0 <<< b = 0` computes; otherwise an amount above
`natCountMax` is refused, and so is a result above the maximum size
(`shiftLeftRefused`). -/
def shiftLeftGuard (a b : Nat) : AM Unit := do
  if a = 0 then pure ()
  else if b > 4294967295 then
    fail (.invalid "the kernel refused to evaluate `Nat.shiftLeft` because its second argument does not fit in a 32-bit unsigned integer")
  else if ← shiftLeftRefused a b then
    fail (.invalid "the kernel refused a `Nat` numeral because its size exceeds the maximum; raise it with --max-nat-size")
  else pure ()

/-- con-leche: ConLeche/Cached/StateC.lean:278-282 NatBinOp — the fourteen
binary `Nat` operations the kernel computes on literals, in the order of
`reduceNat`'s name test.  `reduceNat` finds the operation once
(`natBinOpOfName?`) and dispatches on it (`natBinOpResult`). -/
inductive NatBinOp where
  | add | sub | mul | pow | beq | ble | div | mod | gcd | land | lor | xor
  | shiftLeft | shiftRight

/-- con-leche: ConLeche/Cached/StateC.lean:312-327 NatBinOp.result
con-leche: ConLeche/Cached/StateC.lean:329-347 natOpRefusal
con-leche: ConLeche/Cached/StateC.lean:349-358 natResultRefused — the reduct
of `op` on literal arguments.  `ron::Nat` is con-leche's `Nat` here, and a
literal is a `Literal` value in a `lit` node.  The refusals are by operation,
in the operation's arm: `pow` and `shiftLeft` are refused before computing
(`powGuard`, `shiftLeftGuard`: the cited `natOpRefusal`), an `add`, `sub` or
`mul` result after it (`litNatSized`: `natResultRefused`). -/
def natBinOpResult (op : NatBinOp) (a b : Nat) : AM (Option EIdx) := do
  match op with
  | .add => litNatSized (a + b)
  | .sub => litNatSized (a - b)
  | .mul => litNatSized (a * b)
  | .pow => do
    powGuard a b
    let x ← internE (.lit (.natVal (a ^ b))); pure (some x)
  | .beq => do
    let n ← if a = b then boolTrueName else boolFalseName
    let x ← constE n
    pure (some x)
  | .ble => do
    let n ← if a <= b then boolTrueName else boolFalseName
    let x ← constE n
    pure (some x)
  | .div => do let x ← internE (.lit (.natVal (a / b))); pure (some x)
  | .mod => do let x ← internE (.lit (.natVal (a % b))); pure (some x)
  | .gcd => do let x ← internE (.lit (.natVal (Nat.gcd a b))); pure (some x)
  | .land => do let x ← internE (.lit (.natVal (Nat.land a b))); pure (some x)
  | .lor => do let x ← internE (.lit (.natVal (Nat.lor a b))); pure (some x)
  | .xor => do let x ← internE (.lit (.natVal (Nat.xor a b))); pure (some x)
  | .shiftLeft => do
    shiftLeftGuard a b
    let x ← internE (.lit (.natVal (Nat.shiftLeft a b))); pure (some x)
  | .shiftRight => do let x ← internE (.lit (.natVal (Nat.shiftRight a b))); pure (some x)

/-- con-leche: ConLeche/Kernel/CoreDefs.lean:884-911 natOpGuard — the dependency
half of the guard: every dependency stored, of any kind.  con-leche writes
`(natOpDeps c).all (fun n => (env.find? n).isSome)`; DESIGN §3.4's rule for a
`List` walk is a named helper, so this is one. -/
def natOpDepsStored (fe : IFEnv) : List NIdx → AM Bool
  | [] => pure true
  | n :: ns =>
    match fe.find? n with
    | some _ => natOpDepsStored fe ns
    | none => pure false

/-- con-leche: ConLeche/Kernel/CoreDefs.lean:884-911 natOpGuard — a stored
`Bool` constructor's conjunct, `ci.toConstantVal.levelParams.isEmpty &&
ci.toConstantVal.type == .const boolName []`: level-free, at the type `Bool`
itself (con-leche's task #342).  The `&&` short-circuits as con-leche's does;
the type test is handle equality against the interned `Bool` (exactness). -/
def boolCtorOk (ci : IConstantInfo) : AM Bool := do
  let cv := ci.toConstantVal
  if cv.levelParams.isEmpty then do
    let b ← constE (← boolName)
    pure (cv.type == b)
  else pure false

/-- con-leche: ConLeche/Kernel/CoreDefs.lean:884-911 natOpGuard
con-leche: ConLeche/Kernel/FEnv.lean:488-501 natOpGuardF
Stored-constant guards for op `c`: the `Nat` basis, every dependency stored,
and (for the `Bool`-valued ops and the `ble`-guarded
`div`/`mod`) the `Bool` constructors stored, level-free, at the type `Bool`
itself (`boolCtorOk`). -/
def natOpGuard (fe : IFEnv) (c : NIdx) : AM Bool := do
  if !(← natLitSupported fe) then pure false else do
    let deps ← natOpDeps c
    if !(← natOpDepsStored fe deps) then pure false else do
      let be ← natBeqName
      let bl ← natBleName
      let dm ← natDivModNames
      if c == be || c == bl || dm.contains c then do
        let bt ← boolTrueName
        let okT ←
          match fe.find? bt with
          | some ci => boolCtorOk ci
          | none => pure false
        if !okT then pure false else do
          let bf ← boolFalseName
          match fe.find? bf with
          | some ci => boolCtorOk ci
          | none => pure false
      else pure true

/-- con-leche: ConLeche/Kernel/CoreDefs.lean:913-920 Expr.substConst0 —
substitute the level-monomorphic constant `n` by `r` through an application
spine and projections (the equation sides are binder-free, so only `app` and
`proj` recurse). -/
def substConst0 (n : NIdx) (r : EIdx) : Nat → EIdx → AM EIdx
  | 0, _ => fail (.internal "fuel exhausted: substConst0")
  | fuel + 1, h => do
    match ← view h with
    | .const c us => do
      let el ← emptyLevels
      if c == n && us == el then pure r else pure h
    | .app f a => do
      let f' ← substConst0 n r fuel f
      let a' ← substConst0 n r fuel a
      internE (.app f' a')
    | .proj sn i e2 => do
      let x ← substConst0 n r fuel e2
      internE (.proj sn i x)
    | _ => pure h

/-- con-leche: ConLeche/Kernel/CoreDefs.lean:922-938 Expr.substConstAll —
substitute the level-monomorphic constant `n` by the *closed* term `r`
everywhere, including under binders.  `fvar` annotations are not entered. -/
def substConstAll (n : NIdx) (r : EIdx) : Nat → EIdx → AM EIdx
  | 0, _ => fail (.internal "fuel exhausted: substConstAll")
  | fuel + 1, h => do
    match ← view h with
    | .const c us => do
      let el ← emptyLevels
      if c == n && us == el then pure r else pure h
    | .app f a => do
      let f' ← substConstAll n r fuel f
      let a' ← substConstAll n r fuel a
      internE (.app f' a')
    | .lam ty b => do
      let ty' ← substConstAll n r fuel ty
      let b' ← substConstAll n r fuel b
      internLamE ty' b'
    | .forallE ty b => do
      let ty' ← substConstAll n r fuel ty
      let b' ← substConstAll n r fuel b
      internForallEE ty' b'
    | .letE ty v b => do
      let ty' ← substConstAll n r fuel ty
      let v' ← substConstAll n r fuel v
      let b' ← substConstAll n r fuel b
      internE (.letE ty' v' b')
    | .proj s i e => do
      let e' ← substConstAll n r fuel e
      internE (.proj s i e')
    | _ => pure h

/-- con-leche: ConLeche/Kernel/CoreDefs.lean:940-950 natOpCod — the pinned
codomain of a structural-`Nat` operation: `Bool` for the comparisons, `Nat`
otherwise. -/
def natOpCod (fe : IFEnv) (c : NIdx) (e : EIdx) : AM Bool := do
  let be ← natBeqName
  let bl ← natBleName
  if c == be || c == bl then do
    let bn ← boolName
    let bc ← constE bn
    if e != bc then pure false else
      match fe.find? bn with
      | some ci => do
        let cv := ci.toConstantVal
        let s1 ← sortOne
        pure (cv.levelParams.isEmpty && cv.type == s1)
      | none => pure false
  else do
    let nn ← pinNat
    let nc ← constE nn
    pure (e == nc)

/-- con-leche: ConLeche/Kernel/CoreDefs.lean:952-967 natOpTyPinned — the pinned
type of a certified `Nat` operation: `Nat → Nat` for the unary `pred`,
`Nat → Nat → Nat` for the arithmetic operations, `Nat → Nat → Bool` for the
comparisons. -/
def natOpTyPinned (fe : IFEnv) (c : NIdx) (ty : EIdx) : AM Bool := do
  let nn ← pinNat
  let nc ← constE nn
  let pr ← natPredName
  if c == pr then do
    if ty.tag == ETag.forallE then
      match ← view ty with
      | .forallE dom body =>
        if dom == nc then natOpCod fe c body else pure false
      | _ => pure false
    else pure false
  else do
    if ty.tag == ETag.forallE then
      match ← view ty with
      | .forallE dom rest => do
        if rest.tag == ETag.forallE then
          match ← view rest with
          | .forallE dom2 body =>
            if dom == nc && dom2 == nc then natOpCod fe c body else pure false
          | _ => pure false
        else pure false
      | _ => pure false
    else pure false

/-- con-leche: ConLeche/Kernel/CoreDefs.lean:969-975 natOpStoredOk — op `n` is
stored as a level-monomorphic definition with the pinned type. -/
def natOpStoredOk (fe : IFEnv) (n : NIdx) : AM Bool := do
  match fe.find? n with
  | some (.defnInfo cv _ _) =>
    if cv.levelParams.isEmpty then natOpTyPinned fe n cv.type else pure false
  | _ => pure false

/-! ## The certified byte array operations (lean4#16917)

`ByteArray.size`, `ByteArray.getAsNat!` and `UInt8.ofNat` are certified as the
structural `Nat` operations are: at the definition's check, in the environment
before it is stored, its recurrences hold by definitional equality, its
self-references replaced by its value, and its type is pinned. -/

/-- con-leche: ConLeche/Kernel/CoreDefs.lean:990-993 byteArrayOfList — the
constructor form of a byte array over the byte list `l`: `ByteArray.mk
(Array.mk.{0} UInt8 l)`. -/
def byteArrayOfList (l : EIdx) : AM EIdx := do
  let amn ← pinArrayMk
  let amc ← constEZero amn
  let un ← pinUInt8
  let uc ← constE un
  let am ← internE (.app amc uc)
  let arr ← internE (.app am l)
  let bmn ← pinByteArrayMk
  let bmc ← constE bmn
  internE (.app bmc arr)

/-- con-leche: ConLeche/Kernel/CoreDefs.lean:995-997 byteListCons — `List.cons.{0}
UInt8 x l`. -/
def byteListCons (x l : EIdx) : AM EIdx := do
  let lcn ← pinListCons
  let lcc ← constEZero lcn
  let un ← pinUInt8
  let uc ← constE un
  let f1 ← internE (.app lcc uc)
  let f2 ← internE (.app f1 x)
  internE (.app f2 l)

/-- con-leche: ConLeche/Kernel/CoreDefs.lean:999-1000 byteListNil — `List.nil.{0}
UInt8`. -/
def byteListNil : AM EIdx := do
  let lnn ← pinListNil
  let lnc ← constEZero lnn
  let un ← pinUInt8
  let uc ← constE un
  internE (.app lnc uc)

/-- con-leche: ConLeche/Kernel/CoreDefs.lean:1002-1005 byteNat — a byte's number,
`x.toBitVec.toFin.val`, as three projections (field 0 of `UInt8`, of `BitVec`,
of `Fin`). -/
def byteNat (x : EIdx) : AM EIdx := do
  let un ← pinUInt8
  let p1 ← internE (.proj un 0 x)
  let bv ← pinBitVec
  let p2 ← internE (.proj bv 0 p1)
  let fi ← pinFin
  internE (.proj fi 0 p2)

/-- con-leche: ConLeche/Kernel/CoreDefs.lean:1007-1029 byteOpEquations — the
defining recurrences of a certified byte array operation, over constructor
forms with the free variables `x : UInt8` (`d`), `l : List UInt8` (`d + 1`)
and `i : Nat` (`d + 2`) (binder-free).  The cited `let` prefix, then the
three-way `if` chain.  The Rust interns the prefix into a record
(`ByteEqCtx`, `byte_eq_ctx`, `byte_eq_ctx_rest`) and splits the arms off
(`byte_op_equations_size`, `…_get`, `…_of_nat`): its nesting only. -/
def byteOpEquations (d : Nat) (c : NIdx) : AM (List (EIdx × EIdx)) := do
  let un ← pinUInt8
  let uc ← constE un
  let x ← internE (.fvar d uc)
  let ln ← pinList
  let lc ← constEZero ln
  let lty ← internE (.app lc uc)
  let l ← internE (.fvar (d + 1) lty)
  let nn ← pinNat
  let natTy ← constE nn
  let i ← internE (.fvar (d + 2) natTy)
  let zn ← pinNatZero
  let z ← constE zn
  let sN ← pinNatSucc
  let nilE ← byteListNil
  let baNil ← byteArrayOfList nilE
  let consE ← byteListCons x l
  let baCons ← byteArrayOfList consE
  let baL ← byteArrayOfList l
  let sz ← pinByteArraySize
  let gt ← pinByteArrayGetAsNat
  let on ← pinUInt8OfNat
  if c == sz then do
    let l1 ← natAp1 c baNil
    let l2 ← natAp1 c baCons
    let inner ← natAp1 c baL
    let r2 ← natAp1 sN inner
    pure [(l1, z), (l2, r2)]
  else if c == gt then do
    let l1 ← natAp2 c baNil i
    let si ← natAp1 sN i
    let l2 ← natAp2 c baCons si
    let r2 ← natAp2 c baL i
    let l3 ← natAp2 c baCons z
    let r3 ← byteNat x
    pure [(l1, z), (l2, r2), (l3, r3)]
  else if c == on then do
    let oi ← natAp1 c i
    let l1 ← byteNat oi
    let k ← internE (.lit (.natVal 256))
    let mo ← natModName
    let r1 ← natAp2 mo i k
    pure [(l1, r1)]
  else pure []

/-- con-leche: ConLeche/Kernel/CoreDefs.lean:1031-1038 byteOpTy — the pinned type
of a certified byte array operation: `ByteArray → Nat` for `size`, `ByteArray →
Nat → Nat` for `getAsNat!`, `Nat → UInt8` for `UInt8.ofNat`. -/
def byteOpTy (c : NIdx) : AM EIdx := do
  let sz ← pinByteArraySize
  let gt ← pinByteArrayGetAsNat
  let ba ← pinByteArray
  let nt ← pinNat
  if c == sz then arrowConsts ba nt
  else if c == gt then do
    let bc ← constE ba
    let nn ← arrowConsts nt nt
    internE (.forallE bc nn)
  else do
    let un ← pinUInt8
    arrowConsts nt un

/-- con-leche: ConLeche/Kernel/CoreDefs.lean:1043-1054 byteArraySupported
con-leche: ConLeche/Kernel/DeclCheck.lean:83-93 byteArraySupportedF
`byteLitSupported` but for `UInt8.ofNat`: the support constants the array
operations' recurrences read.  The cited `&&` chain, short-circuiting (the Rust
splits the last five tests off, `byte_array_supported_rest`, for its nesting
only). -/
def byteArraySupported (fe : IFEnv) : AM Bool := do
  if !(← natLitSupported fe) then pure false else do
    let ba ← pinByteArray
    if !(← byteArrayTyOk (fe.find? ba)) then pure false else do
      let bm ← pinByteArrayMk
      if !(← byteArrayMkTyOk (fe.find? bm)) then pure false else do
        let an ← pinArray
        if !(← arrayTyOk (fe.find? an)) then pure false else do
          let am ← pinArrayMk
          if !(← arrayMkTyOk (fe.find? am)) then pure false else do
            let un ← pinUInt8
            if !(← uint8TyOk (fe.find? un)) then pure false else do
              let ln ← pinList
              if !(← listTyOk (fe.find? ln)) then pure false else do
                let nn ← pinListNil
                if !(← listNilTyOk (fe.find? nn)) then pure false else do
                  let cn ← pinListCons
                  listConsTyOk (fe.find? cn)

/-- con-leche: ConLeche/Kernel/CoreDefs.lean:602-616 byteLitSupported
con-leche: ConLeche/Kernel/DeclCheck.lean:95-106 byteLitSupportedF
`natLitSupported` plus `ByteArray`, `ByteArray.mk`, `Array`, `Array.mk`,
`UInt8`, `UInt8.ofNat`, `List`, `List.nil` and `List.cons` stored with exactly
the expected level parameters and types.  The Rust's deviation (order of pure
conjuncts): `byteArraySupported`'s eight tests, then `UInt8.ofNat`'s, where the
cited chain tests `UInt8.ofNat` sixth; every test is a pure lookup and
comparison, so the answer is the same.  After `byteArraySupported` here (the
Rust has it beside `litShapeOk`): a definition precedes its use. -/
def byteLitSupported (fe : IFEnv) : AM Bool := do
  if !(← byteArraySupported fe) then pure false else do
    let un ← pinUInt8OfNat
    uint8OfNatTyOk (fe.find? un)

/-- con-leche: ConLeche/Kernel/CoreDefs.lean:1056-1067 byteOpGuard
con-leche: ConLeche/Kernel/DeclCheck.lean:108-115 byteOpGuardF
**A certified byte array operation's install guard**, read after it is stored:
the byte array's support for `ByteArray.size`; that, `BitVec` and `Fin` for
`ByteArray.getAsNat!`; the `Nat` literal's support, `UInt8`, `BitVec`, `Fin`
and `Nat.mod` for `UInt8.ofNat`. -/
def byteOpGuard (fe : IFEnv) (c : NIdx) : AM Bool := do
  let sz ← pinByteArraySize
  let gt ← pinByteArrayGetAsNat
  let bv ← pinBitVec
  let fi ← pinFin
  if c == sz then byteArraySupported fe
  else if c == gt then do
    let b ← byteArraySupported fe
    pure (b && (fe.find? bv).isSome && (fe.find? fi).isSome)
  else do
    if !(← natLitSupported fe) then pure false else do
      let un ← pinUInt8
      let u ← uint8TyOk (fe.find? un)
      let mo ← natModName
      pure (u && (fe.find? bv).isSome && (fe.find? fi).isSome && (fe.find? mo).isSome)

/-- con-leche: ConLeche/Kernel/CoreDefs.lean:1069-1077 byteOpReads — the names a
byte array operation's install guard reads (`byteOpGuard`), in the cited order.
The Rust splits the array operations' common eight off
(`byte_op_reads_array`) for its nesting only. -/
def byteOpReads (c : NIdx) : AM (List NIdx) := do
  let sz ← pinByteArraySize
  let gt ← pinByteArrayGetAsNat
  let out ← natLitNames
  if c == sz || c == gt then do
    let a ← pinByteArray
    let b ← pinByteArrayMk
    let c' ← pinArray
    let d ← pinArrayMk
    let f ← pinUInt8
    let g ← pinList
    let h ← pinListNil
    let i ← pinListCons
    let out := out ++ [a, b, c', d, f, g, h, i]
    if c == gt then do
      let bv ← pinBitVec
      let fi ← pinFin
      pure (out ++ [bv, fi])
    else pure out
  else do
    let un ← pinUInt8
    let bv ← pinBitVec
    let fi ← pinFin
    let mo ← natModName
    pure (out ++ [un, bv, fi, mo])

/-- con-leche: ConLeche/Kernel/CoreDefs.lean:1079-1083 byteOpStoredOk
con-leche: ConLeche/Kernel/DeclCheck.lean:140-144 byteOpStoredOkF
con-leche: ConLeche/Kernel/CoreDefs.lean:1040-1041 byteOpTyPinned
Byte operation `n` is stored as a level-monomorphic definition with the pinned
type (`byteOpTyPinned`'s comparison inlined, as in the Rust). -/
def byteOpStoredOk (fe : IFEnv) (n : NIdx) : AM Bool := do
  let t ← byteOpTy n
  pure (defnLpFreeTyIs (fe.find? n) t)

/-- con-leche: ConLeche/Kernel/CoreDefs.lean:1085-1088 appOfConst — an
application of the level-free constant `n`, read off a projection's result
type. -/
def appOfConst (n : NIdx) (e : EIdx) : AM Bool := do
  if e.tag == ETag.app then
    match ← viewApp e with
    | none => failDanglingE
    | some (f, _) =>
      if f.tag == ETag.const then
        match ← viewConst f with
        | none => failDanglingE
        | some (h, us) => do
          let el ← emptyLevels
          pure (us == el && h == n)
      else pure false
  else pure false

/-- con-leche: ConLeche/Kernel/CoreDefs.lean:1090-1098 structTypeValued
con-leche: ConLeche/Kernel/DeclCheck.lean:117-124 structTypeValuedF
The stored structure `t` is a type, not a proposition: its stored type ends in
a sort that is not zero at every valuation. -/
def structTypeValued (fe : IFEnv) (t : NIdx) : AM Bool := do
  match fe.find? t with
  | some (.indInfo cvt _) =>
    match ← formerResSort cvt.type with
    | some s => do
      let l ← readLevelM s
      pure (!l.isAlwaysZero)
    | none => pure false
  | _ => pure false

/-- con-leche: ConLeche/Kernel/CoreDefs.lean:1100-1106 byteFieldOk
con-leche: ConLeche/Kernel/DeclCheck.lean:126-131 byteFieldOkF
The test `byteFieldOk` applies to the field's type: the cited `body : Expr →
Bool` argument, which is always one of the two lambdas `appOfConst n` or
`(· == .const n [])`.  Deviation (DESIGN §3.4, no closures): the two as a
datatype, as the Rust's `FieldBody`. -/
inductive FieldBody where
  | appOf (n : NIdx)
  | isConst (n : NIdx)

/-- con-leche: ConLeche/Kernel/CoreDefs.lean:1100-1106 byteFieldOk
con-leche: ConLeche/Kernel/DeclCheck.lean:126-131 byteFieldOkF
Apply a `FieldBody` to a field's type. -/
def fieldBodyOk (body : FieldBody) (e : EIdx) : AM Bool := do
  match body with
  | .appOf n => appOfConst n e
  | .isConst n => do
    let c ← constE n
    pure (e == c)

/-- con-leche: ConLeche/Kernel/CoreDefs.lean:1100-1106 byteFieldOk
con-leche: ConLeche/Kernel/DeclCheck.lean:126-131 byteFieldOkF
Field 0 of the structure `t`: a level-free table of `np` parameters, the
field's type satisfying `body`, and `t` a type. -/
def byteFieldOk (fe : IFEnv) (t : NIdx) (np : Nat) (body : FieldBody) : AM Bool := do
  match fe.findProj? t 0 with
  | some e =>
    if e.numParams == np && e.levelParams.isEmpty then
      if !(← fieldBodyOk body e.body) then pure false else structTypeValued fe t
    else pure false
  | none => pure false

/-- con-leche: ConLeche/Kernel/CoreDefs.lean:1108-1115 byteTowerOk
con-leche: ConLeche/Kernel/CoreDefs.lean:1117-1125 charTowerOk
The towers' common last two steps: field 0 of `BitVec` (one parameter) a
`Fin`, field 0 of `Fin` (one parameter) the type `Nat`.  (The Rust's
`bit_vec_fin_ok`; before `byteTowerOk` here, a definition preceding its use.) -/
def bitVecFinOk (fe : IFEnv) : AM Bool := do
  let bv ← pinBitVec
  let fi ← pinFin
  if !(← byteFieldOk fe bv 1 (.appOf fi)) then pure false else do
    let nt ← pinNat
    byteFieldOk fe fi 1 (.isConst nt)

/-- con-leche: ConLeche/Kernel/CoreDefs.lean:1108-1115 byteTowerOk — **the
projections `byteNat` reads** (`x.toBitVec.toFin.val`): field 0 of `UInt8` is a
`BitVec`, field 0 of `BitVec w` (one parameter) a `Fin`, field 0 of `Fin n` (one
parameter) a `Nat`; all three type-valued structures. -/
def byteTowerOk (fe : IFEnv) : AM Bool := do
  let un ← pinUInt8
  let bv ← pinBitVec
  if !(← byteFieldOk fe un 0 (.appOf bv)) then pure false else bitVecFinOk fe

/-- con-leche: ConLeche/Kernel/CoreDefs.lean:1117-1125 charTowerOk
con-leche: ConLeche/Kernel/DeclCheck.lean:419-424 charTowerOkF
**The projections a character's code point is read through** (task #662,
`c.val.toBitVec.toFin.val`): field 0 of `Char` is a `UInt32`, field 0 of
`UInt32` a `BitVec`, then `byteTowerOk`'s two steps. -/
def charTowerOk (fe : IFEnv) : AM Bool := do
  let ch ← pinChar
  let u32n ← pinUInt32
  if !(← byteFieldOk fe ch 0 (.isConst u32n)) then pure false else do
    let bv ← pinBitVec
    if !(← byteFieldOk fe u32n 0 (.appOf bv)) then pure false else bitVecFinOk fe

/-- con-leche: ConLeche/Kernel/CoreDefs.lean:1127-1129 charCode — a character's
code point, `c.val.toBitVec.toFin.val`, as four projections (task #662). -/
def charCode (c : EIdx) : AM EIdx := do
  let ch ← pinChar
  let p1 ← internE (.proj ch 0 c)
  let u32n ← pinUInt32
  let p2 ← internE (.proj u32n 0 p1)
  let bv ← pinBitVec
  let p3 ← internE (.proj bv 0 p2)
  let fi ← pinFin
  internE (.proj fi 0 p3)

/-- con-leche: ConLeche/Kernel/CoreDefs.lean:1131-1133 byteOpTowerOk
con-leche: ConLeche/Kernel/DeclCheck.lean:133-138 byteOpTowerOkF
The projections an operation's recurrences read: all but `ByteArray.size`'s. -/
def byteOpTowerOk (fe : IFEnv) (c : NIdx) : AM Bool := do
  let sz ← pinByteArraySize
  if c == sz then pure true else byteTowerOk fe

/-- con-leche: ConLeche/Kernel/CoreDefs.lean:1135-1138 rawByteLit? — a byte array
literal, as `reduceNat` reads its argument (official `is_byte_array_lit`): its
bytes. -/
def rawByteLit? (h : EIdx) : AM (Option ByteArray) := do
  if h.tag == ETag.lit then
    match ← viewLit h with
    | none => failDanglingE
    | some (.byteArrayVal b) => pure (some b)
    | some _ => pure none
  else pure none

/-- con-leche: ConLeche/Kernel/CoreDefs.lean:1140-1143 byteGetAsNat —
`ByteArray.getAsNat!` on a literal: the byte at `i` as a number, `0` out of
bounds (official `reduce_byte_array_get_as_nat`). -/
def byteGetAsNat (b : ByteArray) (i : Nat) : Nat :=
  if h : i < b.size then b[i].toNat else 0

/-- con-leche: ConLeche/Cached/StateC.lean:294-310 NatBinOp.ofName?
con-leche: ConLeche/Cached/StateC.lean:284-289 NatBinOp.name — the operation
named `c`, if any: fourteen handle comparisons against the interned pins, in
`reduceNat`'s order.  con-leche compares the cached hashes first (`nameIsC`);
a name here is an interned handle, so each comparison is already one word. -/
def natBinOpOfName? (c : NIdx) : AM (Option NatBinOp) := do
  let ad ← natAddName; let su ← natSubName; let mu ← natMulName
  let po ← natPowName; let be ← natBeqName; let bl ← natBleName
  let di ← natDivName; let mo ← natModName; let gc ← natGcdName
  let la ← natLandName; let lo ← natLorName; let xo ← natXorName
  let sl ← natShiftLeftName; let sr ← natShiftRightName
  if c == ad then pure (some .add) else if c == su then pure (some .sub)
  else if c == mu then pure (some .mul) else if c == po then pure (some .pow)
  else if c == be then pure (some .beq) else if c == bl then pure (some .ble)
  else if c == di then pure (some .div) else if c == mo then pure (some .mod)
  else if c == gc then pure (some .gcd) else if c == la then pure (some .land)
  else if c == lo then pure (some .lor) else if c == xo then pure (some .xor)
  else if c == sl then pure (some .shiftLeft) else if c == sr then pure (some .shiftRight)
  else pure none

/-- con-leche: ConLeche/Kernel/Core.lean:159-217 reduceNat
con-leche: ConLeche/Cached/CoreC.lean:550-621 reduceNatI
-- con-leche: CHANGED since 2605918c — re-port, re-test, re-prove Core.reduceNatByteSize_bridge, then delete this line
`ByteArray.size` on a byte array literal (official `reduce_byte_array_size`):
the argument head-normalised, then, at a byte array literal, its size where its
support is stored (`byteLitStoredBy`, read after the literal test).  No size
refusal, as upstream's (a literal's length is below any bound). -/
def reduceNatByteSize (r : CoreFnsA) (fe : IFEnv) (depth : Nat) (b : EIdx) :
    AM (Option EIdx) := do
  let w ← r.whnf depth b
  match ← rawByteLit? w with
  | some ba =>
    if fe.byteLitStoredBy then do
      let x ← internE (.lit (.natVal ba.size))
      pure (some x)
    else pure none
  | none => pure none

/-- con-leche: ConLeche/Kernel/Core.lean:159-217 reduceNat
con-leche: ConLeche/Cached/CoreC.lean:550-621 reduceNatI
-- con-leche: CHANGED since 2605918c — re-port, re-test, re-prove Core.reduceNatByteGet_bridge, then delete this line
`ByteArray.getAsNat!` on a byte array literal and a `Nat` literal (official
`reduce_byte_array_get_as_nat`): the byte array first, the index only behind a
literal, the guard read after both literal tests. -/
def reduceNatByteGet (r : CoreFnsA) (fe : IFEnv) (depth : Nat) (a b : EIdx) :
    AM (Option EIdx) := do
  let wa ← r.whnf depth a
  match ← rawByteLit? wa with
  | none => pure none
  | some ba => do
    let wb ← r.whnf depth b
    match ← rawNatLit? wb with
    | none => pure none
    | some i =>
      if fe.byteLitStoredBy then do
        let x ← internE (.lit (.natVal (byteGetAsNat ba i)))
        pure (some x)
      else pure none

/-- con-leche: ConLeche/Kernel/Core.lean:159-217 reduceNat
con-leche: ConLeche/Cached/CoreC.lean:550-621 reduceNatI — literal
-- con-leche: CHANGED since 2605918c — re-port, re-test, re-prove Core.reduceNat_bridge, then delete this line
acceleration (the official kernel's `reduceNat`, run in the `whnf` loop
*before* delta-unfolding).  The divergence audit's D15 is preserved: the
FIRST argument is head-normalised and, unless it is a literal, the step
fails WITHOUT touching the second.  The binary operation is found once
(`natBinOpOfName?`, the cached `reduceNatI`'s `NatBinOp.ofName?`) and the
result and its refusals are by operation (`natBinOpResult`); the
specification's name test is the same fourteen names in the same order. -/
def reduceNat (r : CoreFnsA) (fe : IFEnv) (depth : Nat) (e : EIdx) :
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
            match ← rawNatLit? (← r.whnf depth b) with
            | some n => litNatSized (n + 1)
            | none => pure none
          else do
            let sz ← byteArraySizeName
            if c == sz then reduceNatByteSize r fe depth b else pure none
      | .app g a => do
        -- con-leche's `.app (.app (.const c []) a) b`
        if g.tag == ETag.const then
          match ← view g with
          | .const c us => do
            let el ← emptyLevels
            if us != el then pure none else do
              match ← natBinOpOfName? c with
              | some op => do
                match ← rawNatLit? (← r.whnf depth a) with
                | some n₁ => do
                  match ← rawNatLit? (← r.whnf depth b) with
                  | some n₂ => natBinOpResult op n₁ n₂
                  | none => pure none
                | none => pure none
              | none => do
                let gt ← byteArrayGetAsNatName
                if c == gt then reduceNatByteGet r fe depth a b else pure none
          | _ => pure none
        else pure none
      | _ => pure none
    | _ => pure none
  else pure none

/-! ## The certification helpers

con-leche's `Core.lean`:865-1310.  Every one of these recurses structurally
on a LIST (an argument spine, a slot index list), so none of them takes
fuel; what they call into the store does. -/

/-- con-leche: ConLeche/Cached/CoreC.lean:623-647 iotaCertsFullIAux — certify a
-- con-leche: CHANGED since 2605918c — re-port, re-test, re-prove Core.iotaCertsFullAux_bridge, then delete this line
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

/-- con-leche: ConLeche/Kernel/Core.lean:220-235 iotaCertsFull
con-leche: ConLeche/Cached/CoreC.lean:649-652 iotaCertsFullI — the
-- con-leche: CHANGED since 2605918c — re-port, re-test, re-prove Core.iotaCertsFull_bridge, then delete this line
empty-accumulator entry of `iotaCertsFullAux`. -/
def iotaCertsFull (r : CoreFnsA) (fe : IFEnv) (depth : Nat)
    (h : EIdx) (args : List EIdx) : AM Bool :=
  iotaCertsFullAux r fe depth h #[] args.toArray 0

/-- con-leche: ConLeche/Kernel/CoreDefs.lean:1145-1150 piResidual — peel a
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

/-- con-leche: ConLeche/Kernel/Core.lean:237-246 defEqList — pairwise
definitional equality of two spines. -/
def defEqList (r : CoreFnsA) (fe : IFEnv) (depth : Nat) :
    List EIdx → List EIdx → AM Bool
  | [], [] => pure true
  | a :: as, b :: bs => do
    if ← r.defeq depth a b then defEqList r fe depth as bs else pure false
  | _, _ => pure false

/-- con-leche: ConLeche/Kernel/Core.lean:248-262 iotaIndexOk — the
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

/-- con-leche: ConLeche/Kernel/Core.lean:264-286 proofIrrel — proof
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

/-- con-leche: ConLeche/Kernel/Core.lean:288-330 propIrrel — **the hoisted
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

/-- con-leche: ConLeche/Kernel/CoreDefs.lean:1152-1156 etaProjs — the `.proj`
spine, as a counted recursion (con-leche's `(List.range nF).map`). -/
def projNodesGo (T : NIdx) (b : EIdx) : Nat → Nat → AM (List EIdx)
  | 0, _ => pure []
  | n + 1, j => do
    let p ← internE (.proj T j b)
    let rest ← projNodesGo T b n (j + 1)
    pure (p :: rest)

/-- con-leche: ConLeche/Kernel/CoreDefs.lean:1152-1156 etaProjs
con-leche: ConLeche/Cached/CoreC.lean:96-103 projNodesI — the fabricated
projections of a structure-eta spine: the `.proj T j b` nodes, one per field
of the family's projection table. -/
def etaProjs (T : NIdx) (b : EIdx) (nF : Nat) : AM (List EIdx) :=
  projNodesGo T b nF 0

/-- con-leche: ConLeche/Kernel/Basis/Names.lean:133-140 reservedBasisNames —
the names reserved for the pinned basis blocks, interned.  `contains` is
then handle equality, as everywhere else in this module. -/
def reservedBasisNames : AM (List NIdx) :=
  pinReserved

/-- con-leche: ConLeche/Kernel/CoreDefs.lean:777-782 litGuardNames — the names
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

/-- con-leche: ConLeche/Kernel/CoreDefs.lean:784-799 reservedRecName — the last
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

/-- con-leche: ConLeche/Kernel/CoreDefs.lean:784-799 reservedRecName — **a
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

/-- con-leche: ConLeche/Kernel/Core.lean:332-371 structEtaCertWith
con-leche: ConLeche/Cached/CoreC.lean:743-779 structEtaCertWithI — the
-- con-leche: CHANGED since 2605918c — re-port, re-test, re-prove Core.structEtaCertWith_bridge, then delete this line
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

/-- con-leche: ConLeche/Kernel/CoreDefs.lean:1158-1169 etaCtorShape — the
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

/-- con-leche: ConLeche/Kernel/CoreDefs.lean:1171-1194 etaCtorPartial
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

/-- con-leche: ConLeche/Kernel/CoreDefs.lean:1171-1194 etaCtorPartial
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

/-- con-leche: ConLeche/Kernel/CoreDefs.lean:1196-1210 recMajorEta — **does a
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

/-- con-leche: ConLeche/Kernel/CoreDefs.lean:1212-1228 recEtaPartial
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

/-- con-leche: ConLeche/Kernel/CoreDefs.lean:1230-1248 ctorTarget
con-leche: ConLeche/Cached/CoreC.lean:140-153 ctorTargetC — **the constructor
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

/-- con-leche: ConLeche/Kernel/CoreDefs.lean:1250-1255 ctorTargetFor
con-leche: ConLeche/Cached/CoreC.lean:155-157 ctorTargetForC — **the
constructor shortcut's gate**: the target `e` (`ctorTarget`) when the other
side `o`, the one to be head-normalised, is fvar-free or the eager flag is set
(official's `!has_fvar(t) || m_eager_reduce`). -/
def ctorTargetFor (fe : IFEnv) (eager : Bool) (o e : EIdx) : AM (Option NIdx) := do
  if eager then ctorTarget fe e
  else if ← hasFvarFast coreWalkFuel o then pure none
  else ctorTarget fe e

/-- con-leche: ConLeche/Kernel/CoreDefs.lean:1257-1267 ctorHeadAgainst
con-leche: ConLeche/Cached/CoreC.lean:159-167 ctorHeadAgainstC — **a head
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

/-- con-leche: ConLeche/Kernel/Core.lean:373-394 structEtaFull
con-leche: ConLeche/Cached/CoreC.lean:781-790 structEtaFullI — the body of
-- con-leche: CHANGED since 2605918c — re-port, re-test, re-prove Core.structEtaFullAt_bridge, then delete this line
**structure η at a fully applied constructor**, past the constructor-shape
gate: `b`'s io-inferred type, head-normalised, and the certificate against
it. -/
def structEtaFullAt (r : CoreFnsA) (fe : IFEnv)
    (depth : Nat) (a b : EIdx) : AM Bool := do
  let tb ← r.inferIO depth b
  let wtb ← r.whnf depth tb
  structEtaCertWith r fe depth a b wtb

/-- con-leche: ConLeche/Kernel/Core.lean:373-394 structEtaFull
con-leche: ConLeche/Cached/CoreC.lean:781-790 structEtaFullI — **structure η
-- con-leche: CHANGED since 2605918c — re-port, re-test, re-prove Core.structEtaFull_bridge, then delete this line
at a fully applied constructor**.  The constructor-shape test comes FIRST (the
divergence audit's D13). -/
def structEtaFull (r : CoreFnsA) (fe : IFEnv)
    (depth : Nat) (a b : EIdx) : AM Bool := do
  if ← etaCtorShape fe a then structEtaFullAt r fe depth a b
  else pure false

/-- con-leche: ConLeche/Kernel/Core.lean:396-408 structEtaExpand
con-leche: ConLeche/Cached/CoreC.lean:792-800 structEtaExpandI — **the
-- con-leche: CHANGED since 2605918c — re-port, re-test, re-prove Core.structEtaExpand_bridge, then delete this line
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

/-- con-leche: ConLeche/Kernel/Core.lean:410-428 structEtaCert
con-leche: ConLeche/Cached/CoreC.lean:802-814 structEtaCertI — the
-- con-leche: CHANGED since 2605918c — re-port, re-test, re-prove Core.structEtaCertPartial_bridge, then delete this line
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

/-- con-leche: ConLeche/Kernel/Core.lean:410-428 structEtaCert
con-leche: ConLeche/Cached/CoreC.lean:802-814 structEtaCertI — structural eta
-- con-leche: CHANGED since 2605918c — re-port, re-test, re-prove Core.structEtaCert_bridge, then delete this line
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

/-- con-leche: ConLeche/Kernel/Core.lean:430-435 isPropType
con-leche: ConLeche/Cached/CoreC.lean:816-824 isPropTypeI — **is a
-- con-leche: CHANGED since 2605918c — re-port, re-test, re-prove Core.isPropType_bridge, then delete this line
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

/-- con-leche: ConLeche/Kernel/Core.lean:437-450 majorIsProof
con-leche: ConLeche/Cached/CoreC.lean:826-835 majorIsProofI — **is a recursor's
-- con-leche: CHANGED since 2605918c — re-port, re-test, re-prove Core.majorIsProof_bridge, then delete this line
major premise a proof?** (official's `is_prop(infer_type(major))`,
lean4#15371): the rules' family first (`rulesNeverZero`), then the head-symbol
readers, then `isPropType` of the major's io-inferred type. -/
def majorIsProof (r : CoreFnsA) (fe : IFEnv) (depth : Nat) (rules : List IRecRule)
    (m : EIdx) : AM Bool := do
  if rulesNeverZero fe rules then pure false
  else if ← notProofFast fe coreWalkFuel m then pure false
  else if ← isProofFast fe coreWalkFuel m then pure true
  else isPropType r depth (← r.inferIO depth m)

/-- con-leche: ConLeche/Kernel/Core.lean:452-467 unitLikeFields
con-leche: ConLeche/Cached/CoreC.lean:837-850 unitLikeFieldsI — **the field
-- con-leche: CHANGED since 2605918c — re-port, re-test, re-prove Core.unitLikeFields_bridge, then delete this line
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

/-- con-leche: ConLeche/Kernel/Core.lean:469-472 unitLikeFuel — recursion
budget of the unit-like test (`unitLikeLoop`).  Exhaustion is "not
unit-like", which is always sound. -/
@[noinline] def unitLikeFuel : Nat := 4611686018427387904  -- 2^62

/-- con-leche: ConLeche/Kernel/CoreDefs.lean:1277-1304 unitLikeShape
con-leche: ConLeche/Kernel/CoreDefs.lean:1269-1275 unitFieldTele
con-leche: ConLeche/Cached/CoreC.lean:105-126 unitLikeShapeF — the field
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

/-- con-leche: ConLeche/Kernel/CoreDefs.lean:1277-1304 unitLikeShape
con-leche: ConLeche/Cached/CoreC.lean:105-126 unitLikeShapeF — **the shape of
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

/-- con-leche: ConLeche/Kernel/Core.lean:474-484 unitLikeStruct
con-leche: ConLeche/Cached/CoreC.lean:852-857 unitLikeStructI — **the
-- con-leche: CHANGED since 2605918c — re-port, re-test, re-prove Core.unitLikeStruct_bridge, then delete this line
structure arm of official's `is_unit_like`**: `w`, a head normal form that is
no ∀, is an instance of a stored η family every field of whose constructor,
at the instance's parameters, has a proposition or a unit-like type (`ul`). -/
def unitLikeStruct (r : CoreFnsA) (ul : Nat → EIdx → AM Bool) (fe : IFEnv)
    (depth : Nat) (w : EIdx) : AM Bool := do
  match ← unitLikeShape fe w with
  | some (tele, n) => unitLikeFields r ul n depth tele
  | none => pure false

/-- con-leche: ConLeche/Kernel/Core.lean:486-498 unitLikeLoop
con-leche: ConLeche/Cached/CoreC.lean:859-868 unitLikeLoopI — **is a type
-- con-leche: CHANGED since 2605918c — re-port, re-test, re-prove Core.unitLikeLoop_bridge, then delete this line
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

/-- con-leche: ConLeche/Kernel/Core.lean:500-517 structUnitCert
con-leche: ConLeche/Cached/CoreC.lean:870-881 structUnitCertI —
-- con-leche: CHANGED since 2605918c — re-port, re-test, re-prove Core.structUnitCert_bridge, then delete this line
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

/-- con-leche: ConLeche/Kernel/Core.lean:519-545 etaCert — eta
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

/-- con-leche: ConLeche/Kernel/Core.lean:547-558 formerSortLoop
con-leche: ConLeche/Cached/CoreC.lean:908-921 formerSortLoopI
-- con-leche: CHANGED since 2605918c — re-port, re-test, re-prove Core.formerSortLoop_bridge, then delete this line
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

/-- con-leche: ConLeche/Kernel/Core.lean:560-573 formerNeverZeroAt
con-leche: ConLeche/Cached/CoreC.lean:923-933 formerNeverZeroI
-- con-leche: CHANGED since 2605918c — re-port, re-test, re-prove Core.formerNeverZeroAt_bridge, then delete this line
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

/-- con-leche: ConLeche/Kernel/Core.lean:575-596 iotaCase3At
con-leche: ConLeche/Cached/CoreC.lean:935-945 iotaCase3I
-- con-leche: CHANGED since 2605918c — re-port, re-test, re-prove Core.iotaCase3At_bridge, then delete this line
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

/-- con-leche: ConLeche/Kernel/CoreDefs.lean:1501-1512 iotaNoCert — **a rule
fires with no certificate, by the stored facts** (the ι case split's case 2
read off the records): at a K recursor, or where the constructor's family
(stored at its `induct`) records a sort that is never zero (`neverZero`) and
has `n` level parameters, the comparand levels' count.  The family's record
is read in place (`ctorFamily` without the copy). -/
def iotaNoCert (fe : IFEnv) (isK : Bool) (induct : NIdx) (n : Nat) : Bool :=
  if isK then true
  else
    match fe.find? induct with
    | some (.indInfo cvT caps) => caps.neverZero && cvT.levelParams.length == n
    | _ => false

/-- con-leche: ConLeche/Kernel/CoreDefs.lean:1488-1494 recFireLevelCount — **how
many comparand levels a rule has** (`recFireLevels`' length, read without
substituting). -/
def recFireLevelCount (rl : IRecRule) (cvjLps : List NIdx) : Nat :=
  match rl.fire with
  | .nested lvls _ => lvls.length
  | .plain => cvjLps.length
  | .levels lvls => lvls.length

/-- con-leche: ConLeche/Kernel/CoreDefs.lean:1306-1310 etaFabArgsE — the
eta-rescue fabrication's argument spine: the major's type's arguments, then
the major's projections (`etaProjs`). -/
def etaFabArgsE (T : NIdx) (targs : List EIdx) (major : EIdx) (nF : Nat) :
    AM (List EIdx) := do
  let ps ← etaProjs T major nF
  pure (targs ++ ps)

/-- con-leche: ConLeche/Kernel/CoreDefs.lean:1418-1434 etaRescueTable? — **the
structure-η rescue's standing condition, at use**: the single rule's
constructor `ctor` (stored as `cvj`) is the constructor of its family's
projection table `tbl?` (the family `cvT` structure-like, `IIndCaps.eta`), and
carries the family's level parameters; the table, for the fabrication's
counts. -/
def etaRescueTable? (tbl? : Option IProjTable) (ctor : NIdx) (cvj cvT : IConstantVal)
    (caps : IIndCaps) : Option IProjTable :=
  match tbl? with
  | none => none
  | some t =>
    if caps.eta && t.ctor == ctor && cvj.levelParams == cvT.levelParams then some t
    else none

/-! ## The stuck-major rescue and the ι step

con-leche's `Core.lean`:1311-1832. -/

/-- con-leche: ConLeche/Kernel/Core.lean:607-710 majorToCtor
con-leche: ConLeche/Cached/CoreC.lean:947-1018 majorToCtorI — the scope guard
-- con-leche: CHANGED since 2605918c — re-port, re-test, re-prove Core.fabScopeOk_bridge, then delete this line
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

/-- con-leche: ConLeche/Kernel/Core.lean:607-710 majorToCtor
con-leche: ConLeche/Cached/CoreC.lean:947-1018 majorToCtorI — **the
-- con-leche: CHANGED since 2605918c — re-port, re-test, re-prove Core.majorToCtorRescue_bridge, then delete this line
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

/-- con-leche: ConLeche/Kernel/Core.lean:607-710 majorToCtor
con-leche: ConLeche/Cached/CoreC.lean:947-1018 majorToCtorI — the rescue,
-- con-leche: CHANGED since 2605918c — re-port, re-test, re-prove Core.majorToCtor_bridge, then delete this line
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

/-- con-leche: ConLeche/Kernel/Core.lean:712-796 prepareMajor
con-leche: ConLeche/Cached/CoreC.lean:1020-1041 prepareMajorI — the non-K path
-- con-leche: CHANGED since 2605918c — re-port, re-test, re-prove Core.prepareMajorWhnf_bridge, then delete this line
past a rescue that produced no constructor (or produced `Nat.succ x`):
head-normalize the major, convert a `Nat` literal one layer (`litToCtorIfNat`),
try the rescue once more on the reduct. -/
def prepareMajorWhnf (mode : CheckMode) (r : CoreFnsA) (fe : IFEnv) (depth : Nat)
    (recName : NIdx) (isK : Bool) (rules : List IRecRule) (majorE : EIdx) :
    AM MajorView := do
  let major₀ ← r.whnf depth majorE
  let major₁ ← litToCtorIfNat fe major₀
  majorToCtor mode r fe depth recName isK rules major₁

/-- con-leche: ConLeche/Kernel/Core.lean:712-796 prepareMajor
con-leche: ConLeche/Cached/CoreC.lean:1020-1041 prepareMajorI — the non-K path
-- con-leche: CHANGED since 2605918c — re-port, re-test, re-prove Core.prepareMajorProof_bridge, then delete this line
past a rescue that produced no constructor (or `Nat.succ x`): a major that is
a proof (`majorIsProof`, con-leche task #658) is left as found and the redex
is stuck; any other is head-normalized (`prepareMajorWhnf`). -/
def prepareMajorProof (mode : CheckMode) (r : CoreFnsA) (fe : IFEnv) (depth : Nat)
    (recName : NIdx) (isK : Bool) (rules : List IRecRule) (vE : MajorView) :
    AM MajorView := do
  if ← majorIsProof r fe depth rules vE.expr then pure vE
  else prepareMajorWhnf mode r fe depth recName isK rules vE.expr

/-- con-leche: ConLeche/Kernel/Core.lean:712-796 prepareMajor
con-leche: ConLeche/Cached/CoreC.lean:1020-1041 prepareMajorI — the major
-- con-leche: CHANGED since 2605918c — re-port, re-test, re-prove Core.prepareMajor_bridge, then delete this line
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

/-- con-leche: ConLeche/Kernel/CoreDefs.lean:1452-1474 recFireComparands — the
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

/-- con-leche: ConLeche/Kernel/CoreDefs.lean:1452-1474 recFireComparands — the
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

/-- con-leche: ConLeche/Kernel/CoreDefs.lean:1452-1474 recFireComparands — the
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

/-- con-leche: ConLeche/Kernel/CoreDefs.lean:1452-1474 recFireComparands — the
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

/-- con-leche: ConLeche/Kernel/CoreDefs.lean:1452-1474 recFireComparands — the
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

/-- con-leche: ConLeche/Kernel/Core.lean:798-895 iotaRec — the rule lookup
`rules.find? (fun r' => r'.ctor == cj)`, as a named recursion (DESIGN
§3.4). -/
def findRule : List IRecRule → NIdx → Option IRecRule
  | [], _ => none
  | rl :: rs, c => if rl.ctor == c then some rl else findRule rs c

/-- con-leche: ConLeche/Cached/CoreC.lean:174-181 iotaVals — **the values an
ι reduct substitutes for the rule's binders**: the recursor's leading
arguments `args[0:p]`, then the constructor's fields `margs[q:]`, in push
order (`instantiateListFast`'s order: the last field is substituted for
`bvar 0`). -/
def iotaVals (args : Array EIdx) (p : Nat) (margs : Array EIdx) (q : Nat) : Array EIdx :=
  eidxCopyUpto margs margs.size q (eidxCopyUpto args p 0 #[])

/-- con-leche: ConLeche/Cached/CoreC.lean:189-192 iotaValsAt — **the values an
ι reduct substitutes for the FOLDED rule body's binders** (`ruleBodyAt`,
con-leche task #670): the redex's prefix node `pn` for the variable bound
outside the prefix, then `iotaVals`' two ranges. -/
def iotaValsAt (pn : EIdx) (args : Array EIdx) (p : Nat) (margs : Array EIdx) (q : Nat) :
    Array EIdx :=
  eidxCopyUpto margs margs.size q (eidxCopyUpto args p 0 #[pn])

/-- con-leche: ConLeche/Kernel/Core.lean:798-895 iotaRec
con-leche: ConLeche/Cached/CoreC.lean:1043-1134 iotaRecI — **the ι step at the
-- con-leche: CHANGED since 2605918c — re-port, re-test, re-prove Core.iotaRecAt_bridge, then delete this line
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

/-- con-leche: ConLeche/Kernel/ExprOps.lean:848-856 getAppFn — the spine walk's
entry. -/
def getAppSpine (fuel : Nat) (h : EIdx) : AM (EIdx × Array EIdx × Array EIdx) :=
  getAppSpineGo fuel h

/-- con-leche: ConLeche/Kernel/ExprOps.lean:848-856 getAppFn — the head and the
argument vector of a reduct, which is what `whnfApp` re-enters on.  A
non-application is its own head with no arguments. -/
def headAndArgs (v : EIdx) : AM (EIdx × Array EIdx) := do
  if v.tag == ETag.app then do
    let hd ← getAppFn coreWalkFuel v
    let va ← getAppArgs coreWalkFuel v
    pure (hd, va.toArray)
  else pure (v, #[])

/-- con-leche: ConLeche/Kernel/Core.lean:1013-1062 whnfCoreBody
con-leche: ConLeche/Cached/CoreC.lean:356-364 whnfCoreEasy — **the head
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

/-- con-leche: ConLeche/Kernel/Core.lean:1100-1106 whnfBody
-- con-leche: CHANGED since 2605918c — re-port, re-test, re-prove Core.whnfStuckTag_bridge, then delete this line
con-leche: ConLeche/Cached/CoreC.lean:470-478 whnfEasy — **the head kinds
-- con-leche: CHANGED since 2605918c — re-port, re-test, re-prove Core.whnfStuckTag_bridge, then delete this line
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

/-- con-leche: ConLeche/Kernel/Core.lean:1064-1073 WhnfStep — the outcome of one
step of a head-normalization loop: the head normal form, or the term the loop
continues with.  A step RETURNS its continuation instead of calling it, so
every reduction step is the loop's own iteration and a chain of any length —
a non-terminating one included — runs in constant native stack. -/
inductive WhnfStep where
  | done (e : EIdx)
  | cont (e : EIdx)
  deriving Inhabited

/-- con-leche: ConLeche/Kernel/Core.lean:1059-1075 whnfCoreLoopFuel — step budget
-- con-leche: CHANGED since 2605918c — re-port, re-test, re-prove Core.whnfCoreLoopFuel_bridge, then delete this line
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

/-- con-leche: ConLeche/Cached/CoreC.lean:1441-1465 betaPeelI — peel a
-- con-leche: CHANGED since 2605918c — re-port, re-test, re-prove Core.betaPeel_bridge, then delete this line
consecutive run of λ binders, their arguments the spine range `args[s:i]`,
and substitute the whole run in ONE walk straight from the spine
(`instantiateRevRange`: bound variable `j` is `args[i - 1 - j]`); the reduct,
applied to the arguments left over, is the term the loop continues with.  β
is uniform (con-leche's task #342 S0: no certificate, no gate). -/
def betaPeel (t : EIdx) (s : Nat) (args : Array EIdx) (i : Nat) :
    AM WhnfStep := do
  if _hi : i < args.size then do
    if t.tag == ETag.lam then
      match ← viewBind t with
      | none => failDanglingE
      | some (_, body) => betaPeel body s args (i + 1)
    else do
      let e2 ← instantiateRevRange coreWalkFuel t args s i 0
      let e3 ← mkAppNFrom e2 args i
      pure (.cont e3)
  else do
    let e2 ← instantiateRevRange coreWalkFuel t args s i 0
    pure (.cont e2)
termination_by args.size - i

/-- con-leche: ConLeche/Cached/CoreC.lean:1467-1508 whnfAppI — the ι step of
-- con-leche: CHANGED since 2605918c — re-port, re-test, re-prove Core.whnfAppIota_bridge, then delete this line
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

/-- con-leche: ConLeche/Kernel/Core.lean:798-895 iotaRec
con-leche: ConLeche/Cached/CoreC.lean:1136-1150 iotaRecAtI — **the ι step at a
-- con-leche: CHANGED since 2605918c — re-port, re-test, re-prove Core.iotaRecSpine_bridge, then delete this line
spine `e`** (the dispatch of `iotaRec`): the head and the arguments read off the
term (`headAndArgs`), then `whnfAppIota`'s gate and step. -/
def iotaRecSpine (mode : CheckMode) (r : CoreFnsA) (fe : IFEnv) (depth : Nat)
    (e : EIdx) : AM (Option EIdx) := do
  let (hd, args) ← headAndArgs e
  whnfAppIota mode r fe depth e hd args args.size

/-- con-leche: ConLeche/Kernel/Core.lean:897-926 recEtaTele
con-leche: ConLeche/Cached/CoreC.lean:1391-1415 recEtaTeleI — **the
-- con-leche: CHANGED since 2605918c — re-port, re-test, re-prove Core.recEtaTele_bridge, then delete this line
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

/-- con-leche: ConLeche/Kernel/Core.lean:928-945 recEtaCert
con-leche: ConLeche/Cached/CoreC.lean:1417-1428 recEtaCertI — **recursor η**
-- con-leche: CHANGED since 2605918c — re-port, re-test, re-prove Core.recEtaCert_bridge, then delete this line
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

/-- con-leche: ConLeche/Kernel/Core.lean:947-958 stuckIrrel
con-leche: ConLeche/Cached/CoreC.lean:1430-1439 stuckIrrelI — the fallback for
-- con-leche: CHANGED since 2605918c — re-port, re-test, re-prove Core.stuckIrrel_bridge, then delete this line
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

/-- con-leche: ConLeche/Cached/CoreC.lean:1467-1508 whnfAppI — walk the spine's
-- con-leche: CHANGED since 2605918c — re-port, re-test, re-prove Core.whnfApp_bridge, then delete this line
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
      | some (_, body) => betaPeel body i args (i + 1)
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

/-- con-leche: ConLeche/Cached/CoreC.lean:194-198 isStuckHeadC — **a spine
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

/-- con-leche: ConLeche/Cached/CoreC.lean:1510-1540 whnfStuckI — **a spine
-- con-leche: CHANGED since 2605918c — re-port, re-test, re-prove Core.whnfStuck_bridge, then delete this line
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

/-- con-leche: ConLeche/Kernel/CoreDefs.lean:1514-1523 ProjEntry.typeAt — **the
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

/-- con-leche: ConLeche/Kernel/CoreDefs.lean:1312-1320 teleArityOk — **the
telescope check of a spine** (con-leche's task #342 L18): the telescope's
syntactic arity, nothing else. -/
def teleArityOk (ty : EIdx) (args : List EIdx) : AM Bool := do
  let p ← peelPis args.length ty
  pure p.isSome

/-- con-leche: ConLeche/Kernel/Core.lean:960-972 projCert
con-leche: ConLeche/Cached/CoreC.lean:296-300 projCertF — **the structural
projection's certificate**: the redex `proj_i (C p⃗ x⃗)`'s spine has the arity
of `C`'s stored (uninstantiated) type (`teleArityOk`). -/
def projCert (fe : IFEnv) (c : NIdx) (args : List EIdx) : AM Bool := do
  match fe.find? c with
  | some (.ctorInfo cvC _ _ _) => teleArityOk cvC.type args
  | _ => pure false

/-- con-leche: ConLeche/Kernel/Core.lean:974-981 projCertAt
con-leche: ConLeche/Cached/CoreC.lean:302-305 projCertAtF — **the fire
certificate as the mode runs it**: the verified core checks the arity; the
trusted core is the official kernel's, which checks nothing. -/
def projCertAt (fe : IFEnv) (verified : Bool) (c : NIdx) (args : List EIdx) :
    AM Bool :=
  if verified then projCert fe c args else pure true

/-- con-leche: ConLeche/Kernel/Core.lean:983-1011 reduceProjCore
con-leche: ConLeche/Cached/CoreC.lean:307-328 reduceProjCoreF — **the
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

/-- con-leche: ConLeche/Kernel/Core.lean:1013-1062 whnfCoreBody
con-leche: ConLeche/Cached/CoreC.lean:1558-1619 whnfCoreStepI — the `.proj`
-- con-leche: CHANGED since 2605918c — re-port, re-test, re-prove Core.whnfCoreStepProj_bridge, then delete this line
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

/-- con-leche: ConLeche/Cached/CoreC.lean:1558-1619 whnfCoreStepI — the `.app`
-- con-leche: CHANGED since 2605918c — re-port, re-test, re-prove Core.whnfCoreStepApp_bridge, then delete this line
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

/-- con-leche: ConLeche/Kernel/Core.lean:1013-1062 whnfCoreBody
con-leche: ConLeche/Cached/CoreC.lean:1558-1619 whnfCoreStepI — **one
-- con-leche: CHANGED since 2605918c — re-port, re-test, re-prove Core.whnfCoreStep_bridge, then delete this line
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

/-- con-leche: ConLeche/Cached/CoreC.lean:366-377 whnfCoreKeyC — **a
`whnfCore` memo key**: a projection, a let-expression, or an application
whose head `h` is not its own head normal form. -/
@[inline] def whnfCoreKey (h e : EIdx) : Bool :=
  let t := e.tag
  if t == ETag.app then !isStuckHead h
  else if t == ETag.proj then true
  else if t == ETag.letE then true
  else false

/-- con-leche: ConLeche/Cached/CoreC.lean:379-387 whnfCoreStoresDone — a
key whose step ended the chain with `v` is stored, but for an application
answered by itself. -/
@[inline] def whnfCoreStoresDone (key : Bool) (e v : EIdx) : Bool :=
  if e.tag == ETag.app then (if key then !(v == e) else false) else key

/-- con-leche: ConLeche/Cached/CoreC.lean:389-401 whnfCoreCheapSafeC — **a
step the two modes take alike**: a let-expression, or an application whose
head is a λ or stuck. -/
@[inline] def whnfCoreCheapSafe (h e : EIdx) : Bool :=
  let t := e.tag
  if t == ETag.app then (if h.tag == ETag.lam then true else isStuckHead h)
  else if t == ETag.letE then true
  else false

/-- con-leche: ConLeche/Cached/CoreC.lean:416-419 pushKey — the pending keys
past a step on `e`: `e` joins them where it is stored (`b`). -/
@[inline] def pushKey (b : Bool) (e : EIdx) (pend : Array EIdx) : Array EIdx :=
  if b then pend.push e else pend

/-- con-leche: ConLeche/Cached/CoreC.lean:421-425 pushCheapKey — the cheap
mode's pending keys past a step on `e`: kept past a step the two modes take
alike (`safe`), dropped past any other. -/
@[inline] def pushCheapKey (safe b : Bool) (e : EIdx) (pendC : Array EIdx) :
    Array EIdx :=
  if safe then pushKey b e pendC else #[]

/-- con-leche: ConLeche/Cached/CoreC.lean:500-513 memoEI — record a
`whnfCore` answer (detach before update, DESIGN §8.4 lesson 14).  A plain
insert, as con-leche's: the table's cap was removed by task #115. -/
@[noinline] def whnfCoreSet (e r : EIdx) : AM Unit := do
  let s ← get
  let mp := s.caches.whnfCoreC
  let s := { s with caches := { s.caches with whnfCoreC := ∅ } }
  set { s with caches := { s.caches with whnfCoreC := mp.insert e r } }

/-- con-leche: ConLeche/Cached/CoreC.lean:494-512 memoEI — record a
key in the CHEAP mode's OWN table (con-leche's `whnfCoreCheapC`), which the
full mode's chains fill with their cheap-safe keys. -/
@[noinline] def whnfCoreCheapSet (e r : EIdx) : AM Unit := do
  let s ← get
  let mp := s.caches.whnfCoreCheapC
  let s := { s with caches := { s.caches with whnfCoreCheapC := ∅ } }
  set { s with caches := { s.caches with whnfCoreCheapC := mp.insert e r } }

/-- con-leche: ConLeche/Cached/CoreC.lean:403-414 storeChain — the keys
-- con-leche: CHANGED since 2605918c — re-port, re-test, re-prove Core.whnfCoreStoreKeys_bridge, then delete this line
`pend[i:]` map to `v` in the full mode's memo. -/
def whnfCoreStoreKeys (pend : Array EIdx) (i : Nat) (v : EIdx) : AM Unit := do
  if h : i < pend.size then do
    whnfCoreSet pend[i] v
    whnfCoreStoreKeys pend (i + 1) v
  else pure ()
termination_by pend.size - i

/-- con-leche: ConLeche/Cached/CoreC.lean:403-414 storeChain — the cheap keys
-- con-leche: CHANGED since 2605918c — re-port, re-test, re-prove Core.whnfCoreStoreCheapKeys_bridge, then delete this line
`pendC[i:]` map to `v` in the cheap mode's memo. -/
def whnfCoreStoreCheapKeys (pendC : Array EIdx) (i : Nat) (v : EIdx) : AM Unit := do
  if h : i < pendC.size then do
    whnfCoreCheapSet pendC[i] v
    whnfCoreStoreCheapKeys pendC (i + 1) v
  else pure ()
termination_by pendC.size - i

/-- con-leche: ConLeche/Cached/CoreC.lean:449-455 storeChainI — **store a
-- con-leche: CHANGED since 2605918c — re-port, re-test, re-prove Core.whnfCoreStoreChain_bridge, then delete this line
finished chain**: its keys map to the answer in the full mode's memo, its
cheap keys in the cheap mode's; the cheap mode stores nothing, and a chain
without keys has nothing to store. -/
def whnfCoreStoreChain (cheap : Bool) (pend pendC : Array EIdx) (v : EIdx) : AM Unit :=
  if cheap then pure ()
  else if pend.size = 0 then pure ()
  else do
    whnfCoreStoreKeys pend 0 v
    whnfCoreStoreCheapKeys pendC 0 v

/-- con-leche: ConLeche/Cached/CoreC.lean:457-468 whnfCoreLookupI — the
-- con-leche: CHANGED since 2605918c — re-port, re-test, re-prove Core.whnfCoreLookup_bridge, then delete this line
`whnfCore` memo of a mode. -/
def whnfCoreLookup (cheap : Bool) (e : EIdx) : AM (Option EIdx) := do
  if cheap then pure (← get).caches.whnfCoreCheapC[e]?
  else pure (← get).caches.whnfCoreC[e]?

/-- con-leche: ConLeche/Cached/CoreC.lean:1621-1666 whnfCoreLoopI — the loop's
-- con-leche: CHANGED since 2605918c — re-port, re-test, re-prove Core.whnfCoreLookupAt_bridge, then delete this line
lookup: the mode's memo at a key (`whnfCoreKey`), nothing at a term no arm
stores. -/
def whnfCoreLookupAt (key cheap : Bool) (e : EIdx) : AM (Option EIdx) :=
  if key then whnfCoreLookup cheap e else pure none

/-- con-leche: ConLeche/Cached/CoreC.lean:1621-1666 whnfCoreLoopI — iterate
-- con-leche: CHANGED since 2605918c — re-port, re-test, re-prove Core.whnfCoreLoop_bridge, then delete this line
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

/-- con-leche: ConLeche/Kernel/Core.lean:1013-1062 whnfCoreBody
con-leche: ConLeche/Cached/CoreC.lean:1668-1671 whnfCoreBodyI — the
-- con-leche: CHANGED since 2605918c — re-port, re-test, re-prove Core.whnfCoreBody_bridge, then delete this line
head-normalization body: the loop at its own step budget.  `cheap` is the
official kernel's `cheap_proj`: a projection's scrutinee is reduced by
`whnfCore` itself instead of `whnf`, and the flag propagates to every
recursive head normalization. -/
def whnfCoreBody (mode : CheckMode) (r : CoreFnsA) (fe : IFEnv) :
    Bool → Nat → EIdx → AM EIdx :=
  fun cheap depth e => whnfCoreLoop mode r fe cheap depth whnfCoreLoopFuel e #[] #[]

/-- con-leche: ConLeche/Kernel/Core.lean:1088-1099 whnfLoopFuel — step budget
-- con-leche: CHANGED since 2605918c — re-port, re-test, re-prove Core.whnfLoopFuel_bridge, then delete this line
of the `whnf` reduction loop.  Literal-acceleration and delta steps are
*iteration*, not recursion.  Effectively unbounded since con-leche task #330:
`2^62`, con-leche's value (exhaustion is an internal error, never an accept).
`@[noinline]` for con-leche's reason: a literal at or above `2^32` is parsed
from its decimal string at every use otherwise. -/
@[noinline] def whnfLoopFuel : Nat := 4611686018427387904  -- 2^62

/-- con-leche: ConLeche/Kernel/Core.lean:1080-1098 whnfStep
con-leche: ConLeche/Cached/CoreC.lean:1730-1748 whnfLoopI — one iteration of
-- con-leche: CHANGED since 2605918c — re-port, re-test, re-prove Core.whnfStep_bridge, then delete this line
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
  match ← reduceNat r fe depth e₁ with
  | some e₂ => if e₂.tag == ETag.lit then pure (.done e₂) else pure (.cont e₂)
  | none =>
    match ← unfoldDefinition fe e₁ with
    | some e₂ => pure (.cont e₂)
    | none => pure (.done e₁)

/-- con-leche: ConLeche/Kernel/Core.lean:1128-1133 whnfLoop
-- con-leche: CHANGED since 2605918c — re-port, re-test, re-prove Core.whnfLoop_bridge, then delete this line
con-leche: ConLeche/Cached/CoreC.lean:1730-1748 whnfLoopI — the reduction loop:
-- con-leche: CHANGED since 2605918c — re-port, re-test, re-prove Core.whnfLoop_bridge, then delete this line
iterate `whnfStep` on its own step budget, so the whole chain costs one knot
level however many steps it takes, in constant native stack. -/
def whnfLoop (r : CoreFnsA) (fe : IFEnv) (depth : Nat) : Nat → EIdx → AM EIdx
  | 0, _ => fail (.internal "fuel exhausted: whnf loop")
  | n + 1, e => do
    match ← whnfStep r fe depth e with
    | .done v => pure v
    | .cont e' => whnfLoop r fe depth n e'

/-- con-leche: ConLeche/Kernel/Core.lean:1100-1106 whnfBody — the reduction
-- con-leche: CHANGED since 2605918c — re-port, re-test, re-prove Core.whnfBody_bridge, then delete this line
loop's body: run `whnfLoop` at its own step budget. -/
def whnfBody (r : CoreFnsA) (fe : IFEnv) : Nat → EIdx → AM EIdx :=
  fun depth e => whnfLoop r fe depth whnfLoopFuel e

/-- con-leche: ConLeche/Kernel/Core.lean:1108-1114 ensureSort — ensure `e`
(the type of some expression) is a sort, returning its level. -/
def ensureSort (r : CoreFnsA) (_fe : IFEnv) (depth : Nat) (e : EIdx) :
    AM LIdx := do
  let hh ← r.whnf depth e
  if hh.tag == ETag.sort then
    match ← view hh with
    | .sort u => pure u
    | _ => fail (.invalid "expected a sort")
  else fail (.invalid "expected a sort")

/-- con-leche: ConLeche/Kernel/Core.lean:1116-1130 checkGuardRows
con-leche: ConLeche/Cached/CoreC.lean:1783-1795 checkGuardRowsI
-- con-leche: CHANGED since 2605918c — re-port, re-test, re-prove Core.checkGuardRows_bridge, then delete this line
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

/-- con-leche: ConLeche/Kernel/Core.lean:1132-1148 projGuardSort
con-leche: ConLeche/Cached/CoreC.lean:1797-1807 projGuardSortI
-- con-leche: CHANGED since 2605918c — re-port, re-test, re-prove Core.projGuardSort_bridge, then delete this line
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

/-- con-leche: ConLeche/Kernel/CoreDefs.lean:1322-1332 openPisAtFvars — open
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

/-- con-leche: ConLeche/Cached/ExprOpsC.lean:2278-2293 openPisRawGoC — the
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

/-- con-leche: ConLeche/Cached/ExprOpsC.lean:2295-2302 openPisAtFvarsGoC
con-leche: ConLeche/Cached/ExprOpsC.lean:2304-2312 openPisAtFvarsC
The one-pass `openPisAtFvars`: the raw opening, then the residual in one
`instantiateList` pass.  No fallback: instantiating at free variables never
makes a binder appear, so where the one pass finds no `∀` the sequential
opening finds none either. -/
def openPisAtFvarsF (n : Nat) (e : EIdx) (i : Nat) :
    AM (Option (List EIdx × EIdx)) := do
  match ← openPisRawGo #[] n e i with
  | some (fvs, acc, r) => pure (some (fvs, ← instantiateListFast coreWalkFuel r acc 0))
  | none => pure none

/-- con-leche: ConLeche/Cached/ExprOpsC.lean:1629-1696 hasLooseBVarBXP
Record one answer for `(e, i)` in the memo the walk hands back. -/
@[inline] def hasLooseBVarBIns (e : EIdx) (i : Nat)
    (r : Bool × Std.HashMap (EIdx × Nat) Bool) :
    Bool × Std.HashMap (EIdx × Nat) Bool :=
  (r.1, r.2.insert (e, i) r.1)

/-- con-leche: ConLeche/Kernel/CoreDefs.lean:1334-1347 Expr.hasLooseBVar
con-leche: ConLeche/Kernel/CoreDefs.lean:1349-1367 Expr.hasLooseBVarB
con-leche: ConLeche/Cached/ExprOpsC.lean:1629-1696 hasLooseBVarBXP
Does `bvar i` occur loose in `e`?  The packed-bound cutoff (`bvarB ≤ i`) and a
per-call memo, as the cached walk has them: the cutoff stops the walk where
the variable CANNOT occur, the memo shares a shared node's answer
across the paths that reach it.  The memo is keyed by the node and the index,
because the index shifts under binders. -/
def hasLooseBVarBGo (memo : Std.HashMap (EIdx × Nat) Bool) (i : Nat) :
    Nat → EIdx → AM (Bool × Std.HashMap (EIdx × Nat) Bool)
  | 0, _ => fail (.internal "fuel exhausted: hasLooseBVarB")
  | fuel + 1, h => do
    let bb ← bvarB fuel h
    if bb ≤ i then pure (false, memo) else
    match ← view h with
    | .bvar j => pure (i == j, memo)
    | .fvar _ _ => pure (false, memo)
    | .sort _ => pure (false, memo)
    | .const _ _ => pure (false, memo)
    | .lit _ => pure (false, memo)
    | v =>
      match memo[(h, i)]? with
      | some r => pure (r, memo)
      | none => do
        let r ← match v with
          | .app f a => do
            match ← hasLooseBVarBGo memo i fuel f with
            | (true, memo) => pure (true, memo)
            | (false, memo) => hasLooseBVarBGo memo i fuel a
          | .lam ty b => do
            match ← hasLooseBVarBGo memo i fuel ty with
            | (true, memo) => pure (true, memo)
            | (false, memo) => hasLooseBVarBGo memo (i + 1) fuel b
          | .forallE ty b => do
            match ← hasLooseBVarBGo memo i fuel ty with
            | (true, memo) => pure (true, memo)
            | (false, memo) => hasLooseBVarBGo memo (i + 1) fuel b
          | .letE t v b => do
            match ← hasLooseBVarBGo memo i fuel t with
            | (true, memo) => pure (true, memo)
            | (false, memo) => do
              match ← hasLooseBVarBGo memo i fuel v with
              | (true, memo) => pure (true, memo)
              | (false, memo) => hasLooseBVarBGo memo (i + 1) fuel b
          | .proj _ _ sub => hasLooseBVarBGo memo i fuel sub
          | _ => pure (false, memo)
        pure (hasLooseBVarBIns h i r)

/-- con-leche: ConLeche/Cached/ExprOpsC.lean:1698-1702 hasLooseBVarBC
The executed `hasLooseBVarB` (one memoized DAG walk). -/
def hasLooseBVarBFast (i : Nat) (e : EIdx) : AM Bool := do
  pure (← hasLooseBVarBGo ∅ i coreWalkFuel e).1

/-- con-leche: ConLeche/Cached/ExprOpsC.lean:1713-1726 hasLooseBVarInP
con-leche: ConLeche/Cached/ExprOpsC.lean:1742-1795 hasLooseBVarInXP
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

/-- con-leche: ConLeche/Cached/ExprOpsC.lean:1797-1801 hasLooseBVarInC
The window query (one memoized DAG walk); an empty window asks nothing. -/
def hasLooseBVarIn (d w : Nat) (e : EIdx) : AM Bool := do
  if w == 0 then pure false
  else pure (← hasLooseBVarInGo ∅ w d coreWalkFuel e).1

/-- con-leche: ConLeche/Kernel/CoreDefs.lean:1369-1376 structUsedLater
**Field `j` is used by a later field** — the official `infer_proj`'s
`has_loose_bvars(binding_body(r))` at step `j`. -/
def structUsedLater (cty : EIdx) (nP j : Nat) : AM Bool := do
  match ← stripPis (nP + j + 1) cty with
  | some (_, rest) => hasLooseBVarBFast 0 rest
  | none => pure false


/-- con-leche: ConLeche/Kernel/CoreDefs.lean:1378-1396 projGuardRowsGo
con-leche: ConLeche/Cached/ExprOpsC.lean:2363-2374 projGuardRowsGoC — **the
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

/-- con-leche: ConLeche/Cached/ExprOpsC.lean:2376-2388 projGuardFastC —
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

/-- con-leche: ConLeche/Cached/ExprOpsC.lean:2390-2405 projGuardRowsC — the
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

/-- con-leche: ConLeche/Kernel/CoreDefs.lean:1398-1416 projGuardRows
con-leche: ConLeche/Cached/ExprOpsC.lean:2390-2405 projGuardRowsC
con-leche: ConLeche/Cached/CoreC.lean:1809-1820 checkProjRowsI
-- con-leche: CHANGED since 2605918c — re-port, re-test, re-prove Core.projGuardRows_bridge, then delete this line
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

/-- con-leche: ConLeche/Kernel/Core.lean:1150-1163 checkProjGuard
con-leche: ConLeche/Cached/CoreC.lean:1822-1834 checkProjGuardI
-- con-leche: CHANGED since 2605918c — re-port, re-test, re-prove Core.checkProjGuard_bridge, then delete this line
con-leche: ConLeche/Cached/CoreC.lean:1809-1820 checkProjRowsI
-- con-leche: CHANGED since 2605918c — re-port, re-test, re-prove Core.checkProjGuard_bridge, then delete this line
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

/-- con-leche: ConLeche/Kernel/Core.lean:1173-1281 inferBody — the λ clause's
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

/-- con-leche: ConLeche/Cached/StateC.lean:418-422 peelFuel — the telescope
loops' own step budget.  con-leche's note says the peel fuel is semantically
transparent: on exhaustion the leaf phase hands the residual chain back to the
knot, which is the chained spec's next step. -/
def peelFuel : Nat := 16777216

/-- con-leche: ConLeche/Cached/CoreC.lean:330-341 inferLamsOutI — the λ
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

/-- con-leche: ConLeche/Cached/CoreC.lean:1854-1867 inferLamsLeafI — the λ
-- con-leche: CHANGED since 2605918c — re-port, re-test, re-prove Core.inferLamsLeaf_bridge, then delete this line
loop's LEAF: open the residual body against every free variable at once,
infer it, and hand the outward rebuild its starting point. The cited function's `io` flag is
which slot `r.infer` is here (`CoreFnsA.ioView`). -/
def inferLamsLeaf (r : CoreFnsA) (d : Nat) (t : EIdx) (k : Nat)
    (fvs : Array EIdx) (stk : Array EIdx) : AM EIdx := do
  let ob ← instantiateListFast coreWalkFuel t fvs 0
  let bt ← r.infer (d + k) ob
  let cur ← abstractRangeFast coreWalkFuel bt d k 0
  inferLamsOut d stk stk.size cur

/-- con-leche: ConLeche/Cached/CoreC.lean:1869-1889 inferLamsI — the
-- con-leche: CHANGED since 2605918c — re-port, re-test, re-prove Core.inferLams_bridge, then delete this line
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

/-- con-leche: ConLeche/Cached/CoreC.lean:343-354 inferPisOutI — the ∀
loop's outward `imax` fold, innermost binder first (con-leche's task #272:
the fold reads no per-node datum). -/
def inferPisOut (stk : Array LIdx) (n : Nat) (v : LIdx) : AM LIdx := do
  if n = 0 then pure v
  else do
    let j := n - 1
    let v2 ← internLNode (.imax stk[j]! v)
    inferPisOut stk j v2
termination_by n

/-- con-leche: ConLeche/Cached/CoreC.lean:1891-1902 inferPisLeafI — the ∀
-- con-leche: CHANGED since 2605918c — re-port, re-test, re-prove Core.inferPisLeaf_bridge, then delete this line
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

/-- con-leche: ConLeche/Cached/CoreC.lean:1904-1925 inferPisI — the
-- con-leche: CHANGED since 2605918c — re-port, re-test, re-prove Core.inferPis_bridge, then delete this line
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

/-- con-leche: ConLeche/Cached/CoreC.lean:1927-2039 inferBodyI — the `.lam`
-- con-leche: CHANGED since 2605918c — re-port, re-test, re-prove Core.inferLam_bridge, then delete this line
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

/-- con-leche: ConLeche/Cached/CoreC.lean:1927-2039 inferBodyI — the
-- con-leche: CHANGED since 2605918c — re-port, re-test, re-prove Core.inferForall_bridge, then delete this line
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

/-- con-leche: ConLeche/Kernel/Core.lean:1165-1171 defeqArg
con-leche: ConLeche/Cached/CoreC.lean:1673-1676 defeqArgI — **the argument check
-- con-leche: CHANGED since 2605918c — re-port, re-test, re-prove Core.defeqArg_bridge, then delete this line
of a full-grade application** (official `infer_app`): the type of an
`eagerReduce _ _` argument is compared with the domain in the eager tower
(`CoreFnsA.defeqE`), every other argument's in the knot's own. -/
def defeqArg (r : CoreFnsA) (depth : Nat) (a ta ty : EIdx) : AM Bool := do
  if ← isEagerReduce a then r.defeqE depth ta ty else r.defeq depth ta ty

/-- con-leche: ConLeche/Cached/CoreC.lean:1678-1707 inferSpineI — walk the
-- con-leche: CHANGED since 2605918c — re-port, re-test, re-prove Core.inferSpine_bridge, then delete this line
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

/-- con-leche: ConLeche/Cached/CoreC.lean:1927-2039 inferBodyI — the `.app`
-- con-leche: CHANGED since 2605918c — re-port, re-test, re-prove Core.inferApp_bridge, then delete this line
clause: the head is inferred ONCE and the whole argument vector is run through
`inferSpine`. -/
def inferApp (r : CoreFnsA) (fe : IFEnv) (depth : Nat)
    (e : EIdx) : AM EIdx := do
  let hv ← headAndArgs e
  let tf ← r.infer depth hv.1
  inferSpine r fe depth tf #[] hv.2 0

/-- con-leche: ConLeche/Cached/CoreC.lean:1709-1728 inferSpineIOI — the io
-- con-leche: CHANGED since 2605918c — re-port, re-test, re-prove Core.inferSpineIO_bridge, then delete this line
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

/-- con-leche: ConLeche/Cached/CoreC.lean:2041-2090 inferBodyIOI — the io
-- con-leche: CHANGED since 2605918c — re-port, re-test, re-prove Core.inferAppIOAt_bridge, then delete this line
lane's `.app` clause. -/
def inferAppIOAt (r : CoreFnsA) (fe : IFEnv) (depth : Nat)
    (e : EIdx) : AM EIdx := do
  let hv ← headAndArgs e
  let tf ← r.infer depth hv.1
  inferSpineIO r fe depth tf #[] hv.2 0

/-- con-leche: ConLeche/Cached/CoreC.lean:1927-2039 inferBodyI — the `.proj`
-- con-leche: CHANGED since 2605918c — re-port, re-test, re-prove Core.inferProj_bridge, then delete this line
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

/-- con-leche: ConLeche/Kernel/Core.lean:1173-1281 inferBody — the inference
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

/-- con-leche: ConLeche/Kernel/Core.lean:1283-1377 inferBodyIO — **the io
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

/-- con-leche: ConLeche/Kernel/Core.lean:1379-1407 defeqSpine —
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

/-- con-leche: ConLeche/Kernel/Core.lean:1615-1648 lazyDeltaReduction — the
-- con-leche: CHANGED since 2605918c — re-port, re-test, re-prove Core.defeqNoFvars_bridge, then delete this line
literal-acceleration guard: *both* sides free of free variables, mirroring
the official kernel's `lazy_delta_reduction`.  The arena reads the `O(1)`
eager per-node fvar range where the specification walks. -/
def defeqNoFvars (a b : EIdx) : AM Bool := do
  if ← hasFvarFast coreWalkFuel a then pure false
  else do
    let y ← hasFvarFast coreWalkFuel b
    pure !y

/-- con-leche: ConLeche/Kernel/Core.lean:1615-1648 lazyDeltaReduction — **the
-- con-leche: CHANGED since 2605918c — re-port, re-test, re-prove Core.lazyFoldOk_bridge, then delete this line
literal fold's guard**: the eager flag (official
`m_eager_reduce`) or both sides free of free variables — official's
`(!has_fvar(t_n) && !has_fvar(s_n)) || m_eager_reduce`.  Under the flag the
sides are not walked. -/
def lazyFoldOk (eager : Bool) (a b : EIdx) : AM Bool := do
  if eager then pure true else defeqNoFvars a b

/-! ### The binder-telescope congruence -/

/-- con-leche: ConLeche/Kernel/Core.lean:1409-1412 bindersFuel — the
binder-telescope descent's own budget (`2^62`; `@[noinline]` for con-leche's
reason: a literal at or above `2^32` is parsed from its decimal string at
every use otherwise). -/
@[noinline] def bindersFuel : Nat := 4611686018427387904  -- 2^62

/-- con-leche: ConLeche/Kernel/Core.lean:1414-1421 defeqBindersInner
con-leche: ConLeche/Cached/CoreC.lean:2092-2101 defeqBindersInnerI — the
-- con-leche: CHANGED since 2605918c — re-port, re-test, re-prove Core.defeqBindersInner_bridge, then delete this line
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

/-- con-leche: ConLeche/Kernel/Core.lean:1423-1427 defeqDomain
con-leche: ConLeche/Cached/CoreC.lean:2103-2109 defeqDomainI — one level's
-- con-leche: CHANGED since 2605918c — re-port, re-test, re-prove Core.defeqDomain_bridge, then delete this line
domains in `defeqBinders`: the same RAW domain handle is `true`; otherwise the
left domain, opened over the variables so far (`fvs`, push order) in one
`instantiateList`, against the opened right one `dom₂`. -/
def defeqDomain (r : CoreFnsA) (depth : Nat) (fvs : Array EIdx) (ty₁ ty₂ dom₂ : EIdx) :
    AM Bool := do
  if ty₁ == ty₂ then pure true
  else do
    let dom₁ ← instantiateListFast coreWalkFuel ty₁ fvs 0
    r.defeq depth dom₁ dom₂

/-- con-leche: ConLeche/Kernel/Core.lean:1429-1452 defeqBinders
con-leche: ConLeche/Cached/CoreC.lean:2111-2126 defeqBindersI —
-- con-leche: CHANGED since 2605918c — re-port, re-test, re-prove Core.defeqBinders_bridge, then delete this line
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

/-- con-leche: ConLeche/Kernel/Core.lean:1454-1476 quickDefEq
con-leche: ConLeche/Cached/CoreC.lean:2128-2143 quickDefEqI — **the easy
-- con-leche: CHANGED since 2605918c — re-port, re-test, re-prove Core.quickDefEq_bridge, then delete this line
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

/-- con-leche: ConLeche/Kernel/Core.lean:1478-1482 Expr.isNatZero — `Nat.zero`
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

/-- con-leche: ConLeche/Kernel/Core.lean:1484-1489 Expr.natPred? — the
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

/-- con-leche: ConLeche/Kernel/Core.lean:1491-1503 defeqOffset
con-leche: ConLeche/Cached/CoreC.lean:2145-2154 defeqOffsetI — **offsets**
-- con-leche: CHANGED since 2605918c — re-port, re-test, re-prove Core.defeqOffset_bridge, then delete this line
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

/-- con-leche: ConLeche/Kernel/Core.lean:1505-1509 Expr.headIsProj — is the
head of the application spine a projection? -/
def headIsProj (e : EIdx) : AM Bool := do
  let h ← getAppFn coreWalkFuel e
  pure (h.tag == ETag.proj)

/-- con-leche: ConLeche/Kernel/Core.lean:1511-1519 tryUnfoldProjApp
con-leche: ConLeche/Cached/CoreC.lean:2156-2162 tryUnfoldProjAppI — official
-- con-leche: CHANGED since 2605918c — re-port, re-test, re-prove Core.tryUnfoldProjApp_bridge, then delete this line
`try_unfold_proj_app`: a projection-headed term through the FULL `whnfCore`;
`some` whenever that changed it. -/
def tryUnfoldProjApp (r : CoreFnsA) (depth : Nat) (e : EIdx) :
    AM (Option EIdx) := do
  if ← headIsProj e then do
    let e' ← r.whnfCore false depth e
    if e' == e then pure none else pure (some e')
  else pure none

/-- con-leche: ConLeche/Kernel/Core.lean:1521-1528 DeltaStep — the outcome of
one lazy-delta step (official `reduction_status`), over handles. -/
inductive DeltaStepA where
  | cont (a b : EIdx)
  | eq
  | diff
  | unknown

/-- con-leche: ConLeche/Kernel/Core.lean:1530-1535 deltaQuick
con-leche: ConLeche/Cached/CoreC.lean:2164-2170 deltaQuickI — the end of a
-- con-leche: CHANGED since 2605918c — re-port, re-test, re-prove Core.deltaQuick_bridge, then delete this line
lazy-delta step: `quickDefEq` on the new pair. -/
def deltaQuick (mode : CheckMode) (r : CoreFnsA) (depth : Nat) (a b : EIdx) :
    AM DeltaStepA := do
  match ← quickDefEq mode r depth a b with
  | some true => pure .eq
  | some false => pure .diff
  | none => pure (.cont a b)

/-- con-leche: ConLeche/Kernel/Core.lean:1537-1606 lazyDeltaStep
con-leche: ConLeche/Cached/CoreC.lean:2172-2226 lazyDeltaStepI — **one
-- con-leche: CHANGED since 2605918c — re-port, re-test, re-prove Core.lazyDeltaStep_bridge, then delete this line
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
      match ← unfoldDefinition fe a with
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
      match ← unfoldDefinition fe b with
      | some b₂ => do
        let b₃ ← r.whnfCore true depth b₂
        deltaQuick mode r depth a b₃
      | none => pure .unknown
  | true, true => do
    let ha ← headHint fe a
    let hb ← headHint fe b
    if ReducibilityHint.lt hb ha then
      match ← unfoldDefinition fe a with
      | some a₂ => do
        let a₃ ← r.whnfCore true depth a₂
        deltaQuick mode r depth a₃ b
      | none => pure .unknown
    else if ReducibilityHint.lt ha hb then
      match ← unfoldDefinition fe b with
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
        match ← unfoldDefinition fe a, ← unfoldDefinition fe b with
        | some a₂, some b₂ => do
          let a₃ ← r.whnfCore true depth a₂
          let b₃ ← r.whnfCore true depth b₂
          deltaQuick mode r depth a₃ b₃
        | _, _ => pure .unknown

/-- con-leche: ConLeche/Kernel/Core.lean:1608-1613 LazyRes — the outcome of the
lazy-delta loop, over handles: a verdict, or the pair it got stuck on. -/
inductive LazyResA where
  | verdict (v : Bool)
  | unknown (a b : EIdx)

/-- con-leche: ConLeche/Kernel/Core.lean:1646-1652 defeqLoopFuel — step
-- con-leche: CHANGED since 2605918c — re-port, re-test, re-prove Core.defeqLoopFuel_bridge, then delete this line
budget of the two lazy-delta loops.  Exhaustion is an internal error, never a
verdict.  Effectively unbounded since con-leche task #330: `2^62`. -/
@[noinline] def defeqLoopFuel : Nat := 4611686018427387904  -- 2^62

/-- con-leche: ConLeche/Kernel/Core.lean:1615-1648 lazyDeltaReduction
-- con-leche: CHANGED since 2605918c — re-port, re-test, re-prove Core.lazyDeltaReduction_bridge, then delete this line
con-leche: ConLeche/Cached/CoreC.lean:2228-2252 lazyDeltaReductionI — **the
-- con-leche: CHANGED since 2605918c — re-port, re-test, re-prove Core.lazyDeltaReduction_bridge, then delete this line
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
    match ← (if nf then reduceNat r fe depth a else pure none) with
    | some a₂ => do
      let v ← r.defeq depth a₂ b
      pure (.verdict v)
    | none =>
    match ← (if nf then reduceNat r fe depth b else pure none) with
    | some b₂ => do
      let v ← r.defeq depth a b₂
      pure (.verdict v)
    | none =>
    match ← lazyDeltaStep mode r fe depth a b with
    | .cont a' b' => lazyDeltaReduction mode eager r fe depth n a' b'
    | .eq => pure (.verdict true)
    | .diff => pure (.verdict false)
    | .unknown => pure (.unknown a b)

/-- con-leche: ConLeche/Kernel/Core.lean:1650-1668 lazyDeltaProjReduction
-- con-leche: CHANGED since 2605918c — re-port, re-test, re-prove Core.lazyDeltaProjReduction_bridge, then delete this line
con-leche: ConLeche/Cached/CoreC.lean:2254-2268 lazyDeltaProjReductionI —
-- con-leche: CHANGED since 2605918c — re-port, re-test, re-prove Core.lazyDeltaProjReduction_bridge, then delete this line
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

/-- con-leche: ConLeche/Kernel/Core.lean:1670-1679 defeqProjPair
-- con-leche: CHANGED since 2605918c — re-port, re-test, re-prove Core.defeqProjPair_bridge, then delete this line
con-leche: ConLeche/Cached/CoreC.lean:2270-2279 defeqProjPairI — the
-- con-leche: CHANGED since 2605918c — re-port, re-test, re-prove Core.defeqProjPair_bridge, then delete this line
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

/-- con-leche: ConLeche/Kernel/Core.lean:1681-1727 defeqStuck
con-leche: ConLeche/Cached/CoreC.lean:2281-2313 defeqStuckI — **the stuck
-- con-leche: CHANGED since 2605918c — re-port, re-test, re-prove Core.defeqStuck_bridge, then delete this line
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

/-- con-leche: ConLeche/Kernel/Core.lean:1729-1780 defeqLazy
-- con-leche: CHANGED since 2605918c — re-port, re-test, re-prove Core.defeqLazy_bridge, then delete this line
con-leche: ConLeche/Cached/CoreC.lean:2315-2337 defeqLazyI — **the lazy
-- con-leche: CHANGED since 2605918c — re-port, re-test, re-prove Core.defeqLazy_bridge, then delete this line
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

/-- con-leche: ConLeche/Kernel/Core.lean:1782-1824 defeqBody
con-leche: ConLeche/Cached/CoreC.lean:2339-2359 defeqBodyI — **the
-- con-leche: CHANGED since 2605918c — re-port, re-test, re-prove Core.defeqBody_bridge, then delete this line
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

/-- con-leche: ConLeche/Cached/CoreC.lean:500-513 memoEI — record a `whnf`
answer. -/
@[noinline] def whnfSet (e r : EIdx) : AM Unit := do
  let s ← get
  let mp := s.caches.whnfC
  let s := { s with caches := { s.caches with whnfC := ∅ } }
  set { s with caches := { s.caches with whnfC := mp.insert e r } }

/-- con-leche: ConLeche/Cached/CoreC.lean:500-513 memoEI — record a
full-grade `infer` answer. -/
@[noinline] def inferSet (e r : EIdx) : AM Unit := do
  let s ← get
  let mp := s.caches.inferC
  let s := { s with caches := { s.caches with inferC := ∅ } }
  set { s with caches := { s.caches with inferC := mp.insert e r } }

/-- con-leche: ConLeche/Cached/CoreC.lean:500-513 memoEI — record an
io-grade `infer` answer, in the io grade's OWN table (con-leche's task #170
memo ruling). -/
@[noinline] def inferIOSet (e r : EIdx) : AM Unit := do
  let s ← get
  let mp := s.caches.inferIOC
  let s := { s with caches := { s.caches with inferIOC := ∅ } }
  set { s with caches := { s.caches with inferIOC := mp.insert e r } }

/-- con-leche: ConLeche/Cached/CoreC.lean:514-527 memoBI — record a `defeq`
verdict at the ORDERED pair, both signs (con-leche's `defeqC` stores the
`Bool` result `r`, which is what makes a negative memo sound). -/
@[noinline] def defeqSet (a b : EIdx) (r : Bool) : AM Unit := do
  let s ← get
  let mp := s.caches.defeqC
  let s := { s with caches := { s.caches with defeqC := ∅ } }
  set { s with caches := { s.caches with defeqC := mp.insert (a, b) r } }

/-- con-leche: ConLeche/Cached/StateC.lean:623-636 CState.enterEager — enter
-- con-leche: CHANGED since 2605918c — re-port, re-test, re-prove Core.enterEager_bridge, then delete this line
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
               defeqC := em.defeqC, eagerMemos := ModeMemos.empty } }
    pure (some c.modeMemos)

/-- con-leche: ConLeche/Cached/StateC.lean:638-648 CState.leaveEager — leave
-- con-leche: CHANGED since 2605918c — re-port, re-test, re-prove Core.leaveEager_bridge, then delete this line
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
               defeqC := mm.defeqC } }

/-- con-leche: ConLeche/Kernel/TypeChecker.lean:55-63 whnfCore
con-leche: ConLeche/Kernel/TypeChecker.lean:65-71 whnf
con-leche: ConLeche/Kernel/TypeChecker.lean:73-80 inferTypeCore
con-leche: ConLeche/Kernel/TypeChecker.lean:82-89 inferTypeIO
con-leche: ConLeche/Kernel/TypeChecker.lean:91-97 isDefEqCore
con-leche: ConLeche/Cached/CoreC.lean:2616-2623 whnfCoreI
-- con-leche: CHANGED since 2605918c — re-port, re-test, re-prove Core.coreKnot_bridge, then delete this line
con-leche: ConLeche/Cached/CoreC.lean:2625-2635 whnfI
-- con-leche: CHANGED since 2605918c — re-port, re-test, re-prove Core.coreKnot_bridge, then delete this line
con-leche: ConLeche/Cached/CoreC.lean:2665-2682 inferI
-- con-leche: CHANGED since 2605918c — re-port, re-test, re-prove Core.coreKnot_bridge, then delete this line
con-leche: ConLeche/Cached/CoreC.lean:2684-2690 defeqI
-- con-leche: CHANGED since 2605918c — re-port, re-test, re-prove Core.coreKnot_bridge, then delete this line
con-leche: ConLeche/Cached/CoreC.lean:2692-2698 defeqEI
-- con-leche: CHANGED since 2605918c — re-port, re-test, re-prove Core.coreKnot_bridge, then delete this line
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
      whnf := fun _ _ => fail (.internal "fuel exhausted: whnf")
      infer := fun _ _ => fail (.internal "fuel exhausted: infer")
      defeq := fun _ _ _ => fail (.internal "fuel exhausted: defeq")
      defeqE := fun _ _ _ => fail (.internal "fuel exhausted: defeq")
      inferIO := fun _ _ => fail (.internal "fuel exhausted: infer") }
  | fuel + 1 =>
    wrap
      { -- the loop itself (con-leche's `whnfCoreI`): it answers an easy case
        -- off the tag and looks its terms up in the mode's memo
        whnfCore := fun c d e => whnfCoreBody mode (coreKnot mode eager fe wrap fuel) fe c d e
        whnf := fun d e => do
          if whnfStuckTag e then pure e
          else
          match (← get).caches.whnfC[e]? with
          | some x => pure x
          | none => do
            let x ← whnfBody (coreKnot mode eager fe wrap fuel) fe d e
            whnfSet e x
            pure x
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

/-- con-leche: ConLeche/Kernel/Core.lean:1869-1888 checkFuel — the shared
-- con-leche: CHANGED since 2605918c — re-port, re-test, re-prove Core.checkFuel_bridge, then delete this line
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
-- con-leche: CHANGED since 2605918c — re-port, re-test, re-prove Core.whnf_bridge, then delete this line
reduction loop (fueled; the cited `opW` is this at `checkFuel`). -/
def whnf (mode : CheckMode) (fe : IFEnv) (fuel depth : Nat) (e : EIdx) :
    AM EIdx :=
  (pureFnsA mode false fe fuel).whnf depth e

/-- con-leche: ConLeche/Kernel/TypeChecker.lean:73-80 inferTypeCore
con-leche: ConLeche/Cached/CheckerC.lean:157-160 opI —
-- con-leche: CHANGED since 2605918c — re-port, re-test, re-prove Core.inferTypeCore_bridge, then delete this line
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
