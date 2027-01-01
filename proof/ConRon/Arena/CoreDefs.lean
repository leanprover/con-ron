/-
# `ConRon.Arena.CoreDefs` — what the checker core computes outside its knot

The part of `Arena/Core.lean` that needs no entry point of the knot, twinned from
`ConLeche/Kernel/CoreDefs.lean` and `ConLeche/Cached/StateC.lean`: the interned names, the
verdict and constant caches, the readers of the environment, the literals' and the certified
operations' shapes, the facts read off a recursor's rules.  A module of its own so that
`Arena/LoopSpec.lean` can use it and `Arena/Core.lean` can use that.  The deviations are
`Arena/Core.lean`'s, numbered there.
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

/-- con-leche: ConLeche/Kernel/Level.lean:408-414 isEquiv — `Level.isEquiv`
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

/-- con-leche: ConLeche/Kernel/Level.lean:416-421 isEquivList — pairwise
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

/-- con-leche: ConLeche/Cached/StateC.lean:591-615 ruleBodyAtM — **the rule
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

/-- con-leche: ConLeche/Kernel/Core.lean:51-71 unknownConstError — **the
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

/-! ## The bodies' small helpers -/

/-- con-leche: ConLeche/Kernel/Core.lean:73-98 projIndexedStructLike — **could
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

/-- con-leche: ConLeche/Kernel/Core.lean:100-113 projMissError — **the verdict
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

/-- con-leche: ConLeche/Cached/CoreC.lean:241-248 MajorView — **a major
premise as the ι step reads it**: a spine headed by a stored constructor, with
the constructor's name, levels and record (its value, parameter and field
counts and family), found once where the major is classified and handed down
to the rule's firing; or any other term. -/
inductive MajorView where
  | ctor (e : EIdx) (cj : NIdx) (usj : LsIdx) (cvj : IConstantVal) (nP nF : Nat)
      (induct : NIdx)
  | stuck (e : EIdx)
  deriving Inhabited

/-- con-leche: ConLeche/Cached/CoreC.lean:250-253 MajorView.expr — the
classified term. -/
def MajorView.expr : MajorView → EIdx
  | .ctor e .. => e
  | .stuck e => e

/-- con-leche: ConLeche/Cached/CoreC.lean:255-258 MajorView.isCtor — is the
term headed by a stored constructor? -/
def MajorView.isCtor : MajorView → Bool
  | .ctor .. => true
  | .stuck _ => false

/-- con-leche: ConLeche/Kernel/CoreDefs.lean:58-65 isCtorApp
con-leche: ConLeche/Cached/CoreC.lean:260-267 ctorViewC — `isCtorApp` through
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

/-- con-leche: ConLeche/Kernel/CoreDefs.lean:106-126 rulesNeverZero — **a
recursor's majors are never proofs**: with two rules or more nothing is looked
up (a type with two constructors eliminates into every sort only where its own
is never zero); otherwise the family of the one rule's constructor records a sort
that is never zero (`IIndCaps.neverZero`).  `false` claims nothing. -/
def rulesNeverZero (fe : IFEnv) : List IRecRule → Bool
  | _ :: _ :: _ => true
  | rl :: _ =>
    match fe.find? rl.ctor with
    | some (.ctorInfo _ _ _ T) =>
      match ctorFamily fe T with
      | some (_, caps) => caps.neverZero
      | none => false
    | _ => false
  | [] => false

/-- con-leche: ConLeche/Kernel/CoreDefs.lean:128-147 unfoldDefinition — unfold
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

/-- con-leche: ConLeche/Kernel/CoreDefs.lean:149-162 unfoldableHead — may the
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

/-- con-leche: ConLeche/Kernel/CoreDefs.lean:164-173 headHint — the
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

/-- con-leche: ConLeche/Kernel/CoreDefs.lean:175-184 sameConstHeads — are `a`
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

/-- con-leche: ConLeche/Kernel/CoreDefs.lean:186-192 natLitToConstructor — the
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

/-- con-leche: ConLeche/Kernel/CoreDefs.lean:194-198 natIndOk — the stored `Nat`
declaration has the expected shape. -/
def natIndOk : Option IConstantInfo → AM Bool
  | some (.indInfo cv _) => do
    let s1 ← sortOne
    pure (cv.levelParams.isEmpty && cv.type == s1)
  | _ => pure false

/-- con-leche: ConLeche/Kernel/CoreDefs.lean:200-204 natZeroOk — the stored
`Nat.zero` declaration has the expected shape. -/
def natZeroOk : Option IConstantInfo → AM Bool
  | some (.ctorInfo cv _ _ _) => do
    let nt ← pinNat
    let nc ← constE nt
    pure (cv.levelParams.isEmpty && cv.type == nc)
  | _ => pure false

/-- con-leche: ConLeche/Kernel/CoreDefs.lean:206-214 natSuccOk — the stored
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

/-- con-leche: ConLeche/Kernel/CoreDefs.lean:216-221 natLitSupported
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

/-- con-leche: ConLeche/Kernel/CoreDefs.lean:276-301 Expr.constsResolve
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

/-- con-leche: ConLeche/Kernel/CoreDefs.lean:884-887 natSizeBytes — the official
kernel's size of a numeral in bytes (`lean_nat_size_in_bytes`): 8 bytes per
started 64 bits, and at least 8. -/
def natSizeBytes (n : Nat) : Nat := 8 * (n.log2 / 64 + 1)

/-- con-leche: ConLeche/Kernel/CoreDefs.lean:884-887 natSizeBytes
con-leche: ConLeche/Cached/StateC.lean:419-423 maxNatSizeM — whether the numeral
`n` is above the run's maximum `Nat` size, `natSizeBytes n > maxNatSize`. -/
def natSizeRefused (n : Nat) : AM Bool := do
  let m ← maxNatSizeM
  pure (decide (natSizeBytes n > m))

/-- con-leche: ConLeche/Cached/CoreC.lean:92-100 refuseBigMajorM — **a numeral over the run's
maximum size is refused** as a major premise. -/
def refuseBigNat (n : Nat) : AM Unit := do
  if ← natSizeRefused n then
    fail (.invalid "the kernel refused a `Nat` numeral because its size exceeds the maximum; raise it with --max-nat-size")
  else pure ()

/-- con-leche: ConLeche/Cached/CoreC.lean:92-100 refuseBigMajorM — **the refusal of a `Nat` literal
over the maximum size as a major premise**: wherever one is taken for a constructor application, in
the plain path (`litToCtorIfNat`) and in the loops (`loopRuleWhnf`). -/
def refuseBigMajor (fe : IFEnv) (h : EIdx) : AM Unit := do
  if h.tag == ETag.lit then
    match ← viewLit h with
    | none => failDanglingE
    | some (.natVal n) => if fe.natLit then refuseBigNat n else pure ()
    | some _ => pure ()
  else pure ()

/-- con-leche: ConLeche/Kernel/CoreDefs.lean:303-308 litToCtorIfNat
con-leche: ConLeche/Kernel/Core.lean:722-731 natMajorToCtor
con-leche: ConLeche/Cached/CoreC.lean:102-107 litToCtorIfNatI — convert a
`Nat`-literal major premise to constructor form, one layer; one over the maximum
size is refused. -/
def litToCtorIfNat (fe : IFEnv) (h : EIdx) : AM EIdx := do
  if h.tag == ETag.lit then
    match ← view h with
    | .lit (.natVal n) => do
      if fe.natLit then do
        refuseBigNat n
        natLitToConstructor n
      else pure h
    | _ => pure h
  else pure h

/-- con-leche: ConLeche/Kernel/CoreDefs.lean:310-315 rawNatLit? — a `Nat`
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

/-- con-leche: ConLeche/Kernel/CoreDefs.lean:337-343 stringTyOk — the stored
`String` declaration has the expected shape. -/
def stringTyOk : Option IConstantInfo → AM Bool
  | some ci => do
    let cv := ci.toConstantVal
    let s1 ← sortOne
    pure (cv.levelParams.isEmpty && cv.type == s1)
  | none => pure false


/-- con-leche: ConLeche/Kernel/CoreDefs.lean:345-356 listTyOk — the stored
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

/-- con-leche: ConLeche/Kernel/CoreDefs.lean:358-369 listNilTyOk — the stored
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

/-- con-leche: ConLeche/Kernel/CoreDefs.lean:371-387 listConsTyOk — the stored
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


/-- con-leche: ConLeche/Kernel/CoreDefs.lean:389-395 isValidUTF8TyOk
con-leche: ConLeche/Kernel/CoreDefs.lean:397-405 stringOfByteArrayTyOk
con-leche: ConLeche/Kernel/CoreDefs.lean:589-598 byteArrayMkTyOk
con-leche: ConLeche/Kernel/CoreDefs.lean:600-608 uint8OfNatTyOk
The shape test of a level-free pinned name: `ci.levelParams.isEmpty && ci.type
== t`, `t` interned by the caller (the arena compares terms by handle).
`false` where nothing is stored. -/
def lpFreeTyIs (ci : Option IConstantInfo) (t : EIdx) : Bool :=
  match ci with
  | some c =>
    let cv := c.toConstantVal
    cv.levelParams.isEmpty && cv.type == t
  | none => false

/-- con-leche: ConLeche/Kernel/CoreDefs.lean:460-465 charOfNatOk
con-leche: ConLeche/Kernel/CoreDefs.lean:467-472 stringOfListOk
con-leche: ConLeche/Kernel/CoreDefs.lean:1156-1160 byteOpStoredOk
con-leche: ConLeche/Kernel/DeclCheck.lean:140-144 byteOpStoredOkF
`lpFreeTyIs` of a stored DEFINITION: `some (.defnInfo cv _ _)` with
`cv.levelParams.isEmpty && cv.type == t`; any other kind is `false`. -/
def defnLpFreeTyIs (ci : Option IConstantInfo) (t : EIdx) : Bool :=
  match ci with
  | some (.defnInfo cv _ _) => cv.levelParams.isEmpty && cv.type == t
  | some _ => false
  | none => false

/-- con-leche: ConLeche/Kernel/CoreDefs.lean:600-608 uint8OfNatTyOk
con-leche: ConLeche/Kernel/CoreDefs.lean:460-465 charOfNatOk
con-leche: ConLeche/Kernel/CoreDefs.lean:1108-1115 byteOpTy
`.forallE (.const a []) (.const b [])`, interned: the pinned types `Nat →
UInt8`, `Nat → Char`, `ByteArray → Nat`. -/
def arrowConsts (a b : NIdx) : AM EIdx := do
  let ac ← constE a
  let bc ← constE b
  internE (.forallE ac bc)

/-- con-leche: ConLeche/Kernel/CoreDefs.lean:457-458 listCharTy
con-leche: ConLeche/Kernel/CoreDefs.lean:504-513 byteLitData
con-leche: ConLeche/Kernel/CoreDefs.lean:440-448 strLitOfList
`.const n [.zero]`, interned: the `List.{0}`, `List.nil.{0}`, `List.cons.{0}`
and `Array.mk.{0}` heads. -/
def constEZero (n : NIdx) : AM EIdx := do
  let z ← zeroLevel
  let zs ← internLsNode [z]
  internE (.const n zs)

/-- con-leche: ConLeche/Kernel/CoreDefs.lean:389-395 isValidUTF8TyOk — the stored
`ByteArray.IsValidUTF8` declaration has the expected shape
`ByteArray.IsValidUTF8 : ByteArray → Prop`. -/
def isValidUTF8TyOk (ci : Option IConstantInfo) : AM Bool := do
  let ba ← pinByteArray
  let bc ← constE ba
  let z ← zeroLevel
  let p ← internE (.sort z)
  let t ← internE (.forallE bc p)
  pure (lpFreeTyIs ci t)

/-- con-leche: ConLeche/Kernel/CoreDefs.lean:397-405 stringOfByteArrayTyOk — the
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

/-- con-leche: ConLeche/Kernel/CoreDefs.lean:407-414 strTableOk
con-leche: ConLeche/Kernel/FEnv.lean:441-446 strTableOkF
con-leche: ConLeche/Kernel/CoreDefs.lean:521-528 byteTableOk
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

/-- con-leche: ConLeche/Kernel/CoreDefs.lean:407-414 strTableOk
con-leche: ConLeche/Kernel/FEnv.lean:441-446 strTableOkF
**`String` is the structure a string literal is a value of**: the projection
table of `String` at field 1 names `String.ofByteArray` as the level-free
constructor of no parameters and two fields.  One twin of the two spellings. -/
def strTableOk (fe : IFEnv) : AM Bool := do
  let sn ← pinString
  let ob ← pinStringOfByteArray
  pure (projTableOk fe sn 1 ob 0 2)

/-- con-leche: ConLeche/Kernel/CoreDefs.lean:416-418 strGateOk
con-leche: ConLeche/Kernel/FEnv.lean:459-460 strGateOkF
**The check after the declaration storing `String`**: `String` is the structure
a string literal is a value of (`strTableOk`), and the literal's constants are
stored (the layer's `strLit` flag, `strGateOkF`'s `fe.strLit`). -/
def strGateOk (fe : IFEnv) : AM Bool := do
  let t ← strTableOk fe
  pure (t && fe.strLit)

/-- con-leche: ConLeche/Kernel/CoreDefs.lean:420-426 declStoresString —
`block.any (·.name == n)`, as a named recursion over the block's records. -/
def blockHasName : List IConstantInfo → NIdx → Bool
  | [], _ => false
  | c :: cs, n => if c.name == n then true else blockHasName cs n

/-- con-leche: ConLeche/Kernel/CoreDefs.lean:420-426 declStoresString — does the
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

/-- con-leche: ConLeche/Kernel/CoreDefs.lean:440-448 strLitOfList — the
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

/-- con-leche: ConLeche/Kernel/CoreDefs.lean:440-448 strLitOfList — **the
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

/-- con-leche: ConLeche/Kernel/CoreDefs.lean:450-455 charTyOk — the stored
`Char` declaration has the expected shape (`Char : Type`, no level
parameters): `stringTyOk`'s test. -/
def charTyOk (ci : Option IConstantInfo) : AM Bool := stringTyOk ci

/-- con-leche: ConLeche/Kernel/CoreDefs.lean:457-458 listCharTy — `List.{0}
Char`, interned. -/
def listCharTy : AM EIdx := do
  let ln ← pinList
  let lc ← constEZero ln
  let ch ← pinChar
  let cc ← constE ch
  internE (.app lc cc)

/-- con-leche: ConLeche/Kernel/CoreDefs.lean:460-465 charOfNatOk — the stored
`Char.ofNat` is a level-free definition `Char.ofNat : Nat → Char` (its value is
the certificates' business). -/
def charOfNatOk (ci : Option IConstantInfo) : AM Bool := do
  let nt ← pinNat
  let ch ← pinChar
  let t ← arrowConsts nt ch
  pure (defnLpFreeTyIs ci t)

/-- con-leche: ConLeche/Kernel/CoreDefs.lean:467-472 stringOfListOk — the stored
`String.ofList` is a level-free definition `String.ofList : List.{0} Char →
String` (its value is the certificates' business). -/
def stringOfListOk (ci : Option IConstantInfo) : AM Bool := do
  let lct ← listCharTy
  let sn ← pinString
  let sc ← constE sn
  let t ← internE (.forallE lct sc)
  pure (defnLpFreeTyIs ci t)

/-- con-leche: ConLeche/Kernel/CoreDefs.lean:474-479 ofListOn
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

/-- con-leche: ConLeche/Kernel/CoreDefs.lean:481-488 strOfListExpand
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

/-- con-leche: ConLeche/Kernel/CoreDefs.lean:490-492 ofListGateNames — **the
names certified for the old string-literal rule**: `String.ofList` and
`Char.ofNat`, off the pin table. -/
def ofListGateNames : AM (List NIdx) := do
  let a ← pinStringOfList
  let b ← pinCharOfNat
  pure [a, b]

/-! ### Byte array literals -/

/-- con-leche: ConLeche/Kernel/CoreDefs.lean:504-513 byteLitData — the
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

/-- con-leche: ConLeche/Kernel/CoreDefs.lean:504-513 byteLitData — the field of a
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

/-- con-leche: ConLeche/Kernel/CoreDefs.lean:521-528 byteTableOk
con-leche: ConLeche/Kernel/FEnv.lean:462-467 byteTableOkF
**`ByteArray` is the structure a byte array literal's projection reads**: the
projection table of `ByteArray` at field 0 names `ByteArray.mk` as the
level-free constructor of no parameters and one field. -/
def byteTableOk (fe : IFEnv) : AM Bool := do
  let ba ← pinByteArray
  let mk ← pinByteArrayMk
  pure (projTableOk fe ba 0 mk 0 1)

/-- con-leche: ConLeche/Kernel/CoreDefs.lean:530-545 litProj?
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

/-- con-leche: ConLeche/Kernel/CoreDefs.lean:547-552 byteArrayTyOk — the stored
`ByteArray` declaration has the expected shape (`ByteArray : Type`):
`stringTyOk`'s test. -/
def byteArrayTyOk (ci : Option IConstantInfo) : AM Bool := stringTyOk ci

/-- con-leche: ConLeche/Kernel/CoreDefs.lean:554-559 uint8TyOk — the stored
`UInt8` declaration has the expected shape (`UInt8 : Type`): `stringTyOk`'s
test. -/
def uint8TyOk (ci : Option IConstantInfo) : AM Bool := stringTyOk ci

/-- con-leche: ConLeche/Kernel/CoreDefs.lean:561-572 arrayTyOk — the stored
`Array` declaration has the expected shape `Array.{p} : Type p → Type p`:
`listTyOk`'s test. -/
def arrayTyOk (ci : Option IConstantInfo) : AM Bool := listTyOk ci

/-- con-leche: ConLeche/Kernel/CoreDefs.lean:574-587 arrayMkTyOk — the stored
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

/-- con-leche: ConLeche/Kernel/CoreDefs.lean:589-598 byteArrayMkTyOk — the stored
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

/-- con-leche: ConLeche/Kernel/CoreDefs.lean:600-608 uint8OfNatTyOk — the stored
`UInt8.ofNat` declaration has the expected shape `UInt8.ofNat : Nat → UInt8`. -/
def uint8OfNatTyOk (ci : Option IConstantInfo) : AM Bool := do
  let nt ← pinNat
  let un ← pinUInt8
  let t ← arrowConsts nt un
  pure (lpFreeTyIs ci t)

/-- con-leche: ConLeche/Kernel/CoreDefs.lean:634-654 litShapeOk — **the shape a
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

/-- con-leche: ConLeche/Kernel/CoreDefs.lean:686 natPredName -/
def natPredName : AM NIdx := pinNatPred
/-- con-leche: ConLeche/Kernel/CoreDefs.lean:687 natAddName -/
def natAddName : AM NIdx := pinNatAdd
/-- con-leche: ConLeche/Kernel/CoreDefs.lean:688 natSubName -/
def natSubName : AM NIdx := pinNatSub
/-- con-leche: ConLeche/Kernel/CoreDefs.lean:689 natMulName -/
def natMulName : AM NIdx := pinNatMul
/-- con-leche: ConLeche/Kernel/CoreDefs.lean:690 natPowName -/
def natPowName : AM NIdx := pinNatPow
/-- con-leche: ConLeche/Kernel/CoreDefs.lean:691 natBeqName -/
def natBeqName : AM NIdx := pinNatBeq
/-- con-leche: ConLeche/Kernel/CoreDefs.lean:692 natBleName -/
def natBleName : AM NIdx := pinNatBle
/-- con-leche: ConLeche/Kernel/CoreDefs.lean:693 natDivName -/
def natDivName : AM NIdx := pinNatDiv
/-- con-leche: ConLeche/Kernel/CoreDefs.lean:694 natModName -/
def natModName : AM NIdx := pinNatMod
/-- con-leche: ConLeche/Kernel/CoreDefs.lean:695 natGcdName -/
def natGcdName : AM NIdx := pinNatGcd
/-- con-leche: ConLeche/Kernel/CoreDefs.lean:696 natLandName -/
def natLandName : AM NIdx := pinNatLand
/-- con-leche: ConLeche/Kernel/CoreDefs.lean:697 natLorName -/
def natLorName : AM NIdx := pinNatLor
/-- con-leche: ConLeche/Kernel/CoreDefs.lean:698 natXorName -/
def natXorName : AM NIdx := pinNatXor
/-- con-leche: ConLeche/Kernel/CoreDefs.lean:699 natShiftLeftName -/
def natShiftLeftName : AM NIdx := pinNatShiftLeft
/-- con-leche: ConLeche/Kernel/CoreDefs.lean:700 natShiftRightName -/
def natShiftRightName : AM NIdx := pinNatShiftRight
/-- con-leche: ConLeche/Kernel/CoreDefs.lean:701 boolName -/
def boolName : AM NIdx := pinBool
/-- con-leche: ConLeche/Kernel/CoreDefs.lean:713 boolTrueName -/
def boolTrueName : AM NIdx := pinBoolTrue
/-- con-leche: ConLeche/Kernel/CoreDefs.lean:714 boolFalseName -/
def boolFalseName : AM NIdx := pinBoolFalse
/-- con-leche: ConLeche/Kernel/CoreDefs.lean:703-705 eagerReduceName -/
def eagerReduceName : AM NIdx := pinEagerReduce

/-- con-leche: ConLeche/Kernel/CoreDefs.lean:707-712 Expr.isEagerReduce — is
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

/-- con-leche: ConLeche/Kernel/CoreDefs.lean:717-725 natOpNames — the certified
structural-`Nat` operations. -/
def natOpNames : AM (List NIdx) := do
  let a ← natPredName; let b ← natAddName; let c ← natSubName
  let d ← natMulName; let e ← natPowName; let f ← natBeqName
  let g ← natBleName
  pure [a, b, c, d, e, f, g]

/-- con-leche: ConLeche/Kernel/CoreDefs.lean:727-740 natDivModNames — the
WF-recursive operations with a *pinned-declaration* certified fast path. -/
def natDivModNames : AM (List NIdx) := do
  let a ← natDivName; let b ← natModName; let c ← natGcdName
  let d ← natLandName; let e ← natLorName; let f ← natXorName
  let g ← natShiftLeftName; let h ← natShiftRightName
  pure [a, b, c, d, e, f, g, h]

/-- con-leche: ConLeche/Kernel/CoreDefs.lean:742-743 byteArraySizeName —
`ByteArray.size`, off the pin table. -/
def byteArraySizeName : AM NIdx := pinByteArraySize

/-- con-leche: ConLeche/Kernel/CoreDefs.lean:745-746 byteArrayGetAsNatName —
`ByteArray.getAsNat!`, off the pin table. -/
def byteArrayGetAsNatName : AM NIdx := pinByteArrayGetAsNat

/-- con-leche: ConLeche/Kernel/CoreDefs.lean:748-753 byteOpNames — **the
certified byte array operations** (lean4#16917): `ByteArray.size`,
`ByteArray.getAsNat!` and `UInt8.ofNat`. -/
def byteOpNames : AM (List NIdx) := do
  let a ← byteArraySizeName
  let b ← byteArrayGetAsNatName
  let c ← pinUInt8OfNat
  pure [a, b, c]

/-- con-leche: ConLeche/Kernel/CoreDefs.lean:755-760 natOpName — **the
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

/-- con-leche: ConLeche/Kernel/CoreDefs.lean:809-832 natOpDeps — the operations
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

/-- con-leche: ConLeche/Kernel/CoreDefs.lean:834-863 natOpEquations — `ap1 n a`,
one of the equation builder's three local lambdas.  DESIGN §3.4 forbids the
closure, so each is a named `def`. -/
def natAp1 (n : NIdx) (a : EIdx) : AM EIdx := do
  let f ← constE n
  internE (.app f a)

/-- con-leche: ConLeche/Kernel/CoreDefs.lean:834-863 natOpEquations — `ap2 n a b`. -/
def natAp2 (n : NIdx) (a b : EIdx) : AM EIdx := do
  let f ← natAp1 n a
  internE (.app f b)

/-- con-leche: ConLeche/Kernel/CoreDefs.lean:834-863 natOpEquations — the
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

/-- con-leche: ConLeche/Cached/StateC.lean:339-348 natResultRefused
con-leche: ConLeche/Kernel/CoreDefs.lean:893-896 natNumeralTooBig
con-leche: ConLeche/Cached/CoreC.lean:649-720 reduceNatI — a computed numeral,
refused above the run's maximum `Nat` size (the cited `natNumeralTooBig`),
otherwise interned. -/
def litNatSized (n : Nat) : AM (Option EIdx) := do
  if ← natSizeRefused n then
    fail (.invalid "the kernel refused a `Nat` numeral because its size exceeds the maximum; raise it with --max-nat-size")
  else do
    let x ← internE (.lit (.natVal n))
    pure (some x)

/-- con-leche: ConLeche/Cached/StateC.lean:321-337 natOpRefusal — `a ^ b` has
at most `natSizeBytes a * b` bytes, and a base `≤ 1` gives `0` or `1`. -/
def powRefused (a b : Nat) : AM Bool := do
  if a ≤ 1 then pure false
  else if b = 0 then pure false
  else do
    let m ← maxNatSizeM
    pure (decide (natSizeBytes a > m / b))

/-- con-leche: ConLeche/Cached/StateC.lean:321-337 natOpRefusal
con-leche: ConLeche/Kernel/CoreDefs.lean:889-891 natCountMax
con-leche: ConLeche/Kernel/CoreDefs.lean:898-901 natCountTooBig — the cited
`Nat.pow` clause: an exponent above `natCountMax` is refused whatever the base,
and so is a result above the maximum size (`powRefused`). -/
def powGuard (a b : Nat) : AM Unit := do
  if b > 4294967295 then
    fail (.invalid "the kernel refused to evaluate `Nat.pow` because its second argument does not fit in a 32-bit unsigned integer")
  else if ← powRefused a b then
    fail (.invalid "the kernel refused to evaluate `Nat.pow` because the result would exceed the maximum numeral size; raise it with --max-nat-size")
  else pure ()

/-- con-leche: ConLeche/Cached/StateC.lean:321-337 natOpRefusal —
`natSizeBytes a + b / 8 + 1 > maxNatSize`, the `/ 8` a shift. -/
def shiftLeftRefused (a b : Nat) : AM Bool := do
  let m ← maxNatSizeM
  pure (decide (m < natSizeBytes a + Nat.shiftRight b 3 + 1))

/-- con-leche: ConLeche/Cached/StateC.lean:321-337 natOpRefusal — the cited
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

/-- con-leche: ConLeche/Cached/StateC.lean:270-274 NatBinOp — the fourteen
binary `Nat` operations the kernel computes on literals, in the order of
`reduceNat`'s name test.  `reduceNat` finds the operation once
(`natBinOpOfName?`) and dispatches on it (`natBinOpResult`). -/
inductive NatBinOp where
  | add | sub | mul | pow | beq | ble | div | mod | gcd | land | lor | xor
  | shiftLeft | shiftRight

/-- con-leche: ConLeche/Cached/StateC.lean:304-319 NatBinOp.result
con-leche: ConLeche/Cached/StateC.lean:321-337 natOpRefusal
con-leche: ConLeche/Cached/StateC.lean:339-348 natResultRefused — the reduct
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

/-- con-leche: ConLeche/Kernel/CoreDefs.lean:961-988 natOpGuard — the dependency
half of the guard: every dependency stored, of any kind.  con-leche writes
`(natOpDeps c).all (fun n => (env.find? n).isSome)`; DESIGN §3.4's rule for a
`List` walk is a named helper, so this is one. -/
def natOpDepsStored (fe : IFEnv) : List NIdx → AM Bool
  | [] => pure true
  | n :: ns =>
    match fe.find? n with
    | some _ => natOpDepsStored fe ns
    | none => pure false

/-- con-leche: ConLeche/Kernel/CoreDefs.lean:961-988 natOpGuard — a stored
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

/-- con-leche: ConLeche/Kernel/CoreDefs.lean:961-988 natOpGuard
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

/-- con-leche: ConLeche/Kernel/CoreDefs.lean:990-997 Expr.substConst0 —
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

/-- con-leche: ConLeche/Kernel/CoreDefs.lean:999-1015 Expr.substConstAll —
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

/-- con-leche: ConLeche/Kernel/CoreDefs.lean:1017-1027 natOpCod — the pinned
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

/-- con-leche: ConLeche/Kernel/CoreDefs.lean:1029-1044 natOpTyPinned — the pinned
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

/-- con-leche: ConLeche/Kernel/CoreDefs.lean:1046-1052 natOpStoredOk — op `n` is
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

/-- con-leche: ConLeche/Kernel/CoreDefs.lean:1067-1070 byteArrayOfList — the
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

/-- con-leche: ConLeche/Kernel/CoreDefs.lean:1072-1074 byteListCons — `List.cons.{0}
UInt8 x l`. -/
def byteListCons (x l : EIdx) : AM EIdx := do
  let lcn ← pinListCons
  let lcc ← constEZero lcn
  let un ← pinUInt8
  let uc ← constE un
  let f1 ← internE (.app lcc uc)
  let f2 ← internE (.app f1 x)
  internE (.app f2 l)

/-- con-leche: ConLeche/Kernel/CoreDefs.lean:1076-1077 byteListNil — `List.nil.{0}
UInt8`. -/
def byteListNil : AM EIdx := do
  let lnn ← pinListNil
  let lnc ← constEZero lnn
  let un ← pinUInt8
  let uc ← constE un
  internE (.app lnc uc)

/-- con-leche: ConLeche/Kernel/CoreDefs.lean:1079-1082 byteNat — a byte's number,
`x.toBitVec.toFin.val`, as three projections (field 0 of `UInt8`, of `BitVec`,
of `Fin`). -/
def byteNat (x : EIdx) : AM EIdx := do
  let un ← pinUInt8
  let p1 ← internE (.proj un 0 x)
  let bv ← pinBitVec
  let p2 ← internE (.proj bv 0 p1)
  let fi ← pinFin
  internE (.proj fi 0 p2)

/-- con-leche: ConLeche/Kernel/CoreDefs.lean:1084-1106 byteOpEquations — the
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

/-- con-leche: ConLeche/Kernel/CoreDefs.lean:1108-1115 byteOpTy — the pinned type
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

/-- con-leche: ConLeche/Kernel/CoreDefs.lean:1120-1131 byteArraySupported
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

/-- con-leche: ConLeche/Kernel/CoreDefs.lean:610-624 byteLitSupported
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

/-- con-leche: ConLeche/Kernel/CoreDefs.lean:1133-1144 byteOpGuard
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

/-- con-leche: ConLeche/Kernel/CoreDefs.lean:1146-1154 byteOpReads — the names a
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

/-- con-leche: ConLeche/Kernel/CoreDefs.lean:1156-1160 byteOpStoredOk
con-leche: ConLeche/Kernel/DeclCheck.lean:140-144 byteOpStoredOkF
con-leche: ConLeche/Kernel/CoreDefs.lean:1117-1118 byteOpTyPinned
Byte operation `n` is stored as a level-monomorphic definition with the pinned
type (`byteOpTyPinned`'s comparison inlined, as in the Rust). -/
def byteOpStoredOk (fe : IFEnv) (n : NIdx) : AM Bool := do
  let t ← byteOpTy n
  pure (defnLpFreeTyIs (fe.find? n) t)

/-- con-leche: ConLeche/Kernel/CoreDefs.lean:1162-1165 appOfConst — an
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

/-- con-leche: ConLeche/Kernel/CoreDefs.lean:1167-1175 structTypeValued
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

/-- con-leche: ConLeche/Kernel/CoreDefs.lean:1177-1183 byteFieldOk
con-leche: ConLeche/Kernel/DeclCheck.lean:126-131 byteFieldOkF
The test `byteFieldOk` applies to the field's type: the cited `body : Expr →
Bool` argument, which is always one of the two lambdas `appOfConst n` or
`(· == .const n [])`.  Deviation (DESIGN §3.4, no closures): the two as a
datatype, as the Rust's `FieldBody`. -/
inductive FieldBody where
  | appOf (n : NIdx)
  | isConst (n : NIdx)

/-- con-leche: ConLeche/Kernel/CoreDefs.lean:1177-1183 byteFieldOk
con-leche: ConLeche/Kernel/DeclCheck.lean:126-131 byteFieldOkF
Apply a `FieldBody` to a field's type. -/
def fieldBodyOk (body : FieldBody) (e : EIdx) : AM Bool := do
  match body with
  | .appOf n => appOfConst n e
  | .isConst n => do
    let c ← constE n
    pure (e == c)

/-- con-leche: ConLeche/Kernel/CoreDefs.lean:1177-1183 byteFieldOk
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

/-- con-leche: ConLeche/Kernel/CoreDefs.lean:1185-1192 byteTowerOk
con-leche: ConLeche/Kernel/CoreDefs.lean:1194-1202 charTowerOk
The towers' common last two steps: field 0 of `BitVec` (one parameter) a
`Fin`, field 0 of `Fin` (one parameter) the type `Nat`.  (The Rust's
`bit_vec_fin_ok`; before `byteTowerOk` here, a definition preceding its use.) -/
def bitVecFinOk (fe : IFEnv) : AM Bool := do
  let bv ← pinBitVec
  let fi ← pinFin
  if !(← byteFieldOk fe bv 1 (.appOf fi)) then pure false else do
    let nt ← pinNat
    byteFieldOk fe fi 1 (.isConst nt)

/-- con-leche: ConLeche/Kernel/CoreDefs.lean:1185-1192 byteTowerOk — **the
projections `byteNat` reads** (`x.toBitVec.toFin.val`): field 0 of `UInt8` is a
`BitVec`, field 0 of `BitVec w` (one parameter) a `Fin`, field 0 of `Fin n` (one
parameter) a `Nat`; all three type-valued structures. -/
def byteTowerOk (fe : IFEnv) : AM Bool := do
  let un ← pinUInt8
  let bv ← pinBitVec
  if !(← byteFieldOk fe un 0 (.appOf bv)) then pure false else bitVecFinOk fe

/-- con-leche: ConLeche/Kernel/CoreDefs.lean:1194-1202 charTowerOk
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

/-- con-leche: ConLeche/Kernel/CoreDefs.lean:1204-1206 charCode — a character's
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

/-- con-leche: ConLeche/Kernel/CoreDefs.lean:1208-1210 byteOpTowerOk
con-leche: ConLeche/Kernel/DeclCheck.lean:133-138 byteOpTowerOkF
The projections an operation's recurrences read: all but `ByteArray.size`'s. -/
def byteOpTowerOk (fe : IFEnv) (c : NIdx) : AM Bool := do
  let sz ← pinByteArraySize
  if c == sz then pure true else byteTowerOk fe

/-- con-leche: ConLeche/Kernel/CoreDefs.lean:1212-1215 rawByteLit? — a byte array
literal, as `reduceNat` reads its argument (official `is_byte_array_lit`): its
bytes. -/
def rawByteLit? (h : EIdx) : AM (Option ByteArray) := do
  if h.tag == ETag.lit then
    match ← viewLit h with
    | none => failDanglingE
    | some (.byteArrayVal b) => pure (some b)
    | some _ => pure none
  else pure none

/-- con-leche: ConLeche/Kernel/CoreDefs.lean:1217-1220 byteGetAsNat —
`ByteArray.getAsNat!` on a literal: the byte at `i` as a number, `0` out of
bounds (official `reduce_byte_array_get_as_nat`). -/
def byteGetAsNat (b : ByteArray) (i : Nat) : Nat :=
  if h : i < b.size then b[i].toNat else 0

/-- con-leche: ConLeche/Cached/StateC.lean:286-302 NatBinOp.ofName?
con-leche: ConLeche/Cached/StateC.lean:276-281 NatBinOp.name — the operation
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

/-! ## The rules of a recursor, read -/

/-- con-leche: ConLeche/Kernel/Core.lean:827-924 iotaRec — the rule lookup
`rules.find? (fun r' => r'.ctor == cj)`, as a named recursion (DESIGN
§3.4). -/
def findRule : List IRecRule → NIdx → Option IRecRule
  | [], _ => none
  | rl :: rs, c => if rl.ctor == c then some rl else findRule rs c

/-- con-leche: ConLeche/Kernel/CoreDefs.lean:1579-1589 iotaNoCert — **a rule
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

/-- con-leche: ConLeche/Kernel/CoreDefs.lean:1565-1571 recFireLevelCount — **how
many comparand levels a rule has** (`recFireLevels`' length, read without
substituting). -/
def recFireLevelCount (rl : IRecRule) (cvjLps : List NIdx) : Nat :=
  match rl.fire with
  | .nested lvls _ => lvls.length
  | .plain => cvjLps.length
  | .levels lvls => lvls.length

/-- con-leche: ConLeche/Kernel/CoreDefs.lean:1495-1511 etaRescueTable? — **the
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

/-! ## A loose variable, looked for -/

/-- con-leche: ConLeche/Cached/ExprOpsC.lean:1716-1783 hasLooseBVarBXP
Record one answer for `(e, i)` in the memo the walk hands back. -/
@[inline] def hasLooseBVarBIns (e : EIdx) (i : Nat)
    (r : Bool × Std.HashMap (EIdx × Nat) Bool) :
    Bool × Std.HashMap (EIdx × Nat) Bool :=
  (r.1, r.2.insert (e, i) r.1)

/-- con-leche: ConLeche/Kernel/CoreDefs.lean:1411-1424 Expr.hasLooseBVar
con-leche: ConLeche/Kernel/CoreDefs.lean:1426-1444 Expr.hasLooseBVarB
con-leche: ConLeche/Cached/ExprOpsC.lean:1716-1783 hasLooseBVarBXP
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

/-- con-leche: ConLeche/Cached/ExprOpsC.lean:1785-1789 hasLooseBVarBC
The executed `hasLooseBVarB` (one memoized DAG walk). -/
def hasLooseBVarBFast (i : Nat) (e : EIdx) : AM Bool := do
  pure (← hasLooseBVarBGo ∅ i coreWalkFuel e).1

end ConRon.Arena
