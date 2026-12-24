/-
# `ConRon.Arena.Inductives.BlockTail` — the inductive block's check
(DESIGN.md §8, task #105)

`ConLeche/Kernel/Inductives/BlockTail.lean` over handles — `checkBlock`, the
block's check and install — at the executed tier's discipline:
`ConLeche/Cached/CheckerC.lean`'s `checkBlockKS`/`checkBlockPassS`/
`checkBlockTailS`/`reduceMemberS`, whose flushes at the environment transitions are the
arena's (task #97g item 4; the arena has one core, the cached one).  The Rust
twin is `arena::inductives::block_tail`.

**The deviations of this module** (the Rust's, item for item):

* **`BlockPass` is not generic** in the environment representation:
  con-leche parameterises it because it has two (`Env` and `FEnv`); the arena
  has one.
* **The index is threaded by value**, and the recursor stage hands it back
  (`Arena/Inductives/GenRec.lean`'s module note).
* **The generated install is pushed in place and popped** (`consBlockRecsTemp`,
  `IFEnv.popTemp`), where con-leche's cached driver reads an overlay on the
  constructors' index (`FEnv.overlay`): the same read-only environment, a flush
  entering and leaving it, and no copy of the index.
* **`checkBlockPass` is two functions in the Rust** (`check_block_pass` and
  `check_block_pass_classes`), and so are `checkBlock` (`check_block`,
  `check_block_reduced`) and `reduceMember` (`reduce_member`,
  `reduce_member_checked`); here each is one, with the same binds in the same
  order.  The Rust's `check_block_tail_stream` is the second half of
  `checkBlockTail`.
* **The block's install is pushed onto the constructors' environment the
  checks built**, not onto a kept copy of the environment the block was
  checked at: `checkBlockTail` hands that environment back, and it holds
  exactly `blockFormers p₀` and `blockCtors p₀` above the original (the formers
  are consed as declared, and `blockCapsAt` reads neither the sort the pass
  completes nor the members' reduced telescopes).  So the push of the
  recursors and the tables there is con-leche's `pushDelta (blockConstants p₀) Q`
  on the original, with no copy of the index.
-/
module

public import ConRon.Arena.Inductives.GenRec
public import ConRon.Arena.Inductives.StreamRecs
public import ConRon.Arena.Install

@[expose] public section

namespace ConRon.Arena

open ConLeche

/-- con-leche: ConLeche/Kernel/Inductives/BlockTail.lean:24-42 BlockPass
**What one pass over the formers, the constructors and the classes yields**:
the environment holding all k formers, the completed record (the sort read),
the positivity function's field kinds, the canonical parameters, the pre-pass's
reading, the classes, and the positivity check's table. -/
structure BlockPass where
  env1 : IFEnv
  p : BlockShape
  kinds : List (List (List NestFieldKind))
  params : List EIdx
  rd : ClassRead
  cls : List TargetMajor
  tbl : List NestCtorNf

/-- con-leche: ConLeche/Kernel/Inductives/BlockTail.lean:44-62 checkBlockPass
con-leche: ConLeche/Cached/CheckerC.lean:218-232 checkBlockPassS
**One pass over the formers, the constructors and the classes** at the
block's `is_rec` verdict: the formers (and the flush entering the environment
that holds them all), the constructors, the walk's context, the classes, and
the positivity check as ONE walk — the members' root frame, then every
outside class. -/
def checkBlockPass (mode : CheckMode) (fe : IFEnv) (p₀ : BlockShape) (isRec : Bool) :
    AM BlockPass := do
  let (fe₁, p₁) ← checkBlockInds mode fe p₀ isRec
  flushCaches
  checkBlockCtors mode fe₁ fe₁ p₁ p₁.members
  -- the Rust's `check_block_pass_classes`
  let (ctx, holes) ← blockNestCtx p₁
  let (rd, ms) ← checkBlockClasses mode fe₁ p₁ ctx.params
  let (outs, pos) ← checkBlockPositivity mode fe₁ p₁
  let seeds ← classSeeds ctx holes ms
  let ns ← nestSeeds mode fe₁ ctx seeds pos
  pure { env1 := fe₁, p := p₁, kinds := nestOutKinds outs, params := ctx.params,
         rd := rd, cls := ms, tbl := ns.ctorNfs.toList }

/-- con-leche: ConLeche/Kernel/Inductives/BlockTail.lean:64-77 checkBlockRec
con-leche: ConLeche/Cached/CheckerC.lean:234-257 checkBlockTailS
**The installer's recursor stage**: the GENERATED recursor stage at the
constructors' environment, on the stream's own recursor family (the raw
`block`), the pass's classes and table, and the container bit. -/
def checkBlockRec (mode : CheckMode) (fe : IFEnv) (p : BlockShape) (nested : Bool)
    (params : List EIdx) (tbl : List NestCtorNf) (rd : ClassRead)
    (ms : List TargetMajor) (block : List IConstantInfo) :
    AM (IFEnv × List (IConstantVal × TargetMajor × List EIdx)) :=
  genRecCheck mode fe p nested params tbl rd ms block

/-- con-leche: ConLeche/Kernel/CheckDecl.lean:38-189 checkDeclKind
-- con-leche: CHANGED since 2605918c — re-port, re-test, re-prove BlockTail.consBlockRecsTemp_bridge, then delete this line
**Constants consed TEMPORARILY**: the list pushed in place (`blockReadsAt`:
the block's install, against which every recursor it installs reads).
Returns the rows the pushes displaced (`idx[n]?` before each push), in push
order, for the pop. -/
def consBlockRecsTemp :
    List IConstantInfo → IFEnv → List (NIdx × Option IConstantInfo) →
      IFEnv × List (NIdx × Option IConstantInfo)
  | [], fe, prevs => (fe, prevs)
  | ci :: rest, fe, prevs =>
    let prev := fe.idx[ci.name]?
    consBlockRecsTemp rest (fe.push ci) (prevs ++ [(ci.name, prev)])

/-- con-leche: ConLeche/Kernel/Inductives/BlockInstall.lean:333-341 consBlockRecsBare
con-leche: ConLeche/Cached/IndRec.lean:41-45 blockRecInfosBare
**The generated family consed WITHOUT its rules, TEMPORARILY**: each generated
recursor `m` at its record's major index and rule prefix, K flag `false`, no
rule, pushed in place (the environment the generated rules are typed at;
con-leche's `out.map fun t => (t.1, t.2.1.nIdx)`, whose index counts are not
read).  Returns the rows the pushes displaced (`idx[n]?` before each push), in
push order, for the pop. -/
def consBlockRecsBareTemp (p : BlockShape) :
    Nat → List (IConstantVal × TargetMajor × List EIdx) → IFEnv →
      List (NIdx × Option IConstantInfo) → IFEnv × List (NIdx × Option IConstantInfo)
  | _, [], fe, prevs => (fe, prevs)
  | m, (cv, _, _) :: rest, fe, prevs =>
    let prev := fe.idx[cv.name]?
    consBlockRecsBareTemp p (m + 1) rest
      (fe.push (.recInfo cv (p.majorIdxAt m) (p.rulePrefixAt m) false []))
      (prevs ++ [(cv.name, prev)])

/-- con-leche: ConLeche/Kernel/Inductives/BlockTail.lean:92-96 checkBlockBound
con-leche: ConLeche/Cached/IndBlock.lean:189-192 checkBlockBoundC
**The ordinary field bound at a `boundedProp` block**: the constructors' stage
again, at the block taken as no proposition, so that every field's sort is at
most the result sort. -/
def checkBlockBound (mode : CheckMode) (fe : IFEnv) (p : BlockShape) : AM Unit :=
  if p.boundedProp then checkBlockCtors mode fe fe { p with isProp := false } p.members
  else pure ()

/-- con-leche: ConLeche/Kernel/Inductives/BlockTail.lean:98-104 checkBlockTables
con-leche: ConLeche/Cached/IndTail.lean:185-190 checkBlockTablesC
**The checks of the block's projection tables** (`blockTables`), at the
environment holding the formers and the constructors. -/
def checkBlockTables (fe : IFEnv) : List IProjTable → AM Unit
  | [] => pure ()
  | t :: rest => do
    checkStructProjTable t fe
    checkBlockTables fe rest

/-- con-leche: ConLeche/Kernel/Inductives/BlockTail.lean:106-125 checkBlockTail
con-leche: ConLeche/Cached/CheckerC.lean:234-257 checkBlockTailS
**The declared feature flags validated** (`blockFlagsCheck`, at official's
`is_rec` of the pass's record, its classes and the formers' environment); a
block without declared flags reads nothing. -/
def checkBlockFlags (q : BlockPass) : AM Unit :=
  match q.p.flags with
  | none => pure ()
  | some _ => do
    let isRec ← blockIsRec q.p
    blockFlagsCheck q.p isRec q.cls q.env1

/-- con-leche: ConLeche/Kernel/Inductives/BlockTail.lean:106-125 checkBlockTail
con-leche: ConLeche/Cached/CheckerC.lean:234-257 checkBlockTailS
**The checks after the pass**: the declared feature flags
(`checkBlockFlags`), the field bound at a `boundedProp`
block (`checkBlockBound`), the index binders' sorts, the constructors consed
(and the flush entering that environment), the generated recursors, the
stream's K flags and recursors against them (at the generated family pushed in
place WITHOUT its rules, `consBlockRecsBareTemp`, so that no ι step of the
block's own recursors takes part; a flush entering and leaving it, the pushes
undone in reverse order; at
a block whose recursors carry no rules, against the generated ones without
rules or constructors, `ruleOutAll`), and the checks of the block's projection
tables `Q`.  Returns the constructors' environment (the module note's last
deviation). -/
def checkBlockTail (mode : CheckMode) (block : List IConstantInfo) (q : BlockPass)
    (Q : List IProjTable) : AM IFEnv := do
  let p := q.p
  checkBlockFlags q
  checkBlockBound mode q.env1 p
  -- the Rust's `check_block_tail_ctors`
  checkBlockIdxSorts mode q.env1 p p.members
  let fe₂ := consBlockCtors p.nP p.ctorGroups q.env1
  flushCaches
  let nested := blockNestedBit p q.kinds
  let (fe₂b, out) ← checkBlockRec mode fe₂ p nested q.params q.tbl q.rd q.cls block
  -- the Rust's `check_block_tail_stream`
  streamKCheck p p.recs out
  let (feB, prevs) := consBlockRecsBareTemp p 0 out fe₂b []
  flushCaches
  let _ ← (if p.noRules then streamRecsCheck mode feB p.recs (ruleOutAll out)
    else streamRecsCheck mode feB p.recs out)
  let fe₃ := (prevs.foldr (fun (n, prev) acc => acc.popTemp n prev) feB).setFlags fe₂b.natLit
    fe₂b.strLit
  flushCaches
  checkBlockTables fe₃ Q
  pure fe₃

/-! ## The block's check -/

/-- con-leche: ConLeche/Kernel/Inductives/BlockTail.lean:129-138 declinedAtDefinition
**The families declined at a definition**: the names a literal's meaning
applies (`String.ofByteArray`, `List.nil`, `List.cons`, `ByteArray.mk`,
`Array.mk`, `UInt8.ofNat`), and `Bool`, in the cited order. -/
def declinedAtDefinition : AM (List NIdx) := do
  pure [← pinStringOfByteArray, ← pinListNil, ← pinListCons, ← pinBool,
    ← pinByteArrayMk, ← pinArrayMk, ← pinUInt8OfNat]

/-- con-leche: ConLeche/Kernel/Inductives/BlockTail.lean:140-152 reduceMember
con-leche: ConLeche/Cached/CheckerC.lean:259-270 reduceMemberS
-- con-leche: CHANGED since 2605918c — re-port, re-test, re-prove BlockTail.reduceMember_bridge, then delete this line
**A member's former at its telescope**, official's `whnf` loop where the
declared type does not show it: the declared type checked, reduced, and the two
compared; a member already at its telescope as it is. -/
def reduceMember (mode : CheckMode) (fe : IFEnv) (ms : MemberShape) (nP : Nat) :
    AM MemberShape := do
  if ← formerDefHeaded ms.cvT then
    if (← declinedAtDefinition).contains ms.cvT.name then
      fail (.notImplemented "this family stored at a definition")
    else do
      -- the Rust's `reduce_member_checked`
      checkConstantVal mode fe ms.cvT false false false
      let cvR ← reducedFormer mode fe ms.cvT (nP + ms.nIdx)
      unless ← isDefEqCore mode fe checkFuel 0 ms.cvT.type cvR.type do
        fail (.invalid "direct sum: a type former's declared type and its reduct differ")
      pure { ms with cvT := cvR }
  else pure ms

/-- con-leche: ConLeche/Kernel/Inductives/BlockTail.lean:154-161 reduceMembers
con-leche: ConLeche/Cached/CheckerC.lean:272-279 reduceMembersS
The members, each at its telescope, a flush before each (the cached twin's). -/
def reduceMembers (mode : CheckMode) (fe : IFEnv) (nP : Nat) :
    List MemberShape → AM (List MemberShape)
  | [] => pure []
  | ms :: rest => do
    flushCaches
    let ms' ← reduceMember mode fe ms nP
    let rest' ← reduceMembers mode fe nP rest
    pure (ms' :: rest')

/-- con-leche: ConLeche/Kernel/Inductives/BlockTail.lean:163-179 checkBlock
con-leche: ConLeche/Cached/CheckerC.lean:281-293 checkBlockKS
**Check an inductive block and install it**: the distinct names, no member at
a `Bool` constructor's name, each former reduced to its telescope once
(official's `check_inductive_types`), the flush, the pass at official's
`is_rec` (`blockIsRec`, read off the block as declared), the projection tables
read off the block's `projMembers` once (an internal error where a constructor
is too short for them), the checks after the pass (those tables' among them), and the block's
install (`blockRecs` and the same tables on the constructors' environment: the
module note's last deviation). -/
def checkBlock (mode : CheckMode) (fe : IFEnv) (block : List IConstantInfo)
    (p₀ : BlockShape) : AM IFEnv := do
  let ctorNames := p₀.allCtors.map (·.1.name)
  if !nameNodup ctorNames || !nameNodup p₀.memberNames then
    fail (.invalid "direct rec: duplicate constructor")
  else do
    let bt ← pinBoolTrue
    let bf ← pinBoolFalse
    if p₀.memberNames.contains bt || p₀.memberNames.contains bf then
      fail (.invalid "direct rec: a family at a `Bool` constructor's name")
    else do
      -- the Rust's `check_block_reduced`
      let ms ← reduceMembers mode fe p₀.nP p₀.members
      flushCaches
      let isRec ← blockIsRec p₀
      let q ← checkBlockPass mode fe { p₀ with members := ms } isRec
      let Q ← unwrapOr (← blockTables p₀ p₀.projMembers)
        (.internal "direct structure: projection bodies")
      let fe₂ ← checkBlockTail mode block q Q
      let recs ← blockRecs p₀ p₀.recs
      pure (fe₂.pushDelta recs Q)

end ConRon.Arena
