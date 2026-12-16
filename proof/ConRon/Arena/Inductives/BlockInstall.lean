/-
# `ConRon.Arena.Inductives.BlockInstall` — the uniform inductive check, at k members
(DESIGN.md §8, task #105)

`ConLeche/Kernel/Inductives/BlockInstall.lean` over handles, run at the index
as con-leche's cached twins `ConLeche/Cached/IndBlock.lean` run it: the
capability record per member, official's `is_rec`, the formers' stage
(telescopes, the two agreements, the cons), the constructors' stage, the
positivity check on the stored constructors, the index sorts and the
constructors' cons.  Every stage is a check: what the block installs is read
off it (`Arena/Install.lean`).  The Rust twin is
`arena::inductives::block_install`.

**The deviations** (the Rust's, item for item):

* **One function per stage, at the index**: the arena has one environment
  representation, `IFEnv`, so each function is both the `Env`-level
  specification (`checkBlockTele`, `checkBlockInds`, …) and its cached twin
  over the index (`checkBlockTeleC`, `checkBlockIndsC`, …), cited side by
  side.  The executed recursor stage conses the records of `blockRecInfosTF`
  (`Arena/Inductives/RecCheck.lean`), so `consBlockRecs` and
  `consBlockRecsBare` are not ported.
* **`blockCapsAt`'s record is built by branches**, not `&&`/`!` (AENEAS_FINDINGS
  F18).
* **`blockNestCtx` takes no `find?`**: the port's `NestCtx` carries no lookup
  (each walk is handed the environment); `BlockShape.nestCtx` interns the
  block's levels once.
* **A list reversal is not needed**: the formers are consed in block order
  with member 0 deepest, which over the oldest-first `IFEnv` is pushing in
  block order.
* **`piDomsMentionAny` recurses on a handle, so it carries a fuel**
  (`coreWalkFuel`): con-leche's is structural on the term.
-/
module

public import ConRon.Arena.Inductives.SumInstall
public import ConRon.Arena.Inductives.BlockShape

@[expose] public section

namespace ConRon.Arena

open ConLeche

/-! ## The capability record, per member -/

/-- con-leche: ConLeche/Kernel/Inductives/BlockInstall.lean:49-82 blockCapsAt — the
cited `(formerZ (p.members.getD mi default).declared).isNever`: whether member
`mi`'s former, as declared, ends in a sort that is never zero.  The default
member's type ends in no sort, so its datum is `ifAllZero []`, which is not
`never`. -/
def memberNeverZero (p : BlockShape) (mi : Nat) : AM Bool := do
  match p.members[mi]? with
  | some ms => pure (← formerZ ms.declared).isNever
  | none => pure false

/-- con-leche: ConLeche/Kernel/Inductives/BlockInstall.lean:49-82 blockCapsAt
**The capability record of member `mi`**: at a member with ONE constructor, η
(index-free, the block not recursive: official's `is_non_rec_structure`, and
the member's `hasEta`, `BlockShape.flagsAt`; no separate unit-like bit, as
official has none); at every member the block's members, its
parameter count, the member's index count, its constructors and whether its
sort is never zero (`memberNeverZero`).  (`p.members.getD mi default`: the
default member has no constructor and no index.) -/
def blockCapsAt (p : BlockShape) (mi : Nat) (isRec : Bool) : AM IIndCaps := do
  let neverZero ← memberNeverZero p mi
  let names := p.memberNames
  match p.members[mi]? with
  | some ms =>
    match ms.ctors with
    | [c] =>
      let nIdx := ms.nIdx
      let eta : Bool :=
        if nIdx != 0 then false
        else if isRec then false
        else (p.flagsAt mi).hasEta
      pure { eta := eta
             all := names
             nparams := p.nP
             nIdx := nIdx
             ctors := [c.1.name]
             neverZero := neverZero }
    | cs => pure { all := names, nparams := p.nP, nIdx := ms.nIdx,
                   ctors := cs.map (·.1.name), neverZero := neverZero }
  | none => pure { all := names, nparams := p.nP, nIdx := 0, ctors := [], neverZero := neverZero }

/-- con-leche: ConLeche/Kernel/Inductives/BlockInstall.lean:84-89 Expr.piDomsMentionAny
con-leche: ConLeche/Cached/ExprOpsC.lean:2357-2361 piDomsMentionAnyC
Does some binder domain of the SYNTACTIC `∀`-telescope of `e` mention one of
`names`?  No reduction; the `||` short-circuits.  Fueled (the module note). -/
def piDomsMentionAny (names : List NIdx) : Nat → EIdx → AM Bool
  | 0, _ => fail (.internal "fuel exhausted: piDomsMentionAny")
  | fuel + 1, e => do
    if e.tag == ETag.forallE then
      match ← viewBind e with
      | none => failDanglingE
      | some (ty, b) =>
        if ← mentionsAnyConst names ty then pure true
        else piDomsMentionAny names fuel b
    else pure false

/-- con-leche: ConLeche/Kernel/Inductives/BlockInstall.lean:91-103 blockIsRec
**Official's `is_rec`**: does SOME member of the block occur in SOME binder
domain of the syntactic telescope of SOME DECLARED constructor type? -/
def blockIsRec (p : BlockShape) : AM Bool := do
  let names := p.memberNames
  p.members.anyM fun ms =>
    ms.ctors.anyM fun c => piDomsMentionAny names coreWalkFuel c.1.type

/-! ## Stage 1: the formers -/

/-- con-leche: ConLeche/Kernel/Inductives/BlockInstall.lean:107-118 checkBlockTele
con-leche: ConLeche/Cached/IndBlock.lean:56-65 checkBlockTeleC
One member's type former: the constant check, official's telescope loop and
the result sort, without the environment cons. -/
def checkBlockTele (mode : CheckMode) (fe : IFEnv) (nP : Nat) (ms : MemberShape) :
    AM (IConstantVal × LIdx) := do
  checkConstantVal mode fe ms.cvT false false false
  let (cvTa, s) ← checkSumTele (nP + ms.nIdx) ms.cvT
  match ← stripPis (nP + ms.nIdx) cvTa.type with
  | none => fail (.internal "direct sum: type former telescope")
  | some q => do
    let srt ← internSortE s
    if q.2 == srt then pure (cvTa, s)
    else fail (.internal "direct sum: type former result sort")

/-- con-leche: ConLeche/Kernel/Inductives/BlockInstall.lean:120-127 checkBlockTeles
con-leche: ConLeche/Cached/IndBlock.lean:67-74 checkBlockTelesC
The members' type formers, in block order. -/
def checkBlockTeles (mode : CheckMode) (fe : IFEnv) (nP : Nat) :
    List MemberShape → AM (List (IConstantVal × LIdx))
  | [] => pure []
  | ms :: rest => do
    let r ← checkBlockTele mode fe nP ms
    let rs ← checkBlockTeles mode fe nP rest
    pure (r :: rs)

/-- con-leche: ConLeche/Kernel/Inductives/BlockInstall.lean:129-143 checkBlockDomsAt
con-leche: ConLeche/Cached/IndBlock.lean:76-84 checkBlockDomsAtC
**The parameter-domain agreement's comparison**: binder `j - 1`'s domain
against member 0's, defeq at depth `off + j - 1`, from the last binder to the
first; a mismatch is official's REJECT. -/
def checkBlockDomsAt (mode : CheckMode) (fe : IFEnv) (off : Nat)
    (fvs doms : List EIdx) : Nat → AM Unit
  | 0 => pure ()
  | j + 1 => do
    let a ← unwrapOr fvs[j]? (.internal "block: domain index")
    let b ← unwrapOr doms[j]? (.internal "block: domain index")
    let aT ← fvarTypeD a
    unless ← isDefEqCore mode fe checkFuel (off + j) aT b do
      fail (.invalid "parameters of all inductive datatypes must match")
    checkBlockDomsAt mode fe off fvs doms j

/-- con-leche: ConLeche/Kernel/Inductives/BlockInstall.lean:145-165 checkBlockAgree
-- con-leche: CHANGED since 0516f9bb — re-port, re-test, re-prove BlockInstall.checkBlockAgree_bridge, then delete this line
con-leche: ConLeche/Cached/IndBlock.lean:86-101 checkBlockAgreeC
-- con-leche: CHANGED since 0516f9bb — re-port, re-test, re-prove BlockInstall.checkBlockAgree_bridge, then delete this line
**Official's two agreements between the members**: every member's parameter
domains are DEFINITIONALLY member 0's, and every member's result sort is
equivalent to member 0's.  Both REJECT. -/
def checkBlockAgree (mode : CheckMode) (fe : IFEnv) (nP : Nat)
    (cvTa₀ : IConstantVal) (s₀ : LIdx) : List (IConstantVal × LIdx) → AM Unit
  | [] => pure ()
  | (cvTa, s) :: rest => do
    let tq₀ ← unwrapOr (← openPisAtFvarsF nP cvTa₀.type 0)
      (.internal "block: type former telescope")
    let tq ← unwrapOr (← openPisAtFvarsF nP cvTa.type 0)
      (.invalid "parameters of all inductive datatypes must match")
    unless tq.1.length == tq₀.1.length do
      fail (.invalid "parameters of all inductive datatypes must match")
    let doms ← fvarTypeDs tq₀.1
    checkBlockDomsAt mode fe 0 tq.1 doms nP
    unless ← liftFueled "level comparison" (← lvlEq? s s₀) do
      fail (.invalid "mutually inductive types must live in the same universe")
    checkBlockAgree mode fe nP cvTa₀ s₀ rest

/-- con-leche: ConLeche/Kernel/Inductives/BlockInstall.lean:167-173 consBlockInds
con-leche: ConLeche/Cached/IndBlock.lean:42-47 consBlockIndsF
The members' formers consed, in block order (member 0 deepest), each with ITS
capability record at the block's `is_rec` verdict. -/
def consBlockInds (p₁ : BlockShape) (isRec : Bool) :
    List IConstantVal → Nat → IFEnv → AM IFEnv
  | [], _, fe => pure fe
  | cvTa :: rest, i, fe => do
    let caps ← blockCapsAt p₁ i isRec
    consBlockInds p₁ isRec rest (i + 1) (fe.push (.indInfo cvTa caps))

/-- con-leche: ConLeche/Kernel/Inductives/BlockInstall.lean:175-187 checkBlockInds
con-leche: ConLeche/Cached/IndBlock.lean:103-113 checkBlockIndsC
**Stage 1**: the k type formers, checked, agreed and consed — official's
`declare_inductive_types`, which puts every former in the environment before
any constructor is looked at; the formers are consed as declared. -/
def checkBlockInds (mode : CheckMode) (fe : IFEnv) (p : BlockShape) (isRec : Bool) :
    AM (IFEnv × BlockShape) :=
  match p.members with
  | [] => fail (.internal "block: no type former")
  | ms₀ :: rest => do
    let nP := p.nP
    let (cvTa₀, s₀) ← checkBlockTele mode fe nP ms₀
    let cvs ← checkBlockTeles mode fe nP rest
    checkBlockAgree mode fe nP cvTa₀ s₀ cvs
    let p₁ ← p.withSort s₀
    let fe₁ ← consBlockInds p₁ isRec (p.members.map (·.declared)) 0 fe
    pure (fe₁, p₁)

/-! ## Stage 1b: the constructors, and the positivity check -/

/-- con-leche: ConLeche/Kernel/Inductives/BlockInstall.lean:191-198 BlockShape.nestCtx
**The block's positivity context** at the canonical parameter variables
`fvsP`, with the members' formers at their telescopes; its lookup is the
environment every reader takes beside it (the positivity module's note);
`lvls` the block's own levels, interned; the container frames bounded at a
`boundedProp` block. -/
def BlockShape.nestCtx (p : BlockShape) (fvsP : List EIdx) : AM NestCtx := do
  let lps := p.lps
  let lvls ← paramLevels lps
  pure { names := p.memberNames, lps := lps, nP := p.nP, nIdxs := p.nIdxs,
         params := fvsP, sort := p.resSort, formers := p.formers, lvls := lvls,
         bound := p.boundedProp }

/-- con-leche: ConLeche/Kernel/Inductives/BlockInstall.lean:200-209 checkBlockCtors
con-leche: ConLeche/Cached/IndBlock.lean:181-187 checkBlockCtorsC
The constructors of every member (against the member's former at its
telescope), at the environment holding ALL the formers. -/
def checkBlockCtors (mode : CheckMode) (fe₀ fe : IFEnv) (p : BlockShape) :
    List MemberShape → AM Unit
  | [] => pure ()
  | ms :: rest => do
    checkSumCtors mode fe₀ fe ms.cvT.name p.lps p.nP ms.nIdx p.resSort
      p.isProp p.large ms.cvT ms.ctors
    checkBlockCtors mode fe₀ fe p rest

/-- con-leche: ConLeche/Kernel/Inductives/BlockInstall.lean:227-249 checkAbsCtorSorts
-- con-leche: CHANGED since 0516f9bb — re-port, re-test, re-prove BlockInstall.checkAbsCtorSorts_bridge, then delete this line
con-leche: ConLeche/Cached/IndPositivity.lean:534-547 checkAbsCtorSortsC
-- con-leche: CHANGED since 0516f9bb — re-port, re-test, re-prove BlockInstall.checkAbsCtorSorts_bridge, then delete this line
**The fields' universes at the holes**: each constructor's positivity normal
form within the block's level parameters (internal), its fields opened above
the holes and their sorts bounded by the block's (the root's line of
`checkStructFieldSortsI`); pairwise, stopping at the shorter list.  `isProp` is
the block's `isEquiv sort 0 == some true`, read once by the caller. -/
def checkAbsCtorSorts (mode : CheckMode) (fe : IFEnv) (ctx : NestCtx) (isProp : Bool) :
    List (IConstantVal × Nat) → List (List NestFieldKind × EIdx) → AM Unit
  | c :: cs, o :: os => do
    let tyN := o.2
    let nF := c.2
    unless ← allLevelParamsDefined ctx.lps tyN do
      fail (.internal "direct rec: a positivity normal form outside the block's level \
        parameters")
    let hi := ctx.hiAt 0
    let xq ← unwrapOr (← openPisAtFvarsF nF tyN hi)
      (.internal "direct rec: abstracted constructor fields")
    checkStructFieldSortsI mode fe isProp false ctx.sort hi xq.1 [] nF
    checkAbsCtorSorts mode fe ctx isProp cs os
  | _, _ => pure ()

/-- con-leche: ConLeche/Kernel/Inductives/BlockInstall.lean:251-257 checkAbsCtorSortsAll
con-leche: ConLeche/Cached/IndPositivity.lean:549-555 checkAbsCtorSortsAllC
`checkAbsCtorSorts` on every member's constructors; the block's
`isEquiv sort 0 == some true` read once. -/
def checkAbsCtorSortsAll (mode : CheckMode) (fe : IFEnv) (ctx : NestCtx) (isProp : Bool) :
    List (List (IConstantVal × Nat)) → List (List (List NestFieldKind × EIdx)) → AM Unit
  | cs :: css, os :: oss => do
    checkAbsCtorSorts mode fe ctx isProp cs os
    checkAbsCtorSortsAll mode fe ctx isProp css oss
  | _, _ => pure ()

/-- con-leche: ConLeche/Kernel/Inductives/BlockInstall.lean:259-272 blockNestCtx
con-leche: ConLeche/Cached/IndPositivity.lean:557-566 blockNestCtxC
**The walk's context** of a block: the canonical parameter variables are the
first former's opened telescope, with the members' holes. -/
def blockNestCtx (p : BlockShape) : AM (NestCtx × List EIdx) := do
  match p.formers with
  | [] => fail (.internal "direct rec: no type former")
  | cvTa₀ :: _ => do
    let pq ← unwrapOr (← openPisAtFvarsF p.nP cvTa₀.type 0)
      (.internal "direct rec: type former telescope")
    let ctx ← p.nestCtx pq.1
    let holes ← unwrapOr (← nestHoles ctx)
      (.internal "direct rec: a member is not a stored former")
    pure (ctx, holes)

/-- con-leche: ConLeche/Kernel/Inductives/BlockInstall.lean:274-276 nestOutKinds
The field kinds of the root frame's outputs. -/
def nestOutKinds (outs : List (List (List NestFieldKind × EIdx))) :
    List (List (List NestFieldKind)) :=
  outs.map (·.map (·.1))

/-- con-leche: ConLeche/Kernel/Inductives/BlockInstall.lean:278-293 checkBlockPositivity
con-leche: ConLeche/Cached/IndPositivity.lean:574-582 checkBlockPositivityC
**The block's positivity, on its stored constructors**, at the walk's context:
official's uniform-occurrence check, the root frame from the empty state, the
fields' universes at the holes.  Returns the root frame's outputs (each
constructor's field kinds and normal form) and the walk's state. -/
def checkBlockPositivity (mode : CheckMode) (fe : IFEnv) (p : BlockShape) :
    AM (List (List (List NestFieldKind × EIdx)) × NestState) := do
  let (ctx, holes) ← blockNestCtx p
  -- official's `check_uniform_ind_occs`, before the walk
  nestUniform ctx p.memberCtors
  -- the root frame on the STORED (declared) constructors
  let (outs, ns) ← nestRoot mode fe ctx holes p.memberCtors {} []
  let z ← zeroLevel
  let isProp := (← lvlEq? ctx.sort z) == some true
  checkAbsCtorSortsAll mode fe ctx isProp p.memberCtors outs
  pure (outs, ns)

/-! ## Stage 2: the tail -/

/-- con-leche: ConLeche/Kernel/Inductives/BlockInstall.lean:297-307 checkBlockIdxSorts
con-leche: ConLeche/Cached/IndBlock.lean:194-202 checkBlockIdxSortsC
Every member's INDEX binders have sorts: the member's telescope opened at
variables, each index domain's sort inferred (no bound is checked). -/
def checkBlockIdxSorts (mode : CheckMode) (fe : IFEnv) (p : BlockShape) :
    List MemberShape → AM Unit
  | [] => pure ()
  | ms :: rest => do
    let tq ← unwrapOr (← openPisAtFvarsF (p.nP + ms.nIdx) ms.cvT.type 0)
      (.internal "direct rec: type former telescope")
    checkStructFieldSortsI mode fe true false p.resSort p.nP (tq.1.drop p.nP) [] ms.nIdx
    checkBlockIdxSorts mode fe p rest

/-- con-leche: ConLeche/Kernel/Inductives/BlockInstall.lean:309-313 consBlockCtors
con-leche: ConLeche/Cached/IndBlock.lean:49-52 consBlockCtorsF
The members' constructors consed, member by member, in block order, each group
under its member's name (`BlockShape.ctorGroups`).  Pure: the index push
touches no term. -/
def consBlockCtors (nP : Nat) : List (NIdx × List (IConstantVal × Nat)) → IFEnv → IFEnv
  | [], fe => fe
  | (T, ctorList) :: rest, fe => consBlockCtors nP rest (consSumCtors nP T ctorList fe)

end ConRon.Arena
