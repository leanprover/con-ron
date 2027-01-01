/-
# `ConRon.Arena.LoopSpec` — partial evaluation of loops: the syntactic part

The twin of con-leche's `ConLeche/Cached/LoopSpec.lean`, whose module note says what the
partial evaluation of loops does and where: an ι step records the induction hypotheses of its
reduct, reducing one of them is the second round of a loop, and under `whnf` it fires through
the recursor specialised to its prefix, whose rules are normalised at their second firing.  The
functions of the knot (`loopIota`, `specRule`, `markRule`) are in `Arena/Core.lean`.

**A specialised recursor is con-leche's own term here**: a free variable from index `specBase` on,
typed by itself (`specConst`), interned as any other node.  The derived word's free-variable range
saturates at con-leche's `satRange`, which marks the terms that mention one (`mentionsSpec`), so the
test is one read of the word, and no walk, no table and no invariant of the store had to learn a new
kind of node.

**Deviations**, all of representation:

* the answer walk (`unspecGo`) keeps the arguments of a spine in push order (innermost last) with
  ONE flag for "one of them has changed", where con-leche has a list of pairs;
* a prefix's variables (`prefixBVars`) are found by asking for each index below the largest whether
  it occurs, largest first, where con-leche collects them in a hash set and filters the range;
* the walks that put markers (`markArg`, `markBody`) are by a fuel, as `specialise` is; `markBodyM`'s
  clauses are the position of the argument that the head is stuck on (`stuckOn`), and one walk of the spine;
* `specialiseArgM` is the read of one argument, since the spine is an array here.
-/
module

public import ConRon.Arena.CoreDefs

@[expose] public section

namespace ConRon.Arena

open ConLeche

/-! ## Positions -/

/-- con-leche: none — a stored count as a position in an array of `m` entries (the Rust's vectors are
indexed by a machine word): `n`, or the length where `n` is past it.  The ranges it bounds read the
same. -/
def clampTo (n m : Nat) : Nat := if n < m then n else m

/-! ## Open values -/

/-- con-leche: ConLeche/Cached/LoopSpec.lean:58-59 isOpen — `e` has a loose bound variable.  The
cached bound, recomputed where it is saturated (`bvarB`): under that many binders a closed term can
have a saturated one. -/
def isOpen (e : EIdx) : AM Bool := do
  let b ← bvarB coreWalkFuel e
  pure (b != 0)

/-- con-leche: ConLeche/Cached/LoopSpec.lean:58-59 isOpen — is one of `args[i:]` open? -/
def anyOpen (args : Array EIdx) (i : Nat) : AM Bool := do
  if h : i < args.size then do
    if ← isOpen args[i] then pure true else anyOpen args (i + 1)
  else pure false
termination_by args.size - i

/-- con-leche: ConLeche/Cached/LoopSpec.lean:62-65 instRevRangeAt — `instantiateRevRange` at values
that may be open (`opn`): the substitution then lifts them under binders. -/
def instRevRangeAt (opn : Bool) (t : EIdx) (args : Array EIdx) (s i : Nat) : AM EIdx :=
  if opn then instantiateLiftFast coreWalkFuel t (eidxCopyUpto args i s #[]) 0
  else instantiateRevRange coreWalkFuel t args s i 0

/-- con-leche: ConLeche/Cached/StateC.lean:448-452 mkAppRange — `f` applied to the arguments `args[i:j]`. -/
def mkAppRange (f : EIdx) (args : Array EIdx) (i j : Nat) : AM EIdx := do
  if h : i < j ∧ i < args.size then do
    let g ← internAppE f args[i]
    mkAppRange g args (i + 1) j
  else pure f
termination_by j - i

/-! ## The specialised recursors' constants -/

/-- con-leche: ConLeche/Cached/LoopSpec.lean:68-71 specBase — the number the specialised recursors
are counted from: past what the derived word's free-variable range can hold. -/
def specBase : Nat := 32768

/-- con-leche: ConLeche/Cached/LoopSpec.lean:73-77 specConst — **the constant of the specialised
recursor number `i`**: a free variable typed by a free variable of the same index. -/
def specConst (i : Nat) : AM EIdx := do
  let z ← zeroLevel
  let s ← internSortE z
  let n ← addWord specBase i
  let t ← internFVarE n s
  internFVarE n t

/-- con-leche: ConLeche/Cached/LoopSpec.lean:80-83 specNum? — the number of a specialised recursor's
constant. -/
def specNum? (e : EIdx) : AM (Option Nat) := do
  if e.tag == ETag.fvar then
    match ← viewFVarIdx e with
    | none => failDanglingE
    | some i =>
      if i < specBase then pure none
      else
      match ← viewFVarTy e with
      | none => failDanglingE
      | some t =>
        if t.tag == ETag.fvar then
          match ← viewFVarIdx t with
          | none => failDanglingE
          | some j => if i == j then pure (some (i - specBase)) else pure none
        else pure none
  else pure none

/-- con-leche: ConLeche/Cached/LoopSpec.lean:84-86 mentionsSpec — can `e` mention a specialised
recursor? -/
def mentionsSpec (e : EIdx) : AM Bool := do
  let der ← derivedE e
  pure ((fvarOfData der).toNat == satRange)

/-- con-leche: ConLeche/Cached/LoopSpec.lean:96-98 hasSpecsM
con-leche: ConLeche/Cached/CoreC.lean:332-335 hasSpecsAtM — the declaration has specialised a
recursor. -/
def hasSpecs : AM Bool := do
  pure ((← get).caches.loops.specs.size != 0)

/-- con-leche: ConLeche/Cached/LoopSpec.lean:99-106 specHeadM — the specialised recursor number `i`. -/
def specAt (i : Nat) : AM (Option ISpecRec) := do
  pure (← get).caches.loops.specs[i]?

/-- con-leche: ConLeche/Cached/LoopSpec.lean:99-106 specHeadM — the specialised recursor a spine is
headed by; none at a marker. -/
def specHead (e : EIdx) : AM (Option (Nat × ISpecRec)) := do
  let h ← getAppFn coreWalkFuel e
  match ← specNum? h with
  | none => pure none
  | some i =>
    match ← specAt i with
    | none => pure none
    | some sr => if sr.mark.isSome then pure none else pure (some (i, sr))

/-! ## The tables, written -/

/-- con-leche: ConLeche/Cached/LoopSpec.lean:89-94 modifyLoops — a new specialised recursor under
the next number. -/
@[noinline] def specsPush (sr : ISpecRec) : AM Unit :=
  modify fun s => { s with caches := { s.caches with loops := { s.caches.loops with
    specs := s.caches.loops.specs.push sr } } }

/-- con-leche: ConLeche/Cached/LoopSpec.lean:89-94 modifyLoops -/
@[noinline] def specIxSet (k : EIdx × Nat) (i : Nat) : AM Unit :=
  modify fun s => { s with caches := { s.caches with loops := { s.caches.loops with
    specIx := s.caches.loops.specIx.insert k i } } }

/-- con-leche: ConLeche/Cached/StateC.lean:187-226 LoopState.specIx — the entry at a key. -/
def specIxProbe (k : EIdx × Nat) : AM (Option Nat) := do
  pure (← get).caches.loops.specIx[k]?

/-- con-leche: ConLeche/Cached/LoopSpec.lean:89-94 modifyLoops — an insert that keeps an entry that
is there. -/
def specIxSetIfNew (k : EIdx × Nat) (i : Nat) : AM Unit := do
  match ← specIxProbe k with
  | some _ => pure ()
  | none => specIxSet k i

/-- con-leche: ConLeche/Cached/LoopSpec.lean:89-94 modifyLoops -/
@[noinline] def projIxSet (k : Nat × NIdx × Nat) (i : Nat) : AM Unit :=
  modify fun s => { s with caches := { s.caches with loops := { s.caches.loops with
    projIx := s.caches.loops.projIx.insert k i } } }

/-- con-leche: ConLeche/Cached/StateC.lean:187-226 LoopState.projIx — the entry at a key. -/
def projIxProbe (k : Nat × NIdx × Nat) : AM (Option Nat) := do
  pure (← get).caches.loops.projIx[k]?

/-- con-leche: ConLeche/Cached/LoopSpec.lean:89-94 modifyLoops -/
@[noinline] def ruleCSet (k : Nat × NIdx × Nat) (b : EIdx) : AM Unit :=
  modify fun s => { s with caches := { s.caches with loops := { s.caches.loops with
    ruleC := s.caches.loops.ruleC.insert k b } } }

/-- con-leche: ConLeche/Cached/StateC.lean:187-226 LoopState.ruleC — the entry at a key. -/
def ruleCProbe (k : Nat × NIdx × Nat) : AM (Option EIdx) := do
  pure (← get).caches.loops.ruleC[k]?

/-- con-leche: ConLeche/Cached/LoopSpec.lean:89-94 modifyLoops -/
@[noinline] def markIxSet (k : EIdx × Nat) (i : Nat) : AM Unit :=
  modify fun s => { s with caches := { s.caches with loops := { s.caches.loops with
    markIx := s.caches.loops.markIx.insert k i } } }

/-- con-leche: ConLeche/Cached/StateC.lean:187-226 LoopState.markIx — the entry at a key. -/
def markIxProbe (k : EIdx × Nat) : AM (Option Nat) := do
  pure (← get).caches.loops.markIx[k]?

/-- con-leche: ConLeche/Cached/LoopSpec.lean:584-591 memoMark — the memo of the marking walk, written. -/
@[noinline] def markCSet (e r : EIdx) : AM Unit :=
  modify fun s => { s with caches := { s.caches with loops := { s.caches.loops with
    markC := s.caches.loops.markC.insert e r } } }

/-- con-leche: ConLeche/Cached/LoopSpec.lean:584-591 memoMark — the memo of the marking walk, read. -/
def markCProbe (e : EIdx) : AM (Option EIdx) := do
  pure (← get).caches.loops.markC[e]?

/-- con-leche: ConLeche/Cached/LoopSpec.lean:667-672 markStoredM — the memo of the marking walk, dropped at
its end. -/
@[noinline] def markCClear : AM Unit :=
  modify fun s => { s with caches := { s.caches with loops := { s.caches.loops with markC := ∅ } } }

/-- con-leche: ConLeche/Cached/LoopSpec.lean:89-94 modifyLoops -/
@[noinline] def hypsSet (e : EIdx) (cj : NIdx) : AM Unit :=
  modify fun s => { s with caches := { s.caches with loops := { s.caches.loops with
    hyps := s.caches.loops.hyps.insert e cj, hasHyps := true } } }

/-- con-leche: ConLeche/Cached/StateC.lean:187-226 LoopState.hyps — the constructor whose rule has
produced `e` as an induction hypothesis, if one has. -/
def hypCtor (e : EIdx) : AM (Option NIdx) := do
  pure (← get).caches.loops.hyps[e]?

/-- con-leche: ConLeche/Cached/LoopSpec.lean:415-417 markFiredM — record that the rule for `cj` of the
specialised recursor number `i` has fired. -/
@[noinline] def markFired (i : Nat) (cj : NIdx) : AM Unit :=
  modify fun s => { s with caches := { s.caches with loops := { s.caches.loops with
    fired := s.caches.loops.fired.insert (i, cj) true } } }

/-- con-leche: ConLeche/Cached/StateC.lean:187-226 LoopState.fired — has the rule for `cj` of the
specialised recursor number `i` fired? -/
def hasFired (i : Nat) (cj : NIdx) : AM Bool := do
  pure (← get).caches.loops.fired[(i, cj)]?.isSome

/-- con-leche: ConLeche/Cached/LoopSpec.lean:502-505 ifHypsM — has an ι step produced an induction
hypothesis at all?  The test alone; the branch is the caller's. -/
def hasHyps : AM Bool := do
  pure (← get).caches.loops.hasHyps

/-- con-leche: ConLeche/Cached/LoopSpec.lean:125-130 recordOut — `e` unfolds to something else. -/
@[noinline] def outCSet (e : EIdx) (r : Option EIdx) : AM Unit :=
  modify fun s => { s with caches := { s.caches with loops := { s.caches.loops with
    outC := s.caches.loops.outC.insert e r } } }

/-- con-leche: ConLeche/Cached/LoopSpec.lean:125-130 recordOut — the way back. -/
@[noinline] def inCSet (r e : EIdx) : AM Unit :=
  modify fun s => { s with caches := { s.caches with loops := { s.caches.loops with
    inC := s.caches.loops.inC.insert r e } } }

/-- con-leche: ConLeche/Cached/StateC.lean:187-226 LoopState.outC — the entry at a key. -/
def outCProbe (e : EIdx) : AM (Option (Option EIdx)) := do
  pure (← get).caches.loops.outC[e]?

/-- con-leche: ConLeche/Cached/StateC.lean:187-226 LoopState.inC — the entry at a key. -/
def inCProbe (e : EIdx) : AM (Option EIdx) := do
  pure (← get).caches.loops.inC[e]?

/-- con-leche: ConLeche/Cached/LoopSpec.lean:125-130 recordOut — record that `e` unfolds to `r`, in
both directions. -/
def recordOut (e : EIdx) (r : Option EIdx) : AM Unit := do
  outCSet e r
  match r with
  | none => pure ()
  | some x => inCSet x e

/-! ## Unfolding one -/

/-- con-leche: ConLeche/Cached/StateC.lean:162-163 SpecRec.majorPos — the position of the major premise
among a specialised recursor's arguments. -/
@[inline] def ISpecRec.majorPos (sr : ISpecRec) : Nat := sr.k + (sr.mI - sr.rP)

/-- con-leche: ConLeche/Cached/LoopSpec.lean:110-112 projChain — the projections `ps`, innermost
first, around `e`. -/
def mkProjs (e : EIdx) : List (NIdx × Nat) → AM EIdx
  | [] => pure e
  | (sn, j) :: ps => do
    let x ← internProjE sn j e
    mkProjs x ps

/-- con-leche: ConLeche/Cached/LoopSpec.lean:118-123 SpecRec.unfold — the recursor at its prefix. -/
def specUnfoldHead (sr : ISpecRec) (args : Array EIdx) : AM EIdx := do
  if sr.k = 0 then pure sr.out
  else do
    let o ← anyOpen args 0
    instRevRangeAt o sr.out args 0 (clampTo sr.k args.size)

/-- con-leche: ConLeche/Cached/LoopSpec.lean:118-123 SpecRec.unfold — `R args`, for `R` the constant
of `sr`, as the recursor's application. -/
def specUnfold (sr : ISpecRec) (args : Array EIdx) : AM EIdx := do
  let f ← specUnfoldHead sr args
  let m := clampTo (sr.majorPos + 1) args.size
  let f1 ← mkAppRange f args (clampTo sr.k args.size) m
  let f2 ← mkProjs f1 sr.projs
  mkAppNFrom f2 args m

/-- con-leche: ConLeche/Cached/LoopSpec.lean:147-187 unspecGo — `f` applied to `args[:n]`, the last
one first: a spine's arguments as the walk has pushed them. -/
def mkAppRev (f : EIdx) (args : Array EIdx) : Nat → AM EIdx
  | 0 => pure f
  | n + 1 =>
    if h : n < args.size then do
      let g ← internAppE f args[n]
      mkAppRev g args n
    else fail (.internal "mkAppRev: past the end")

/-- con-leche: ConLeche/Cached/LoopSpec.lean:147-187 unspecGo — its local `spine`: the head's answer
`r` applied to the arguments, `none` where nothing has changed. -/
def unspecSpine (e : EIdx) (r : Option EIdx) (args : Array EIdx) (chg : Bool) :
    AM (Option EIdx) := do
  match r with
  | none =>
    if chg then do
      let x ← mkAppRev e args args.size
      pure (some x)
    else pure none
  | some h => do
    let x ← mkAppRev h args args.size
    pure (some x)

/-- con-leche: ConLeche/Cached/LoopSpec.lean:147-187 unspecGo — the answer, or the term itself. -/
@[inline] def orSelf (r : Option EIdx) (e : EIdx) : EIdx :=
  match r with
  | none => e
  | some x => x

/-- con-leche: ConLeche/Cached/LoopSpec.lean:147-187 unspecGo — the entries of `args[:n]`, the last
one first, after `out`. -/
def eidxRevUpto (args : Array EIdx) : Nat → Array EIdx → Array EIdx
  | 0, out => out
  | n + 1, out => if h : n < args.size then eidxRevUpto args n (out.push args[n]) else out

/-- con-leche: ConLeche/Cached/LoopSpec.lean:147-187 unspecGo — its `fvar` clause: a specialised
recursor's constant, unfolded at the arguments. -/
def unspecFVar (e : EIdx) (args : Array EIdx) (chg : Bool) : AM (Option EIdx) := do
  match ← specNum? e with
  | none => unspecSpine e none args chg
  | some i =>
    match ← specAt i with
    | none => unspecSpine e none args chg
    | some sr => do
      let x ← specUnfold sr (eidxRevUpto args args.size #[])
      pure (some x)

mutual

/-- con-leche: ConLeche/Cached/LoopSpec.lean:147-187 unspecGo — **unfold every specialised recursor
in the spine `e args`** (`args` in push order, `chg`: one of them has changed); `none` where there is
none, so that a term without one stays the same handle.  The memo is the declaration's
(`outC`, `inC`); a spine's entry is its topmost node. -/
def unspecGo : Nat → EIdx → Array EIdx → Bool → AM (Option EIdx)
  | 0, _, _, _ => fail (.internal "fuel exhausted: unspec")
  | fuel + 1, e, args, chg => do
    if ← mentionsSpec e then
      if e.tag == ETag.app then
        if args.size = 0 then do
          match ← outCProbe e with
          | some r => pure r
          | none => do
            let r ← unspecApp fuel e args chg
            recordOut e r
            pure r
        else unspecApp fuel e args chg
      else if e.tag == ETag.fvar then unspecFVar e args chg
      else do
        match ← outCProbe e with
        | some r => unspecSpine e r args chg
        | none => do
          let r ← unspecNode fuel e
          recordOut e r
          unspecSpine e r args chg
    else unspecSpine e none args chg

/-- con-leche: ConLeche/Cached/LoopSpec.lean:147-187 unspecGo — its `app` clause: the argument, then
on down the spine. -/
def unspecApp : Nat → EIdx → Array EIdx → Bool → AM (Option EIdx)
  | 0, _, _, _ => fail (.internal "fuel exhausted: unspec")
  | fuel + 1, e, args, chg => do
    match ← viewApp e with
    | none => failDanglingE
    | some (f, a) => do
      let a' ← unspecGo fuel a #[] false
      match a' with
      | none => unspecGo fuel f (args.push a) chg
      | some x => unspecGo fuel f (args.push x) true

/-- con-leche: ConLeche/Cached/LoopSpec.lean:147-187 unspecGo — its clauses for a binder, a
let-expression and a projection. -/
def unspecNode : Nat → EIdx → AM (Option EIdx)
  | 0, _ => fail (.internal "fuel exhausted: unspec")
  | fuel + 1, e => do
    match ← view e with
    | .lam t b => do
      let t' ← unspecGo fuel t #[] false
      let b' ← unspecGo fuel b #[] false
      if t'.isNone && b'.isNone then pure none else do
        let x ← internLamE (orSelf t' t) (orSelf b' b)
        pure (some x)
    | .forallE t b => do
      let t' ← unspecGo fuel t #[] false
      let b' ← unspecGo fuel b #[] false
      if t'.isNone && b'.isNone then pure none else do
        let x ← internForallEE (orSelf t' t) (orSelf b' b)
        pure (some x)
    | .letE t v b => do
      let t' ← unspecGo fuel t #[] false
      let v' ← unspecGo fuel v #[] false
      let b' ← unspecGo fuel b #[] false
      if t'.isNone && v'.isNone && b'.isNone then pure none else do
        let x ← internLetEE (orSelf t' t) (orSelf v' v) (orSelf b' b)
        pure (some x)
    | .proj sn i b => do
      match ← unspecGo fuel b #[] false with
      | none => pure none
      | some y => do
        let x ← internProjE sn i y
        pure (some x)
    | _ => pure none

end

/-- con-leche: ConLeche/Cached/LoopSpec.lean:194-203 unspecM — **a term that leaves `whnf`'s loop**
mentions no specialised recursor: each one unfolded. -/
def unspec (e : EIdx) : AM EIdx := do
  if ← hasSpecs then do
    let r ← unspecGo coreWalkFuel e #[] false
    pure (orSelf r e)
  else pure e

/-- con-leche: ConLeche/Cached/LoopSpec.lean:205-210 enterLoopM — a term that enters `whnf`'s loop,
as the loop knows it if it came from there. -/
def enterLoop (e : EIdx) : AM EIdx := do
  match ← inCProbe e with
  | none => pure e
  | some x => pure x

/-- con-leche: ConLeche/Cached/LoopSpec.lean:212-215 knownAsM — the closed term `e` of the loop as it was
called there before it left, if it mentions no specialised constant and has left before. -/
def knownAs (e : EIdx) : AM (Option EIdx) := do
  if ← isOpen e then pure none
  else if ← mentionsSpec e then pure none
  else inCProbe e

/-! ## Making one -/

/-- con-leche: ConLeche/Cached/LoopSpec.lean:243-249 ctorParams — the number of parameters of the
constructor of the first rule. -/
def ctorParams (fe : IFEnv) : List IRecRule → Nat
  | rl :: _ =>
    match fe.find? rl.ctor with
    | some (.ctorInfo _ nP _ _) => nP
    | _ => 0
  | [] => 0

/-- con-leche: ConLeche/Cached/LoopSpec.lean:251-257 isNatRules — are the rules those for `Nat.zero`
and `Nat.succ`, in this order? -/
def isNatRules (nP : Nat) (rules : List IRecRule) : AM Bool := do
  match rules with
  | rz :: rs :: _ => do
    let nz ← pinNatZero
    let ns ← pinNatSucc
    pure (rz.ctor == nz && rs.ctor == ns && nP == 0 && rz.nfields == 0 && rs.nfields == 1)
  | _ => pure false

/-- con-leche: ConLeche/Cached/LoopSpec.lean:259-269 specialisable — its test of the rules. -/
def specialisableRules (fe : IFEnv) (isK : Bool) (nP : Nat) : List IRecRule → Bool
  | [] => true
  | rl :: rs =>
    match fe.find? rl.ctor with
    | some (.ctorInfo cvj nP' _ induct) =>
      if nP' == nP && iotaNoCert fe isK induct (recFireLevelCount rl cvj.levelParams) then
        specialisableRules fe isK nP rs
      else false
    | _ => false

/-- con-leche: ConLeche/Cached/LoopSpec.lean:259-269 specialisable — a recursor whose every rule
fires without a certificate, at the levels `us`, and whose rules' constructors have the same number
of parameters. -/
def specialisable (fe : IFEnv) (cv : IConstantVal) (us : LsIdx) (mI rP : Nat) (isK : Bool)
    (rules : List IRecRule) : AM Bool := do
  match ← viewLsLen us with
  | none => failDanglingLs
  | some usl =>
    if usl ≠ cv.levelParams.length then pure false
    else if mI < rP then pure false
    else
      match ← peelPis (mI + 1) cv.type with
      | none => pure false
      | some _ => pure (specialisableRules fe isK (ctorParams fe rules) rules)

/-- con-leche: ConLeche/Cached/LoopSpec.lean:271-291 litOpsOk — the operations computed on
literals. -/
def litOpNames : AM (List NIdx) := do
  let ad ← natAddName; let su ← natSubName; let mu ← natMulName
  let po ← natPowName; let be ← natBeqName; let bl ← natBleName
  let di ← natDivName; let mo ← natModName; let gc ← natGcdName
  let la ← natLandName; let lo ← natLorName; let xo ← natXorName
  let sl ← natShiftLeftName; let sr ← natShiftRightName
  let bs ← byteArraySizeName; let bg ← byteArrayGetAsNatName
  pure [ad, su, mu, po, be, bl, di, mo, gc, la, lo, xo, sl, sr, bs, bg]

/-- con-leche: ConLeche/Cached/LoopSpec.lean:271-291 litOpsOk — each name is a definition where it is
stored. -/
def allDefnOrAbsent (fe : IFEnv) : List NIdx → Bool
  | [] => true
  | n :: ns =>
    match fe.find? n with
    | none => allDefnOrAbsent fe ns
    | some (.defnInfo _ _ _) => allDefnOrAbsent fe ns
    | some _ => false

/-- con-leche: ConLeche/Cached/LoopSpec.lean:271-291 litOpsOk — a truth value is a constructor
without fields where it is stored. -/
def plainCtorOrAbsent (fe : IFEnv) (n : NIdx) : Bool :=
  match fe.find? n with
  | none => true
  | some (.ctorInfo cv _ _ _) => !(cv.type.tag == ETag.forallE)
  | some _ => false

/-- con-leche: ConLeche/Cached/LoopSpec.lean:271-291 litOpsOk — a constructor, or not stored. -/
def ctorOrAbsent (fe : IFEnv) (n : NIdx) : Bool :=
  match fe.find? n with
  | none => true
  | some (.ctorInfo _ _ _ _) => true
  | some _ => false

/-- con-leche: ConLeche/Cached/LoopSpec.lean:271-291 litOpsOk — stored as a constructor. -/
def isStoredCtor (fe : IFEnv) (n : NIdx) : Bool :=
  match fe.find? n with
  | some (.ctorInfo _ _ _ _) => true
  | _ => false

/-- con-leche: ConLeche/Cached/LoopSpec.lean:271-291 litOpsOk — the constants the core computes with
are what it takes them for, where they are stored.  Loops are specialised only then. -/
def litOpsOk (fe : IFEnv) : AM Bool := do
  let ops ← litOpNames
  if allDefnOrAbsent fe ops then do
    let t ← boolTrueName
    let f ← boolFalseName
    let ns ← pinNatSucc
    let nz ← pinNatZero
    pure (plainCtorOrAbsent fe t && plainCtorOrAbsent fe f && ctorOrAbsent fe ns
      && isStoredCtor fe nz)
  else pure false

/-- con-leche: ConLeche/Cached/LoopSpec.lean:314-319 prefixBVars — the largest loose bound of
`pre[i:]` and `n`. -/
def maxBVar (pre : Array EIdx) (i n : Nat) : AM Nat := do
  if h : i < pre.size then do
    let b ← bvarB coreWalkFuel pre[i]
    maxBVar pre (i + 1) (if n < b then b else n)
  else pure n
termination_by pre.size - i

/-- con-leche: ConLeche/Cached/LoopSpec.lean:295-316 looseBVarsGo — does one of `pre[i:]` mention
the loose variable `j`? -/
def anyLoose (j : Nat) (pre : Array EIdx) (i : Nat) : AM Bool := do
  if h : i < pre.size then do
    if ← hasLooseBVarBFast j pre[i] then pure true else anyLoose j pre (i + 1)
  else pure false
termination_by pre.size - i

/-- con-leche: ConLeche/Cached/LoopSpec.lean:314-319 prefixBVars — the loose variables below `n` of
a prefix, after those in `out`, largest first. -/
def prefixBVars (pre : Array EIdx) : Nat → List Nat → AM (List Nat)
  | 0, out => pure out
  | n + 1, out => do
    if ← anyLoose n pre 0 then prefixBVars pre n (out ++ [n])
    else prefixBVars pre n out

/-- con-leche: ConLeche/Cached/LoopSpec.lean:321-326 renumber — the values, in push order (the one for
`#(n - 1)` first), of the bound variables below `n`: the `q`-th of the `k` parameters, `ps` the ones
from there on, is `#(k - 1 - q)`; any other is not used. -/
def renumber : Nat → List Nat → Array EIdx → AM (Array EIdx)
  | 0, _, out => pure out
  | n + 1, ps, out => do
    match ps with
    | [] => do
      let b ← internBVarE 0
      renumber n [] (out.push b)
    | p :: ps' =>
      if p = n then do
        let b ← internBVarE ps'.length
        renumber n ps' (out.push b)
      else do
        let b ← internBVarE 0
        renumber n (p :: ps') (out.push b)

/-- con-leche: ConLeche/Cached/LoopSpec.lean:334-342 abstractVars — `pre[i:]` over the renumbered
variables `vs`, after `out`. -/
def instLiftAll (vs pre : Array EIdx) (i : Nat) (out : Array EIdx) : AM (Array EIdx) := do
  if h : i < pre.size then do
    let x ← instantiateLiftFast coreWalkFuel pre[i] vs 0
    instLiftAll vs pre (i + 1) (out.push x)
  else pure out
termination_by pre.size - i

/-- con-leche: ConLeche/Cached/LoopSpec.lean:334-342 abstractVars — the arguments over the parameters
`ps`. -/
def overParams (ps : List Nat) (pre : Array EIdx) : AM (Array EIdx) := do
  match ps with
  | [] => pure pre
  | p :: _ => do
    let vs ← renumber (p + 1) ps #[]
    instLiftAll vs pre 0 #[]

/-- con-leche: ConLeche/Cached/LoopSpec.lean:334-342 abstractVars — the arguments `pre` with their loose
bound variables renumbered as parameters, and these variables, the parameters' values here. -/
def abstractVars (pre : Array EIdx) : AM (List Nat × Array EIdx) := do
  let n ← maxBVar pre 0 0
  -- one variable that is `#0` already
  if n ≤ 1 then pure (if n = 0 then [] else [0], pre)
  else do
    let ps ← prefixBVars pre n []
    let pre1 ← overParams ps pre
    pure (ps, pre1)

/-- con-leche: ConLeche/Cached/LoopSpec.lean:328-332 newSpecM
con-leche: ConLeche/Cached/LoopSpec.lean:344-364 getSpecM — its making: the next number for the
recursor at the prefix `pre`, which is the term `key`, and `out` with its specialised constants unfolded. -/
def newSpec (c : NIdx) (us : LsIdx) (mI rP : Nat) (isK : Bool) (rules : List IRecRule) (nP k : Nat)
    (pre : Array EIdx) (key out : EIdx) : AM Nat := do
  let nat ← isNatRules nP rules
  let i := (← get).caches.loops.specs.size
  specsPush { recN := c, us, k, pre, out, mI, rP, isK, rules, nP, isNat := nat, projs := [],
              root := i, mark := none }
  specIxSet (key, k) i
  specIxSetIfNew (out, k) i
  pure i

/-- con-leche: ConLeche/Cached/LoopSpec.lean:344-364 getSpecM — **the specialised recursor of
`c.{us} pre`**, made on first use: its number, and the bound variables that are its parameters'
values here.  A prefix that is known with its specialised constants unfolded is the same recursor's. -/
def getSpec (c : NIdx) (us : LsIdx) (mI rP : Nat) (isK : Bool) (rules : List IRecRule) (nP : Nat)
    (pre : Array EIdx) : AM (Nat × List Nat) := do
  let p ← abstractVars pre
  let k := p.1.length
  let hd ← internConstE c us
  let key ← mkAppNFrom hd p.2 0
  match ← specIxProbe (key, k) with
  | some i => pure (i, p.1)
  | none => do
    let out ← unspec key
    match ← specIxProbe (out, k) with
    | some i => do
      specIxSet (key, k) i
      pure (i, p.1)
    | none => do
      let i ← newSpec c us mI rP isK rules nP k p.2 key out
      pure (i, p.1)

/-- con-leche: ConLeche/Cached/LoopSpec.lean:366-373 getProjSpecM — the projection `(sn, j)` of the
specialised recursor number `i`, made on first use. -/
def getProjSpec (i : Nat) (sr : ISpecRec) (sn : NIdx) (j : Nat) : AM Nat := do
  match ← projIxProbe (i, sn, j) with
  | some i' => pure i'
  | none => do
    let i' := (← get).caches.loops.specs.size
    specsPush { sr with projs := sr.projs ++ [(sn, j)] }
    projIxSet (i, sn, j) i'
    pure i'

/-- con-leche: ConLeche/Cached/LoopSpec.lean:375-381 getProjSpecsM — the specialised recursor number
`i`, projected by `projs`. -/
def getProjSpecs (i : Nat) : List (NIdx × Nat) → AM Nat
  | [] => pure i
  | (sn, j) :: projs => do
    match ← specAt i with
    | some sr => do
      let i' ← getProjSpec i sr sn j
      getProjSpecs i' projs
    | none => fail (.internal "getProjSpecs: no such specialised recursor")

/-- con-leche: ConLeche/Cached/LoopSpec.lean:383-396 foldProjsM — **projections folded into the
loop**: `(R p⃗ i⃗ x).j` is the projected recursor's application, and so for more projections (`ps`,
innermost first). -/
def foldProjs (b : EIdx) (sn : NIdx) (j : Nat) (ps : List (NIdx × Nat)) : AM (Option EIdx) := do
  match ← specHead b with
  | none => pure none
  | some (i, sr) => do
    let args := (← getAppArgs coreWalkFuel b).toArray
    if args.size = sr.majorPos + 1 then do
      let i1 ← getProjSpec i sr sn j
      let i' ← getProjSpecs i1 ps
      let c ← specConst i'
      let x ← mkAppNFrom c args 0
      pure (some x)
    else pure none

/-! ## Specialising a normalised body -/

/-- con-leche: ConLeche/Cached/LoopSpec.lean:399-403 closeLams — `n` λs of domain `z` around `b`. -/
def closeLamsNAt (z : EIdx) : Nat → EIdx → AM EIdx
  | 0, b => pure b
  | n + 1, b => do
    let x ← internLamE z b
    closeLamsNAt z n x

/-- con-leche: ConLeche/Cached/LoopSpec.lean:399-403 closeLams — `n` λs around `b`. -/
def closeLamsN (n : Nat) (b : EIdx) : AM EIdx := do
  let u ← zeroLevel
  let z ← internSortE u
  closeLamsNAt z n b

/-- con-leche: ConLeche/Cached/LoopSpec.lean:405-413 specRuleBodyM — `f` applied to the bound
variables `#(k - 1) … #0`. -/
def appBVars (f : EIdx) : Nat → AM EIdx
  | 0 => pure f
  | k + 1 => do
    let b ← internBVarE k
    let g ← internAppE f b
    appBVars g k

/-- con-leche: ConLeche/Cached/LoopSpec.lean:405-413 specRuleBodyM — the stored rule's body `body` at
the prefix, with the specialised recursor at its parameters for the induction hypotheses' prefix. -/
def specRuleBodyAt (i : Nat) (sr : ISpecRec) (nfields : Nat) (body : EIdx) : AM EIdx := do
  let c ← specConst i
  let R ← appBVars c sr.k
  instantiateLiftFast coreWalkFuel body (eidxCopyUpto sr.pre sr.pre.size 0 #[R]) nfields

/-- con-leche: ConLeche/Cached/LoopSpec.lean:405-413 specRuleBodyM — **the rule of the specialised
recursor number `i`** (`sr`, without projections) for the constructor of `rl`, before normalisation.
The rule is read off the stored recursor, as con-leche's `ruleBodyAtM` does. -/
def specRuleBody (fe : IFEnv) (i : Nat) (sr : ISpecRec) (rl : IRecRule) : AM EIdx := do
  match fe.find? sr.recN with
  | some (.recInfo cv _ rP _ rules) =>
    match findRule rules rl.ctor with
    | none => fail (.internal "specRuleBody: the recursor is not stored")
    | some rs => do
      let body ← ruleBodyAt sr.recN rl.ctor cv.levelParams rs.rhs rP rs.nfields sr.us
      specRuleBodyAt i sr rl.nfields body
  | _ => fail (.internal "specRuleBody: the recursor is not stored")

/-- con-leche: ConLeche/Cached/LoopSpec.lean:419-427 specAppM — `f` applied to the bound variables
`ps`. -/
def appVars (f : EIdx) : List Nat → AM EIdx
  | [] => pure f
  | j :: ps => do
    let b ← internBVarE j
    let g ← internAppE f b
    appVars g ps

/-- con-leche: ConLeche/Cached/LoopSpec.lean:419-427 specAppM — the recursor `c.{us}` at the prefix
`pre`, projected (`projs`) and applied to `args[s:]`, as its specialised recursor's application. -/
def specApp (c : NIdx) (us : LsIdx) (mI rP : Nat) (isK : Bool) (rules : List IRecRule) (nP : Nat)
    (pre : Array EIdx) (projs : List (NIdx × Nat)) (args : Array EIdx) (s : Nat) : AM EIdx := do
  let p ← getSpec c us mI rP isK rules nP pre
  let i ← getProjSpecs p.1 projs
  let h ← specConst i
  let f ← appVars h p.2
  mkAppNFrom f args s

/-- con-leche: ConLeche/Cached/LoopSpec.lean:431-459 specialiseM — `args` with `x` at position `i`. -/
def setEidx (args : Array EIdx) (i : Nat) (x : EIdx) : Array EIdx :=
  eidxCopyUpto args args.size (i + 1) ((eidxCopyUpto args i 0 #[]).push x)

/-- con-leche: ConLeche/Cached/LoopSpec.lean:431-459 specialiseM — is one of `args[i:k]` no
variable? -/
def anyNonBVar (args : Array EIdx) (i k : Nat) : Bool :=
  if h : i < k ∧ i < args.size then
    if args[i].tag == ETag.bvar then anyNonBVar args (i + 1) k else true
  else false
termination_by k - i

/-- con-leche: ConLeche/Cached/LoopSpec.lean:431-459 specialiseM — `pre[i:]` at the parameters
`args[:k]`, after `out`. -/
def instPre (opn : Bool) (pre args : Array EIdx) (k i : Nat) (out : Array EIdx) :
    AM (Array EIdx) := do
  if h : i < pre.size then do
    let x ← instRevRangeAt opn pre[i] args 0 k
    instPre opn pre args k (i + 1) (out.push x)
  else pure out
termination_by pre.size - i

mutual

/-- con-leche: ConLeche/Cached/LoopSpec.lean:431-459 specialiseM — **specialise what a
head-normalised body is stuck on**: the recursor at its head, through projections and major premises,
becomes its specialised recursor. -/
def specialise (fe : IFEnv) : Nat → EIdx → AM EIdx
  | 0, _ => fail (.internal "fuel exhausted: specialise")
  | fuel + 1, e => do
    let h ← getAppFn coreWalkFuel e
    if h.tag == ETag.proj then specialiseHead fe fuel e
    else if h.tag == ETag.const then specialiseConst fe fuel e h
    else if h.tag == ETag.fvar then specialiseSpec fe fuel e
    else pure e

/-- con-leche: ConLeche/Cached/LoopSpec.lean:431-459 specialiseM — at a constant: a stored recursor
that can be specialised. -/
def specialiseConst (fe : IFEnv) : Nat → EIdx → EIdx → AM EIdx
  | 0, _, _ => fail (.internal "fuel exhausted: specialise")
  | fuel + 1, e, h => do
    match ← viewConst h with
    | none => failDanglingE
    | some (c, us) =>
      match fe.find? c with
      | some (.recInfo cv mI rP isK rules) => do
        let args := (← getAppArgs coreWalkFuel e).toArray
        let p := clampTo mI args.size
        if h : p < args.size then do
          if ← specialisable fe cv us mI rP isK rules then do
            let major ← specialise fe fuel args[p]
            let q := clampTo rP args.size
            specApp c us mI rP isK rules (ctorParams fe rules) (eidxCopyUpto args q 0 #[]) []
              (setEidx args p major) q
          else pure e
        else pure e
      | _ => pure e

/-- con-leche: ConLeche/Cached/LoopSpec.lean:431-459 specialiseM — at a specialised recursor: one
with a parameter that is no variable here is specialised to its value too. -/
def specialiseSpec (fe : IFEnv) : Nat → EIdx → AM EIdx
  | 0, _ => fail (.internal "fuel exhausted: specialise")
  | fuel + 1, e => do
    match ← specHead e with
    | none => pure e
    | some (_, sr) => do
      let args := (← getAppArgs coreWalkFuel e).toArray
      let p := clampTo sr.majorPos args.size
      let k := clampTo sr.k args.size
      if h : p < args.size then
        if anyNonBVar args 0 k then do
          let major ← specialise fe fuel args[p]
          let o ← anyOpen args 0
          let pre ← instPre o sr.pre args k 0 #[]
          specApp sr.recN sr.us sr.mI sr.rP sr.isK sr.rules sr.nP pre sr.projs
            (setEidx args p major) k
        else pure e
      else pure e

/-- con-leche: ConLeche/Cached/LoopSpec.lean:469-477 specialiseHeadM — the spine `e` with the
projection at its head specialised. -/
def specialiseHead (fe : IFEnv) : Nat → EIdx → AM EIdx
  | 0, _ => fail (.internal "fuel exhausted: specialise")
  | fuel + 1, e => do
    if e.tag == ETag.app then
      match ← viewApp e with
      | none => failDanglingE
      | some (f, a) => do
        let f' ← specialiseHead fe fuel f
        internAppE f' a
    else if e.tag == ETag.proj then
      match ← viewProj e with
      | none => failDanglingE
      | some (sn, j, b) => do
        let b' ← specialise fe fuel b
        match ← foldProjs b' sn j [] with
        | some x => pure x
        | none => internProjE sn j b'
    else pure e

end

/-! ## The hypotheses -/

/-- con-leche: ConLeche/Cached/LoopSpec.lean:483-490 markHypM — record `a` where it is an induction
hypothesis, from the rule for `cj`: headed by the recursor `c`; with loose bound variables too, in the
normalisation of a body. -/
def markHyp (c cj : NIdx) (a : EIdx) : AM Unit := do
  let h ← getAppFn coreWalkFuel a
  if h.tag == ETag.const then
    match ← viewConstName h with
    | none => failDanglingE
    | some c' =>
      if c' == c then hypsSet a cj else pure ()
  else pure ()

/-- con-leche: ConLeche/Cached/LoopSpec.lean:492-495 markHypsGo — along the spine. -/
def markHypsGo (c cj : NIdx) : Nat → EIdx → AM Unit
  | 0, _ => fail (.internal "fuel exhausted: markHyps")
  | fuel + 1, e => do
    if e.tag == ETag.app then
      match ← viewApp e with
      | none => failDanglingE
      | some (f, a) => do
        markHyp c cj a
        markHypsGo c cj fuel f
    else pure ()

/-- con-leche: ConLeche/Cached/LoopSpec.lean:497-500 markHypsM — record the induction hypotheses among
the arguments of an ι step's reduct, from the rule for `cj`.  The flag is the run's
(`Pins.loopPartialEval`, con-leche's `LoopState.enabled`). -/
def markHyps (c cj : NIdx) (e : EIdx) : AM Unit := do
  if (← get).pins.loopPartialEval then markHypsGo c cj coreWalkFuel e else pure ()

/-- con-leche: ConLeche/Cached/LoopSpec.lean:507-510 ruleNatVar — the variable that is the field, in a
rule for `Nat.succ`. -/
def ruleNatVar (first : Bool) (ctor : NIdx) : AM (Option Nat) := do
  let ns ← pinNatSucc
  pure (if first && ctor == ns then some 0 else none)

/-- con-leche: ConLeche/Cached/LoopSpec.lean:217-228 inBodyM — the memos for open terms and the
variable, set aside for the normalisation of one body, or for a call of the core outside of the loop. -/
structure IBodySave where
  openCoreC : Std.HashMap EIdx EIdx
  openWhnfC : Std.HashMap EIdx EIdx
  natVar : Option Nat

/-- con-leche: ConLeche/Cached/LoopSpec.lean:217-228 inBodyM — into a body in which `v` is the field
of the rule for `Nat.succ`; the loops' other tables stay, and grow.

con-leche: ConLeche/Cached/LoopSpec.lean:230-234 outsideM — with `none`, out of the loop: into no body,
for a call of the plain core. -/
@[noinline] def enterBody (v : Option Nat) : AM IBodySave := do
  let s ← get
  let l := s.caches.loops
  set { s with caches := { s.caches with loops :=
    { l with openCoreC := ∅, openWhnfC := ∅, natVar := v } } }
  pure ⟨l.openCoreC, l.openWhnfC, l.natVar⟩

/-- con-leche: ConLeche/Cached/LoopSpec.lean:217-228 inBodyM — and back. -/
@[noinline] def leaveBody (b : IBodySave) : AM Unit :=
  modify fun s => { s with caches := { s.caches with loops := { s.caches.loops with
    openCoreC := b.openCoreC, openWhnfC := b.openWhnfC, natVar := b.natVar } } }

/-- con-leche: ConLeche/Cached/LoopSpec.lean:512-516 litOpArity? — the number of arguments of an
operation the core computes on literals. -/
def litOpArity? (c : NIdx) : AM (Option Nat) := do
  match ← natBinOpOfName? c with
  | some _ => pure (some 2)
  | none => do
    let bg ← byteArrayGetAsNatName
    let bs ← byteArraySizeName
    if c == bg then pure (some 2) else if c == bs then pure (some 1) else pure none

/-- con-leche: ConLeche/Cached/LoopSpec.lean:518-525 isPendingLitOp — an operation the core computes on
literals that is not to be unfolded: an argument is a variable (`opn`) or missing, and can be a literal
later.  At the head of a body (`body`), which may be applied to further arguments, one at its number of
arguments is left alone too: only its instance is computed, or unfolded. -/
def isPendingLitOp (body opn : Bool) (c : NIdx) (nargs : Nat) : AM Bool := do
  match ← litOpArity? c with
  | some n => pure (opn || nargs < n || body && nargs == n)
  | none => pure false

/-! ## Markers -/

/-- con-leche: ConLeche/Cached/LoopSpec.lean:529-539 getMarkM — the number of the marker of the term
`body` with `k` parameters, made on first use. -/
def getMark (body : EIdx) (k : Nat) : AM Nat := do
  match ← markIxProbe (body, k) with
  | some i => pure i
  | none => do
    let out ← unspec body
    let nm ← internNNode .anonymous
    let us ← emptyLevels
    let i := (← get).caches.loops.specs.size
    specsPush { recN := nm, us, k, pre := #[], out, mI := 0, rP := 0, isK := false, rules := [],
                nP := 0, isNat := false, projs := [], root := i, mark := some body }
    markIxSet (body, k) i
    pure i

/-- con-leche: ConLeche/Cached/LoopSpec.lean:541-546 markM — **the marker of the term `e`**: a constant that
stands for `e`, with its loose bound variables as parameters, applied to these variables. -/
def markOf (e : EIdx) : AM EIdx := do
  let p ← abstractVars #[e]
  let i ← getMark (p.2.getD 0 e) p.1.length
  let f ← specConst i
  appVars f p.1

/-- con-leche: ConLeche/Cached/LoopSpec.lean:548-554 isDirect — a term that does not wait for its
evaluation: an application of a variable or of a specialised constant, or a chain of projections of one. -/
def isDirect : Nat → EIdx → AM Bool
  | 0, _ => fail (.internal "fuel exhausted: marks")
  | fuel + 1, e => do
    if e.tag == ETag.app then
      match ← viewApp e with
      | none => failDanglingE
      | some (f, _) => isDirect fuel f
    else if e.tag == ETag.proj then
      match ← viewProj e with
      | none => failDanglingE
      | some (_, _, b) => isDirect fuel b
    else pure (e.tag == ETag.bvar || e.tag == ETag.fvar)

/-- con-leche: ConLeche/Cached/LoopSpec.lean:556-564 keepsHead — is the constant a constructor or a type
former? -/
def isFormer (fe : IFEnv) (c : NIdx) : Bool :=
  match fe.find? c with
  | some (.ctorInfo _ _ _ _) => true
  | some (.indInfo _ _) => true
  | _ => false

/-- con-leche: ConLeche/Cached/LoopSpec.lean:556-564 keepsHead — an application that stays in a rule, with
its arguments marked: one that is direct, or whose head is a constructor or a type former, so that it is
its own weak head normal form. -/
def keepsHead (fe : IFEnv) (e : EIdx) : AM Bool := do
  let h ← getAppFn coreWalkFuel e
  if h.tag == ETag.const then
    match ← viewConstName h with
    | none => failDanglingE
    | some c => pure (isFormer fe c)
  else isDirect coreWalkFuel h

/-- con-leche: ConLeche/Cached/LoopSpec.lean:566-575 isCode — is `e` a λ-expression with something to
prepare under its λs?  Not where its body is a variable, a value or an application that stays in a rule
(`keepsHead`). -/
def isCode (fe : IFEnv) : Nat → EIdx → AM Bool
  | 0, _ => fail (.internal "fuel exhausted: marks")
  | fuel + 1, e => do
    if e.tag == ETag.lam then
      match ← viewBind e with
      | none => failDanglingE
      | some (_, b) => do
        if b.tag == ETag.lam then isCode fe fuel b
        else if b.tag == ETag.app || b.tag == ETag.proj then do
          let k ← keepsHead fe b
          pure (!k)
        else pure (b.tag == ETag.letE)
    else pure false

/-- con-leche: ConLeche/Cached/LoopSpec.lean:577-578 updApp — `e = f a` with `f` and `a` replaced. -/
def updApp (e f a f' a' : EIdx) : AM EIdx :=
  if f' == f && a' == a then pure e else internAppE f' a'

/-- con-leche: ConLeche/Cached/LoopSpec.lean:580-582 updProj — `e = b.j` with `b` replaced. -/
def updProj (e : EIdx) (sn : NIdx) (j : Nat) (b b' : EIdx) : AM EIdx :=
  if b' == b then pure e else internProjE sn j b'

mutual

/-- con-leche: ConLeche/Cached/LoopSpec.lean:595-609 markArgM — **an argument of a prepared rule, which is
not evaluated yet**: a marker for it (`markOf`), so that what is in it is prepared when, and if, it is
evaluated.  A term without variables of the rule stays, and so does what is a weak head normal form, with
the fields of a constructor application treated alike. -/
def markArg (fe : IFEnv) : Nat → EIdx → AM EIdx
  | 0, _ => fail (.internal "fuel exhausted: marks")
  | fuel + 1, e => do
    if ← isOpen e then
      if e.tag == ETag.lam then do
        if ← isCode fe coreWalkFuel e then markOf e else pure e
      else if e.tag == ETag.app then do
        match ← markCProbe e with
        | some r => pure r
        | none => do
          let r ← markArgApp fe fuel e
          markCSet e r
          pure r
      else if e.tag == ETag.proj then do
        match ← viewProj e with
        | none => failDanglingE
        | some (sn, j, b) => do
          if ← isDirect coreWalkFuel b then do
            let b' ← markArg fe fuel b
            updProj e sn j b b'
          else markOf e
      else if e.tag == ETag.letE then markOf e
      else pure e
    else pure e

/-- con-leche: ConLeche/Cached/LoopSpec.lean:595-609 markArgM — its clause for an application, past the
memo. -/
def markArgApp (fe : IFEnv) : Nat → EIdx → AM EIdx
  | 0, _ => fail (.internal "fuel exhausted: marks")
  | fuel + 1, e => do
    if ← keepsHead fe e then markArgs fe fuel e else markOf e

/-- con-leche: ConLeche/Cached/LoopSpec.lean:611-617 markArgsM — the spine `e` with its arguments marked. -/
def markArgs (fe : IFEnv) : Nat → EIdx → AM EIdx
  | 0, _ => fail (.internal "fuel exhausted: marks")
  | fuel + 1, e => do
    if e.tag == ETag.app then
      match ← viewApp e with
      | none => failDanglingE
      | some (f, a) => do
        let f' ← markArgs fe fuel f
        let a' ← markArg fe fuel a
        updApp e f a f' a'
    else if e.tag == ETag.proj then
      match ← viewProj e with
      | none => failDanglingE
      | some (sn, j, b) => do
        let b' ← markArg fe fuel b
        updProj e sn j b b'
    else pure e

end

/-- con-leche: ConLeche/Cached/LoopSpec.lean:623-641 markBodyM — the position from the end of the major
premise `p`, among `n` arguments. -/
def stuckArg (p n : Nat) : Option Nat := if p < n then some (n - 1 - p) else none

/-- con-leche: ConLeche/Cached/LoopSpec.lean:623-641 markBodyM — the position from the end of the argument
that the spine `e`, of the head `h`, is stuck on. -/
def stuckOn (fe : IFEnv) (h e : EIdx) : AM (Option Nat) := do
  if h.tag == ETag.const then
    match ← viewConstName h with
    | none => failDanglingE
    | some c =>
      match fe.find? c with
      | some (.recInfo _ mI _ _ _) => do
        let n ← numArgs coreWalkFuel e
        pure (stuckArg mI n)
      | _ => pure none
  else if h.tag == ETag.fvar then do
    match ← specHead e with
    | some (_, sr) => do
      let n ← numArgs coreWalkFuel e
      pure (stuckArg sr.majorPos n)
    | none => pure none
  else pure none

/-- con-leche: ConLeche/Cached/LoopSpec.lean:643-652 markForcedM — is the term with the head `h`, which a
head is stuck on, marked as an argument is?  Not where it is a head normal form. -/
def isForcedArg (fe : IFEnv) (h : EIdx) : AM Bool := do
  if h.tag == ETag.const then
    match ← viewConstName h with
    | none => failDanglingE
    | some c =>
      match fe.find? c with
      | some (.defnInfo _ _ _) => do
        let o ← litOpArity? c
        pure o.isNone
      | _ => pure false
  else pure (h.tag == ETag.lam || h.tag == ETag.letE)

/-- con-leche: ConLeche/Cached/LoopSpec.lean:654-663 markSpineM — the position from the end, one argument
further on. -/
def stuckPred : Option Nat → Option Nat
  | some (n + 1) => some n
  | _ => none

mutual

/-- con-leche: ConLeche/Cached/LoopSpec.lean:623-641 markBodyM — **mark what is not evaluated in a
head-normalised body**: the arguments, but not what the head is stuck on (`markForced`). -/
def markBody (fe : IFEnv) : Nat → EIdx → AM EIdx
  | 0, _ => fail (.internal "fuel exhausted: marks")
  | fuel + 1, e => do
    let h ← getAppFn coreWalkFuel e
    let n ← stuckOn fe h e
    markSpine fe fuel e n

/-- con-leche: ConLeche/Cached/LoopSpec.lean:643-652 markForcedM — what a head is stuck on: a head normal
form as a body, any other term as an argument. -/
def markForced (fe : IFEnv) : Nat → EIdx → AM EIdx
  | 0, _ => fail (.internal "fuel exhausted: marks")
  | fuel + 1, e => do
    let h ← getAppFn coreWalkFuel e
    if ← isForcedArg fe h then markArg fe coreWalkFuel e else markBody fe fuel e

/-- con-leche: ConLeche/Cached/LoopSpec.lean:654-663 markSpineM — the spine `e` with its arguments marked;
the one at position `n` from the end is what the head is stuck on. -/
def markSpine (fe : IFEnv) : Nat → EIdx → Option Nat → AM EIdx
  | 0, _, _ => fail (.internal "fuel exhausted: marks")
  | fuel + 1, e, n => do
    if e.tag == ETag.app then
      match ← viewApp e with
      | none => failDanglingE
      | some (f, a) => do
        let a' ← if n == some 0 then markForced fe fuel a else markArg fe coreWalkFuel a
        let f' ← markSpine fe fuel f (stuckPred n)
        updApp e f a f' a'
    else if e.tag == ETag.proj then
      match ← viewProj e with
      | none => failDanglingE
      | some (sn, j, b) => do
        let b' ← markForced fe fuel b
        updProj e sn j b b'
    else pure e

end

/-- con-leche: ConLeche/Cached/LoopSpec.lean:667-672 markStoredM — **mark what is not evaluated in a body
that is stored.**  The memo is for this walk only. -/
def markStored (fe : IFEnv) (e : EIdx) : AM EIdx := do
  let r ← markBody fe coreWalkFuel e
  markCClear
  pure r

/-- con-leche: ConLeche/Cached/LoopSpec.lean:674-679 markCodeM — a marker for a closed λ-expression that has
something to prepare; any other term as it is. -/
def markCodeOne (fe : IFEnv) (a : EIdx) : AM EIdx := do
  if ← isCode fe coreWalkFuel a then
    if ← isOpen a then pure a else markOf a
  else pure a

/-- con-leche: ConLeche/Cached/LoopSpec.lean:674-679 markCodeM — the terms `args[i:]`, after `out`. -/
def markCode (fe : IFEnv) (args : Array EIdx) (i : Nat) (out : Array EIdx) : AM (Array EIdx) := do
  if h : i < args.size then do
    let x ← markCodeOne fe args[i]
    markCode fe args (i + 1) (out.push x)
  else pure out
termination_by args.size - i

/-- con-leche: ConLeche/Cached/LoopSpec.lean:681-685 markEntryM — is one of `args[i:]` code? -/
def anyCode (fe : IFEnv) (args : Array EIdx) (i : Nat) : AM Bool := do
  if h : i < args.size then do
    if ← isCode fe coreWalkFuel args[i] then pure true else anyCode fe args (i + 1)
  else pure false
termination_by args.size - i

/-- con-leche: ConLeche/Cached/LoopSpec.lean:681-685 markEntryM — the arguments with which a loop is
entered: a closed λ-expression among them is code that the loop runs, and gets a marker. -/
def markEntry (fe : IFEnv) (args : Array EIdx) : AM (Array EIdx) := do
  if ← anyCode fe args 0 then markCode fe args 0 #[] else pure args

/-- con-leche: ConLeche/Cached/CoreC.lean:1489-1510 loopIotaI — the bound variables `ps`, after `out`. -/
def pushBVars : List Nat → Array EIdx → AM (Array EIdx)
  | [], out => pure out
  | j :: ps, out => do
    let b ← internBVarE j
    pushBVars ps (out.push b)

end ConRon.Arena
