/-
# `ConRon.Arena.LoopSpec` — partial evaluation of loops: the syntactic part

The twin of con-leche's `ConLeche/Cached/LoopSpec.lean`, whose module note says what the
partial evaluation of loops does and where: an ι step records the induction hypotheses of its
reduct, reducing one of them is the second round of a loop, and under `whnf` it fires through
the recursor specialised to its prefix, whose rules are normalised once.  The functions of the
knot (`loopIota`, `specRule`, `hotValue`) are in `Arena/Core.lean`.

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
* the names a term calls (`callees`) are a list with repetitions, and the closure of the hot
  definitions (`hotClosure`) works through one growing list, where con-leche folds hash sets into
  its worklist: the set is the same whatever the order (`Bridge/Core/LoopHot.lean`);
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

/-- con-leche: ConLeche/Cached/LoopSpec.lean:53-54 isOpen — `e` has a loose bound variable.  The
cached bound, recomputed where it is saturated (`bvarB`): under that many binders a closed term can
have a saturated one. -/
def isOpen (e : EIdx) : AM Bool := do
  let b ← bvarB coreWalkFuel e
  pure (b != 0)

/-- con-leche: ConLeche/Cached/LoopSpec.lean:53-54 isOpen — is one of `args[i:]` open? -/
def anyOpen (args : Array EIdx) (i : Nat) : AM Bool := do
  if h : i < args.size then do
    if ← isOpen args[i] then pure true else anyOpen args (i + 1)
  else pure false
termination_by args.size - i

/-- con-leche: ConLeche/Cached/LoopSpec.lean:57-60 instRevRangeAt — `instantiateRevRange` at values
that may be open (`opn`): the substitution then lifts them under binders. -/
def instRevRangeAt (opn : Bool) (t : EIdx) (args : Array EIdx) (s i : Nat) : AM EIdx :=
  if opn then instantiateLiftFast coreWalkFuel t (eidxCopyUpto args i s #[]) 0
  else instantiateRevRange coreWalkFuel t args s i 0

/-- con-leche: ConLeche/Cached/StateC.lean:440-444 mkAppRange — `f` applied to the arguments `args[i:j]`. -/
def mkAppRange (f : EIdx) (args : Array EIdx) (i j : Nat) : AM EIdx := do
  if h : i < j ∧ i < args.size then do
    let g ← internAppE f args[i]
    mkAppRange g args (i + 1) j
  else pure f
termination_by j - i

/-! ## The specialised recursors' constants -/

/-- con-leche: ConLeche/Cached/LoopSpec.lean:63-66 specBase — the number the specialised recursors
are counted from: past what the derived word's free-variable range can hold. -/
def specBase : Nat := 32768

/-- con-leche: ConLeche/Cached/LoopSpec.lean:68-72 specConst — **the constant of the specialised
recursor number `i`**: a free variable typed by a free variable of the same index. -/
def specConst (i : Nat) : AM EIdx := do
  let z ← zeroLevel
  let s ← internSortE z
  let n ← addWord specBase i
  let t ← internFVarE n s
  internFVarE n t

/-- con-leche: ConLeche/Cached/LoopSpec.lean:75-78 specNum? — the number of a specialised recursor's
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

/-- con-leche: ConLeche/Cached/LoopSpec.lean:79-81 mentionsSpec — can `e` mention a specialised
recursor? -/
def mentionsSpec (e : EIdx) : AM Bool := do
  let der ← derivedE e
  pure ((fvarOfData der).toNat == satRange)

/-- con-leche: ConLeche/Cached/LoopSpec.lean:91-93 hasSpecsM — the declaration has specialised a
recursor. -/
def hasSpecs : AM Bool := do
  pure ((← get).caches.loops.specs.size != 0)

/-- con-leche: ConLeche/Cached/LoopSpec.lean:95-99 specHeadM — the specialised recursor number `i`. -/
def specAt (i : Nat) : AM (Option ISpecRec) := do
  pure (← get).caches.loops.specs[i]?

/-- con-leche: ConLeche/Cached/LoopSpec.lean:95-99 specHeadM — the specialised recursor a spine is
headed by. -/
def specHead (e : EIdx) : AM (Option (Nat × ISpecRec)) := do
  let h ← getAppFn coreWalkFuel e
  match ← specNum? h with
  | none => pure none
  | some i =>
    match ← specAt i with
    | none => pure none
    | some sr => pure (some (i, sr))

/-! ## The tables, written -/

/-- con-leche: ConLeche/Cached/LoopSpec.lean:84-89 modifyLoops — a new specialised recursor under
the next number. -/
@[noinline] def specsPush (sr : ISpecRec) : AM Unit :=
  modify fun s => { s with caches := { s.caches with loops := { s.caches.loops with
    specs := s.caches.loops.specs.push sr } } }

/-- con-leche: ConLeche/Cached/LoopSpec.lean:84-89 modifyLoops -/
@[noinline] def specIxSet (k : EIdx × Nat) (i : Nat) : AM Unit :=
  modify fun s => { s with caches := { s.caches with loops := { s.caches.loops with
    specIx := s.caches.loops.specIx.insert k i } } }

/-- con-leche: ConLeche/Cached/StateC.lean:183-222 LoopState.specIx — the entry at a key. -/
-- con-leche: CHANGED since b5b03cb8 — re-port, re-test, re-prove LoopSpec.specIxProbe_bridge, then delete this line
def specIxProbe (k : EIdx × Nat) : AM (Option Nat) := do
  pure (← get).caches.loops.specIx[k]?

/-- con-leche: ConLeche/Cached/LoopSpec.lean:84-89 modifyLoops — an insert that keeps an entry that
is there. -/
def specIxSetIfNew (k : EIdx × Nat) (i : Nat) : AM Unit := do
  match ← specIxProbe k with
  | some _ => pure ()
  | none => specIxSet k i

/-- con-leche: ConLeche/Cached/LoopSpec.lean:84-89 modifyLoops -/
@[noinline] def projIxSet (k : Nat × NIdx × Nat) (i : Nat) : AM Unit :=
  modify fun s => { s with caches := { s.caches with loops := { s.caches.loops with
    projIx := s.caches.loops.projIx.insert k i } } }

/-- con-leche: ConLeche/Cached/StateC.lean:183-222 LoopState.projIx — the entry at a key. -/
-- con-leche: CHANGED since b5b03cb8 — re-port, re-test, re-prove LoopSpec.projIxProbe_bridge, then delete this line
def projIxProbe (k : Nat × NIdx × Nat) : AM (Option Nat) := do
  pure (← get).caches.loops.projIx[k]?

/-- con-leche: ConLeche/Cached/LoopSpec.lean:84-89 modifyLoops -/
@[noinline] def ruleCSet (k : Nat × NIdx × Nat) (b : EIdx) : AM Unit :=
  modify fun s => { s with caches := { s.caches with loops := { s.caches.loops with
    ruleC := s.caches.loops.ruleC.insert k b } } }

/-- con-leche: ConLeche/Cached/StateC.lean:183-222 LoopState.ruleC — the entry at a key. -/
-- con-leche: CHANGED since b5b03cb8 — re-port, re-test, re-prove LoopSpec.ruleCProbe_bridge, then delete this line
def ruleCProbe (k : Nat × NIdx × Nat) : AM (Option EIdx) := do
  pure (← get).caches.loops.ruleC[k]?

/-- con-leche: ConLeche/Cached/LoopSpec.lean:84-89 modifyLoops -/
@[noinline] def hotCSet (k : NIdx × LsIdx × Nat) (b : EIdx) : AM Unit :=
  modify fun s => { s with caches := { s.caches with loops := { s.caches.loops with
    hotC := s.caches.loops.hotC.insert k b } } }

/-- con-leche: ConLeche/Cached/StateC.lean:183-222 LoopState.hotC — the entry at a key. -/
-- con-leche: CHANGED since b5b03cb8 — re-port, re-test, re-prove LoopSpec.hotCProbe_bridge, then delete this line
def hotCProbe (k : NIdx × LsIdx × Nat) : AM (Option EIdx) := do
  pure (← get).caches.loops.hotC[k]?

/-- con-leche: ConLeche/Cached/LoopSpec.lean:84-89 modifyLoops -/
@[noinline] def hotSet (c : NIdx) : AM Unit :=
  modify fun s => { s with caches := { s.caches with loops := { s.caches.loops with
    hot := s.caches.loops.hot.insert c true } } }

/-- con-leche: ConLeche/Cached/StateC.lean:183-222 LoopState.hot — is the definition hot? -/
-- con-leche: CHANGED since b5b03cb8 — re-port, re-test, re-prove LoopSpec.isHotName_bridge, then delete this line
def isHotName (c : NIdx) : AM Bool := do
  pure (← get).caches.loops.hot[c]?.isSome

/-- con-leche: ConLeche/Cached/LoopSpec.lean:84-89 modifyLoops -/
@[noinline] def hypsSet (e : EIdx) : AM Unit :=
  modify fun s => { s with caches := { s.caches with loops := { s.caches.loops with
    hyps := s.caches.loops.hyps.insert e true, hasHyps := true } } }

/-- con-leche: ConLeche/Cached/StateC.lean:183-222 LoopState.hyps — has an ι step produced `e` as an
-- con-leche: CHANGED since b5b03cb8 — re-port, re-test, re-prove LoopSpec.isHyp_bridge, then delete this line
induction hypothesis? -/
def isHyp (e : EIdx) : AM Bool := do
  pure (← get).caches.loops.hyps[e]?.isSome

/-- con-leche: ConLeche/Cached/LoopSpec.lean:486-489 ifHypsM — has an ι step produced an induction
hypothesis at all?  The test alone; the branch is the caller's. -/
def hasHyps : AM Bool := do
  pure (← get).caches.loops.hasHyps

/-- con-leche: ConLeche/Cached/LoopSpec.lean:113-118 recordOut — `e` unfolds to something else. -/
@[noinline] def outCSet (e : EIdx) (r : Option EIdx) : AM Unit :=
  modify fun s => { s with caches := { s.caches with loops := { s.caches.loops with
    outC := s.caches.loops.outC.insert e r } } }

/-- con-leche: ConLeche/Cached/LoopSpec.lean:113-118 recordOut — the way back. -/
@[noinline] def inCSet (r e : EIdx) : AM Unit :=
  modify fun s => { s with caches := { s.caches with loops := { s.caches.loops with
    inC := s.caches.loops.inC.insert r e } } }

/-- con-leche: ConLeche/Cached/StateC.lean:183-222 LoopState.outC — the entry at a key. -/
-- con-leche: CHANGED since b5b03cb8 — re-port, re-test, re-prove LoopSpec.outCProbe_bridge, then delete this line
def outCProbe (e : EIdx) : AM (Option (Option EIdx)) := do
  pure (← get).caches.loops.outC[e]?

/-- con-leche: ConLeche/Cached/StateC.lean:183-222 LoopState.inC — the entry at a key. -/
-- con-leche: CHANGED since b5b03cb8 — re-port, re-test, re-prove LoopSpec.inCProbe_bridge, then delete this line
def inCProbe (e : EIdx) : AM (Option EIdx) := do
  pure (← get).caches.loops.inC[e]?

/-- con-leche: ConLeche/Cached/LoopSpec.lean:113-118 recordOut — record that `e` unfolds to `r`, in
both directions. -/
def recordOut (e : EIdx) (r : Option EIdx) : AM Unit := do
  outCSet e r
  match r with
  | none => pure ()
  | some x => inCSet x e

/-! ## Unfolding one -/

/-- con-leche: ConLeche/Cached/StateC.lean:158-159 SpecRec.majorPos — the position of the major premise
among a specialised recursor's arguments. -/
@[inline] def ISpecRec.majorPos (sr : ISpecRec) : Nat := sr.k + (sr.mI - sr.rP)

/-- con-leche: ConLeche/Cached/LoopSpec.lean:107-113 SpecRec.unfold — the projections `ps`, innermost
first, around `e`. -/
def mkProjs (e : EIdx) : List (NIdx × Nat) → AM EIdx
  | [] => pure e
  | (sn, j) :: ps => do
    let x ← internProjE sn j e
    mkProjs x ps

/-- con-leche: ConLeche/Cached/LoopSpec.lean:107-113 SpecRec.unfold — the recursor at its prefix. -/
def specUnfoldHead (sr : ISpecRec) (args : Array EIdx) : AM EIdx := do
  if sr.k = 0 then pure sr.out
  else do
    let o ← anyOpen args 0
    instRevRangeAt o sr.out args 0 (clampTo sr.k args.size)

/-- con-leche: ConLeche/Cached/LoopSpec.lean:107-113 SpecRec.unfold — `R args`, for `R` the constant
of `sr`, as the recursor's application. -/
def specUnfold (sr : ISpecRec) (args : Array EIdx) : AM EIdx := do
  let f ← specUnfoldHead sr args
  let m := clampTo (sr.majorPos + 1) args.size
  let f1 ← mkAppRange f args (clampTo sr.k args.size) m
  let f2 ← mkProjs f1 sr.projs
  mkAppNFrom f2 args m

/-- con-leche: ConLeche/Cached/LoopSpec.lean:135-175 unspecGo — `f` applied to `args[:n]`, the last
one first: a spine's arguments as the walk has pushed them. -/
def mkAppRev (f : EIdx) (args : Array EIdx) : Nat → AM EIdx
  | 0 => pure f
  | n + 1 =>
    if h : n < args.size then do
      let g ← internAppE f args[n]
      mkAppRev g args n
    else fail (.internal "mkAppRev: past the end")

/-- con-leche: ConLeche/Cached/LoopSpec.lean:135-175 unspecGo — its local `spine`: the head's answer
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

/-- con-leche: ConLeche/Cached/LoopSpec.lean:135-175 unspecGo — the answer, or the term itself. -/
@[inline] def orSelf (r : Option EIdx) (e : EIdx) : EIdx :=
  match r with
  | none => e
  | some x => x

/-- con-leche: ConLeche/Cached/LoopSpec.lean:135-175 unspecGo — the entries of `args[:n]`, the last
one first, after `out`. -/
def eidxRevUpto (args : Array EIdx) : Nat → Array EIdx → Array EIdx
  | 0, out => out
  | n + 1, out => if h : n < args.size then eidxRevUpto args n (out.push args[n]) else out

/-- con-leche: ConLeche/Cached/LoopSpec.lean:135-175 unspecGo — its `fvar` clause: a specialised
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

/-- con-leche: ConLeche/Cached/LoopSpec.lean:135-175 unspecGo — **unfold every specialised recursor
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

/-- con-leche: ConLeche/Cached/LoopSpec.lean:135-175 unspecGo — its `app` clause: the argument, then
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

/-- con-leche: ConLeche/Cached/LoopSpec.lean:135-175 unspecGo — its clauses for a binder, a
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

/-- con-leche: ConLeche/Cached/LoopSpec.lean:182-191 unspecM — **a term that leaves `whnf`'s loop**
mentions no specialised recursor: each one unfolded. -/
def unspec (e : EIdx) : AM EIdx := do
  if ← hasSpecs then do
    let r ← unspecGo coreWalkFuel e #[] false
    pure (orSelf r e)
  else pure e

/-- con-leche: ConLeche/Cached/LoopSpec.lean:193-198 enterLoopM — a term that enters `whnf`'s loop,
as the loop knows it if it came from there. -/
def enterLoop (e : EIdx) : AM EIdx := do
  match ← inCProbe e with
  | none => pure e
  | some x => pure x

/-! ## Making one -/

/-- con-leche: ConLeche/Cached/LoopSpec.lean:226-232 ctorParams — the number of parameters of the
constructor of the first rule. -/
def ctorParams (fe : IFEnv) : List IRecRule → Nat
  | rl :: _ =>
    match fe.find? rl.ctor with
    | some (.ctorInfo _ nP _ _) => nP
    | _ => 0
  | [] => 0

/-- con-leche: ConLeche/Cached/LoopSpec.lean:234-240 isNatRules — are the rules those for `Nat.zero`
and `Nat.succ`, in this order? -/
def isNatRules (nP : Nat) (rules : List IRecRule) : AM Bool := do
  match rules with
  | rz :: rs :: _ => do
    let nz ← pinNatZero
    let ns ← pinNatSucc
    pure (rz.ctor == nz && rs.ctor == ns && nP == 0 && rz.nfields == 0 && rs.nfields == 1)
  | _ => pure false

/-- con-leche: ConLeche/Cached/LoopSpec.lean:242-252 specialisable — its test of the rules. -/
def specialisableRules (fe : IFEnv) (isK : Bool) (nP : Nat) : List IRecRule → Bool
  | [] => true
  | rl :: rs =>
    match fe.find? rl.ctor with
    | some (.ctorInfo cvj nP' _ induct) =>
      if nP' == nP && iotaNoCert fe isK induct (recFireLevelCount rl cvj.levelParams) then
        specialisableRules fe isK nP rs
      else false
    | _ => false

/-- con-leche: ConLeche/Cached/LoopSpec.lean:242-252 specialisable — a recursor whose every rule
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

/-- con-leche: ConLeche/Cached/LoopSpec.lean:254-274 litOpsOk — the operations computed on
literals. -/
def litOpNames : AM (List NIdx) := do
  let ad ← natAddName; let su ← natSubName; let mu ← natMulName
  let po ← natPowName; let be ← natBeqName; let bl ← natBleName
  let di ← natDivName; let mo ← natModName; let gc ← natGcdName
  let la ← natLandName; let lo ← natLorName; let xo ← natXorName
  let sl ← natShiftLeftName; let sr ← natShiftRightName
  let bs ← byteArraySizeName; let bg ← byteArrayGetAsNatName
  pure [ad, su, mu, po, be, bl, di, mo, gc, la, lo, xo, sl, sr, bs, bg]

/-- con-leche: ConLeche/Cached/LoopSpec.lean:254-274 litOpsOk — each name is a definition where it is
stored. -/
def allDefnOrAbsent (fe : IFEnv) : List NIdx → Bool
  | [] => true
  | n :: ns =>
    match fe.find? n with
    | none => allDefnOrAbsent fe ns
    | some (.defnInfo _ _ _) => allDefnOrAbsent fe ns
    | some _ => false

/-- con-leche: ConLeche/Cached/LoopSpec.lean:254-274 litOpsOk — a truth value is a constructor
without fields where it is stored. -/
def plainCtorOrAbsent (fe : IFEnv) (n : NIdx) : Bool :=
  match fe.find? n with
  | none => true
  | some (.ctorInfo cv _ _ _) => !(cv.type.tag == ETag.forallE)
  | some _ => false

/-- con-leche: ConLeche/Cached/LoopSpec.lean:254-274 litOpsOk — a constructor, or not stored. -/
def ctorOrAbsent (fe : IFEnv) (n : NIdx) : Bool :=
  match fe.find? n with
  | none => true
  | some (.ctorInfo _ _ _ _) => true
  | some _ => false

/-- con-leche: ConLeche/Cached/LoopSpec.lean:254-274 litOpsOk — stored as a constructor. -/
def isStoredCtor (fe : IFEnv) (n : NIdx) : Bool :=
  match fe.find? n with
  | some (.ctorInfo _ _ _ _) => true
  | _ => false

/-- con-leche: ConLeche/Cached/LoopSpec.lean:254-274 litOpsOk — the constants the core computes with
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

/-- con-leche: ConLeche/Cached/LoopSpec.lean:297-302 prefixBVars — the largest loose bound of
`pre[i:]` and `n`. -/
def maxBVar (pre : Array EIdx) (i n : Nat) : AM Nat := do
  if h : i < pre.size then do
    let b ← bvarB coreWalkFuel pre[i]
    maxBVar pre (i + 1) (if n < b then b else n)
  else pure n
termination_by pre.size - i

/-- con-leche: ConLeche/Cached/LoopSpec.lean:278-299 looseBVarsGo — does one of `pre[i:]` mention
the loose variable `j`? -/
def anyLoose (j : Nat) (pre : Array EIdx) (i : Nat) : AM Bool := do
  if h : i < pre.size then do
    if ← hasLooseBVarBFast j pre[i] then pure true else anyLoose j pre (i + 1)
  else pure false
termination_by pre.size - i

/-- con-leche: ConLeche/Cached/LoopSpec.lean:297-302 prefixBVars — the loose variables below `n` of
a prefix, after those in `out`, largest first. -/
def prefixBVars (pre : Array EIdx) : Nat → List Nat → AM (List Nat)
  | 0, out => pure out
  | n + 1, out => do
    if ← anyLoose n pre 0 then prefixBVars pre n (out ++ [n])
    else prefixBVars pre n out

/-- con-leche: ConLeche/Cached/LoopSpec.lean:304-309 renumber — the values, in push order (the one for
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

/-- con-leche: ConLeche/Cached/LoopSpec.lean:317-334 getSpecM — `pre[i:]` over the renumbered
variables `vs`, after `out`. -/
def instLiftAll (vs pre : Array EIdx) (i : Nat) (out : Array EIdx) : AM (Array EIdx) := do
  if h : i < pre.size then do
    let x ← instantiateLiftFast coreWalkFuel pre[i] vs 0
    instLiftAll vs pre (i + 1) (out.push x)
  else pure out
termination_by pre.size - i

/-- con-leche: ConLeche/Cached/LoopSpec.lean:317-334 getSpecM — the prefix over its parameters
`ps`. -/
def overParams (ps : List Nat) (pre : Array EIdx) : AM (Array EIdx) := do
  match ps with
  | [] => pure pre
  | p :: _ => do
    let vs ← renumber (p + 1) ps #[]
    instLiftAll vs pre 0 #[]

/-- con-leche: ConLeche/Cached/LoopSpec.lean:311-315 newSpecM
con-leche: ConLeche/Cached/LoopSpec.lean:317-334 getSpecM — its making: the next number for the
recursor at the prefix `pre`, which is the term `key`. -/
def newSpec (c : NIdx) (us : LsIdx) (mI rP : Nat) (isK : Bool) (rules : List IRecRule) (nP k : Nat)
    (pre : Array EIdx) (key : EIdx) : AM Nat := do
  let out ← unspec key
  let nat ← isNatRules nP rules
  let i := (← get).caches.loops.specs.size
  specsPush { recN := c, us, k, pre, out, mI, rP, isK, rules, nP, isNat := nat, projs := [],
              root := i }
  specIxSet (key, k) i
  specIxSetIfNew (out, k) i
  pure i

/-- con-leche: ConLeche/Cached/LoopSpec.lean:317-334 getSpecM — **the specialised recursor of
`c.{us} pre`**, made on first use: its number, and the bound variables that are its parameters'
values here. -/
def getSpec (c : NIdx) (us : LsIdx) (mI rP : Nat) (isK : Bool) (rules : List IRecRule) (nP : Nat)
    (pre : Array EIdx) : AM (Nat × List Nat) := do
  let n ← maxBVar pre 0 0
  let ps ← prefixBVars pre n []
  let k := ps.length
  let pre1 ← overParams ps pre
  let hd ← internConstE c us
  let key ← mkAppNFrom hd pre1 0
  match ← specIxProbe (key, k) with
  | some i => pure (i, ps)
  | none => do
    let i ← newSpec c us mI rP isK rules nP k pre1 key
    pure (i, ps)

/-- con-leche: ConLeche/Cached/LoopSpec.lean:336-342 getProjSpecM — the projection `(sn, j)` of the
specialised recursor number `i`, made on first use. -/
def getProjSpec (i : Nat) (sr : ISpecRec) (sn : NIdx) (j : Nat) : AM Nat := do
  match ← projIxProbe (i, sn, j) with
  | some i' => pure i'
  | none => do
    let i' := (← get).caches.loops.specs.size
    specsPush { sr with projs := sr.projs ++ [(sn, j)] }
    projIxSet (i, sn, j) i'
    pure i'

/-- con-leche: ConLeche/Cached/LoopSpec.lean:344-355 foldProjM — **a projection folded into the
loop**: `(R p⃗ i⃗ x).j` is the projected recursor's application. -/
def foldProj (sn : NIdx) (j : Nat) (b : EIdx) : AM (Option EIdx) := do
  match ← specHead b with
  | none => pure none
  | some (i, sr) => do
    let args := (← getAppArgs coreWalkFuel b).toArray
    if args.size = sr.majorPos + 1 then do
      let i' ← getProjSpec i sr sn j
      let c ← specConst i'
      let x ← mkAppNFrom c args 0
      pure (some x)
    else pure none

/-- con-leche: ConLeche/Cached/LoopSpec.lean:357-361 foldHeadM — `foldProj` at a spine's head. -/
def foldHead (h : EIdx) : AM (Option EIdx) := do
  if h.tag == ETag.proj then
    match ← viewProj h with
    | none => failDanglingE
    | some (sn, j, b) => foldProj sn j b
  else pure none

/-! ## Specialising a normalised body -/

/-- con-leche: ConLeche/Cached/LoopSpec.lean:365-369 closeLams — `n` λs of domain `z` around `b`. -/
def closeLamsNAt (z : EIdx) : Nat → EIdx → AM EIdx
  | 0, b => pure b
  | n + 1, b => do
    let x ← internLamE z b
    closeLamsNAt z n x

/-- con-leche: ConLeche/Cached/LoopSpec.lean:365-369 closeLams — `n` λs around `b`. -/
def closeLamsN (n : Nat) (b : EIdx) : AM EIdx := do
  let u ← zeroLevel
  let z ← internSortE u
  closeLamsNAt z n b

/-- con-leche: ConLeche/Cached/LoopSpec.lean:371-374 lamCount — `n` and the number of leading λs. -/
def lamCountFrom : Nat → EIdx → Nat → AM Nat
  | 0, _, _ => fail (.internal "fuel exhausted: lamCount")
  | fuel + 1, e, n => do
    if e.tag == ETag.lam then
      match ← viewBind e with
      | none => failDanglingE
      | some (_, b) => lamCountFrom fuel b (n + 1)
    else pure n

/-- con-leche: ConLeche/Cached/LoopSpec.lean:371-374 lamCount — the number of leading λs. -/
def lamCount (e : EIdx) : AM Nat := lamCountFrom coreWalkFuel e 0

/-- con-leche: ConLeche/Cached/LoopSpec.lean:376-379 withLamBody — `v` with the body under its `k`
leading λs replaced by `w`. -/
def withLamBody : Nat → EIdx → EIdx → AM EIdx
  | 0, _, w => pure w
  | k + 1, v, w => do
    if v.tag == ETag.lam then
      match ← viewBind v with
      | none => failDanglingE
      | some (ty, b) => do
        let x ← withLamBody k b w
        internLamE ty x
    else pure w

/-- con-leche: ConLeche/Cached/LoopSpec.lean:381-389 specRuleBodyM — `f` applied to the bound
variables `#(k - 1) … #0`. -/
def appBVars (f : EIdx) : Nat → AM EIdx
  | 0 => pure f
  | k + 1 => do
    let b ← internBVarE k
    let g ← internAppE f b
    appBVars g k

/-- con-leche: ConLeche/Cached/LoopSpec.lean:381-389 specRuleBodyM — the stored rule's body `body` at
the prefix, with the specialised recursor at its parameters for the induction hypotheses' prefix. -/
def specRuleBodyAt (i : Nat) (sr : ISpecRec) (nfields : Nat) (body : EIdx) : AM EIdx := do
  let c ← specConst i
  let R ← appBVars c sr.k
  instantiateLiftFast coreWalkFuel body (eidxCopyUpto sr.pre sr.pre.size 0 #[R]) nfields

/-- con-leche: ConLeche/Cached/LoopSpec.lean:381-389 specRuleBodyM — **the rule of the specialised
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

/-- con-leche: ConLeche/Cached/LoopSpec.lean:391-397 getProjSpecsM — the specialised recursor number
`i`, projected by `projs`. -/
def getProjSpecs (i : Nat) : List (NIdx × Nat) → AM Nat
  | [] => pure i
  | (sn, j) :: projs => do
    match ← specAt i with
    | some sr => do
      let i' ← getProjSpec i sr sn j
      getProjSpecs i' projs
    | none => fail (.internal "getProjSpecs: no such specialised recursor")

/-- con-leche: ConLeche/Cached/LoopSpec.lean:403-411 specAppM — `f` applied to the bound variables
`ps`. -/
def appVars (f : EIdx) : List Nat → AM EIdx
  | [] => pure f
  | j :: ps => do
    let b ← internBVarE j
    let g ← internAppE f b
    appVars g ps

/-- con-leche: ConLeche/Cached/LoopSpec.lean:403-411 specAppM — the recursor `c.{us}` at the prefix
`pre`, projected (`projs`) and applied to `args[s:]`, as its specialised recursor's application. -/
def specApp (c : NIdx) (us : LsIdx) (mI rP : Nat) (isK : Bool) (rules : List IRecRule) (nP : Nat)
    (pre : Array EIdx) (projs : List (NIdx × Nat)) (args : Array EIdx) (s : Nat) : AM EIdx := do
  let p ← getSpec c us mI rP isK rules nP pre
  let i ← getProjSpecs p.1 projs
  let h ← specConst i
  let f ← appVars h p.2
  mkAppNFrom f args s

/-- con-leche: ConLeche/Cached/LoopSpec.lean:415-443 specialiseM — `args` with `x` at position `i`. -/
def setEidx (args : Array EIdx) (i : Nat) (x : EIdx) : Array EIdx :=
  eidxCopyUpto args args.size (i + 1) ((eidxCopyUpto args i 0 #[]).push x)

/-- con-leche: ConLeche/Cached/LoopSpec.lean:415-443 specialiseM — is one of `args[i:k]` no
variable? -/
def anyNonBVar (args : Array EIdx) (i k : Nat) : Bool :=
  if h : i < k ∧ i < args.size then
    if args[i].tag == ETag.bvar then anyNonBVar args (i + 1) k else true
  else false
termination_by k - i

/-- con-leche: ConLeche/Cached/LoopSpec.lean:415-443 specialiseM — `pre[i:]` at the parameters
`args[:k]`, after `out`. -/
def instPre (opn : Bool) (pre args : Array EIdx) (k i : Nat) (out : Array EIdx) :
    AM (Array EIdx) := do
  if h : i < pre.size then do
    let x ← instRevRangeAt opn pre[i] args 0 k
    instPre opn pre args k (i + 1) (out.push x)
  else pure out
termination_by pre.size - i

mutual

/-- con-leche: ConLeche/Cached/LoopSpec.lean:415-443 specialiseM — **specialise what a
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

/-- con-leche: ConLeche/Cached/LoopSpec.lean:415-443 specialiseM — at a constant: a stored recursor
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

/-- con-leche: ConLeche/Cached/LoopSpec.lean:415-443 specialiseM — at a specialised recursor: one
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

/-- con-leche: ConLeche/Cached/LoopSpec.lean:453-461 specialiseHeadM — the spine `e` with the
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
        match ← foldProj sn j b' with
        | some x => pure x
        | none => internProjE sn j b'
    else pure e

end

/-! ## The hypotheses and the hot definitions -/

/-- con-leche: ConLeche/Cached/LoopSpec.lean:467-474 markHypM — record `a` where it is an induction
-- con-leche: CHANGED since b5b03cb8 — re-port, re-test, re-prove LoopSpec.markHyp_bridge, then delete this line
hypothesis: closed, and headed by the recursor `c`. -/
def markHyp (c : NIdx) (a : EIdx) : AM Unit := do
  let h ← getAppFn coreWalkFuel a
  if h.tag == ETag.const then
    match ← viewConstName h with
    | none => failDanglingE
    | some c' =>
      if c' == c then do
        if ← isOpen a then pure () else hypsSet a
      else pure ()
  else pure ()

/-- con-leche: ConLeche/Cached/LoopSpec.lean:476-479 markHypsGo — along the spine. -/
-- con-leche: CHANGED since b5b03cb8 — re-port, re-test, re-prove LoopSpec.markHypsGo_bridge, then delete this line
def markHypsGo (c : NIdx) : Nat → EIdx → AM Unit
  | 0, _ => fail (.internal "fuel exhausted: markHyps")
  | fuel + 1, e => do
    if e.tag == ETag.app then
      match ← viewApp e with
      | none => failDanglingE
      | some (f, a) => do
        markHyp c a
        markHypsGo c fuel f
    else pure ()

/-- con-leche: ConLeche/Cached/LoopSpec.lean:481-484 markHypsM — record the induction hypotheses among
-- con-leche: CHANGED since b5b03cb8 — re-port, re-test, re-prove LoopSpec.markHyps_bridge, then delete this line
the arguments of an ι step's reduct.  The flag is the run's (`Pins.loopPartialEval`, con-leche's
`LoopState.enabled`). -/
def markHyps (c : NIdx) (e : EIdx) : AM Unit := do
  if (← get).pins.loopPartialEval then markHypsGo c coreWalkFuel e else pure ()

/-- con-leche: ConLeche/Cached/LoopSpec.lean:491-494 ruleNatVar — the variable that is the field, in a
rule for `Nat.succ`. -/
def ruleNatVar (first : Bool) (ctor : NIdx) : AM (Option Nat) := do
  let ns ← pinNatSucc
  pure (if first && ctor == ns then some 0 else none)

/-- con-leche: ConLeche/Cached/LoopSpec.lean:200-211 inBodyM — the memos for open terms and the
variable, set aside for the normalisation of one body, or for a call of the core outside of the loop. -/
structure IBodySave where
  openCoreC : Std.HashMap EIdx EIdx
  openWhnfC : Std.HashMap EIdx EIdx
  natVar : Option Nat

/-- con-leche: ConLeche/Cached/LoopSpec.lean:200-211 inBodyM — into a body in which `v` is the field
of the rule for `Nat.succ`; the loops' other tables stay, and grow.

con-leche: ConLeche/Cached/LoopSpec.lean:213-217 outsideM — with `none`, out of the loop: into no body,
for a call of the plain core. -/
@[noinline] def enterBody (v : Option Nat) : AM IBodySave := do
  let s ← get
  let l := s.caches.loops
  set { s with caches := { s.caches with loops :=
    { l with openCoreC := ∅, openWhnfC := ∅, natVar := v } } }
  pure ⟨l.openCoreC, l.openWhnfC, l.natVar⟩

/-- con-leche: ConLeche/Cached/LoopSpec.lean:200-211 inBodyM — and back. -/
@[noinline] def leaveBody (b : IBodySave) : AM Unit :=
  modify fun s => { s with caches := { s.caches with loops := { s.caches.loops with
    openCoreC := b.openCoreC, openWhnfC := b.openWhnfC, natVar := b.natVar } } }

/-- con-leche: ConLeche/Cached/LoopSpec.lean:496-500 litOpArity? — the number of arguments of an
operation the core computes on literals. -/
def litOpArity? (c : NIdx) : AM (Option Nat) := do
  match ← natBinOpOfName? c with
  | some _ => pure (some 2)
  | none => do
    let bg ← byteArrayGetAsNatName
    let bs ← byteArraySizeName
    if c == bg then pure (some 2) else if c == bs then pure (some 1) else pure none

/-- con-leche: ConLeche/Cached/LoopSpec.lean:502-509 isPendingLitOp — an operation the core computes on
literals that is not to be unfolded: an argument is a variable (`opn`) or missing, and can be a literal
later.  At the head of a body (`body`), which may be applied to further arguments, one at its number of
arguments is left alone too: only its instance is computed, or unfolded. -/
def isPendingLitOp (body opn : Bool) (c : NIdx) (nargs : Nat) : AM Bool := do
  match ← litOpArity? c with
  | some n => pure (opn || nargs < n || body && nargs == n)
  | none => pure false

mutual

/-- con-leche: ConLeche/Cached/LoopSpec.lean:511-535 calleesGo — add the definitions `e` mentions to
`acc.2` (a memoised walk, `acc.1` the nodes seen). -/
def calleesGo (fe : IFEnv) : Nat → EIdx → Std.HashMap EIdx Bool × Array NIdx →
    AM (Std.HashMap EIdx Bool × Array NIdx)
  | 0, _, _ => fail (.internal "fuel exhausted: callees")
  | fuel + 1, e, acc => do
    if e.tag == ETag.const then
      match ← viewConstName e with
      | none => failDanglingE
      | some c =>
        match fe.find? c with
        | some (.defnInfo _ _ _) => pure (acc.1, acc.2.push c)
        | _ => pure acc
    else
    match acc.1[e]? with
    | some _ => pure acc
    | none => calleesNode fe fuel e acc

/-- con-leche: ConLeche/Cached/LoopSpec.lean:511-535 calleesGo — its clauses, past the memo. -/
def calleesNode (fe : IFEnv) : Nat → EIdx → Std.HashMap EIdx Bool × Array NIdx →
    AM (Std.HashMap EIdx Bool × Array NIdx)
  | 0, _, _ => fail (.internal "fuel exhausted: callees")
  | fuel + 1, e, acc => do
    match ← view e with
    | .app f a => do
      let acc1 ← calleesGo fe fuel f (acc.1.insert e true, acc.2)
      calleesGo fe fuel a acc1
    | .lam t b => do
      let acc1 ← calleesGo fe fuel t (acc.1.insert e true, acc.2)
      calleesGo fe fuel b acc1
    | .forallE t b => do
      let acc1 ← calleesGo fe fuel t (acc.1.insert e true, acc.2)
      calleesGo fe fuel b acc1
    | .letE t v b => do
      let acc1 ← calleesGo fe fuel t (acc.1.insert e true, acc.2)
      let acc2 ← calleesGo fe fuel v acc1
      calleesGo fe fuel b acc2
    | .proj _ _ b => calleesGo fe fuel b (acc.1.insert e true, acc.2)
    | _ => pure acc

end

/-- con-leche: ConLeche/Cached/LoopSpec.lean:511-535 calleesGo — the definitions `e` mentions, after
`out`. -/
def callees (fe : IFEnv) (e : EIdx) (out : Array NIdx) : AM (Array NIdx) := do
  let r ← calleesGo fe coreWalkFuel e (∅, out)
  pure r.2

/-- con-leche: ConLeche/Cached/LoopSpec.lean:541-560 hotClosure — the names `work[i:]` become hot, and
with a definition without λs the definitions in its value, transitively: `work` grows. -/
def hotClosure (fe : IFEnv) : Nat → Array NIdx → Nat → AM Unit
  | 0, _, _ => fail (.internal "fuel exhausted: hotClosure")
  | fuel + 1, work, i => do
    if h : i < work.size then do
      let c := work[i]
      if ← isHotName c then hotClosure fe fuel work (i + 1)
      else do
        hotSet c
        match fe.find? c with
        | some (.defnInfo _ v _) => do
          if v.tag == ETag.lam then hotClosure fe fuel work (i + 1)
          else do
            let work1 ← callees fe v work
            hotClosure fe fuel work1 (i + 1)
        | _ => hotClosure fe fuel work (i + 1)
    else pure ()

/-- con-leche: ConLeche/Cached/LoopSpec.lean:556-560 markHotM — the definitions a normalised body
mentions are hot. -/
def markHot (fe : IFEnv) (e : EIdx) : AM Unit := do
  let work ← callees fe e #[]
  hotClosure fe coreWalkFuel work 0

end ConRon.Arena
