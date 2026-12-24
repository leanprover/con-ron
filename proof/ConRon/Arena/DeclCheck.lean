/-
# `ConRon.Arena.DeclCheck` — the declaration-level checks, over handles

The twin of `ConLeche/Kernel/DeclCheck.lean` and of the declaration-level
halves of `ConLeche/Kernel/Checker.lean`, `StdAxioms.lean` and
`TrustAxioms.lean`.

## One twin per PAIR

con-leche carries each of these functions twice — once reading the linear
environment (`Checker.lean`, `StdAxioms.lean`, `TrustAxioms.lean`) and once
the index (`DeclCheck.lean`'s `…F` mirrors, which is what both binaries run).
The arena has ONE environment type, the index (`Arena/Core.lean`'s deviation
1), so each pair collapses into one twin carrying a `con-leche:` line per
collapsed declaration, and the twin keeps the UNSUFFIXED name — as
`Arena/Core.lean`'s thirteen collapsed pairs do.

## No closures

* `divModCertStmts`' eleven local lambdas (`ble2`, `eqB`, `eqN`, `op2`, …) are
  named `def`s here, as `Arena/Core.lean`'s `natOpEquations` does with its
  three.  DESIGN §3.4 forbids a function value in code Aeneas must translate,
  and over handles each of them has to intern anyway.
* `divModCertsGuard`'s `(… .zip …).all (fun p => …)` is an explicit
  two-list recursion.
-/
module

public import ConRon.Arena.Basis
public import ConRon.Arena.NatOpPinSet
public import ConRon.Arena.TrustAxioms
public import ConRon.Arena.StdAxioms

@[expose] public section

namespace ConRon.Arena

open ConLeche

/-! ## The standard axioms' environment shape -/

/-- con-leche: ConLeche/Kernel/StdAxioms.lean:162-208 stdAxiomOk
con-leche: ConLeche/Kernel/DeclCheck.lean:146-176 stdAxiomOkF
con-leche: ConLeche/Kernel/TrustAxioms.lean:166-176 ofReduceAxOk
con-leche: ConLeche/Kernel/Checker.lean:314-327 divModEnvGuard
The `(fe.find? eqName).isSome` the three guards share: the environment holds
`Eq` only ever as a copy of its pin (at the stream's level-parameter names), so
presence is the whole test. -/
def eqStored (fe : IFEnv) : AM Bool := do
  pure (fe.find? (← pinEq)).isSome

/-- con-leche: ConLeche/Kernel/StdAxioms.lean:162-208 stdAxiomOk
con-leche: ConLeche/Kernel/DeclCheck.lean:146-176 stdAxiomOkF
Is this checked axiom one of the two recognized standard axioms, over
standardly-shaped stored `Iff` / `Nonempty` families (and the pinned `Eq`
basis)?  All three of each family's constants are pinned (the check must
REALIZE the axiom).  The comparands are con-leche's pins `iffA` … `choiceA`,
compared by plain equality (`matchesPin`, con-leche's task #342). -/
def stdAxiomOk (fe : IFEnv) (cv : IConstantVal) : AM Bool := do
  let pn ← propextName
  if cv.name == pn then do
    if !(← eqStored fe) then pure false else do
      match fe.find? (← iffName) with
      | some (.indInfo cvI _) => do
        if !(← cvI.matchesPin (← iffA).toConstantVal) then pure false else do
          match fe.find? (← iffIntroName) with
          | some (.ctorInfo cvIi 2 2 _) => do
            if !(← cvIi.matchesPin (← iffIntroA).toConstantVal) then pure false
            else do
              match fe.find? (← iffRecName) with
              | some (.recInfo cvIr 4 4 _ _) => do
                if !(← cvIr.matchesPin (← iffRecA).toConstantVal) then pure false
                else cv.matchesPin (← propextA)
              | _ => pure false
          | _ => pure false
      | _ => pure false
  else do
    -- the `Classical.choice` name is read only past the `propext` test, as the
    -- port's `std_axiom_ok` does (task #97-T2-LOCKSTEP lane Checker DeclCheck
    -- slice 2: the twin read both names first; a pin read can fail)
    let cn ← choiceName
    if cv.name == cn then do
      match fe.find? (← nonemptyName) with
      | some (.indInfo cvN _) => do
        if !(← cvN.matchesPin (← nonemptyA).toConstantVal) then pure false else do
          match fe.find? (← nonemptyIntroName) with
          | some (.ctorInfo cvNi 1 1 _) => do
            if !(← cvNi.matchesPin (← nonemptyIntroA).toConstantVal) then pure false
            else do
              match fe.find? (← nonemptyRecName) with
              | some (.recInfo cvNr 3 3 _ _) => do
                if !(← cvNr.matchesPin (← nonemptyRecA).toConstantVal) then pure false
                else cv.matchesPin (← choiceA)
              | _ => pure false
          | _ => pure false
      | _ => pure false
    else pure false

/-! ## The compiler-trust family's environment shape -/

/-- con-leche: ConLeche/Kernel/TrustAxioms.lean:133-144 trustCompilerOk
con-leche: ConLeche/Kernel/DeclCheck.lean:178-186 trustCompilerOkF
Is `Lean.trustCompiler` installable here?  The `True` family must be stored
with the pinned shapes, and the checked axiom's type must match the pin. -/
def trustCompilerOk (fe : IFEnv) (cv : IConstantVal) : AM Bool := do
  match fe.find? (← trueName) with
  | some (.indInfo cvT _) => do
    if !(← cvT.matchesPin (← trueCvA)) then pure false else do
      match fe.find? (← trueIntroName) with
      | some (.ctorInfo cvTi 0 0 _) => do
        if !(← cvTi.matchesPin (← trueIntroCvA)) then pure false
        else cv.matchesPin (← trustCompilerA)
      | _ => pure false
  | _ => pure false

/-- con-leche: ConLeche/Kernel/TrustAxioms.lean:146-152 reduceStoredOk
con-leche: ConLeche/Kernel/DeclCheck.lean:188-192 reduceStoredOkF
Is the reduce operation `c` stored as a checked opaque (`axiomInfo`, the
storage kind of every checked `opaque`) of the pinned type? -/
def reduceStoredOk (fe : IFEnv) (c : NIdx) : AM Bool := do
  match fe.find? c with
  | some (.axiomInfo cvR) => cvR.matchesPin (← reduceOpCvA c)
  | _ => pure false

/-- con-leche: ConLeche/Kernel/TrustAxioms.lean:154-164 reduceElemOk
con-leche: ConLeche/Kernel/DeclCheck.lean:194-203 reduceElemOkF
The element-inductive shape an `ofReduce*` axiom needs: a stored `Nat`
inductive at the pin's `ConstantVal` resp. a standardly-shaped stored `Bool`. -/
def reduceElemOk (fe : IFEnv) (c : NIdx) : AM Bool := do
  let rn ← reduceNatName
  if c == rn then do
    let nn ← pinNat
    match fe.find? nn with
    | some (.indInfo cvN _) => cvN.matchesPin (← natA).toConstantVal
    | _ => pure false
  else
    match fe.find? (← boolName) with
    | some (.indInfo cvB _) => cvB.matchesPin (← boolCvA)
    | _ => pure false

/-- con-leche: ConLeche/Kernel/TrustAxioms.lean:166-176 ofReduceAxOk
con-leche: ConLeche/Kernel/DeclCheck.lean:205-211 ofReduceAxOkF
Is this checked axiom a pinned `ofReduce*` over a standardly-shaped
environment? -/
def ofReduceAxOk (fe : IFEnv) (cv : IConstantVal) : AM Bool := do
  let c ← ofReduceOp cv.name
  if !(← eqStored fe) then pure false
  else if !(← reduceElemOk fe c) then pure false
  else if !(← reduceStoredOk fe c) then pure false
  else cv.matchesPin (← ofReducePinA cv.name)

/-- con-leche: ConLeche/Kernel/TrustAxioms.lean:187-191 reducePinGuard
con-leche: ConLeche/Kernel/DeclCheck.lean:213-217 reducePinGuardF
con-leche: ConLeche/Cached/ParsedC.lean:363-367 reducePinGuardC
Syntactic guards on the generated reduce pin (checked once). -/
def reducePinGuard (fe : IFEnv) (c : NIdx) : AM Bool := do
  let p ← reduceDeclPin c
  if !(← looseBVarsBoundedFast coreWalkFuel 0 p) then pure false
  else if ← hasFvarFast coreWalkFuel p then pure false
  else if !(← allLevelParamsDefined [] p) then pure false
  else constsResolveFFast fe p

/-! `lps.map .param` as an interned universe-argument list — the spelling of
"the constant at its own level parameters", which every model statement below
is written with — is `Arena/Inductives/StructParts.lean`'s `paramLevels`
(P2d-2's half of this phase, which needs the same spelling for the block's
own types).  One twin, in the module that sits lower. -/

/-! ## The `Nat.div`/`Nat.mod` pin variants

`Arena/NatOpPinSet.lean` holds the record; these are the checks that read
it. -/

/-- con-leche: ConLeche/Kernel/Checker.lean:132-144 divModDeclPin — the pinned
defining expression of a pin-certified WF-recursive op in one pin variant.
con-leche's `c = natDivName` chain is a handle comparison here. -/
def divModDeclPin (ps : INatOpPinSet) (c : NIdx) : AM EIdx := do
  if c == (← natDivName) then pure ps.divPin
  else if c == (← natGcdName) then pure ps.gcdPin
  else if c == (← natLandName) then pure ps.landPin
  else if c == (← natLorName) then pure ps.lorPin
  else if c == (← natXorName) then pure ps.xorPin
  else if c == (← natShiftLeftName) then pure ps.shiftLeftPin
  else if c == (← natShiftRightName) then pure ps.shiftRightPin
  else pure ps.modPin

/-- con-leche: ConLeche/Kernel/Checker.lean:146-156 divModCertProofs — the
certificate proof terms of a pin-certified WF-recursive op in one pin
variant, one per statement of `divModCertStmts`. -/
def divModCertProofs (ps : INatOpPinSet) (c : NIdx) : AM (List EIdx) := do
  if c == (← natDivName) then pure ps.divProofs
  else if c == (← natGcdName) then pure ps.gcdProofs
  else if c == (← natLandName) then pure ps.landProofs
  else if c == (← natLorName) then pure ps.lorProofs
  else if c == (← natXorName) then pure ps.xorProofs
  else if c == (← natShiftLeftName) then pure ps.shiftLeftProofs
  else if c == (← natShiftRightName) then pure ps.shiftRightProofs
  else pure ps.modProofs

/-- con-leche: ConLeche/Kernel/Checker.lean:158-170 divModTypePins — the
type pins of a pin-certified WF-recursive op in one pin variant: the
constants its certificates use whose types differ between supported
toolchains, each with its type in this variant's toolchain. -/
def divModTypePins (ps : INatOpPinSet) (c : NIdx) : AM (List (NIdx × EIdx)) := do
  if c == (← natDivName) then pure ps.divTypePins
  else if c == (← natGcdName) then pure ps.gcdTypePins
  else if c == (← natLandName) then pure ps.landTypePins
  else if c == (← natLorName) then pure ps.lorTypePins
  else if c == (← natXorName) then pure ps.xorTypePins
  else if c == (← natShiftLeftName) then pure ps.shiftLeftTypePins
  else if c == (← natShiftRightName) then pure ps.shiftRightTypePins
  else pure ps.modTypePins

/-- con-leche: ConLeche/Kernel/Checker.lean:172-179 typePinStored
con-leche: ConLeche/Kernel/DeclCheck.lean:241-245 typePinStoredF
The stored type a type pin is compared against: the constant's type in the
environment.  An absent constant gives `Sort 0`, which nothing is compared
against: the guard (`divModPinGuard`) requires every type-pinned constant
present. -/
def typePinStored (fe : IFEnv) (n : NIdx) : AM EIdx := do
  match fe.find? n with
  | some ci => pure ci.toConstantVal.type
  | none => internE (.sort (← zeroLevel))

/-! ### The pinned characterization statements

con-leche writes `divModCertStmts` with eleven local lambdas over `Expr`
constructors.  Over handles every one of them interns, and DESIGN §3.4
forbids the function values, so each is a `def` — the treatment
`Arena/Core.lean` gives `natOpEquations`' three. -/

/-- con-leche: ConLeche/Kernel/Checker.lean:181-259 divModCertStmts — the
statements' `Eq.{1} τ a b` former. -/
def eqAt1 (ty a b : EIdx) : AM EIdx := do
  let z ← zeroLevel
  let one ← internLNode (.succ z)
  let us ← internLsNode [one]
  let en ← pinEq
  let e ← internE (.const en us)
  let e1 ← internE (.app e ty)
  let e2 ← internE (.app e1 a)
  internE (.app e2 b)

/-- con-leche: ConLeche/Kernel/Checker.lean:181-259 divModCertStmts — the
numeral `1` as `Nat.succ Nat.zero`. -/
def natOne : AM EIdx := do
  let s ← pinNatSucc
  let z ← pinNatZero
  natAp1 s (← constE z)

/-- con-leche: ConLeche/Kernel/Checker.lean:181-259 divModCertStmts — the
open statements' variables `x := fvar 0`, `y := fvar 1` at `Nat`. -/
def natVar (i : Nat) : AM EIdx := do
  let nt ← pinNat
  internE (.fvar i (← constE nt))

/-- con-leche: ConLeche/Kernel/Checker.lean:181-259 divModCertStmts — the
twenty-one pinned handles the statements are built from (the port's
`CertCtx`: a record, because a `let`-bound handle that outlives a `match` arm is
a loan the Aeneas subset will not take; the twin follows the port's factoring,
task #97-T2-LOCKSTEP lane Checker DeclCheck slice 2). -/
structure CertCtxA where
  natTy : EIdx
  x : EIdx
  y : EIdx
  one : EIdx
  bleN : NIdx
  boolTy : EIdx
  bT : EIdx
  bF : EIdx
  z : EIdx
  two : EIdx
  modN : NIdx
  divN : NIdx
  addN : NIdx
  mulN : NIdx
  subN : NIdx
  gcdN : NIdx
  slN : NIdx
  srN : NIdx
  landN : NIdx
  lorN : NIdx
  xorN : NIdx

/-- con-leche: ConLeche/Kernel/Checker.lean:181-259 divModCertStmts — the
context, in the port's order (`cert_ctx`). -/
def certCtx : AM CertCtxA := do
  let nt ← pinNat
  let natTy ← constE nt
  let x ← natVar 0
  let y ← natVar 1
  let one ← natOne
  let bleN ← natBleName
  let bn ← boolName
  let boolTy ← constE bn
  let bT ← constE (← boolTrueName)
  let bF ← constE (← boolFalseName)
  let z ← constE (← pinNatZero)
  let two ← natAp1 (← pinNatSucc) one
  let modN ← natModName
  let divN ← natDivName
  let addN ← natAddName
  let mulN ← natMulName
  let subN ← natSubName
  let gcdN ← natGcdName
  let slN ← natShiftLeftName
  let srN ← natShiftRightName
  let landN ← natLandName
  let lorN ← natLorName
  let xorN ← natXorName
  pure ⟨natTy, x, y, one, bleN, boolTy, bT, bF, z, two, modN, divN, addN, mulN,
    subN, gcdN, slN, srN, landN, lorN, xorN⟩

/-- con-leche: ConLeche/Kernel/Checker.lean:181-259 divModCertStmts — the
guard `ble a b = r` (`eqB (ble2 a b) r`). -/
def certGuard (cx : CertCtxA) (a b r : EIdx) : AM EIdx := do
  eqAt1 cx.boolTy (← natAp2 cx.bleN a b) r

/-- con-leche: ConLeche/Kernel/Checker.lean:181-259 divModCertStmts — the
characteristic equation `c x y = rhs` (`eqN (op2 x y) rhs`), its left side
interned AFTER the right one, as the port does. -/
def certEq (cx : CertCtxA) (c : NIdx) (rhs : EIdx) : AM EIdx := do
  eqAt1 cx.natTy (← natAp2 c cx.x cx.y) rhs

/-- con-leche: ConLeche/Kernel/Checker.lean:181-259 divModCertStmts — the
bitwise branches' `op2 (div2 x two) (div2 y two)`. -/
def certHalves (cx : CertCtxA) (c : NIdx) : AM EIdx := do
  let hx ← natAp2 cx.divN cx.x cx.two
  let hy ← natAp2 cx.divN cx.y cx.two
  natAp2 c hx hy

/-- con-leche: ConLeche/Kernel/Checker.lean:181-259 divModCertStmts — the
six one-hypothesis branches' two certificates. -/
def certTwoEqs (cx : CertCtxA) (c : NIdx) (h1 h2 r1 r2 : EIdx) :
    AM (List (List EIdx × EIdx)) := do
  let e1 ← certEq cx c r1
  let e2 ← certEq cx c r2
  pure [([h1], e1), ([h2], e2)]

/-- con-leche: ConLeche/Kernel/Checker.lean:181-259 divModCertStmts —
`gcd`: `1 ≤ x → gcd x y = gcd (y % x) x`, `x = 0 → gcd x y = y`. -/
def certGcd (cx : CertCtxA) (c : NIdx) : AM (List (List EIdx × EIdx)) := do
  let h1 ← certGuard cx cx.one cx.x cx.bT
  let h2 ← certGuard cx cx.one cx.x cx.bF
  let r1 ← natAp2 c (← natAp2 cx.modN cx.y cx.x) cx.x
  certTwoEqs cx c h1 h2 r1 cx.y

/-- con-leche: ConLeche/Kernel/Checker.lean:181-259 divModCertStmts —
`1 ≤ y → x <<< y = (2*x) <<< (y-1)`, `y = 0 → x <<< y = x`. -/
def certShiftLeft (cx : CertCtxA) (c : NIdx) : AM (List (List EIdx × EIdx)) := do
  let h1 ← certGuard cx cx.one cx.y cx.bT
  let h2 ← certGuard cx cx.one cx.y cx.bF
  let r1 ← natAp2 c (← natAp2 cx.mulN cx.two cx.x) (← natAp2 cx.subN cx.y cx.one)
  certTwoEqs cx c h1 h2 r1 cx.x

/-- con-leche: ConLeche/Kernel/Checker.lean:181-259 divModCertStmts —
`1 ≤ y → x >>> y = (x >>> (y-1)) / 2`, `y = 0 → x >>> y = x`. -/
def certShiftRight (cx : CertCtxA) (c : NIdx) : AM (List (List EIdx × EIdx)) := do
  let h1 ← certGuard cx cx.one cx.y cx.bT
  let h2 ← certGuard cx cx.one cx.y cx.bF
  let r1 ← natAp2 cx.divN (← natAp2 c cx.x (← natAp2 cx.subN cx.y cx.one)) cx.two
  certTwoEqs cx c h1 h2 r1 cx.x

/-- con-leche: ConLeche/Kernel/Checker.lean:181-259 divModCertStmts —
`1 ≤ x → x &&& y = 2*((x/2) &&& (y/2)) + (x%2)*(y%2)`, `x = 0 → … = 0`. -/
def certLand (cx : CertCtxA) (c : NIdx) : AM (List (List EIdx × EIdx)) := do
  let h1 ← certGuard cx cx.one cx.x cx.bT
  let h2 ← certGuard cx cx.one cx.x cx.bF
  let rec1 ← certHalves cx c
  let r1 ← natAp2 cx.addN (← natAp2 cx.mulN cx.two rec1)
    (← natAp2 cx.mulN (← natAp2 cx.modN cx.x cx.two)
      (← natAp2 cx.modN cx.y cx.two))
  certTwoEqs cx c h1 h2 r1 cx.z

/-- con-leche: ConLeche/Kernel/Checker.lean:181-259 divModCertStmts —
`|||`'s right-hand side `2*((x/2) ||| (y/2)) + (x%2 + y%2 - (x%2)*(y%2))`. -/
def certLorRhs (cx : CertCtxA) (c : NIdx) : AM EIdx := do
  let rec1 ← certHalves cx c
  let t2 ← natAp2 cx.mulN cx.two rec1
  let mx ← natAp2 cx.modN cx.x cx.two
  let my ← natAp2 cx.modN cx.y cx.two
  natAp2 cx.addN t2 (← natAp2 cx.subN (← natAp2 cx.addN mx my)
    (← natAp2 cx.mulN mx my))

/-- con-leche: ConLeche/Kernel/Checker.lean:181-259 divModCertStmts —
`|||`: `x = 0 → x ||| y = y`. -/
def certLor (cx : CertCtxA) (c : NIdx) : AM (List (List EIdx × EIdx)) := do
  let h1 ← certGuard cx cx.one cx.x cx.bT
  let h2 ← certGuard cx cx.one cx.x cx.bF
  let r1 ← certLorRhs cx c
  certTwoEqs cx c h1 h2 r1 cx.y

/-- con-leche: ConLeche/Kernel/Checker.lean:181-259 divModCertStmts —
`^^^`'s right-hand side `2*((x/2) ^^^ (y/2)) + (x%2 + y%2) % 2`. -/
def certXorRhs (cx : CertCtxA) (c : NIdx) : AM EIdx := do
  let rec1 ← certHalves cx c
  let t2 ← natAp2 cx.mulN cx.two rec1
  let mx ← natAp2 cx.modN cx.x cx.two
  let my ← natAp2 cx.modN cx.y cx.two
  natAp2 cx.addN t2 (← natAp2 cx.modN (← natAp2 cx.addN mx my) cx.two)

/-- con-leche: ConLeche/Kernel/Checker.lean:181-259 divModCertStmts —
`^^^`: `x = 0 → x ^^^ y = y`. -/
def certXor (cx : CertCtxA) (c : NIdx) : AM (List (List EIdx × EIdx)) := do
  let h1 ← certGuard cx cx.one cx.x cx.bT
  let h2 ← certGuard cx cx.one cx.x cx.bF
  let r1 ← certXorRhs cx c
  certTwoEqs cx c h1 h2 r1 cx.y

/-- con-leche: ConLeche/Kernel/Checker.lean:181-259 divModCertStmts — the
`div`/`mod` branch's recursive right-hand side: `c (x - y) y`, under
`Nat.succ` for `div` (the successor pin read after the two interns, as the
port's `cert_rec_rhs` does). -/
def certRecRhs (cx : CertCtxA) (c : NIdx) : AM EIdx := do
  let d ← natAp2 cx.subN cx.x cx.y
  let step ← natAp2 c d cx.y
  if c == cx.divN then natAp1 (← pinNatSucc) step else pure step

/-- con-leche: ConLeche/Kernel/Checker.lean:181-259 divModCertStmts — the
`div`/`mod` branch's three certificates, at the four guards. -/
def certDivModEqs (cx : CertCtxA) (c : NIdx)
    (h1 h2 h3 h4 recRhs baseRhs : EIdx) : AM (List (List EIdx × EIdx)) := do
  let e1 ← certEq cx c recRhs
  let e2 ← certEq cx c baseRhs
  pure [([h1, h2], e1), ([h3], e2), ([h4], e2)]

/-- con-leche: ConLeche/Kernel/Checker.lean:181-259 divModCertStmts — the
`div`/`mod` branch's four guards. -/
def certDivModGuards (cx : CertCtxA) (c : NIdx) (recRhs baseRhs : EIdx) :
    AM (List (List EIdx × EIdx)) := do
  let h1 ← certGuard cx cx.y cx.x cx.bT
  let h2 ← certGuard cx cx.one cx.y cx.bT
  let h3 ← certGuard cx cx.y cx.x cx.bF
  let h4 ← certGuard cx cx.one cx.y cx.bF
  certDivModEqs cx c h1 h2 h3 h4 recRhs baseRhs

/-- con-leche: ConLeche/Kernel/Checker.lean:181-259 divModCertStmts — the
`div`/`mod` branch. -/
def certDivMod (cx : CertCtxA) (c : NIdx) : AM (List (List EIdx × EIdx)) := do
  let recRhs ← certRecRhs cx c
  let baseRhs := if c == cx.divN then cx.z else cx.x
  certDivModGuards cx c recRhs baseRhs

/-- con-leche: ConLeche/Kernel/Checker.lean:181-259 divModCertStmts — the
seven-way dispatch over the operation name. -/
def divModCertStmtsAt (cx : CertCtxA) (c : NIdx) :
    AM (List (List EIdx × EIdx)) := do
  if c == cx.gcdN then certGcd cx c
  else if c == cx.slN then certShiftLeft cx c
  else if c == cx.srN then certShiftRight cx c
  else if c == cx.landN then certLand cx c
  else if c == cx.lorN then certLor cx c
  else if c == cx.xorN then certXor cx c
  else certDivMod cx c

/-- con-leche: ConLeche/Kernel/Checker.lean:181-259 divModCertStmts — **the
pinned characterization statements** of a pin-certified WF-recursive op, in
*open* form over `x := fvar 0`, `y := fvar 1` (the hypotheses become
`fvar 2, fvar 3`): per certificate, the list of hypothesis types and the
characteristic equation `Eq Nat lhs rhs`.  The guards are spelled with the
already-certified `Nat.ble` and the numeral `1` as `Nat.succ Nat.zero`.

In the port's factoring (task #97-T2-LOCKSTEP lane Checker DeclCheck slice 2):
the twin used to intern each equation's left side `c x y` before its right
side, and the port (`cert_eq`) interns it after — different append order,
different handles. -/
def divModCertStmts (c : NIdx) : AM (List (List EIdx × EIdx)) := do
  divModCertStmtsAt (← certCtx) c

/-- con-leche: ConLeche/Kernel/Checker.lean:261-274 divModCertApplied — the
vendored proof applied to the statement's free variables (`x`, `y`, then one
`fvar` per hypothesis, carrying the hypothesis *type* as its annotation — the
checker's implicit local context). -/
def divModCertApplied (proofS : EIdx) (hyps : List EIdx) : AM EIdx := do
  let x ← natVar 0
  let y ← natVar 1
  let b1 ← internE (.app proofS x)
  let base ← internE (.app b1 y)
  match hyps with
  | [h1] => do
    let f2 ← internE (.fvar 2 h1)
    internE (.app base f2)
  | [h1, h2] => do
    let f2 ← internE (.fvar 2 h1)
    let a1 ← internE (.app base f2)
    let f3 ← internE (.fvar 3 h2)
    internE (.app a1 f3)
  | _ => pure base

/-- con-leche: none — `hyps.map (Expr.substConst0 c annVal)`, as an explicit
list recursion (DESIGN §3.4 forbids the closure). -/
def substConst0List (n : NIdx) (r : EIdx) : List EIdx → AM (List EIdx)
  | [] => pure []
  | h :: hs => do
    let h' ← substConst0 n r coreWalkFuel h
    let hs' ← substConst0List n r hs
    pure (h' :: hs')

/-- con-leche: none — `(hyps.map …).all (fun h => h.constsResolveF fe)`, as an
explicit list recursion. -/
def constsResolveAll (fe : IFEnv) : List EIdx → AM Bool
  | [] => pure true
  | h :: hs => do
    if ← constsResolveFFast fe h then constsResolveAll fe hs else pure false

/-- con-leche: ConLeche/Kernel/Checker.lean:276-287 divModCertGuard
con-leche: ConLeche/Kernel/DeclCheck.lean:230-239 divModCertGuardF
The syntactic guards of one certificate check: the substituted proof is
closed, level-monomorphic and resolving, and the substituted statement
components resolve. -/
def divModCertGuard (fe : IFEnv) (c : NIdx) (annVal : EIdx)
    (hyps : List EIdx) (eqE proof : EIdx) : AM Bool := do
  let p ← substConstAll c annVal coreWalkFuel proof
  if !(← looseBVarsBoundedFast coreWalkFuel 0 p) then pure false
  else if ← hasFvarFast coreWalkFuel p then pure false
  else if !(← allLevelParamsDefined [] p) then pure false
  else if !(← constsResolveFFast fe p) then pure false
  else if !(← constsResolveAll fe (← substConst0List c annVal hyps)) then
    pure false
  else constsResolveFFast fe (← substConst0 c annVal coreWalkFuel eqE)

/-- con-leche: ConLeche/Kernel/Checker.lean:314-327 divModEnvGuard
One `Bool` constructor's clause: is `n` stored with the type `Bool` itself?  The
lookup first, then the stored type, then `Bool` interned: the Rust's order
(`bool_ctor_typed`).  The twin used to intern `.const Bool []` once, BEFORE
both lookups, which writes the store where the Rust (on a miss) does not —
task #97-T2-LOCKSTEP lane Checker round 2. -/
def boolCtorTyped (fe2 : IFEnv) (n : NIdx) : AM Bool := do
  match fe2.find? n with
  | some ci => do
    let cv := ci.toConstantVal
    let bn ← boolName
    let boolTy ← constE bn
    pure (cv.type == boolTy)
  | none => pure false

/-- con-leche: ConLeche/Kernel/Checker.lean:314-327 divModEnvGuard
con-leche: ConLeche/Kernel/DeclCheck.lean:219-228 divModEnvGuardF
Environment prerequisites of a certified `Nat.div`/`Nat.mod`: dependency
guard, the operation's own pinned type, the pinned `Eq` basis, and the `Bool`
constructors stored at the type `Bool` itself. -/
def divModEnvGuard (fe2 : IFEnv) (c : NIdx) : AM Bool := do
  if !(← natOpGuard fe2 c) then pure false else do
    if !(← natOpStoredOk fe2 c) then pure false else do
      if !(← eqStored fe2) then pure false else do
        if !(← boolCtorTyped fe2 (← boolTrueName)) then pure false
        else boolCtorTyped fe2 (← boolFalseName)

/-- con-leche: ConLeche/Kernel/Checker.lean:329-339 divModPinGuard
con-leche: ConLeche/Kernel/DeclCheck.lean:247-254 divModPinGuardF
con-leche: ConLeche/Cached/ParsedC.lean:153-160 divModPinGuardC
The pin's four ground guards — closed, free-variable-free, level-monomorphic
and resolving — the first four clauses of `divModPinGuard`. -/
def groundGuards (fe : IFEnv) (p : EIdx) : AM Bool := do
  if !(← looseBVarsBoundedFast coreWalkFuel 0 p) then pure false
  else if ← hasFvarFast coreWalkFuel p then pure false
  else if !(← allLevelParamsDefined [] p) then pure false
  else constsResolveFFast fe p

/-- con-leche: ConLeche/Kernel/Checker.lean:329-339 divModPinGuard
con-leche: ConLeche/Kernel/DeclCheck.lean:247-254 divModPinGuardF
con-leche: ConLeche/Cached/ParsedC.lean:153-160 divModPinGuardC
One type pin's guard, the body of `divModPinGuard`'s `List.all` closure: the
constant stored, its stored type free of free variables, the pinned type
closed, free of free variables and resolving. -/
def typePinGuard (fe : IFEnv) (n : NIdx) (ty : EIdx) : AM Bool := do
  if (fe.find? n).isSome then
    if ← hasFvarFast coreWalkFuel (← typePinStored fe n) then pure false
    else if !(← looseBVarsBoundedFast coreWalkFuel 0 ty) then pure false
    else if ← hasFvarFast coreWalkFuel ty then pure false
    else constsResolveFFast fe ty
  else pure false

/-- con-leche: ConLeche/Kernel/Checker.lean:329-339 divModPinGuard
con-leche: ConLeche/Kernel/DeclCheck.lean:247-254 divModPinGuardF
con-leche: ConLeche/Cached/ParsedC.lean:153-160 divModPinGuardC
`(divModTypePins ps c).all fun p => …` as a list recursion (DESIGN §3.4
forbids the closure). -/
def typePinsGuard (fe : IFEnv) : List (NIdx × EIdx) → AM Bool
  | [] => pure true
  | p :: rest => do
    if ← typePinGuard fe p.1 p.2 then typePinsGuard fe rest
    else pure false

/-- con-leche: ConLeche/Kernel/Checker.lean:329-339 divModPinGuard
con-leche: ConLeche/Kernel/DeclCheck.lean:247-254 divModPinGuardF
con-leche: ConLeche/Cached/ParsedC.lean:153-160 divModPinGuardC
Syntactic guards on one variant's pin (generated; checked once at install
rather than proven about the blob), and on its type pins: each type-pinned
constant stored with a closed type, each pinned type closed over constants
the stream declares. -/
def divModPinGuard (ps : INatOpPinSet) (fe : IFEnv) (c : NIdx) : AM Bool := do
  let p ← divModDeclPin ps c
  if ← groundGuards fe p then typePinsGuard fe (← divModTypePins ps c)
  else pure false

/-- con-leche: ConLeche/Kernel/Checker.lean:341-348 divModCertsGuard
con-leche: ConLeche/Kernel/DeclCheck.lean:256-260 divModCertsGuardF
All of one variant's certificates' syntactic guards at once, `zip`ped with
the statements.  Checked *before* the pin comparison; a failure moves on to
the next variant. -/
def divModCertsGuardGo (fe : IFEnv) (c : NIdx) (annVal : EIdx) :
    List (List EIdx × EIdx) → List EIdx → AM Bool
  | [], _ => pure true
  | _, [] => pure true
  | (hyps, eqE) :: srest, proof :: prest => do
    if ← divModCertGuard fe c annVal hyps eqE proof then
      divModCertsGuardGo fe c annVal srest prest
    else pure false

/-- con-leche: ConLeche/Kernel/Checker.lean:341-348 divModCertsGuard
con-leche: ConLeche/Kernel/DeclCheck.lean:256-260 divModCertsGuardF
`List.zip` truncates at the shorter list, which is why the helper's two
`[]` clauses are both `true`. -/
def divModCertsGuard (ps : INatOpPinSet) (fe : IFEnv) (c : NIdx)
    (annVal : EIdx) : AM Bool := do
  divModCertsGuardGo fe c annVal (← divModCertStmts c) (← divModCertProofs ps c)

/-- con-leche: ConLeche/Kernel/Checker.lean:289-312 checkDivModCerts
con-leche: ConLeche/Kernel/DeclCheck.lean:310-324 checkDivModCertsF
Check the pinned certificates of op `c`: per certificate, the vendored proof
(with the op's self-references replaced by the stored value — the
checks run in the *pre-insertion* environment) is applied to free variables
typed by the pinned open statement, its type inferred, and compared against
the pinned characteristic equation. -/
def checkDivModCerts (mode : CheckMode) (fe : IFEnv) (c : NIdx)
    (annVal : EIdx) : List (List EIdx × EIdx) → List EIdx → AM Bool
  | [], [] => pure true
  | (hyps, eqE) :: srest, proof :: prest => do
    if ← divModCertGuard fe c annVal hyps eqE proof then do
      let p ← substConstAll c annVal coreWalkFuel proof
      let hs ← substConst0List c annVal hyps
      let appliedA ← divModCertApplied p hs
      let tp ← inferTypeCore mode fe checkFuel 4 appliedA
      let rhs ← substConst0 c annVal coreWalkFuel eqE
      if ← isDefEqCore mode fe checkFuel 4 tp rhs then
        checkDivModCerts mode fe c annVal srest prest
      else pure false
    else pure false
  | _, _ => pure false

/-- con-leche: ConLeche/Kernel/Checker.lean:350-358 checkTypePins
con-leche: ConLeche/Kernel/DeclCheck.lean:326-333 checkTypePinsF
con-leche: ConLeche/Cached/ParsedC.lean:162-168 checkTypePinsC
-- con-leche: CHANGED since 2605918c — re-port, re-test, re-prove DeclCheck.checkTypePins_bridge, then delete this line
The type pins: each type-pinned constant's stored type against the variant's
pinned one, by definitional equality. -/
def checkTypePins (mode : CheckMode) (fe : IFEnv) : List (NIdx × EIdx) → AM Bool
  | [] => pure true
  | p :: rest => do
    if ← isDefEqCore mode fe checkFuel 0 (← typePinStored fe p.1) p.2 then
      checkTypePins mode fe rest
    else pure false

/-- con-leche: ConLeche/Kernel/Checker.lean:360-387 checkDivModPinAt
con-leche: ConLeche/Kernel/DeclCheck.lean:509-519 checkDivModPinAtF
The attempt past its type pins: the stored value against the variant's pin
by definitional equality, and on a match the variant's certificates. -/
def checkDivModPinValue (mode : CheckMode) (fe : IFEnv) (c : NIdx)
    (value' : EIdx) (ps : INatOpPinSet) : AM Bool := do
  let pinA ← divModDeclPin ps c
  let okPin ← isDefEqCore mode fe checkFuel 0 value' pinA
  if okPin then
    checkDivModCerts mode fe c value' (← divModCertStmts c)
      (← divModCertProofs ps c)
  else pure false

/-- con-leche: ConLeche/Kernel/Checker.lean:360-387 checkDivModPinAt
con-leche: ConLeche/Kernel/DeclCheck.lean:509-519 checkDivModPinAtF
**One pin variant's attempt**: the variant's type pins (`checkTypePins`),
then the value pin and the certificates (`checkDivModPinValue`).  `true` =
matched; `false` = a type pin or the pin is not definitionally equal, or a
certificate did not check.  Every outcome is a boolean; an error is the
run's. -/
def checkDivModPinAt (mode : CheckMode) (fe : IFEnv) (c : NIdx)
    (value' : EIdx) (ps : INatOpPinSet) : AM Bool := do
  if ← checkTypePins mode fe (← divModTypePins ps c) then
    checkDivModPinValue mode fe c value' ps
  else pure false

/-- con-leche: ConLeche/Kernel/Checker.lean:389-393 divModAttemptReason —
what a variant whose guards passed failed on, for the decline message. -/
def divModAttemptReason (ps : INatOpPinSet) : String :=
  s!"{ps.toolchain}: a type pin or the pin not definitionally equal, or \
    a certificate failed"

/-- con-leche: ConLeche/Kernel/Checker.lean:395-415 checkDivModPinLoop
con-leche: ConLeche/Kernel/DeclCheck.lean:521-536 checkDivModPinLoopF
**The variant loop**: the first variant whose guards pass and whose attempt
succeeds enables the fast path; every other outcome moves on to the next
variant, and when none is left the stream DECLINES with the per-variant
reasons.  Every step is a boolean decision: the guards, then the attempt's
`true`/`false` (`checkDivModPinAt`).  The two guards short-circuit, as
con-leche's `&&` of two pure `Bool`s does: a variant whose pin guard fails
never walks its certificates. -/
def checkDivModPinLoop (mode : CheckMode) (fe : IFEnv) (c : NIdx)
    (value' : EIdx) : List INatOpPinSet → List String → AM Unit
  | [], tried => do
    fail (.notImplemented s!"unsupported Nat.div/mod spelling (no pin variant \
      matched — {String.intercalate "; " tried})")
  | ps :: rest, tried => do
    if ← divModPinGuard ps fe c then
      if ← divModCertsGuard ps fe c value' then
        if ← checkDivModPinAt mode fe c value' ps then pure ()
        else
          checkDivModPinLoop mode fe c value' rest
            (tried ++ [divModAttemptReason ps])
      else
        checkDivModPinLoop mode fe c value' rest
          (tried ++ [s!"{ps.toolchain}: pin or certificate ground constants \
            absent"])
    else
      checkDivModPinLoop mode fe c value' rest
        (tried ++ [s!"{ps.toolchain}: pin or certificate ground constants \
          absent"])

/-! ## The UTF-8 certificates of the string literal (task #657), and the
certificates of the old string-literal rule (task #662)

con-leche writes the statements with local lambdas over `Expr` constructors;
over handles every one of them interns, and DESIGN §3.4 forbids the function
values, so each is a `def`, as the Rust's (`ble_true`, `utf8_byte`, …). -/

/-- con-leche: ConLeche/Kernel/Checker.lean:433-464 strCertStmts
con-leche: ConLeche/Kernel/Checker.lean:575-622 ofListCertStmts
con-leche: ConLeche/Kernel/Checker.lean:624-638 charOfNatCertStmts
`Eq.{1} Bool (Nat.ble a b) Bool.true`, the statements' bound hypotheses. -/
def bleTrue (a b : EIdx) : AM EIdx := do
  let bl ← natBleName
  let x ← natAp2 bl a b
  let bn ← boolName
  let bty ← constE bn
  let btn ← boolTrueName
  let bt ← constE btn
  eqAt1 bty x bt

/-- con-leche: ConLeche/Kernel/Checker.lean:433-464 strCertStmts
con-leche: ConLeche/Kernel/Checker.lean:575-622 ofListCertStmts
con-leche: ConLeche/Kernel/Checker.lean:624-638 charOfNatCertStmts
The numeral `lit k`, interned. -/
def litK (k : Nat) : AM EIdx := internE (.lit (.natVal k))

/-- con-leche: ConLeche/Kernel/Checker.lean:433-464 strCertStmts
con-leche: ConLeche/Kernel/Checker.lean:575-622 ofListCertStmts
`geq k`: `Nat.ble (lit k) n = true`. -/
def utf8Geq (n : EIdx) (k : Nat) : AM EIdx := do
  let lk ← litK k
  bleTrue lk n

/-- con-leche: ConLeche/Kernel/Checker.lean:433-464 strCertStmts
con-leche: ConLeche/Kernel/Checker.lean:575-622 ofListCertStmts
`leq k`: `Nat.ble n (lit k) = true`. -/
def utf8Leq (n : EIdx) (k : Nat) : AM EIdx := do
  let lk ← litK k
  bleTrue n lk

/-- con-leche: ConLeche/Kernel/Checker.lean:433-464 strCertStmts
con-leche: ConLeche/Kernel/Checker.lean:575-622 ofListCertStmts
`u x`: `UInt8.ofNat x`. -/
def utf8U (x : EIdx) : AM EIdx := do
  let on ← pinUInt8OfNat
  natAp1 on x

/-- con-leche: ConLeche/Kernel/Checker.lean:433-464 strCertStmts
con-leche: ConLeche/Kernel/Checker.lean:575-622 ofListCertStmts
One encoded byte, `UInt8.ofNat (Nat.add (Nat.mod (q) (lit m)) (lit k))` with `q`
the code point `n` itself (`d = 1`) or `Nat.div n (lit d)`: the cited `tail`
(`d = 1, m = 64, k = 128`), `mid d` (`m = 64, k = 128`) and `lead d m k`. -/
def utf8Byte (n : EIdx) (d m k : Nat) : AM EIdx := do
  let q ← if d == 1 then pure n else do
    let ld ← litK d
    let dv ← natDivName
    natAp2 dv n ld
  let lm ← litK m
  let mo ← natModName
  let r ← natAp2 mo q lm
  let lk ← litK k
  let ad ← natAddName
  let s ← natAp2 ad r lk
  utf8U s

/-- con-leche: ConLeche/Kernel/Checker.lean:433-464 strCertStmts
con-leche: ConLeche/Kernel/Checker.lean:575-622 ofListCertStmts
The ranges' lower and upper bounds, in the cited order (the Rust's `los`,
`his`). -/
def utf8Bounds : List (Nat × Nat) :=
  [(0, 127), (128, 2047), (2048, 55295), (57344, 65535), (65536, 1114111)]

/-- con-leche: ConLeche/Kernel/Checker.lean:433-464 strCertStmts
con-leche: ConLeche/Kernel/Checker.lean:575-622 ofListCertStmts
The five ranges' hypotheses: `[leq 127]`, `[geq 128, leq 2047]`, `[geq 2048, leq
55295]`, `[geq 57344, leq 65535]`, `[geq 65536, leq 1114111]`; the first range
has no lower bound (the Rust's loop at `i > 0`). -/
def utf8RangeHypsGo (n : EIdx) (first : Bool) :
    List (Nat × Nat) → AM (List (List EIdx))
  | [] => pure []
  | (lo, hi) :: rest => do
    let hs ← if first then pure [] else do
      let g ← utf8Geq n lo
      pure [g]
    let l ← utf8Leq n hi
    let out ← utf8RangeHypsGo n false rest
    pure ((hs ++ [l]) :: out)

/-- con-leche: ConLeche/Kernel/Checker.lean:433-464 strCertStmts
con-leche: ConLeche/Kernel/Checker.lean:575-622 ofListCertStmts
The five ranges' hypotheses (`utf8RangeHypsGo`). -/
def utf8RangeHyps (n : EIdx) : AM (List (List EIdx)) :=
  utf8RangeHypsGo n true utf8Bounds

/-- con-leche: ConLeche/Kernel/Checker.lean:433-464 strCertStmts
con-leche: ConLeche/Kernel/Checker.lean:575-622 ofListCertStmts
The five ranges' bytes: `[u n]`, `[lead 64 32 192, tail]`, `[lead 4096 16 224,
mid 64, tail]` twice, `[lead 262144 8 240, mid 4096, mid 64, tail]`; each byte
interned once, in the Rust's order. -/
def utf8RangeBytes (n : EIdx) : AM (List (List EIdx)) := do
  let un ← utf8U n
  let tail ← utf8Byte n 1 64 128
  let mid64 ← utf8Byte n 64 64 128
  let mid4096 ← utf8Byte n 4096 64 128
  let lead2 ← utf8Byte n 64 32 192
  let lead3 ← utf8Byte n 4096 16 224
  let lead4 ← utf8Byte n 262144 8 240
  pure [[un], [lead2, tail], [lead3, mid64, tail], [lead3, mid64, tail],
    [lead4, mid4096, mid64, tail]]

/-- con-leche: ConLeche/Kernel/Checker.lean:433-464 strCertStmts
con-leche: ConLeche/Kernel/Checker.lean:575-622 ofListCertStmts
**The five UTF-8 ranges over the code point `n`**, both statement lists' shared
part: per range its `Nat.ble` hypotheses and its bytes
(`String.utf8EncodeChar`'s formulas), in the cited order. -/
def utf8Ranges (n : EIdx) : AM (List (List EIdx × List EIdx)) := do
  let hs ← utf8RangeHyps n
  let bs ← utf8RangeBytes n
  pure (hs.zip bs)

/-- con-leche: ConLeche/Kernel/Checker.lean:433-464 strCertStmts
con-leche: ConLeche/Kernel/Checker.lean:575-622 ofListCertStmts
`bs.foldr byteListCons t`: the bytes `bs` in front of the byte list `t`, the
innermost cell first. -/
def bytesOnto : List EIdx → EIdx → AM EIdx
  | [], t => pure t
  | b :: bs, t => do
    let r ← bytesOnto bs t
    byteListCons b r

/-- con-leche: ConLeche/Kernel/Checker.lean:433-464 strCertStmts
con-leche: ConLeche/Kernel/Checker.lean:575-622 ofListCertStmts
`valid bs`: `ByteArray.IsValidUTF8 (ByteArray.mk (Array.mk.{0} UInt8 bs))`. -/
def utf8Valid (bs : EIdx) : AM EIdx := do
  let vn ← pinByteArrayIsValidUtf8
  let ba ← byteArrayOfList bs
  natAp1 vn ba

/-- con-leche: ConLeche/Kernel/Checker.lean:433-464 strCertStmts
con-leche: ConLeche/Kernel/Checker.lean:575-622 ofListCertStmts
`List.{0} UInt8`, interned. -/
def listU8Ty : AM EIdx := do
  let ln ← pinList
  let lc ← constEZero ln
  let un ← pinUInt8
  let uc ← constE un
  internE (.app lc uc)

/-- con-leche: ConLeche/Kernel/Checker.lean:433-464 strCertStmts — the five range
statements, `step bs = ∀ (_ : valid l), valid (bs ++ l)`, onto `out`. -/
def strCertSteps (l vl : EIdx) (out : List (Nat × List EIdx × EIdx)) :
    List (List EIdx × List EIdx) → AM (List (Nat × List EIdx × EIdx))
  | [] => pure out
  | (hs, bs) :: rest => do
    let bl ← bytesOnto bs l
    let vb ← utf8Valid bl
    let stp ← internE (.forallE vl vb)
    strCertSteps l vl (out ++ [(2, hs, stp)]) rest

/-- con-leche: ConLeche/Kernel/Checker.lean:433-464 strCertStmts — **the pinned
UTF-8 certificate statements**, open over `n := fvar 0 : Nat`, `l := fvar 1 :
List UInt8`: per certificate the number of variables it quantifies (`0` for the
empty list's, `2` otherwise), its `Nat.ble` hypotheses, and its conclusion
`IsValidUTF8 ⟨⟨l⟩⟩ → IsValidUTF8 ⟨⟨bytes ++ l⟩⟩`. -/
def strCertStmts : AM (List (Nat × List EIdx × EIdx)) := do
  let n ← natVar 0
  let lty ← listU8Ty
  let l ← internE (.fvar 1 lty)
  let nilE ← byteListNil
  let vnil ← utf8Valid nilE
  let vl ← utf8Valid l
  let rs ← utf8Ranges n
  strCertSteps l vl [(0, [], vnil)] rs

/-- con-leche: ConLeche/Kernel/Checker.lean:466-476 strCertApplied — the vendored
proof applied to the statement's variables and hypotheses (`fvar 0 : Nat`, `fvar
1 : List UInt8`, then one `fvar` per hypothesis, carrying its type); a statement
of no variables is its proof.  The hypotheses' arm is `divModCertApplied`'s (the
Rust's `div_mod_cert_applied_hyps`). -/
def strCertApplied (proof : EIdx) (vars : Nat) (hyps : List EIdx) : AM EIdx := do
  if vars == 0 then pure proof else do
    let n ← natVar 0
    let lty ← listU8Ty
    let l ← internE (.fvar 1 lty)
    let b1 ← internE (.app proof n)
    let base ← internE (.app b1 l)
    match hyps with
    | [h1] => do
      let f2 ← internE (.fvar 2 h1)
      internE (.app base f2)
    | [h1, h2] => do
      let f2 ← internE (.fvar 2 h1)
      let a1 ← internE (.app base f2)
      let f3 ← internE (.fvar 3 h2)
      internE (.app a1 f3)
    | _ => pure base

/-- con-leche: ConLeche/Kernel/Checker.lean:478-482 strCertGuard
con-leche: ConLeche/Kernel/DeclCheck.lean:348-351 strCertGuardF
con-leche: ConLeche/Cached/ParsedC.lean:229-233 strCertGuardC
con-leche: ConLeche/Kernel/Checker.lean:658-662 teleCertGuard
con-leche: ConLeche/Kernel/DeclCheck.lean:426-429 teleCertGuardF
con-leche: ConLeche/Cached/ParsedC.lean:291-295 teleCertGuardC
The syntactic guards of one certificate (the UTF-8 ones and the telescope ones
are spelled alike): the proof is closed, level-monomorphic and resolving
(`groundGuards`), and the statement's components resolve. -/
def litCertGuard (fe : IFEnv) (hyps : List EIdx) (concl proof : EIdx) : AM Bool := do
  if !(← groundGuards fe proof) then pure false
  else if !(← constsResolveAll fe hyps) then pure false
  else constsResolveFFast fe concl

/-- con-leche: ConLeche/Kernel/Checker.lean:484-496 checkStrCerts
con-leche: ConLeche/Kernel/DeclCheck.lean:353-363 checkStrCertsF
con-leche: ConLeche/Cached/ParsedC.lean:235-244 checkStrCertsC
-- con-leche: CHANGED since 2605918c — re-port, re-test, re-prove DeclCheck.checkStrCerts_bridge, then delete this line
Check the UTF-8 certificates: per certificate, the vendored proof applied to the
statement's variables, its type inferred and compared with the pinned
conclusion by definitional equality, at depth 4.  Lists of different lengths
are `false`. -/
def checkStrCerts (mode : CheckMode) (fe : IFEnv) :
    List (Nat × List EIdx × EIdx) → List EIdx → AM Bool
  | [], [] => pure true
  | (vars, hyps, concl) :: srest, proof :: prest => do
    if ← litCertGuard fe hyps concl proof then do
      let a ← strCertApplied proof vars hyps
      let tp ← inferTypeCore mode fe checkFuel 4 a
      if ← isDefEqCore mode fe checkFuel 4 tp concl then
        checkStrCerts mode fe srest prest
      else pure false
    else pure false
  | _, _ => pure false

/-- con-leche: ConLeche/Kernel/Checker.lean:498-509 strCertEnvGuard
con-leche: ConLeche/Kernel/Checker.lean:722-726 charOfNatEnvGuard
`ns.all (fun n => (env.find? n).isSome)`, as a list recursion. -/
def namesStored (fe : IFEnv) : List NIdx → Bool
  | [] => true
  | n :: ns => if (fe.find? n).isNone then false else namesStored fe ns

/-- con-leche: ConLeche/Kernel/Checker.lean:722-726 charOfNatEnvGuard — the cited
name list `[natBleName, eqName, boolName, boolTrueName]`.  (Before
`strCertEnvNames` here, which reads it: a definition precedes its use.) -/
def charOfNatEnvNames : AM (List NIdx) := do
  let a ← natBleName
  let b ← pinEq
  let c ← boolName
  let d ← boolTrueName
  pure [a, b, c, d]

/-- con-leche: ConLeche/Kernel/Checker.lean:498-509 strCertEnvGuard — the cited
name list `[natAddName, natDivName, natModName, natBleName, eqName, boolName,
boolTrueName]`. -/
def strCertEnvNames : AM (List NIdx) := do
  let a ← natAddName
  let b ← natDivName
  let c ← natModName
  let rest ← charOfNatEnvNames
  pure ([a, b, c] ++ rest)

/-- con-leche: ConLeche/Kernel/Checker.lean:498-509 strCertEnvGuard — `match
env.find? listUtf8EncodeName with | some (.defnInfo cv _ _) =>
cv.levelParams.isEmpty | _ => false`: a stored level-free definition. -/
def defnLpFree : Option IConstantInfo → Bool
  | some (.defnInfo cv _ _) => cv.levelParams.isEmpty
  | some _ => false
  | none => false

/-- con-leche: ConLeche/Kernel/Checker.lean:498-509 strCertEnvGuard
con-leche: ConLeche/Kernel/DeclCheck.lean:365-373 strCertEnvGuardF
The certificates' environment: the byte array literal's support constants with
their pinned types, the certified `Nat` operations the statements read, the
pinned `Eq`, `Bool` and its constructor `true`, `List.utf8Encode` a level-free
definition and `ByteArray.IsValidUTF8 : ByteArray → Prop`. -/
def strCertEnvGuard (fe : IFEnv) : AM Bool := do
  if !(← byteLitSupported fe) then pure false else do
    let ns ← strCertEnvNames
    if !namesStored fe ns then pure false else do
      let ue ← pinListUtf8Encode
      if !defnLpFree (fe.find? ue) then pure false else do
        let iv ← pinByteArrayIsValidUtf8
        isValidUTF8TyOk (fe.find? iv)

/-- con-leche: ConLeche/Kernel/Checker.lean:770-796 checkDivModPin — the
`match fe2.find? c with | some (.defnInfo _ value' _)`: the stored definition's
value. -/
def defnValue (fe : IFEnv) (c : NIdx) : Option EIdx :=
  match fe.find? c with
  | some (.defnInfo _ v _) => some v
  | _ => none

/-- con-leche: ConLeche/Kernel/Checker.lean:511-516 utf8EncodeStored
con-leche: ConLeche/Kernel/DeclCheck.lean:375-379 utf8EncodeStoredF
The stored value of `List.utf8Encode` (`Sort 0` where it is not a stored
definition, which the guard excludes). -/
def utf8EncodeStored (fe : IFEnv) : AM EIdx := do
  let ue ← pinListUtf8Encode
  match defnValue fe ue with
  | some v => pure v
  | none => do
    let z ← zeroLevel
    internE (.sort z)

/-- con-leche: ConLeche/Kernel/Checker.lean:518-526 checkStrCertsAt
con-leche: ConLeche/Kernel/DeclCheck.lean:381-387 checkStrCertsAtF
con-leche: ConLeche/Cached/ParsedC.lean:246-252 checkStrCertsAtC
-- con-leche: CHANGED since 2605918c — re-port, re-test, re-prove DeclCheck.checkStrCertsAt_bridge, then delete this line
One variant's attempt at the UTF-8 certificates: its type pins, the stored
`List.utf8Encode` against its pin by definitional equality (a foreign variant
fails here by a boolean `false`, before any certificate is inferred), then its
proofs.  The statements are built once by the caller (`checkStrCertPin`), as
the Rust's. -/
def checkStrCertsAt (mode : CheckMode) (fe : IFEnv)
    (stmts : List (Nat × List EIdx × EIdx)) (ps : INatOpPinSet) : AM Bool := do
  if !(← checkTypePins mode fe ps.stringTypePins) then pure false else do
    let ue ← utf8EncodeStored fe
    if !(← isDefEqCore mode fe checkFuel 0 ue ps.stringPin) then pure false
    else checkStrCerts mode fe stmts ps.stringProofs

/-- con-leche: ConLeche/Kernel/Checker.lean:528-534 strPinGuard
con-leche: ConLeche/Kernel/DeclCheck.lean:389-395 strPinGuardF
con-leche: ConLeche/Cached/ParsedC.lean:254-260 strPinGuardC
The certificates' syntactic guards, `zip`ped with the statements (the shorter
list bounds them, hence the two `[]` clauses). -/
def strPinGuardGo (fe : IFEnv) :
    List (Nat × List EIdx × EIdx) → List EIdx → AM Bool
  | [], _ => pure true
  | _, [] => pure true
  | (_, hyps, concl) :: srest, proof :: prest => do
    if ← litCertGuard fe hyps concl proof then strPinGuardGo fe srest prest
    else pure false

/-- con-leche: ConLeche/Kernel/Checker.lean:528-534 strPinGuard
con-leche: ConLeche/Kernel/DeclCheck.lean:389-395 strPinGuardF
con-leche: ConLeche/Cached/ParsedC.lean:254-260 strPinGuardC
A variant's ground guard: its certificates' syntactic guards, its type pins'
and its pin's (the Rust splits the tail off, `str_pin_guard_rest`, for its
nesting only). -/
def strPinGuard (fe : IFEnv) (stmts : List (Nat × List EIdx × EIdx))
    (ps : INatOpPinSet) : AM Bool := do
  if !(← strPinGuardGo fe stmts ps.stringProofs) then pure false else do
    if !(← typePinsGuard fe ps.stringTypePins) then pure false
    else groundGuards fe ps.stringPin

/-- con-leche: ConLeche/Kernel/Checker.lean:536-551 checkStrCertLoop
con-leche: ConLeche/Kernel/DeclCheck.lean:397-411 checkStrCertLoopF
con-leche: ConLeche/Cached/ParsedC.lean:262-275 checkStrCertLoopC
**The variant loop of the UTF-8 certificates**: the first variant whose guards
pass and whose certificates check admits `String`; none is a decline.  The
Rust's deviation (as its `check_div_mod_pin_loop`): the message is the cited
one's fixed part, without the per-variant reasons. -/
def checkStrCertLoop (mode : CheckMode) (fe : IFEnv)
    (stmts : List (Nat × List EIdx × EIdx)) : List INatOpPinSet → AM Unit
  | [] => fail (.notImplemented
      "unsupported String: no pin variant's UTF-8 certificates checked")
  | ps :: rest => do
    if ← strPinGuard fe stmts ps then
      if ← checkStrCertsAt mode fe stmts ps then pure ()
      else checkStrCertLoop mode fe stmts rest
    else checkStrCertLoop mode fe stmts rest

/-- con-leche: ConLeche/Kernel/Checker.lean:553-558 checkStrCertPin
con-leche: ConLeche/Kernel/DeclCheck.lean:413-417 checkStrCertPinF
con-leche: ConLeche/Cached/ParsedC.lean:277-281 checkStrCertPinC
**The UTF-8 certificates' gate** (task #657), run at the declaration that
stores `String`, in the environment before it: the certificates' environment,
then the statements (once) and the variant loop. -/
def checkStrCertPin (mode : CheckMode) (pins : List INatOpPinSet) (fe : IFEnv) :
    AM Unit := do
  if !(← strCertEnvGuard fe) then
    fail (.notImplemented
      "unsupported String environment (the UTF-8 certificates' constants)")
  else do
    let stmts ← strCertStmts
    checkStrCertLoop mode fe stmts pins

/-- con-leche: ConLeche/Kernel/Checker.lean:575-622 ofListCertStmts —
`String.ofByteArray ⟨⟨bs⟩⟩ h`, the statements' right-hand sides. -/
def ofBA (bs h : EIdx) : AM EIdx := do
  let ob ← pinStringOfByteArray
  let ba ← byteArrayOfList bs
  natAp2 ob ba h

/-- con-leche: ConLeche/Kernel/Checker.lean:575-622 ofListCertStmts — `Eq.{1}
String a b`. -/
def eqStr (a b : EIdx) : AM EIdx := do
  let sn ← pinString
  let sty ← constE sn
  eqAt1 sty a b

/-- con-leche: ConLeche/Kernel/Checker.lean:575-622 ofListCertStmts — the
comparands the cited `let` block opens with: `c := fvar 0 : Char`, its code
point `n := charCode c`, `l := fvar 1 : List Char`, `t := fvar 2 : List UInt8`,
`List UInt8`, `valid t`, and `heq := String.ofList l = String.ofByteArray ⟨⟨t⟩⟩
h'` (`h' := fvar 3 : valid t`): a record, as the Rust's `OfListCtx` (and as
`CertCtxA`). -/
structure OfListCtxA where
  charTy : EIdx
  listChar : EIdx
  listU8 : EIdx
  c : EIdx
  n : EIdx
  l : EIdx
  t : EIdx
  validT : EIdx
  heq : EIdx

/-- con-leche: ConLeche/Kernel/Checker.lean:575-622 ofListCertStmts — the `let`
prefix of `ofListCertStmts`, over the term `ofl` standing for `String.ofList`
(the Rust splits the last two off, `of_list_ctx_rest`, for its nesting
only). -/
def ofListCtx (ofl : EIdx) : AM OfListCtxA := do
  let chn ← pinChar
  let charTy ← constE chn
  let c ← internE (.fvar 0 charTy)
  let n ← charCode c
  let listChar ← listCharTy
  let l ← internE (.fvar 1 listChar)
  let listU8 ← listU8Ty
  let t ← internE (.fvar 2 listU8)
  let validT ← utf8Valid t
  let h1 ← internE (.fvar 3 validT)
  let ol ← internE (.app ofl l)
  let rhs ← ofBA t h1
  let heq ← eqStr ol rhs
  pure ⟨charTy, listChar, listU8, c, n, l, t, validT, heq⟩

/-- con-leche: ConLeche/Kernel/Checker.lean:575-622 ofListCertStmts — the cited
`step hyps bs`: `bt := bs ++ t`, `h := fvar (5 + hyps.length) : valid bt`; the
binders `[Char, List Char, List UInt8, valid t, heq] ++ hyps ++ [valid bt]`
and the conclusion `String.ofList (c :: l) = String.ofByteArray ⟨⟨bt⟩⟩ h`. -/
def ofListStep (ofl : EIdx) (cx : OfListCtxA) (hyps bs : List EIdx) :
    AM (List EIdx × EIdx) := do
  let bt ← bytesOnto bs cx.t
  let vbt ← utf8Valid bt
  let h ← internE (.fvar (5 + hyps.length) vbt)
  let rhs ← ofBA bt h
  let lcn ← pinListCons
  let lcc ← constEZero lcn
  let f1 ← internE (.app lcc cx.charTy)
  let f2 ← internE (.app f1 cx.c)
  let cl ← internE (.app f2 cx.l)
  let lhs ← internE (.app ofl cl)
  let concl ← eqStr lhs rhs
  pure ([cx.charTy, cx.listChar, cx.listU8, cx.validT, cx.heq] ++ hyps ++ [vbt], concl)

/-- con-leche: ConLeche/Kernel/Checker.lean:575-622 ofListCertStmts — the five
range statements onto `out`, one `ofListStep` per range. -/
def ofListStepsGo (ofl : EIdx) (cx : OfListCtxA) (out : List (List EIdx × EIdx)) :
    List (List EIdx × List EIdx) → AM (List (List EIdx × EIdx))
  | [] => pure out
  | (hs, bs) :: rest => do
    let s ← ofListStep ofl cx hs bs
    ofListStepsGo ofl cx (out ++ [s]) rest

/-- con-leche: ConLeche/Kernel/Checker.lean:575-622 ofListCertStmts — the five
range statements, over `utf8Ranges` of the code point. -/
def ofListSteps (ofl : EIdx) (cx : OfListCtxA) (out : List (List EIdx × EIdx)) :
    AM (List (List EIdx × EIdx)) := do
  let rs ← utf8Ranges cx.n
  ofListStepsGo ofl cx out rs

/-- con-leche: ConLeche/Kernel/Checker.lean:575-622 ofListCertStmts — **the
pinned `String.ofList` certificate statements**, over the term `ofl` standing
for `String.ofList`: per certificate its binders' types (binder `i` is `fvar
i`) and its conclusion.  The empty list's, then one per UTF-8 range
(`ofListStep`). -/
def ofListCertStmts (ofl : EIdx) : AM (List (List EIdx × EIdx)) := do
  let cx ← ofListCtx ofl
  let nilE ← byteListNil
  let vnil ← utf8Valid nilE
  let h0 ← internE (.fvar 0 vnil)
  let rhs ← ofBA nilE h0
  let lnn ← pinListNil
  let lnc ← constEZero lnn
  let nilC ← internE (.app lnc cx.charTy)
  let lhs ← internE (.app ofl nilC)
  let c0 ← eqStr lhs rhs
  ofListSteps ofl cx [([vnil], c0)]

/-- con-leche: ConLeche/Kernel/Checker.lean:624-638 charOfNatCertStmts — **the
pinned `Char.ofNat` certificate statements**, over the term `ofn` standing for
`Char.ofNat`: `∀ n, Nat.ble n 55295 = true → charCode (ofn n) = n` and `∀ n,
Nat.ble 57344 n = true → Nat.ble n 1114111 = true → charCode (ofn n) = n`. -/
def charOfNatCertStmts (ofn : EIdx) : AM (List (List EIdx × EIdx)) := do
  let nn ← pinNat
  let natTy ← constE nn
  let n ← internE (.fvar 0 natTy)
  let on ← internE (.app ofn n)
  let cc ← charCode on
  let concl ← eqAt1 natTy cc n
  let h1 ← utf8Leq n 55295
  let h2 ← utf8Geq n 57344
  let h3 ← utf8Leq n 1114111
  pure [([natTy, h1], concl), ([natTy, h2, h3], concl)]

/-- con-leche: ConLeche/Kernel/Checker.lean:640-643 ofListCertStmtsAt — the
statements at the definition of `c` (`String.ofList` or `Char.ofNat`), whose
value `v` stands for it. -/
def ofListCertStmtsAt (c : NIdx) (v : EIdx) : AM (List (List EIdx × EIdx)) := do
  let sl ← pinStringOfList
  if c == sl then ofListCertStmts v else charOfNatCertStmts v

/-- con-leche: ConLeche/Kernel/Checker.lean:645-647 ofListProofsOf — a variant's
proofs of `c`'s certificates (`isOfList`: `c` is `String.ofList`; the Rust's
flag, read once by the caller). -/
def ofListProofsOf (ps : INatOpPinSet) (isOfList : Bool) : List EIdx :=
  if isOfList then ps.ofListProofs else ps.charOfNatProofs

/-- con-leche: ConLeche/Kernel/Checker.lean:649-651 ofListTypePinsOf — a
variant's type pins of `c`'s certificates. -/
def ofListTypePinsOf (ps : INatOpPinSet) (isOfList : Bool) : List (NIdx × EIdx) :=
  if isOfList then ps.ofListTypePins else ps.charOfNatTypePins

/-- con-leche: ConLeche/Kernel/Checker.lean:653-656 teleApplied — a proof applied
to its statement's binders, `fvar i` carrying the binder `i`'s type. -/
def teleApplied (e : EIdx) (i : Nat) : List EIdx → AM EIdx
  | [] => pure e
  | ty :: tys => do
    let f ← internE (.fvar i ty)
    let a ← internE (.app e f)
    teleApplied a (i + 1) tys

/-- con-leche: ConLeche/Kernel/Checker.lean:664-675 checkTeleCerts
con-leche: ConLeche/Kernel/DeclCheck.lean:431-441 checkTeleCertsF
con-leche: ConLeche/Cached/ParsedC.lean:297-306 checkTeleCertsC
-- con-leche: CHANGED since 2605918c — re-port, re-test, re-prove DeclCheck.checkTeleCerts_bridge, then delete this line
Check telescope certificates: per certificate, the proof applied to its binders,
its type inferred and compared with the pinned conclusion by definitional
equality, at the depth of its binders.  Lists of different lengths are
`false`. -/
def checkTeleCerts (mode : CheckMode) (fe : IFEnv) :
    List (List EIdx × EIdx) → List EIdx → AM Bool
  | [], [] => pure true
  | (tys, concl) :: srest, proof :: prest => do
    if ← litCertGuard fe tys concl proof then do
      let a ← teleApplied proof 0 tys
      let tp ← inferTypeCore mode fe checkFuel tys.length a
      if ← isDefEqCore mode fe checkFuel tys.length tp concl then
        checkTeleCerts mode fe srest prest
      else pure false
    else pure false
  | _, _ => pure false

/-- con-leche: ConLeche/Kernel/Checker.lean:677-679 ofListProofsAt
con-leche: ConLeche/Cached/ParsedC.lean:331-346 checkOfListLoopC
A variant's proofs of `c`'s certificates at the definition of `c` (value `v`):
each with `c` replaced by `v` (`substConstAll`).  Run once per variant, as the
cached tier's loop does (`sps`), and fed to both the guard and the check. -/
def ofListProofsAt (c : NIdx) (v : EIdx) : List EIdx → AM (List EIdx)
  | [] => pure []
  | p :: ps => do
    let p' ← substConstAll c v coreWalkFuel p
    let ps' ← ofListProofsAt c v ps
    pure (p' :: ps')

/-- con-leche: ConLeche/Kernel/Checker.lean:681-691 checkOfListCertsAt
con-leche: ConLeche/Kernel/DeclCheck.lean:443-452 checkOfListCertsAtF
con-leche: ConLeche/Cached/ParsedC.lean:308-317 checkOfListCertsAtC
-- con-leche: CHANGED since 2605918c — re-port, re-test, re-prove DeclCheck.checkOfListCertsAt_bridge, then delete this line
One variant's attempt at `c`'s certificates, at the substituted proofs `sps`:
its type pins, for `String.ofList` the stored `List.utf8Encode` against its
pin, its proofs. -/
def checkOfListCertsAt (mode : CheckMode) (fe : IFEnv) (isOfList : Bool)
    (stmts : List (List EIdx × EIdx)) (ps : INatOpPinSet) (sps : List EIdx) :
    AM Bool := do
  if !(← checkTypePins mode fe (ofListTypePinsOf ps isOfList)) then pure false
  else if isOfList then do
    let ue ← utf8EncodeStored fe
    if !(← isDefEqCore mode fe checkFuel 0 ue ps.ofListPin) then pure false
    else checkTeleCerts mode fe stmts sps
  else checkTeleCerts mode fe stmts sps

/-- con-leche: ConLeche/Kernel/Checker.lean:693-703 ofListPinGuard
con-leche: ConLeche/Kernel/DeclCheck.lean:454-464 ofListPinGuardF
con-leche: ConLeche/Cached/ParsedC.lean:319-329 ofListPinGuardC
The certificates' syntactic guards, `zip`ped with the statements. -/
def ofListPinGuardGo (fe : IFEnv) : List (List EIdx × EIdx) → List EIdx → AM Bool
  | [], _ => pure true
  | _, [] => pure true
  | (tys, concl) :: srest, sp :: sprest => do
    if ← litCertGuard fe tys concl sp then ofListPinGuardGo fe srest sprest
    else pure false

/-- con-leche: ConLeche/Kernel/Checker.lean:693-703 ofListPinGuard
con-leche: ConLeche/Kernel/DeclCheck.lean:454-464 ofListPinGuardF
con-leche: ConLeche/Cached/ParsedC.lean:319-329 ofListPinGuardC
A variant's ground guard for `c`'s certificates, at the substituted proofs
`sps`: the certificates' guards (`zip`ped), the type pins', for `String.ofList`
its pin's. -/
def ofListPinGuard (fe : IFEnv) (isOfList : Bool) (stmts : List (List EIdx × EIdx))
    (ps : INatOpPinSet) (sps : List EIdx) : AM Bool := do
  if !(← ofListPinGuardGo fe stmts sps) then pure false
  else if !(← typePinsGuard fe (ofListTypePinsOf ps isOfList)) then pure false
  else if isOfList then groundGuards fe ps.ofListPin
  else pure true

/-- con-leche: ConLeche/Kernel/Checker.lean:705-720 checkOfListLoop
con-leche: ConLeche/Kernel/DeclCheck.lean:466-480 checkOfListLoopF
con-leche: ConLeche/Cached/ParsedC.lean:331-346 checkOfListLoopC
**The variant loop of `c`'s certificates**: per variant its proofs substituted
once (the cached tier's `sps`), the first variant whose guards pass and whose
certificates check; none is a decline.  The Rust's deviation (as its
`check_div_mod_pin_loop`): the message is the cited one's fixed part, naming
`c`, without the per-variant reasons. -/
def checkOfListLoop (mode : CheckMode) (fe : IFEnv) (c : NIdx) (v : EIdx)
    (isOfList : Bool) (stmts : List (List EIdx × EIdx)) :
    List INatOpPinSet → AM Unit
  | [] =>
    if isOfList then
      fail (.notImplemented "unsupported String.ofList: no pin variant's certificates checked")
    else
      fail (.notImplemented "unsupported Char.ofNat: no pin variant's certificates checked")
  | ps :: rest => do
    let sps ← ofListProofsAt c v (ofListProofsOf ps isOfList)
    if ← ofListPinGuard fe isOfList stmts ps sps then
      if ← checkOfListCertsAt mode fe isOfList stmts ps sps then pure ()
      else checkOfListLoop mode fe c v isOfList stmts rest
    else checkOfListLoop mode fe c v isOfList stmts rest

/-- con-leche: ConLeche/Kernel/Checker.lean:722-726 charOfNatEnvGuard
con-leche: ConLeche/Kernel/DeclCheck.lean:482-485 charOfNatEnvGuardF
The constants `Char.ofNat`'s certificate statements read beyond the code
point's projections: the `Nat` literal's support, `Nat.ble`, the pinned `Eq`,
`Bool` and `Bool.true`. -/
def charOfNatEnvGuard (fe : IFEnv) : AM Bool := do
  if !(← natLitSupported fe) then pure false else do
    let ns ← charOfNatEnvNames
    pure (namesStored fe ns)

/-- con-leche: ConLeche/Kernel/Checker.lean:728-737 ofListEnvOk
con-leche: ConLeche/Kernel/DeclCheck.lean:487-492 ofListEnvOkF
**What `c`'s certificates need**, in the environment `fe` before its
definition: `Char : Type` and the code point's projections (`charTowerOk`); `c`
stored at its type, a level-free definition (`ok2`, read at `fe2` by the
caller); for `String.ofList`, `String` the literal's structure and the UTF-8
certificates' constants, for `Char.ofNat` its statements'.  The cited `&&`
chain, short-circuiting. -/
def ofListEnvOk (fe : IFEnv) (isOfList ok2 : Bool) : AM Bool := do
  let ch ← pinChar
  if !(← charTyOk (fe.find? ch)) then pure false
  else if !(← charTowerOk fe) then pure false
  else if !ok2 then pure false
  else if isOfList then do
    if !(← strTableOk fe) then pure false else strCertEnvGuard fe
  else charOfNatEnvGuard fe

/-- con-leche: ConLeche/Kernel/Checker.lean:739-744 ofListBytesEq —
`String.ofList`'s bytes are `List.utf8Encode`'s, at an open list `l` (`fvar 0 :
List Char`): `(v l).toByteArray` (field 0 of `String`) against
`List.utf8Encode l`. -/
def ofListBytesEq (v : EIdx) : AM (EIdx × EIdx) := do
  let lct ← listCharTy
  let l ← internE (.fvar 0 lct)
  let vl ← internE (.app v l)
  let sn ← pinString
  let lhs ← internE (.proj sn 0 vl)
  let ue ← pinListUtf8Encode
  let rhs ← natAp1 ue l
  pure (lhs, rhs)

/-- con-leche: ConLeche/Kernel/Checker.lean:746-762 checkOfListGate
con-leche: ConLeche/Kernel/DeclCheck.lean:494-507 checkOfListGateF
The two reads at `fe2`: `c` stored at its type, a level-free definition
(`stringOfListOk`/`charOfNatOk`), and its stored value. -/
def checkOfListGateAtFe2 (fe2 : IFEnv) (c : NIdx) (isOfList : Bool) :
    AM (Bool × Option EIdx) := do
  let ok2 ← if isOfList then stringOfListOk (fe2.find? c) else charOfNatOk (fe2.find? c)
  pure (ok2, defnValue fe2 c)

/-- con-leche: ConLeche/Kernel/Checker.lean:746-762 checkOfListGate
con-leche: ConLeche/Kernel/DeclCheck.lean:494-507 checkOfListGateF
con-leche: ConLeche/Cached/ParsedC.lean:348-361 checkOfListGateC
-- con-leche: CHANGED since 2605918c — re-port, re-test, re-prove DeclCheck.checkOfListGateAt_bridge, then delete this line
The gate past the reads at `fe2`: the environment (`ofListEnvOk`), the stored
value, for `String.ofList` its bytes (`ofListBytesEq`, at depth 1), then the
statements and the variant loop. -/
def checkOfListGateAt (mode : CheckMode) (pins : List INatOpPinSet) (fe : IFEnv)
    (c : NIdx) (isOfList ok2 : Bool) (value2 : Option EIdx) : AM Unit := do
  if !(← ofListEnvOk fe isOfList ok2) then
    if isOfList then
      fail (.notImplemented
        "unsupported String.ofList environment (its certificates' constants)")
    else
      fail (.notImplemented
        "unsupported Char.ofNat environment (its certificates' constants)")
  else
    match value2 with
    | none => fail (.internal "String.ofList certificate name not stored")
    | some v => do
      let bytesOk ← if isOfList then do
          let (lhs, rhs) ← ofListBytesEq v
          isDefEqCore mode fe checkFuel 1 lhs rhs
        else pure true
      if !bytesOk then
        fail (.notImplemented
          "nonstandard String.ofList (its bytes are not List.utf8Encode's)")
      else do
        let stmts ← ofListCertStmtsAt c v
        checkOfListLoop mode fe c v isOfList stmts pins

/-- con-leche: ConLeche/Kernel/Checker.lean:746-762 checkOfListGate
con-leche: ConLeche/Kernel/DeclCheck.lean:494-507 checkOfListGateF
con-leche: ConLeche/Cached/ParsedC.lean:348-361 checkOfListGateC
-- con-leche: CHANGED since 2605918c — re-port, re-test, re-prove DeclCheck.checkOfListGate_bridge, then delete this line
**The old string-literal rule's gate at a definition** (task #662): at the
definition of `String.ofList` or `Char.ofNat`, its certificates at its stored
value, in the environment `fe` before it; what they need absent, the value
nonstandard, or no variant's certificates checking is a decline.  Any other
name passes.

**Deviation** (as `checkDivModPin`): the cited `fe2` is `fe.overlay [ci]`,
pushed for its two reads and popped before the reads at `fe`; the index comes
back, as the Rust's `&mut` does. -/
def checkOfListGate (mode : CheckMode) (pins : List INatOpPinSet) (fe : IFEnv)
    (ci : IConstantInfo) (c : NIdx) : AM IFEnv := do
  let gs ← ofListGateNames
  if !gs.contains c then pure fe else do
    let sl ← pinStringOfList
    let isOfList := c == sl
    let prev := fe.idx[c]?
    let fe2 := fe.push ci
    let (ok2, value2) ← checkOfListGateAtFe2 fe2 c isOfList
    let fe := (fe2.popTemp c prev).setFlags fe.natLit fe.strLit
    checkOfListGateAt mode pins fe c isOfList ok2 value2
    pure fe

/-- con-leche: ConLeche/Kernel/Checker.lean:764-768 strTableError — what the
declaration storing `String` reports when `String` is not the structure a
string literal is a value of (`strTableOk`). -/
def strTableError : CheckError :=
  .notImplemented "unsupported String: not the structure String.ofByteArray (toByteArray : ByteArray) (isValidUTF8 : toByteArray.IsValidUTF8)"

/-- con-leche: ConLeche/Kernel/Checker.lean:770-796 checkDivModPin
con-leche: ConLeche/Kernel/DeclCheck.lean:538-548 checkDivModPinF
The two reads at `fe2`, the environment with the definition:
`divModEnvGuardF fe2 c`, then the stored definition's value. -/
def checkDivModPinAtFe2 (fe2 : IFEnv) (c : NIdx) : AM EIdx := do
  if ← divModEnvGuard fe2 c then
    match fe2.find? c with
    | some (.defnInfo _ value' _) => pure value'
    | _ => fail (.internal "Nat.div/mod operation not stored")
  else fail (.notImplemented
    "unsupported Nat.div/mod environment")

/-- con-leche: ConLeche/Kernel/Checker.lean:770-796 checkDivModPin
con-leche: ConLeche/Kernel/DeclCheck.lean:538-548 checkDivModPinF
The pin-certified operations' gate: the environment guards and the stored
value at `fe2`, then the variant loop at `fe`, the environment without the
definition.  The variant list is its parameter (con-leche's task #304).

**Deviation:** the cited `fe2` is `fe.overlay [ci]` (`checkDeclC`'s argument),
passed as `ci`: it is pushed for the reads at `fe2` and popped before the loop
(`IFEnv.popTemp`, the port's overlay), and the index comes back, as the Rust's
`&mut` does. -/
def checkDivModPin (mode : CheckMode) (pins : List INatOpPinSet)
    (fe : IFEnv) (ci : IConstantInfo) (c : NIdx) : AM IFEnv := do
  let prev := fe.idx[c]?
  let fe2 := fe.push ci
  let value' ← checkDivModPinAtFe2 fe2 c
  let fe := (fe2.popTemp c prev).setFlags fe.natLit fe.strLit
  checkDivModPinLoop mode fe c value' pins []
  pure fe

/-- con-leche: ConLeche/Kernel/Checker.lean:798-833 checkReducePin
con-leche: ConLeche/Kernel/DeclCheck.lean:550-569 checkReducePinF
con-leche: ConLeche/Cached/ParsedC.lean:369-387 checkReducePinC
-- con-leche: CHANGED since 2605918c — re-port, re-test, re-prove DeclCheck.checkReducePinPre_bridge, then delete this line
The body at `fe`, the environment without the opaque: the element guard, the
pin's own syntactic guards, the definitional comparison of the witness
against the pin, and the identity certificate. -/
def checkReducePinPre (mode : CheckMode) (fe : IFEnv) (c : NIdx)
    (value : EIdx) : AM Unit := do
  if ← reduceElemOk fe c then
    if ← reducePinGuard fe c then do
      let valA := value
      let pinA ← reduceDeclPin c
      let okPin ← isDefEqCore mode fe checkFuel 0 valA pinA
      if okPin then do
        let x ← reduceCertVar c
        let ax ← internE (.app valA x)
        let ok ← isDefEqCore mode fe checkFuel 1 ax x
        if ok then pure ()
        else fail (.internal
          "pinned compiler-trust opaque is not the identity")
      else fail (.notImplemented
        "unsupported compiler-trust opaque spelling")
    else fail (.notImplemented
      "unsupported compiler-trust opaque spelling (pin ground constants absent)")
  else fail (.notImplemented
    "unsupported compiler-trust opaque declaration")

/-- con-leche: ConLeche/Kernel/Checker.lean:798-833 checkReducePin
con-leche: ConLeche/Kernel/DeclCheck.lean:550-569 checkReducePinF
con-leche: ConLeche/Cached/ParsedC.lean:369-387 checkReducePinC
-- con-leche: CHANGED since 2605918c — re-port, re-test, re-prove DeclCheck.checkReducePin_bridge, then delete this line
The `Lean.reduceNat`/`Lean.reduceBool` gate, after the ordinary opaque check:
the stored constant carries the pinned type (at `fe2`, the environment with
it), then `checkReducePinPre` at `fe`.  The two guards short-circuit, as the
Rust's do.

**Deviation:** as `checkDivModPin`, `fe2` is `fe.overlay [ci]`, pushed for its
one read and popped. -/
def checkReducePin (mode : CheckMode) (fe : IFEnv) (ci : IConstantInfo) (c : NIdx)
    (value : EIdx) : AM IFEnv := do
  let prev := fe.idx[c]?
  let fe2 := fe.push ci
  let stored ← reduceStoredOk fe2 c
  let fe := (fe2.popTemp c prev).setFlags fe.natLit fe.strLit
  if stored then do
    checkReducePinPre mode fe c value
    pure fe
  else fail (.notImplemented
    "unsupported compiler-trust opaque declaration")

/-! ## The structural-`Nat` recurrence certification -/

/-- con-leche: ConLeche/Kernel/Checker.lean:103-112 certifyEqs — certify a list
of recurrence equations by definitional equality at depth `d` (the equations'
variables are `fvar 0` … `fvar (d - 1)`: two for the structural `Nat`
operations, three for the byte array operations). -/
def certifyEqs (mode : CheckMode) (fe : IFEnv) (d : Nat) :
    List (EIdx × EIdx) → AM Bool
  | [] => pure true
  | eq :: rest => do
    if ← isDefEqCore mode fe checkFuel d eq.1 eq.2 then
      certifyEqs mode fe d rest
    else pure false

/-- con-leche: none — `(natOpEquations 0 c).map fun eq => (substConst0 c v
eq.1, substConst0 c v eq.2)`, as an explicit list recursion. -/
def substConst0Pairs (n : NIdx) (r : EIdx) : List (EIdx × EIdx) → AM (List (EIdx × EIdx))
  | [] => pure []
  | (a, b) :: rest => do
    let a' ← substConst0 n r coreWalkFuel a
    let b' ← substConst0 n r coreWalkFuel b
    let rest' ← substConst0Pairs n r rest
    pure ((a', b') :: rest')

/-- con-leche: ConLeche/Kernel/Checker.lean:114-130 checkByteOp
con-leche: ConLeche/Kernel/DeclCheck.lean:335-346 checkByteOpF
The reads at `fe2`: `byteOpGuard` and `byteOpStoredOk`, then the stored value
(`none`: a guard failed, the decline).  A stored definition is what
`byteOpStoredOk` passed, so the value is there; the cited `byte array operation
not stored` is the internal error otherwise. -/
def checkByteOpAtFe2 (fe2 : IFEnv) (c : NIdx) : AM (Option EIdx) := do
  if !(← byteOpGuard fe2 c) then pure none
  else if !(← byteOpStoredOk fe2 c) then pure none
  else
    match defnValue fe2 c with
    | none => fail (.internal "byte array operation not stored")
    | some v => pure (some v)

/-- con-leche: ConLeche/Kernel/Checker.lean:114-130 checkByteOp — the decline of
a byte array operation's environment, naming the operation as the cited message
does (`({c})`, one of the three `byteOpNames`). -/
def byteOpEnvFail (c : NIdx) : AM Unit := do
  let sz ← byteArraySizeName
  let gt ← byteArrayGetAsNatName
  if c == sz then
    fail (.notImplemented "nonstandard byte array operation environment (ByteArray.size)")
  else if c == gt then
    fail (.notImplemented "nonstandard byte array operation environment (ByteArray.getAsNat!)")
  else
    fail (.notImplemented "nonstandard byte array operation environment (UInt8.ofNat)")

/-- con-leche: ConLeche/Kernel/Checker.lean:114-130 checkByteOp
con-leche: ConLeche/Kernel/DeclCheck.lean:335-346 checkByteOpF
The recurrences, substituted with the stored value, certified at `fe` at depth
3 (`certifyEqs`); a failure is the decline naming the operation. -/
def checkByteOpEqs (mode : CheckMode) (fe : IFEnv) (c : NIdx) (value2 : EIdx) :
    AM Unit := do
  let eqs ← byteOpEquations 0 c
  let seqs ← substConst0Pairs c value2 eqs
  if ← certifyEqs mode fe 3 seqs then pure ()
  else do
    let sz ← byteArraySizeName
    let gt ← byteArrayGetAsNatName
    if c == sz then
      fail (.notImplemented "nonstandard byte array operation (ByteArray.size)")
    else if c == gt then
      fail (.notImplemented "nonstandard byte array operation (ByteArray.getAsNat!)")
    else
      fail (.notImplemented "nonstandard byte array operation (UInt8.ofNat)")

/-- con-leche: ConLeche/Kernel/Checker.lean:114-130 checkByteOp
con-leche: ConLeche/Kernel/DeclCheck.lean:335-346 checkByteOpF
**A certified byte array operation's install check** (lean4#16917), in the
environment `fe` before it is stored and `fe2` after: the support constants its
recurrences read stored with their pinned types (`byteOpGuard`), the
operation's own type pinned (`byteOpStoredOk`), the projections its recurrences
read the expected ones in `fe` (`byteOpTowerOk`), and its recurrences
(`byteOpEquations`, three variables) holding by definitional equality in `fe`
with its self-references replaced by its value.  A nonstandard definition is
declined.

**Deviation** (as `checkStructuralNatPin`): the cited `fe2` is `fe.overlay
[ci]`, pushed for the reads at `fe2` and popped before the reads at `fe`; the
tower test, a pure read of `fe`, runs after the two at `fe2` it follows in the
cited `&&`. -/
def checkByteOp (mode : CheckMode) (fe : IFEnv) (ci : IConstantInfo) (c : NIdx) :
    AM IFEnv := do
  let prev := fe.idx[c]?
  let fe2 := fe.push ci
  let atFe2 ← checkByteOpAtFe2 fe2 c
  let fe := (fe2.popTemp c prev).setFlags fe.natLit fe.strLit
  match atFe2 with
  | none => byteOpEnvFail c
  | some value2 =>
    if !(← byteOpTowerOk fe c) then byteOpEnvFail c
    else checkByteOpEqs mode fe c value2
  pure fe

/-! ## The three value kinds' full checks -/

/-- con-leche: ConLeche/Kernel/Checker.lean:30-47 checkDefnVal
con-leche: ConLeche/Kernel/Checker.lean:49-78 checkThmVal
con-leche: ConLeche/Kernel/Checker.lean:80-102 checkOpaqueVal
con-leche: ConLeche/Cached/ParsedC.lean:37-54 checkDefnValCI
-- con-leche: CHANGED since 2605918c — re-port, re-test, re-prove DeclCheck.valueGuards_bridge, then delete this line
The value's syntactic guards the three value checks spell alike (no loose
bound variable, no free variable, declared universe parameters, resolving
constants), spelled once here. -/
def valueGuards (fe : IFEnv) (cv : IConstantVal) (value : EIdx) : AM Unit := do
  unless ← looseBVarsBoundedFast coreWalkFuel 0 value do
    fail (.invalid "loose bound variable in value")
  if ← hasFvarFast coreWalkFuel value then
    fail (.invalid "unexpected free variable in value")
  unless ← allLevelParamsDefined cv.levelParams value do
    fail (.invalid
      "undeclared universe parameter in value")
  unless ← constsResolveFFast fe value do
    fail (← unresolvedConstsErrorL fe.strLit s!"value of {← readName cv.name}" value)

/-- con-leche: ConLeche/Kernel/Checker.lean:30-47 checkDefnVal
con-leche: ConLeche/Cached/ParsedC.lean:37-54 checkDefnValCI
-- con-leche: CHANGED since 2605918c — re-port, re-test, re-prove DeclCheck.checkDefnVal_bridge, then delete this line
Check a `def` declaration's value against its checked constant, returning the
record to install, unpushed (the cached twin's shape: the caller certifies the
pinned operations against the environment with and without it, then pushes).
The reducibility hint is stored untouched: it steers only the lazy delta
unfolding order, never a verdict. -/
def checkDefnVal (mode : CheckMode) (fe : IFEnv) (cv : IConstantVal)
    (value : EIdx) (hint : ReducibilityHint) : AM IConstantInfo := do
  valueGuards fe cv value
  let vtype ← inferTypeCore mode fe checkFuel 0 value
  unless ← isDefEqCore mode fe checkFuel 0 vtype cv.type do
    fail (.invalid "type mismatch in definition")
  pure (.defnInfo cv value hint)

/-- con-leche: ConLeche/Kernel/Checker.lean:49-78 checkThmVal
con-leche: ConLeche/Cached/ParsedC.lean:56-76 checkThmValCI
-- con-leche: CHANGED since 2605918c — re-port, re-test, re-prove DeclCheck.checkThmVal_bridge, then delete this line
Check a `theorem` declaration's value against its checked constant (whose
type must additionally be a proposition), returning the record to install,
unpushed.  **A theorem is stored by its statement only**: the checked value is
a realizability witness, checked and then discarded.  The Rust splits off the
witness half (`check_thm_val_witness`). -/
def checkThmVal (mode : CheckMode) (fe : IFEnv) (cv : IConstantVal)
    (value : EIdx) : AM IConstantInfo := do
  let stype ← inferTypeCore mode fe checkFuel 0 cv.type
  let u ← ensureSortCore mode fe checkFuel 0 stype
  let z ← zeroLevel
  unless ← lvlEq? u z do
    fail (.invalid "type of theorem is not a proposition")
  valueGuards fe cv value
  let vtype ← inferTypeCore mode fe checkFuel 0 value
  unless ← isDefEqCore mode fe checkFuel 0 vtype cv.type do
    fail (.invalid "type mismatch in theorem")
  pure (.thmInfo cv)

/-- con-leche: ConLeche/Kernel/Checker.lean:80-102 checkOpaqueVal
con-leche: ConLeche/Cached/ParsedC.lean:78-94 checkOpaqueValCI
-- con-leche: CHANGED since 2605918c — re-port, re-test, re-prove DeclCheck.checkOpaqueVal_bridge, then delete this line
Check an `opaque` declaration's value against its checked constant: exactly
the theorem check without the is-a-proposition requirement, returning the
record to install, unpushed.  It is an `axiomInfo` — the checked value is a
realizability witness, consumed by the model extension and then discarded. -/
def checkOpaqueVal (mode : CheckMode) (fe : IFEnv) (cv : IConstantVal)
    (value : EIdx) : AM IConstantInfo := do
  valueGuards fe cv value
  let vtype ← inferTypeCore mode fe checkFuel 0 value
  unless ← isDefEqCore mode fe checkFuel 0 vtype cv.type do
    fail (.invalid "type mismatch in opaque")
  pure (.axiomInfo cv)

/-! ## The quotient records -/

/-- con-leche: ConLeche/Kernel/Checker.lean:24-28 installBasisDecl
con-leche: ConLeche/Kernel/DeclCheck.lean:304-308 installBasisDeclF
Install one pinned basis declaration (duplicate-checked), returning the
pushed index. -/
def installBasisDecl (fe : IFEnv) (ci : IConstantInfo) : AM IFEnv := do
  unless (fe.find? ci.name).isNone do
    fail (.invalid "duplicate declaration")
  pure (fe.push ci)

/-- con-leche: ConLeche/Kernel/Checker.lean:835-850 checkQuotRecord
con-leche: ConLeche/Cached/ParsedC.lean:96-106 checkQuotRecordC
**A quotient record's check and install**: compared with its slot's pin in
either form, the slots it needs stored, `Quot.sound` in the stored `Quot`'s
form, and installed at its own names in the form it declares.  A `quot` record
that matches neither form, or comes before the slots it needs, is rejected; a
`Quot.sound` that matches neither is declined (official accepts the soundness
axiom, an ordinary `axiom`, at any type). -/
def checkQuotRecord (fe : IFEnv) (k : QuotKind) (cv : IConstantVal) : AM IFEnv := do
  unless ← quotPinHit k cv do
    fail (match k with
      | .sound => .notImplemented "quotient soundness axiom mismatch"
      | _ => .invalid "quotient declaration mismatch")
  unless ← quotPredsOk fe k do
    fail (.invalid "quotient declaration before what it needs")
  unless ← quotFormOk fe k cv do
    fail (.invalid "Quot.sound's equation is at another universe than the stored Quot's type")
  installBasisDecl fe (← quotAt k cv)

end ConRon.Arena
