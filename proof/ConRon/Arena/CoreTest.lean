/-
# The `Core` twins, differentially (task #97 P2c)

**The module-level differential check**, the same shape `ExprOpsTest.lean`
uses one tier down and for the same reason (DESIGN §8.4, "correctness before
proofs"):

> build a tiny environment by hand as con-leche values, intern it into the
> arena, run the arena twin on handles, read the answer back with `denoteE`,
> and compare with con-leche's own `whnf` / `inferTypeCore` / `isDefEqCore`
> applied to the *denotations*.

The comparison is over the **whole outcome**: an `ok` must meet an `ok` at
the same term, and an error must meet an error of the same kind AND the same
message (`errEq` below).  So a check passes only if the two checkers agree
about what happened, not merely about whether something did — which is what
makes the failure cases (an unknown constant, an out-of-scope free variable,
a let whose value mismatches) real tests rather than "both sides threw".

**The environment is written ONCE**, as con-leche `ConstantInfo` values, and
the arena's is *derived* from it by `internConstantInfo`.  That is the same
discipline `ExprOpsTest.lean` applies to terms ("the expected side is
computed, never written out"): the two environments cannot drift, because
there is only one.

Nothing here is a proof and nothing here is an `#eval` print: every check is
kernel-reduced, so a disagreement is a build failure.
-/
module -- shake: keep-all (a `#guard` stores no constant shake can see)

public import ConRon.Arena.CoreIO
public import ConLeche.Kernel.TypeChecker
/- The `#guard`s below are EVALUATED, so the constants they name have to be
reachable from meta code too; a module needed at both levels is imported
twice. -/
meta import ConRon.Arena.CoreIO
meta import ConLeche.Kernel.TypeChecker

@[expose] public section

namespace ConRon.Arena

open ConLeche

/-! ## Interning a con-leche environment

The one direction the test needs: con-leche value ↦ arena handle.  These are
test scaffolding — the checker never goes this way (the parser interns from
the export's bytes) — so they carry `con-leche: none`. -/

/-- con-leche: none — intern a con-leche `Expr` into the arena, structurally.
Test scaffolding: the real parser interns from the export's bytes. -/
private def internExprT : ConLeche.Expr → AM EIdx
  | .bvar i => internE (.bvar i)
  | .fvar i ty => do
    let t ← internExprT ty
    internE (.fvar i t)
  | .sort u => do
    let l ← internLevel u
    internE (.sort l)
  | .const n us => do
    let hn ← internName n
    let hu ← internLevels us
    internE (.const hn hu)
  | .app f a => do
    let hf ← internExprT f
    let ha ← internExprT a
    internE (.app hf ha)
  | .lam ty b => do
    let ht ← internExprT ty
    let hb ← internExprT b
    internE (.lam ht hb)
  | .forallE ty b => do
    let ht ← internExprT ty
    let hb ← internExprT b
    internE (.forallE ht hb)
  | .letE ty v b => do
    let ht ← internExprT ty
    let hv ← internExprT v
    let hb ← internExprT b
    internE (.letE ht hv hb)
  | .lit l => internE (.lit l)
  | .proj s i e => do
    let hs ← internName s
    let he ← internExprT e
    internE (.proj hs i he)

/-- con-leche: none — intern a list of names. -/
private def internNameListT : List ConLeche.Name → AM (List NIdx)
  | [] => pure []
  | n :: ns => do
    let h ← internName n
    let hs ← internNameListT ns
    pure (h :: hs)

/-- con-leche: none — intern a list of expressions. -/
private def internExprList : List ConLeche.Expr → AM (List EIdx)
  | [] => pure []
  | e :: es => do
    let h ← internExprT e
    let hs ← internExprList es
    pure (h :: hs)

/-- con-leche: none — intern a list of levels, one handle each. -/
private def internLevelListT : List Level → AM (List LIdx)
  | [] => pure []
  | u :: us => do
    let h ← internLevel u
    let hs ← internLevelListT us
    pure (h :: hs)

/-- con-leche: none — intern a `ConstantVal`. -/
private def internCV (cv : ConstantVal) : AM IConstantVal := do
  let n ← internName cv.name
  let lps ← internNameListT cv.levelParams
  let ty ← internExprT cv.type
  pure ⟨n, lps, ty⟩

/-- con-leche: none — intern an `IndCaps`: its scalars (the fixture's member
and constructor lists are empty). -/
private def internCaps (c : IndCaps) : AM IIndCaps := do
  pure { eta := c.eta, nparams := c.nparams, nIdx := c.nIdx, neverZero := c.neverZero }

/-- con-leche: none — intern a `RecRuleFire`. -/
private def internFire : RecRuleFire → AM IRecRuleFire
  | .plain => pure .plain
  | .nested lvls pins => do
    let ls ← internLevelListT lvls
    let ps ← internExprList pins
    pure (.nested ls ps)
  | .levels lvls => do
    let ls ← internLevelListT lvls
    pure (.levels ls)

/-- con-leche: none — intern a `RecRule`. -/
private def internRule (rl : RecRule) : AM IRecRule := do
  let c ← internName rl.ctor
  let f ← internFire rl.fire
  let rhs ← internExprT rl.rhs
  pure { ctor := c, nfields := rl.nfields, fire := f, rhs := rhs }

/-- con-leche: none — intern a list of `RecRule`s. -/
private def internRules : List RecRule → AM (List IRecRule)
  | [] => pure []
  | r :: rs => do
    let h ← internRule r
    let hs ← internRules rs
    pure (h :: hs)

/-- con-leche: none — intern a `ConstantInfo`. -/
private def internCI : ConstantInfo → AM IConstantInfo
  | .axiomInfo cv => do pure (.axiomInfo (← internCV cv))
  | .defnInfo cv v h => do
    let icv ← internCV cv
    let iv ← internExprT v
    pure (.defnInfo icv iv h)
  | .thmInfo cv => do
    let icv ← internCV cv
    pure (.thmInfo icv)
  | .indInfo cv caps => do
    let icv ← internCV cv
    let ic ← internCaps caps
    pure (.indInfo icv ic)
  | .ctorInfo cv nP nF T => do
    let icv ← internCV cv
    pure (.ctorInfo icv nP nF (← internName T))
  | .recInfo cv mI rP isK rules => do
    let icv ← internCV cv
    let rs ← internRules rules
    pure (.recInfo icv mI rP isK rs)

/-- con-leche: none — intern a whole environment, newest first. -/
private def internConsts : List ConstantInfo → AM (List IConstantInfo)
  | [] => pure []
  | c :: cs => do
    let h ← internCI c
    let hs ← internConsts cs
    pure (h :: hs)

/-! ## The environment, written once

Six constants: the `Nat` literal trio at exactly the shapes
`natLitSupported` pins, a definition that unfolds to a literal, an axiom
that does not unfold, a proposition and two of its proofs (so proof
irrelevance has something to decide). -/

/-- con-leche: none — a fixture name, written as a con-leche value. -/
private def uAnon : ConLeche.Name := .anonymous
/-- con-leche: none — a fixture name, written as a con-leche value. -/
private def twoName : ConLeche.Name := uAnon.str "two"
/-- con-leche: none — a fixture name, written as a con-leche value. -/
private def axName : ConLeche.Name := uAnon.str "myax"
/-- con-leche: none — a fixture name, written as a con-leche value. -/
private def propName : ConLeche.Name := uAnon.str "P"
/-- con-leche: none — a fixture name, written as a con-leche value. -/
private def pfAName : ConLeche.Name := uAnon.str "pfA"
/-- con-leche: none — a fixture name, written as a con-leche value. -/
private def pfBName : ConLeche.Name := uAnon.str "pfB"

/-- con-leche: none — a fixture term, written as a con-leche value. -/
private def natTy : ConLeche.Expr := .const ConLeche.natName []
/-- con-leche: none — a fixture term, written as a con-leche value. -/
private def zeroE : ConLeche.Expr := .const ConLeche.natZeroName []
/-- con-leche: none — a fixture term, written as a con-leche value. -/
private def succE : ConLeche.Expr := .const ConLeche.natSuccName []
/-- con-leche: none — a fixture term, written as a con-leche value. -/
private def propE : ConLeche.Expr := .const propName []

/-- con-leche: none — the fixture environment, newest first (the order
`Env.find?` reads). -/
private def envCL : ConLeche.Env :=
  ⟨[ .axiomInfo ⟨pfBName, [], propE⟩,
     .axiomInfo ⟨pfAName, [], propE⟩,
     .axiomInfo ⟨propName, [], .sort .zero⟩,
     .axiomInfo ⟨axName, [], natTy⟩,
     .defnInfo ⟨twoName, [], natTy⟩ (.app succE (.app succE zeroE)) (.regular 1),
     .ctorInfo ⟨ConLeche.natSuccName, [], .forallE natTy natTy⟩ 0 1 ConLeche.natName,
     .ctorInfo ⟨ConLeche.natZeroName, [], natTy⟩ 0 0 ConLeche.natName,
     .indInfo ⟨ConLeche.natName, [], .sort (.succ .zero)⟩ {} ], []⟩

/-! ## The subject terms, written once

Every check below names one of these; the arena side is its interning and
the con-leche side is the value itself. -/

/-- con-leche: none — a subject term, written once as a con-leche value; the arena side is its interning. -/
private def tTwo : ConLeche.Expr := .const twoName []
/-- con-leche: none — a subject term, written once as a con-leche value; the arena side is its interning. -/
private def tAx : ConLeche.Expr := .const axName []
/-- con-leche: none — a subject term, written once as a con-leche value; the arena side is its interning. -/
private def tLit7 : ConLeche.Expr := .lit (.natVal 7)
/-- con-leche: none — a subject term, written once as a con-leche value; the arena side is its interning. -/
private def tLit3 : ConLeche.Expr := .lit (.natVal 3)
/-- con-leche: none — a subject term, written once as a con-leche value; the arena side is its interning. -/
private def tSucc3 : ConLeche.Expr := .app succE tLit3
/-- con-leche: none — a subject term, written once as a con-leche value; the arena side is its interning. -/
private def tIdNat : ConLeche.Expr := .lam natTy (.bvar 0)
/-- con-leche: none — a subject term, written once as a con-leche value; the arena side is its interning. -/
private def tBetaTwo : ConLeche.Expr := .app tIdNat tTwo
/-- con-leche: none — a subject term, written once as a con-leche value; the arena side is its interning. -/
private def tSuccLam : ConLeche.Expr := .lam natTy (.app succE (.bvar 0))
/-- con-leche: none — a subject term, written once as a con-leche value; the arena side is its interning. -/
private def tBetaSucc : ConLeche.Expr := .app tSuccLam tLit3
/-- con-leche: none — a subject term, written once as a con-leche value; the arena side is its interning. -/
private def tPiNat : ConLeche.Expr := .forallE natTy natTy
/-- con-leche: none — a subject term, written once as a con-leche value; the arena side is its interning. -/
private def tSort0 : ConLeche.Expr := .sort .zero
/-- con-leche: none — a subject term, written once as a con-leche value; the arena side is its interning. -/
private def tSort1 : ConLeche.Expr := .sort (.succ .zero)
/-- con-leche: none — a subject term, written once as a con-leche value; the arena side is its interning. -/
private def tFv0 : ConLeche.Expr := .fvar 0 natTy
/-- con-leche: none — a subject term, written once as a con-leche value; the arena side is its interning. -/
private def tPfA : ConLeche.Expr := .const pfAName []
/-- con-leche: none — a subject term, written once as a con-leche value; the arena side is its interning. -/
private def tPfB : ConLeche.Expr := .const pfBName []
/-- con-leche: none — a subject term, written once as a con-leche value; the arena side is its interning. -/
private def tIdProp : ConLeche.Expr := .lam propE (.bvar 0)
/-- con-leche: none — a subject term, written once as a con-leche value; the arena side is its interning. -/
private def tUnknown : ConLeche.Expr := .const (uAnon.str "nope") []
/-- con-leche: none — a subject term, written once as a con-leche value; the arena side is its interning. -/
private def tLetTwo : ConLeche.Expr := .letE natTy tTwo (.bvar 0)
/-- con-leche: none — a subject term, written once as a con-leche value; the arena side is its interning. -/
private def tLetBad : ConLeche.Expr := .letE natTy tSort0 (.bvar 0)
/-- con-leche: none — a subject term, written once as a con-leche value; the arena side is its interning. -/
private def tAppAx : ConLeche.Expr := .app tIdNat tAx
/-- con-leche: none — a subject term, written once as a con-leche value; the arena side is its interning. -/
private def tPiPi : ConLeche.Expr := .forallE natTy tPiNat
/-- con-leche: none — a subject term, written once as a con-leche value; the
arena side is its interning.  A THREE-binder ∀ and a TWO-binder λ, so that the
telescope loops of tasks #97-P6-11 and #97-P6-12 are compared against
con-leche's chained bodies at a depth the single-binder subjects cannot
reach. -/
private def tPi3 : ConLeche.Expr :=
  .forallE natTy (.forallE natTy (.forallE natTy natTy))
/-- con-leche: none — a subject term, written once as a con-leche value; the arena side is its interning. -/
private def tLam2 : ConLeche.Expr :=
  .lam natTy (.lam natTy (.app succE (.bvar 1)))
/-- con-leche: none — a subject term, written once as a con-leche value; the
arena side is its interning.  A TWO-argument β redex, which is what task
#97-P6-9's `betaPeel` peels in one group. -/
private def tBeta2 : ConLeche.Expr := .app (.app tLam2 tLit3) tTwo

/-! ## The fixture: the environment and the subjects, interned -/

/-- con-leche: none — the handles the checks name. -/
private structure Fx where
  fe : IFEnv
  two : EIdx
  ax : EIdx
  lit7 : EIdx
  lit3 : EIdx
  succ3 : EIdx
  idNat : EIdx
  betaTwo : EIdx
  succLam : EIdx
  betaSucc : EIdx
  piNat : EIdx
  sort0 : EIdx
  sort1 : EIdx
  fv0 : EIdx
  pfA : EIdx
  pfB : EIdx
  idProp : EIdx
  unknown : EIdx
  letTwo : EIdx
  letBad : EIdx
  appAx : EIdx
  piPi : EIdx
  nat : EIdx
  zero : EIdx
  pi3 : EIdx
  lam2 : EIdx
  beta2 : EIdx

private instance : Inhabited IFEnv := ⟨⟨IEnv.empty, ∅, {}, ∅, false, false⟩⟩
private instance : Inhabited Fx := ⟨⟨default, default, default, default, default,
  default, default, default, default, default, default, default, default,
  default, default, default, default, default, default, default, default,
  default, default, default, default, default, default⟩⟩

/-- con-leche: none — build the arena fixture: intern the environment, index
it, and intern every subject term. -/
private def buildFx : AM Fx := do
  let cs ← internConsts envCL.consts
  let fe ← mkIFEnvLits ⟨cs, []⟩
  let two ← internExprT tTwo
  let ax ← internExprT tAx
  let lit7 ← internExprT tLit7
  let lit3 ← internExprT tLit3
  let succ3 ← internExprT tSucc3
  let idNat ← internExprT tIdNat
  let betaTwo ← internExprT tBetaTwo
  let succLam ← internExprT tSuccLam
  let betaSucc ← internExprT tBetaSucc
  let piNat ← internExprT tPiNat
  let sort0 ← internExprT tSort0
  let sort1 ← internExprT tSort1
  let fv0 ← internExprT tFv0
  let pfA ← internExprT tPfA
  let pfB ← internExprT tPfB
  let idProp ← internExprT tIdProp
  let unknown ← internExprT tUnknown
  let letTwo ← internExprT tLetTwo
  let letBad ← internExprT tLetBad
  let appAx ← internExprT tAppAx
  let piPi ← internExprT tPiPi
  let nat ← internExprT natTy
  let zero ← internExprT zeroE
  let pi3 ← internExprT tPi3
  let lam2 ← internExprT tLam2
  let beta2 ← internExprT tBeta2
  pure ⟨fe, two, ax, lit7, lit3, succ3, idNat, betaTwo, succLam, betaSucc,
    piNat, sort0, sort1, fv0, pfA, pfB, idProp, unknown, letTwo, letBad,
    appAx, piPi, nat, zero, pi3, lam2, beta2⟩

/-- con-leche: none — the fixture, built once; every check reads its state. -/
private def fxE : Except CheckError (Fx × AState) :=
  (do internReservedPins; buildFx).run (AState.init EStore.empty)

/- The fixture built without a `Native` or an internal error. -/
#guard fxE.toOption.isSome

/-- con-leche: none — the fixture, built once; every check reads its state. -/
private def FX : Fx := (fxE.toOption.map (·.1)).getD default
/-- con-leche: none — the fixture, built once; every check reads its state. -/
private def S0 : AState := (fxE.toOption.map (·.2)).getD (AState.init EStore.empty)

/-! ## The fixture denotes what it should

The one place a con-leche value is compared against a handle by hand;
everything after this compares the arena against con-leche's own functions,
which is only meaningful because these hold. -/

#guard denoteE S0.store FX.two == some tTwo
#guard denoteE S0.store FX.betaTwo == some tBetaTwo
#guard denoteE S0.store FX.piPi == some tPiPi
#guard denoteE S0.store FX.letBad == some tLetBad
#guard denoteE S0.store FX.idProp == some tIdProp
#guard denoteE S0.store FX.succ3 == some tSucc3
#guard FX.fe.env.consts.length == 8
#guard (FX.fe.find? (FX.fe.env.consts.getD 0 default).name).isSome

/-! ## The mode, the fuel, and the outcome comparison -/

/-- con-leche: none — the mode every check runs at: `.verified`, the lane the
bridge is stated at. -/
private def MU : CheckMode := .verified

/-- con-leche: none — con-leche's configuration at that mode, and at the default maximum `Nat` size,
which is the fixture's too. -/
private def CU : CoreConfig := { mode := MU }

/-- con-leche: none — the knot fuel and the ambient depth.  The fixture's
deepest reduction is a handful of knot levels; 60 is a comfortable margin,
and a smaller number than `checkFuel` keeps the kernel reduction of these
`#guard`s cheap. -/
private def F : Nat := 60

/-- con-leche: none — the arena's error against con-leche's: same
constructor, same message.  The arena's fourth constructor (`native`) has no
con-leche counterpart and never matches, which is right: a `Native` claims
nothing. -/
private def errEq : CheckError → ConLeche.CheckError → Bool
  | .notImplemented a, .notImplemented b => a == b
  | .invalid a, .invalid b => a == b
  | .internal a, .internal b => a == b
  | _, _ => false

/-- con-leche: none — an `EIdx`-valued entry point against con-leche's
`Expr`-valued one, over the WHOLE outcome. -/
private def chkE (c : AM EIdx) (expect : ConLeche.CheckM ConLeche.Expr) : Bool :=
  match c.run S0, expect with
  | .ok (r, s'), .ok e => denoteE s'.store r == some e
  | .error a, .error b => errEq a b
  | _, _ => false

/-- con-leche: none — `chkE` comparing the error CONSTRUCTOR only, for a
failure whose message the twin no longer spells like con-leche: the unknown
constant's name is not read back since task #97-P5-Core round 4 (the port
does not read it, and messages are never compared, DESIGN §3.1). -/
private def chkEKind (c : AM EIdx) (expect : ConLeche.CheckM ConLeche.Expr) : Bool :=
  match c.run S0, expect with
  | .ok (r, s'), .ok e => denoteE s'.store r == some e
  | .error (.notImplemented _), .error (.notImplemented _) => true
  | .error (.invalid _), .error (.invalid _) => true
  | .error (.internal _), .error (.internal _) => true
  | _, _ => false

/-- con-leche: none — a `Bool`-valued entry point (definitional equality)
against con-leche's, over the whole outcome. -/
private def chkB (c : AM Bool) (expect : ConLeche.CheckM Bool) : Bool :=
  match c.run S0, expect with
  | .ok (r, _), .ok e => r == e
  | .error a, .error b => errEq a b
  | _, _ => false

/-! ## What the checks are actually seeing

`chkE` passes when the two checkers AGREE, and two agreeing errors agree.
So the differential alone cannot tell "both reduce to `2`" from "both throw":
these seven lines pin the positive outcomes by hand, on both sides, which is
what makes the thirty-odd differential lines below evidence of something. -/

/-- con-leche: none — con-leche's outcome is this expression (`CheckError`
derives only `Repr`, so the `Except` has no `BEq` to compare with). -/
private def okE : ConLeche.CheckM ConLeche.Expr → ConLeche.Expr → Bool
  | .ok a, e => a == e
  | .error _, _ => false

/-- con-leche: none — con-leche's outcome is this verdict. -/
private def okB : ConLeche.CheckM Bool → Bool → Bool
  | .ok a, b => a == b
  | .error _, _ => false

#guard okE (ConLeche.whnf CU false envCL 0 tTwo) (.lit (.natVal 2))
#guard okE (ConLeche.whnf CU false envCL 0 tBetaSucc) (.lit (.natVal 4))
#guard okE (ConLeche.inferTypeCore CU false envCL 0 tLit7) natTy
#guard okE (ConLeche.inferTypeCore CU false envCL 0 tIdNat) tPiNat
#guard okB (ConLeche.isDefEqCore CU false envCL 0 tPfA tPfB) true
#guard okB (ConLeche.isDefEqCore CU false envCL 0 tTwo tLit7) false
#guard okE (ConLeche.inferTypeCore CU false envCL 0 tLetTwo) natTy

/-! ## `whnf` — twelve subjects

Each line is "the arena's `whnf` and con-leche's `whnf` agree on this term",
with the con-leche side computed from the denotation. -/

#guard chkE (whnf MU FX.fe F 0 FX.two) (ConLeche.whnf CU false envCL 0 tTwo)
#guard chkE (whnf MU FX.fe F 0 FX.ax) (ConLeche.whnf CU false envCL 0 tAx)
#guard chkE (whnf MU FX.fe F 0 FX.lit7) (ConLeche.whnf CU false envCL 0 tLit7)
#guard chkE (whnf MU FX.fe F 0 FX.succ3) (ConLeche.whnf CU false envCL 0 tSucc3)
#guard chkE (whnf MU FX.fe F 0 FX.betaTwo) (ConLeche.whnf CU false envCL 0 tBetaTwo)
#guard chkE (whnf MU FX.fe F 0 FX.betaSucc) (ConLeche.whnf CU false envCL 0 tBetaSucc)
#guard chkE (whnf MU FX.fe F 0 FX.piNat) (ConLeche.whnf CU false envCL 0 tPiNat)
#guard chkE (whnf MU FX.fe F 0 FX.sort0) (ConLeche.whnf CU false envCL 0 tSort0)
#guard chkE (whnf MU FX.fe F 1 FX.fv0) (ConLeche.whnf CU false envCL 1 tFv0)
#guard chkE (whnf MU FX.fe F 0 FX.idNat) (ConLeche.whnf CU false envCL 0 tIdNat)
#guard chkE (whnf MU FX.fe F 0 FX.appAx) (ConLeche.whnf CU false envCL 0 tAppAx)
#guard chkE (whnf MU FX.fe F 0 FX.nat) (ConLeche.whnf CU false envCL 0 natTy)

/-! ## `whnfCore` — the delta-free head normal form

The same subjects: `whnfCore` must NOT unfold `two`, where `whnf` does. -/

#guard chkE ((pureFnsA MU false FX.fe F).whnfCore false 0 FX.two) (ConLeche.whnfCore CU false envCL 0 tTwo)
#guard chkE ((pureFnsA MU false FX.fe F).whnfCore false 0 FX.betaTwo)
  (ConLeche.whnfCore CU false envCL 0 tBetaTwo)
#guard chkE ((pureFnsA MU false FX.fe F).whnfCore false 0 FX.succ3)
  (ConLeche.whnfCore CU false envCL 0 tSucc3)
#guard chkE ((pureFnsA MU false FX.fe F).whnfCore false 0 FX.piPi) (ConLeche.whnfCore CU false envCL 0 tPiPi)

/-! ## `infer` — twelve subjects, the last two failures -/

#guard chkE (inferTypeCore MU FX.fe F 0 FX.sort0)
  (ConLeche.inferTypeCore CU false envCL 0 tSort0)
#guard chkE (inferTypeCore MU FX.fe F 0 FX.sort1)
  (ConLeche.inferTypeCore CU false envCL 0 tSort1)
#guard chkE (inferTypeCore MU FX.fe F 0 FX.lit7)
  (ConLeche.inferTypeCore CU false envCL 0 tLit7)
#guard chkE (inferTypeCore MU FX.fe F 0 FX.two)
  (ConLeche.inferTypeCore CU false envCL 0 tTwo)
#guard chkE (inferTypeCore MU FX.fe F 0 FX.ax)
  (ConLeche.inferTypeCore CU false envCL 0 tAx)
#guard chkE (inferTypeCore MU FX.fe F 0 FX.pfA)
  (ConLeche.inferTypeCore CU false envCL 0 tPfA)
#guard chkE (inferTypeCore MU FX.fe F 0 FX.succ3)
  (ConLeche.inferTypeCore CU false envCL 0 tSucc3)
#guard chkE (inferTypeCore MU FX.fe F 0 FX.idNat)
  (ConLeche.inferTypeCore CU false envCL 0 tIdNat)
#guard chkE (inferTypeCore MU FX.fe F 0 FX.piNat)
  (ConLeche.inferTypeCore CU false envCL 0 tPiNat)
#guard chkE (inferTypeCore MU FX.fe F 1 FX.fv0)
  (ConLeche.inferTypeCore CU false envCL 1 tFv0)
-- the two failure shapes: an unknown constant, and an out-of-scope `fvar`
#guard chkEKind (inferTypeCore MU FX.fe F 0 FX.unknown)
  (ConLeche.inferTypeCore CU false envCL 0 tUnknown)
#guard chkE (inferTypeCore MU FX.fe F 0 FX.fv0)
  (ConLeche.inferTypeCore CU false envCL 0 tFv0)

/-! ## `inferIO` — the io grade, under its own memo

A hit in the io table must never serve a full-`infer` query and vice versa;
what this checks is the weaker, necessary condition — the two grades agree on
the fixture, which they must at `.verified`. -/

#guard chkE ((pureFnsA MU false FX.fe F).inferIO 0 FX.two)
  (ConLeche.inferTypeIO CU false envCL 0 tTwo)
#guard chkE ((pureFnsA MU false FX.fe F).inferIO 0 FX.idNat)
  (ConLeche.inferTypeIO CU false envCL 0 tIdNat)
#guard chkE ((pureFnsA MU false FX.fe F).inferIO 0 FX.succ3)
  (ConLeche.inferTypeIO CU false envCL 0 tSucc3)

/-! ## `defeq` — twelve pairs, both verdicts -/

#guard chkB (isDefEqCore MU FX.fe F 0 FX.two FX.two)
  (ConLeche.isDefEqCore CU false envCL 0 tTwo tTwo)
#guard chkB (isDefEqCore MU FX.fe F 0 FX.two FX.lit7)
  (ConLeche.isDefEqCore CU false envCL 0 tTwo tLit7)
#guard chkB (isDefEqCore MU FX.fe F 0 FX.zero FX.zero)
  (ConLeche.isDefEqCore CU false envCL 0 zeroE zeroE)
#guard chkB (isDefEqCore MU FX.fe F 0 FX.pfA FX.pfB)
  (ConLeche.isDefEqCore CU false envCL 0 tPfA tPfB)
#guard chkB (isDefEqCore MU FX.fe F 0 FX.pfA FX.pfA)
  (ConLeche.isDefEqCore CU false envCL 0 tPfA tPfA)
#guard chkB (isDefEqCore MU FX.fe F 0 FX.sort0 FX.sort1)
  (ConLeche.isDefEqCore CU false envCL 0 tSort0 tSort1)
#guard chkB (isDefEqCore MU FX.fe F 0 FX.sort0 FX.sort0)
  (ConLeche.isDefEqCore CU false envCL 0 tSort0 tSort0)
#guard chkB (isDefEqCore MU FX.fe F 0 FX.idNat FX.idNat)
  (ConLeche.isDefEqCore CU false envCL 0 tIdNat tIdNat)
#guard chkB (isDefEqCore MU FX.fe F 0 FX.piNat FX.piNat)
  (ConLeche.isDefEqCore CU false envCL 0 tPiNat tPiNat)
#guard chkB (isDefEqCore MU FX.fe F 0 FX.ax FX.two)
  (ConLeche.isDefEqCore CU false envCL 0 tAx tTwo)
#guard chkB (isDefEqCore MU FX.fe F 0 FX.betaTwo FX.succ3)
  (ConLeche.isDefEqCore CU false envCL 0 tBetaTwo tSucc3)
#guard chkB (isDefEqCore MU FX.fe F 0 FX.nat FX.sort0)
  (ConLeche.isDefEqCore CU false envCL 0 natTy tSort0)

/-! ## `let` — official's `infer_let` (con-leche's task #342), and `whnf`'s ζ

A let whose value fits its type infers its body at the value; a let whose
value does not is rejected; `whnfCore` reduces the `let`. -/

#guard chkE (inferTypeCore MU FX.fe F 0 FX.letTwo)
  (ConLeche.inferTypeCore CU false envCL 0 tLetTwo)
#guard chkE (inferTypeCore MU FX.fe F 0 FX.letBad)
  (ConLeche.inferTypeCore CU false envCL 0 tLetBad)
#guard chkE ((pureFnsA MU false FX.fe F).inferIO 0 FX.letTwo)
  (ConLeche.inferTypeIO CU false envCL 0 tLetTwo)
#guard chkE ((pureFnsA MU false FX.fe F).whnfCore false 0 FX.letTwo)
  (ConLeche.whnfCore CU false envCL 0 tLetTwo)
#guard chkE (whnf MU FX.fe F 0 FX.letTwo) (ConLeche.whnf CU false envCL 0 tLetTwo)

/-! ## The batched walks, against con-leche's own chained bodies

Task #97-LC.  Each of the four binder-telescope loops (tasks #97-P6-11 and
#97-P6-12), the two application spines and the batched β and defeq descents
(tasks #97-P6-9 and #97-P6-14) is exercised here on a subject at depth ≥ 2, so
that a clause the single-binder subjects above cannot reach is still compared
against `ConLeche`'s chained body on the denotation. -/

-- `inferPis` / `inferPisOut`'s `imax` fold, three binders deep
#guard chkE (inferTypeCore MU FX.fe F 0 FX.pi3)
  (ConLeche.inferTypeCore CU false envCL 0 tPi3)
-- `inferLams` / `inferLamsLeaf` / `inferLamsOut`, two binders deep
#guard chkE (inferTypeCore MU FX.fe F 0 FX.lam2)
  (ConLeche.inferTypeCore CU false envCL 0 tLam2)
-- `whnfApp` / `betaPeel`: a two-argument β redex peeled in ONE group
#guard chkE ((pureFnsA MU false FX.fe F).whnfCore false 0 FX.beta2)
  (ConLeche.whnfCore CU false envCL 0 tBeta2)
#guard chkE (whnf MU FX.fe F 0 FX.beta2) (ConLeche.whnf CU false envCL 0 tBeta2)
-- `inferApp` / `inferSpine`: the same spine, inferred head-first
#guard chkE (inferTypeCore MU FX.fe F 0 FX.beta2)
  (ConLeche.inferTypeCore CU false envCL 0 tBeta2)
#guard chkE ((pureFnsA MU false FX.fe F).inferIO 0 FX.beta2)
  (ConLeche.inferTypeIO CU false envCL 0 tBeta2)
-- `defeqBinders` (∀ and λ): two telescopes descended together
#guard chkB (isDefEqCore MU FX.fe F 0 FX.pi3 FX.pi3)
  (ConLeche.isDefEqCore CU false envCL 0 tPi3 tPi3)
#guard chkB (isDefEqCore MU FX.fe F 0 FX.pi3 FX.piPi)
  (ConLeche.isDefEqCore CU false envCL 0 tPi3 tPiPi)
#guard chkB (isDefEqCore MU FX.fe F 0 FX.lam2 FX.lam2)
  (ConLeche.isDefEqCore CU false envCL 0 tLam2 tLam2)
#guard chkB (isDefEqCore MU FX.fe F 0 FX.lam2 FX.idNat)
  (ConLeche.isDefEqCore CU false envCL 0 tLam2 tIdNat)

/-! ## `ensureSort` -/

/-- con-leche: none — an `LIdx`-valued entry point against con-leche's
`Level`-valued one. -/
private def chkL (c : AM LIdx) (expect : ConLeche.CheckM Level) : Bool :=
  match c.run S0, expect with
  | .ok (r, s'), .ok u => denoteL s'.store.ls r == some u
  | .error a, .error b => errEq a b
  | _, _ => false

#guard chkL (ensureSortCore MU FX.fe F 0 FX.nat)
  (ConLeche.ensureSortCore CU false envCL 0 natTy)
#guard chkL (ensureSortCore MU FX.fe F 0 FX.sort0)
  (ConLeche.ensureSortCore CU false envCL 0 tSort0)
#guard chkL (ensureSortCore MU FX.fe F 0 FX.two)
  (ConLeche.ensureSortCore CU false envCL 0 tTwo)

/-! ## The memo: the second call hits, and answers identically

The entry-point memos are the reason this tier exists, so they get their own
checks: after one `whnf`, the state's table carries the entry; a second call
returns the SAME HANDLE; and the two infer grades keep two tables (a `whnf`
never populates `inferC`). -/

/-- con-leche: none — run a computation from the fixture state and read a
`Bool` out of it. -/
private def runB (c : AM Bool) : Bool :=
  match c.run S0 with
  | .ok (r, _) => r
  | .error _ => false

/- The `whnf` table is empty before the first call and carries the subject
afterwards. -/
#guard runB (do
  let before := (← get).caches.whnfC.contains FX.two
  let _ ← whnf MU FX.fe F 0 FX.two
  let after := (← get).caches.whnfC.contains FX.two
  pure (!before && after))

/- The second call returns the same handle as the first. -/
#guard runB (do
  let r₁ ← whnf MU FX.fe F 0 FX.two
  let r₂ ← whnf MU FX.fe F 0 FX.two
  pure (r₁ == r₂))

/- …and the second call is a HIT: it is answered from the table, so running
it against a state whose table was filled by hand gives that entry back. -/
#guard runB (do
  let _ ← whnf MU FX.fe F 0 FX.two
  match (← get).caches.whnfC[FX.two]? with
  | some r => do
    let r₂ ← whnf MU FX.fe F 0 FX.two
    pure (r == r₂)
  | none => pure false)

/- A `whnf` run populates `whnfC`, never the infer tables; a β step's key
lands in `whnfCoreC` (con-leche's task #572: the stored arms only — `two` is
an easy case of `whnfCore`, stored nowhere). -/
#guard runB (do
  let _ ← whnf MU FX.fe F 0 FX.two
  let _ ← whnf MU FX.fe F 0 FX.betaTwo
  let s ← get
  pure (s.caches.whnfC.size > 0 && s.caches.whnfCoreC.size > 0 &&
    s.caches.inferC.size == 0))

/- A full-grade `infer` populates `inferC`; the io grade populates
`inferIOC`, and an io hit never lands in `inferC` (DESIGN §8.3, lesson 9). -/
#guard runB (do
  let _ ← inferTypeCore MU FX.fe F 0 FX.succ3
  let s ← get
  pure (s.caches.inferC.size > 0))

#guard runB (do
  let _ ← (pureFnsA MU false FX.fe F).inferIO 0 FX.succ3
  let s ← get
  pure (s.caches.inferIOC.size > 0))

/- The `defeq` table stores the verdict at the ordered pair, both signs: a
`false` answer is memoized too, and answers the same query again. -/
#guard runB (do
  let r₁ ← isDefEqCore MU FX.fe F 0 FX.two FX.lit7
  let hit := (← get).caches.defeqC[(FX.two, FX.lit7)]?
  let r₂ ← isDefEqCore MU FX.fe F 0 FX.two FX.lit7
  pure (hit == some r₁ && r₁ == r₂ && r₁ == false))

/-! ## The per-declaration bracket

`enterScratch` opens the scratch tier; `dropScratch` closes it, drops the
caches whole (con-leche's `flushC`, `Cached/StateC.lean:394-400` — task #97f
replaced DESIGN §8.3's survivor policy with it, and §8.3 is amended) and
truncates the scratch tier of the store. -/

/- The caches go whole, persistent rows included: `dropScratch` is `flushC`. -/
#guard runB (do
  let _ ← whnf MU FX.fe F 0 FX.two
  let before := (← get).caches.whnfC.size
  enterScratch
  dropScratch
  let after := (← get).caches.whnfC.size
  pure (before > 0 && after == 0))

/- And a row whose VALUE is a scratch handle certainly goes: this is the one
the bracket must not leave behind, because the handle it names is about to be
reused by the next declaration. -/
-- (The subject is a scratch APPLICATION, not a scratch literal: since task
-- #97-P6-7's stuck-tag lever the knot answers a `lit` off the handle's tag
-- and never writes the memo at all, which is the point of that lever.)
#guard runB (do
  enterScratch
  let l ← internE (.lit (.natVal 123456))
  let h ← internE (.app FX.ax l)
  let _ ← whnf MU FX.fe F 0 h
  let inside := (← get).caches.whnfC.contains h
  let scratch := !h.isPersistent
  dropScratch
  let after := (← get).caches.whnfC.contains h
  pure (inside && scratch && !after))

/-! ## Operations on literals and the loops

con-leche's `CheckerIOTests.lean` (`MajorConversion`, `LoopRuleFurther`): a literal over the maximum size is
refused where it becomes a constructor, and an operation on literals at the head of a loop's rule is not
computed there, because the loop's result may be applied to further arguments. -/

section Literals

/-- con-leche: none — `x` at the empty store's reserved names, with the maximum size `limit` and the
loops evaluated partially or not. -/
private def runLit {α : Type} (limit : Nat) (loops : Bool) (x : AM α) : Except CheckError (α × AState) :=
  (do
    internReservedPins
    modify fun (s : AState) => { s with pins := { s.pins with maxNatSize := limit, loopPartialEval := loops } }
    x).run (AState.init EStore.empty)

/-- con-leche: none — an environment that stores the literal support. -/
private def litCL : ConLeche.Env :=
  ⟨[ .axiomInfo ⟨ConLeche.natName, [], .sort .zero⟩, .axiomInfo ⟨ConLeche.natZeroName, [], .sort .zero⟩,
     .axiomInfo ⟨ConLeche.natSuccName, [], .sort .zero⟩ ], []⟩

/-- con-leche: none — the twin converts the literal `n` as con-leche's specification does. -/
private def convAgrees (limit n : Nat) : Bool :=
  let e : ConLeche.Expr := .lit (.natVal n)
  let run := runLit limit true do
    let fe ← mkIFEnvLits ⟨← internConsts litCL.consts, []⟩
    litToCtorIfNat fe (← internExprT e)
  match run, ConLeche.natMajorToCtor { maxNatSize := limit } litCL e with
  | .ok (r, s), .ok v => denoteE s.store r == some v
  | .error a, .error b => errEq a b
  | _, _ => false

#guard [0, 1, 2 ^ 64 - 1, 2 ^ 64, 2 ^ 130].all fun n => [8, 16, 24, 134217728].all (convAgrees · n)

/-- con-leche: none — `refuseBigMajor` alone accepts the literal `n`. -/
private def majorOk (limit n : Nat) : Bool :=
  (runLit limit true do
    let fe ← mkIFEnvLits ⟨← internConsts litCL.consts, []⟩
    refuseBigMajor fe (← internExprT (.lit (.natVal n)))).toOption.isSome

#guard majorOk 8 (2 ^ 64 - 1)
#guard !majorOk 8 (2 ^ 64)
#guard majorOk 16 (2 ^ 64)

/-- con-leche: none — `f` applied to `as`. -/
private def appsT (f : ConLeche.Expr) (as : List ConLeche.Expr) : ConLeche.Expr := as.foldl .app f

/-- con-leche: none — a literal. -/
private def numT (n : Nat) : ConLeche.Expr := .lit (.natVal n)

/-- con-leche: none — `Nat.rec` at a constant motive; `s` is the step under its two variables. -/
private def natRecT (z s m : ConLeche.Expr) : ConLeche.Expr :=
  appsT (.const (ConLeche.natName.str "rec") [.succ .zero])
    [.lam natTy natTy, z, .lam natTy (.lam natTy s), m]

/-- con-leche: none — the basis of `Nat`, never a proposition as an install finds it (a loop over it is
specialised only then), and a `Nat.mul` by recursion on its second argument. -/
private def mulCL : ConLeche.Env :=
  ⟨.defnInfo ⟨ConLeche.natMulName, [], .forallE natTy (.forallE natTy natTy)⟩
      (.lam natTy (.lam natTy (natRecT zeroE (.bvar 0) (.bvar 0)))) .abbrev ::
    ConLeche.natBasis.map fun
      | .indInfo cv caps => .indInfo cv { caps with neverZero := true }
      | c => c, []⟩

/-- con-leche: none — an operation that is refused when it is computed. -/
private def refusedT : ConLeche.Expr := appsT (.const ConLeche.natPowName []) [numT 2, numT (2 ^ 40)]

/-- con-leche: none — a loop of three rounds that returns `z`. -/
private def loopT (z : ConLeche.Expr) : ConLeche.Expr := natRecT z (.bvar 0) (numT 3)

/-- con-leche: none — the twin's `whnf` with the loops on and off answers as con-leche's specification
does, whose answer is `v` (`none`: refused); and a loop was specialised where they are on. -/
private def loopAnswers (e : ConLeche.Expr) (v : Option ConLeche.Expr) : Bool :=
  let spec := ConLeche.whnf {} false mulCL 0 e
  [false, true].all fun on =>
    let run := runLit maxNatSizeDefault on do
      let fe ← mkIFEnvLits ⟨← internConsts mulCL.consts, []⟩
      let r ← whnf MU fe F 0 (← internExprT e)
      pure (r, ← hasSpecs)
    match run, spec, v with
    | .ok ((r, specs), s), .ok w, some v => denoteE s.store r == some w && w == v && specs == on
    | .error a, .error b, none => errEq a b
    | _, _, _ => false

#guard loopAnswers (loopT (numT 5)) (some (numT 5))
-- the operation has a further argument, seen by the loop or not: it is unfolded, never computed
#guard loopAnswers (.app (loopT (appsT (.const ConLeche.natMulName []) [refusedT, numT 0])) (numT 7))
  (some (.app zeroE (numT 7)))
#guard loopAnswers
  (.app (.letE natTy (numT 1) (loopT (appsT (.const ConLeche.natMulName []) [refusedT, numT 0]))) (numT 7))
  (some (.app zeroE (numT 7)))
-- without it the operation is computed, and refused
#guard loopAnswers (loopT (appsT (.const ConLeche.natMulName []) [refusedT, numT 0])) none

/-- con-leche: none — the loop with the refused operation at its exit, run twice at different further
arguments: its answers, and after each run whether the exit's rule has been normalised. -/
private def exitTwice : Except CheckError (List (EIdx × Bool)) :=
  (·.1) <$> runLit maxNatSizeDefault true do
    let fe ← mkIFEnvLits ⟨← internConsts mulCL.consts, []⟩
    let zero ← internName ConLeche.natZeroName
    [7, 8].mapM fun n => do
      let e := .app (loopT (appsT (.const ConLeche.natMulName []) [refusedT, numT 0])) (numT n)
      let w ← whnf MU fe F 0 (← internExprT e)
      unless w == (← internExprT (.app zeroE (numT n))) do fail (.internal "exitTwice")
      pure (w, (← ruleCProbe (0, zero, 1)).isSome)

-- the exit fires once in a run: as it is stored in the first, normalised in the second
#guard (exitTwice.toOption.map (·.map (·.2))) == some [false, true]

/-- con-leche: none — a loop from the outer loop's result `#ih` on, by recursion on `m`. -/
private def innerT (ih : Nat) (m : ConLeche.Expr) : ConLeche.Expr := natRecT (.bvar ih) (.bvar 0) m

/-- con-leche: none — the rule for `Nat.succ` that the loop with the given step prepares has the inner loop
at the constructor's field `#0`. -/
private def majorKept (step : ConLeche.Expr) : Bool :=
  let run := runLit maxNatSizeDefault true do
    let fe ← mkIFEnvLits ⟨← internConsts mulCL.consts, []⟩
    let h ← internExprT (natRecT (numT 1) step (numT 4))
    let w ← whnf MU fe F 0 h
    unless w == (← internExprT (numT 1)) do fail (.internal "majorKept")
    let succ ← internName ConLeche.natSuccName
    -- the outer loop is the one with this step in its prefix
    let some stepIx := (← getAppArgs coreWalkFuel h)[2]? | pure false
    let some k := (← get).caches.loops.specs.findIdx? (·.pre[2]? == some stepIx) | pure false
    let some rule ← ruleCProbe (k, succ, 0) | pure false
    let some (_, body) ← viewBind rule | pure false
    let some m := (← getAppArgs coreWalkFuel body).getLast? | pure false
    pure ((← specHead body).isSome && m == (← internBVarE 0))
  (run.toOption.map (·.1)) == some true

-- a loop's rule keeps the major premise as it is reduced, and an open `let` is reduced
#guard majorKept (innerT 0 (.bvar 1))
#guard majorKept (innerT 0 (.app (.lam natTy (.bvar 0)) (.bvar 1)))
#guard majorKept (.letE natTy (.bvar 1) (innerT 1 (.bvar 0)))

/-- con-leche: none — `R (n + 1) x := R n (x * n)`, run from `4` and `5`: the number of parameters of the
marker in its rule for `Nat.succ`, and whether the marker's term has been normalised. -/
private def markerOf : Except CheckError (Option (Nat × Bool)) :=
  (·.1) <$> runLit maxNatSizeDefault true do
    let fe ← mkIFEnvLits ⟨← internConsts mulCL.consts, []⟩
    let step := .lam natTy (.app (.bvar 1) (appsT (.const ConLeche.natMulName []) [.bvar 0, .bvar 2]))
    let w ← whnf MU fe F 0 (← internExprT (.app (natRecT (.lam natTy (.bvar 0)) step (numT 4)) (numT 5)))
    unless w == (← internExprT (numT 0)) do fail (.internal "markerOf")
    let some rule ← ruleCProbe (0, ← internName ConLeche.natSuccName, 1) | pure none
    let some arg := (← getAppArgs coreWalkFuel (← lamBody 2 rule))[1]? | pure none
    let some i ← specNum? (← getAppFn coreWalkFuel arg) | pure none
    let some sr ← specAt i | pure none
    let b ← ruleCProbe (i, sr.recN, 0)
    pure (if sr.mark.isSome && (← specHead arg).isNone then some (sr.k, b.isSome) else none)

-- what a loop's rule leaves unevaluated is a marker at its variables
#guard markerOf.toOption == some (some (2, true))

/-- con-leche: none — the projections that `resolveHead` folds into the loop below `.1.0.2`, and whether
such a chain on a term that is no loop is left alone. -/
private def projsFolded : Except CheckError (List Nat × Bool) :=
  (·.1) <$> runLit maxNatSizeDefault true do
    let fe ← mkIFEnvLits ⟨← internConsts mulCL.consts, []⟩
    let h ← internExprT (natRecT (numT 1) (.bvar 0) (numT 3))
    let _ ← whnf MU fe F 0 h
    let sn ← internName ConLeche.natName
    let chain (b : EIdx) : AM EIdx := [1, 0, 2].foldlM (fun e j => internProjE sn j e) b
    let v ← resolveHead MU fe (← chain (← internAppE (← specConst 0) (← internExprT (numT 3))))
    let n ← resolveHead MU fe (← chain h)
    match v with
    | none => pure ([], n.isNone)
    | some v => pure ((((← specHead v).map (·.2.projs)).getD []).map (·.2), n.isNone)

#guard projsFolded.toOption == some ([1, 0, 2], true)

end Literals

end ConRon.Arena
