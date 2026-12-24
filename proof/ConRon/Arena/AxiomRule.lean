/-
# `ConRon.Arena.AxiomRule` — nothing the checker computes with rests on a declared axiom

The twin of con-leche's `ConLeche/Cached/AxiomRule.lean`.  A run that allows axioms
(`--allow-axioms`) shows something of a declaration under the condition that the axioms it depends
on can hold.  The checker itself uses constants a declaration does not mention: it computes
`Nat.div` on literals because the certificates checked at `Nat.div`'s definition say what
`Nat.div` is.  So such a run has one more check over its records, after the check phase
(`axiomRule`): no constant the checker computes with, and none its certificates read, in any pin
set, depends on a non-standard axiom.

**Deviations.**

* The walk's worklist grows at its end (`ns ++ rs`), where con-leche's list has what a record
  mentions in front: the same constants are read, in another order.
* con-leche's walk reads a record through a `fetch`, as a theorem's value of an `.olean` run is
  still in its file.  Here only the value is read through a function (`val`, the Rust's
  `ValueSource`); the record is `ds[k]`.
* A failure is the monad's, without the position of the record it names, which the Rust's has.
-/
module

public import ConRon.Arena.Justify
public import ConRon.Arena.Frontend.NatOpGround

@[expose] public section

namespace ConRon.Arena

open ConLeche

/-! ## The names to start from -/

/-- con-leche: ConLeche/Cached/AxiomRule.lean:31-39 certExprs — the cited `typePins`: each type
pin's constant and its type, pushed onto `out`. -/
def typePinExprs : List (NIdx × EIdx) → List EIdx → AM (List EIdx)
  | [], out => pure out
  | p :: l, out => do
    let c ← constE p.1
    typePinExprs l (out ++ [c] ++ [p.2])

/-- con-leche: ConLeche/Cached/AxiomRule.lean:31-39 certExprs — **what a pin set holds for `op`**:
its pin, its certificates and its type pins. -/
def certExprs (ps : INatOpPinSet) (op : NIdx) : AM (List EIdx) := do
  if (← natDivModNames).contains op then
    let pin ← divModDeclPin ps op
    let proofs ← divModCertProofs ps op
    let tps ← divModTypePins ps op
    typePinExprs tps ([pin] ++ proofs)
  else if op == (← pinString) then
    typePinExprs ps.stringTypePins ([ps.stringPin] ++ ps.stringProofs)
  else if (← ofListGateNames).contains op then
    let b := op == (← pinStringOfList)
    typePinExprs (ofListTypePinsOf ps b) ([ps.ofListPin] ++ ofListProofsOf ps b)
  else pure []

/-- con-leche: ConLeche/Cached/AxiomRule.lean:41-47 certFootprint — **what the check at `op` looks
up beside its pins**. -/
def certFootprint (op : NIdx) : AM (List NIdx) := do
  if op == (← propextName) then
    let a ← pinEq
    let b ← iffName
    let c ← iffIntroName
    let d ← iffRecName
    pure [a, b, c, d]
  else if op == (← choiceName) then
    let a ← nonemptyName
    let b ← nonemptyIntroName
    let c ← nonemptyRecName
    pure [a, b, c]
  else if op == (← pinQuotSound) then
    let a ← pinEq
    pure [a]
  else if op == (← trustCompilerName) then
    let a ← trueName
    let b ← trueIntroName
    pure [a, b]
  else pinFootprint op

/-- con-leche: ConLeche/Cached/AxiomRule.lean:49-52 certReads — the cited
`(pins.flatMap (certExprs · op)).foldl NeedsSt.expr`. -/
def certNeeds (op : NIdx) : List INatOpPinSet → NeedsSt → AM NeedsSt
  | [], x => pure x
  | ps :: rest, x => do
    let es ← certExprs ps op
    let x2 ← x.exprs es
    certNeeds op rest x2

/-- con-leche: ConLeche/Cached/AxiomRule.lean:49-52 certReads — **the names the checker reads for
`op`**, itself among them. -/
def certReads (pins : List INatOpPinSet) (op : NIdx) : AM (List NIdx) := do
  let fp ← certFootprint op
  let x ← certNeeds op pins ((NeedsSt.empty.name op).names fp)
  pure x.acc

/-! ## The walk -/

/-- con-leche: ConLeche/Cached/AxiomRule.lean:59-61 nonStdAxiomName — **a non-standard axiom's
name**: other than Lean's standard ones and the compiler-trust family; `sorryAx` is one. -/
def nonStdAxiomName (n : NIdx) : AM Bool := do
  if ← builtinAxiomName n then
    let sa ← pinSorryAx
    pure (n == sa)
  else pure true

/-- con-leche: ConLeche/Cached/AxiomRule.lean:63-66 nonStdAxiom — **a non-standard axiom's
record**. -/
def nonStdAxiom (d : IDeclaration) : AM Bool :=
  match d with
  | .axiomDecl cv => nonStdAxiomName cv.name
  | _ => pure false

/-- con-leche: ConLeche/Cached/AxiomRule.lean:68-73 NeedsSt.record — the cited `rules.foldl`: each
rule's right-hand side, then its constructor. -/
def NeedsSt.recordRules (x : NeedsSt) : List IRecRule → AM NeedsSt
  | [] => pure x
  | r :: rs => do
    let x1 ← x.expr r.rhs
    (x1.name r.ctor).recordRules rs

/-- con-leche: ConLeche/Cached/AxiomRule.lean:68-73 NeedsSt.record — **what a constant of an
inductive block mentions**. -/
def NeedsSt.record (x : NeedsSt) (ci : IConstantInfo) : AM NeedsSt := do
  let x1 ← x.expr ci.toConstantVal.type
  match ci with
  | .recInfo _ _ _ _ rules => x1.recordRules rules
  | _ => pure x1

/-- con-leche: ConLeche/Cached/AxiomRule.lean:80-85 declReads — the cited
`block.foldl NeedsSt.record`. -/
def NeedsSt.records (x : NeedsSt) : List IConstantInfo → AM NeedsSt
  | [] => pure x
  | ci :: cs => do
    let x1 ← x.record ci
    x1.records cs

/-- con-leche: ConLeche/Cached/AxiomRule.lean:80-85 declReads — a value record's arm: its type's
names, then its value's. -/
def declReadsVal (ty v : EIdx) : AM (List NIdx) := do
  let x ← NeedsSt.empty.expr ty
  let x2 ← x.expr v
  pure x2.acc

/-- con-leche: ConLeche/Cached/AxiomRule.lean:80-85 declReads — the arm of an axiom and of a
quotient constant: its type's names. -/
def declReadsType (ty : EIdx) : AM (List NIdx) := do
  let x ← NeedsSt.empty.expr ty
  pure x.acc

section Walk

/-- con-leche: ConLeche/Driver/CheckMain.lean:184-195 recordRead — **where a theorem's value is**:
the value its record holds as a handle, read from a state `σ` (the Rust's `ValueSource`). -/
abbrev ValueOf (σ : Type) := σ → EIdx → AM (σ × EIdx)

/-- con-leche: ConLeche/Cached/AxiomRule.lean:137-145 axiomRule — every value as the record holds
it. -/
def storedValue : ValueOf Unit := fun u v => pure (u, v)

variable {σ : Type} (val : ValueOf σ)

/-- con-leche: ConLeche/Cached/AxiomRule.lean:80-85 declReads — **what a record mentions**, one
memoised walk; a theorem's value read through `val`. -/
def declReads (c : σ) (d : IDeclaration) : AM (σ × List NIdx) := do
  match d with
  | .axiomDecl cv => pure (c, ← declReadsType cv.type)
  | .quotDecl _ cv => pure (c, ← declReadsType cv.type)
  | .defnDecl cv v _ => pure (c, ← declReadsVal cv.type v)
  | .opaqueDecl cv v => pure (c, ← declReadsVal cv.type v)
  | .thmDecl cv v => do
    let (c, v') ← val c v
    pure (c, ← declReadsVal cv.type v')
  | .indDecl block _ => do
    let x ← NeedsSt.empty.records block
    pure (c, x.acc)

/-- con-leche: ConLeche/Cached/AxiomRule.lean:94-97 axiomRuleError — **the decline**: `op` rests
on the axiom `a`. -/
def axiomRuleError (op a : NIdx) : AM CheckError := do
  let o ← readNameM op
  let x ← readNameM a
  pure (.notImplemented s!"the checker computes with or relies on {o}, whose definition or \
    certificates depend on the axiom {x}; --allow-axioms does not cover it")

/-- con-leche: ConLeche/Cached/AxiomRule.lean:103-123 axiomWalk — one record of the walk, `d`,
reached as `n`: no non-standard axiom, and the names it mentions. -/
def axiomWalkAt (c : σ) (op n : NIdx) (d : IDeclaration) : AM (σ × List NIdx) := do
  if ← nonStdAxiom d then fail (← axiomRuleError op n)
  else declReads val c d

/-- con-leche: ConLeche/Cached/AxiomRule.lean:103-123 axiomWalk — **the walk**: every constant
reached from `ns`, each read once (`seen`: those read so far), none a non-standard axiom.  `idx`
says which record declares a name; a name nothing declares is passed over.  The fuel bounds the
names looked at. -/
def axiomWalk (idx : Std.HashMap NIdx Nat) (ds : Array IDeclaration) (op : NIdx) :
    Nat → σ → List NIdx → Std.HashMap NIdx Bool → AM (σ × Std.HashMap NIdx Bool)
  | _, c, [], seen => pure (c, seen)
  | 0, _, _ :: _, _ => fail (.internal "fuel exhausted: axiomWalk")
  | fuel + 1, c, n :: ns, seen => do
    if seen.contains n then axiomWalk idx ds op fuel c ns seen
    else
      match idx[n]? with
      | none => axiomWalk idx ds op fuel c ns seen
      | some k =>
        match ds[k]? with
        | none => fail (.internal "the axioms' check: no such record")
        | some d => do
          let (c, rs) ← axiomWalkAt val c op n d
          axiomWalk idx ds op fuel c (ns ++ rs) (seen.insert n true)

/-- con-leche: ConLeche/Cached/AxiomRule.lean:125-133 axiomRuleGo — the walk from what the checker
reads for every name of the list. -/
def axiomRuleGo (idx : Std.HashMap NIdx Nat) (pins : List INatOpPinSet) (ds : Array IDeclaration) :
    List NIdx → σ → Std.HashMap NIdx Bool → AM Unit
  | [], _, _ => pure ()
  | op :: ops, c, seen => do
    let ns ← certReads pins op
    let (c, seen) ← axiomWalk val idx ds op coreWalkFuel c ns seen
    axiomRuleGo idx pins ds ops c seen

/-- con-leche: ConLeche/Cached/AxiomRule.lean:137-145 axiomRule
con-leche: ConLeche/Driver/CheckMain.lean:197-206 axiomRuleG — **no constant the checker computes
with, and none its certificates read, depends on a non-standard axiom**; asked of a run that allows
axioms (`allow`). -/
def axiomRule (c : σ) (allow : Bool) (pins : List INatOpPinSet) (ds : Array IDeclaration) :
    AM Unit := do
  if allow then
    let ops ← builtinNames
    axiomRuleGo val (Frontend.nameIndex ds ∅ 0) pins ds ops c ∅
  else pure ()

end Walk

end ConRon.Arena
