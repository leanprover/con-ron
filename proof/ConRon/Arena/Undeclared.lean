/-
# `ConRon.Arena.Undeclared` — a use of `sorryAx` that nothing declares

The twin of the part of con-leche's `ConLeche/Driver/CheckMain.lean` of that name.  The check of one
record sees the constants stored before it, and a declared `sorryAx` stores none unless the run
allows axioms; so at a use of it the check cannot tell a declared axiom, an unsupported feature (a
decline), from an unknown constant (a reject).  The records tell.  They are asked only where a check
declined (`checkFailure`), and at a compared challenge, whose holes no check reads
(`firstUndeclaredSorry`).  And whether a stream declares non-standard axioms, which a run that
allows them says in its accept line (`axiomsFound`).
-/
module

public import ConRon.Arena.AxiomRule
public import ConLeche.Cached.Config

@[expose] public section

namespace ConRon.Arena

open ConLeche

/-- con-leche: ConLeche/Cached/AxiomRule.lean:75-78 declaresSorry — `sorryAx`'s declaration (`sa`:
its name). -/
def declaresSorry (sa : NIdx) : IDeclaration → Bool
  | .axiomDecl cv => cv.name == sa
  | _ => false

variable (uses : IDeclaration → AM (Array NIdx))

/-- con-leche: ConLeche/Driver/CheckMain.lean:228-236 checkFailure — the cited
`(uses d).contains sorryAxName`. -/
def usesSorryAx (sa : NIdx) (d : IDeclaration) : AM Bool := do
  let us ← uses d
  pure (us.contains sa)

/-- con-leche: ConLeche/Driver/CheckMain.lean:228-236 checkFailure — **whether a decline at the
record `i` is a reject**: it uses a `sorryAx` no earlier record declares.  `uses`: what a record
mentions. -/
def undeclaredAt (ds : Array IDeclaration) (i : Nat) : AM Bool := do
  match ds[i]? with
  | none => pure false
  | some d => do
    let sa ← pinSorryAx
    if ← usesSorryAx uses sa d then pure (!(ds.toList.take i).any (declaresSorry sa))
    else pure false

/-- con-leche: ConLeche/Driver/CheckMain.lean:225-226 undeclaredSorry — the error at a constant no
record declares before its use. -/
def undeclaredSorry : CheckError := .invalid "unknown constant sorryAx"

/-- con-leche: ConLeche/Driver/CheckMain.lean:238-241 firstUndeclaredSorry — the walk, from
position `i`. -/
def firstUndeclaredSorryGo (sa : NIdx) : List IDeclaration → Nat → AM (Option Nat)
  | [], _ => pure none
  | d :: ds, i => do
    if declaresSorry sa d then pure none
    else if ← usesSorryAx uses sa d then pure (some i)
    else firstUndeclaredSorryGo sa ds (i + 1)

/-- con-leche: ConLeche/Driver/CheckMain.lean:238-241 firstUndeclaredSorry — **the first record of a
challenge that uses `sorryAx` before it is declared**: no hole, but a use of an unknown constant. -/
def firstUndeclaredSorry (ds : Array IDeclaration) : AM (Option Nat) := do
  let sa ← pinSorryAx
  firstUndeclaredSorryGo uses sa ds.toList 0

/-- con-leche: ConLeche/Cached/Config.lean:57-61 axiomNote — the cited `found`, over a stream's
records: whether one is a non-standard axiom. -/
def anyNonStdAxiom : List IDeclaration → AM Bool
  | [] => pure false
  | d :: ds => do if ← nonStdAxiom d then pure true else anyNonStdAxiom ds

/-- con-leche: ConLeche/Cached/Config.lean:57-61 axiomNote — the cited `found`, asked where the run
allows axioms. -/
def axiomsFound (allow : Bool) (ds : Array IDeclaration) : AM Bool :=
  if allow then anyNonStdAxiom ds.toList else pure false

end ConRon.Arena
