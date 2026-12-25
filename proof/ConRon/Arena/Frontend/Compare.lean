/-
# `ConRon.Arena.Frontend.Compare` — a challenge and its solution, the pure parts (task #165)

The twin of `frontend/compare.rs`: the name a record is found under (`recKey`), its kind for
the messages (`recKind`), which theorems of an `--olean` challenge are holes (`readHoles`), a
theorem read as the hole it is (`holeRecord`, `holeRecordsGo`), and
a `--constant` name that is no declaration of the challenge module
(`foreignConstant`, over the homes the challenge's read reports, `homesOf`).  `recKey` of an
inductive block with no type is `none`, upstream's `.anonymous` (the Rust's note); names are
compared by handle.
-/
module

public import ConRon.Arena.Env
public import ConRon.Arena.Monad
public import ConRon.Arena.Justify
public import ConRon.Arena.Frontend.Olean.Records

@[expose] public section

namespace ConRon.Arena.Frontend

open ConLeche

/-- con-leche: ConLeche/Driver/Compare.lean:47-51 recKey
**The name a record is found under**: its constant's, an inductive block's first (`none` for a
block with no type). -/
def recKey : IDeclaration → Option NIdx
  | .axiomDecl cv | .defnDecl cv _ _ | .thmDecl cv _ | .opaqueDecl cv _ | .quotDecl _ cv =>
    some cv.name
  | .indDecl b _ => b.head?.map (·.name)

/-- con-leche: ConLeche/Driver/Compare.lean:53-60 recKind
A record's kind, for the messages. -/
def recKind : IDeclaration → String
  | .axiomDecl _ => "axiom"
  | .defnDecl .. => "definition"
  | .thmDecl .. => "theorem"
  | .opaqueDecl .. => "opaque constant"
  | .quotDecl .. => "quotient constant"
  | .indDecl .. => "inductive type"

/-- con-leche: none — the reference a theorem's record holds for its value, `readHoles`'s and
`holeRecord`'s pattern `.thmDecl _ (.bvar code)`. -/
def holeCode (st : EStore) : IDeclaration → Option Nat
  | .thmDecl _ v => Olean.valueCode st v
  | _ => none

/-- con-leche: ConLeche/Driver/Compare.lean:62-80 readHoles
One record of `readHoles`, a theorem at the reference `code`: whether its value uses `sorryAx`.
What the theorem's file says its value uses (`used`, the read's used constants: `OleanRead.usedOf`)
tells whether to read the value; the value read decides. -/
def readHole (fs : Olean.OleanFs) (pk : Olean.OleanPins) (sp : ConLeche.Frontend.Olean.Roots)
    (values : Array Olean.ModRef) (used : IDeclaration → AM (Array NIdx)) (c : Olean.ValueCache)
    (d : IDeclaration) (code : Nat) : AM (Olean.ValueCache × Except CheckError Bool) := do
  let us ← used d
  let sa ← pinSorryAx
  if us.contains sa then
    match ← Olean.readValue fs pk sp values c code with
    | (c, .error e) => pure (c, .error e)
    | (c, .ok v) => do
      let b ← mentionsConst sa v
      pure (c, .ok b)
  else pure (c, .ok false)

/-- con-leche: ConLeche/Driver/Compare.lean:62-80 readHoles
**The holes among the theorems of `ds`**: the references of the values that use `sorryAx`
(`readHole`). -/
def readHoles (fs : Olean.OleanFs) (pk : Olean.OleanPins) (sp : ConLeche.Frontend.Olean.Roots)
    (values : Array Olean.ModRef) (used : IDeclaration → AM (Array NIdx)) :
    Olean.ValueCache → List IDeclaration → Std.HashSet Nat →
      AM (Except CheckError (Std.HashSet Nat))
  | _, [], holes => pure (.ok holes)
  | c, d :: ds, holes => do
    match holeCode (← get).store d with
    | none => readHoles fs pk sp values used c ds holes
    | some code =>
      match ← readHole fs pk sp values used c d code with
      | (_, .error e) => pure (.error e)
      | (c, .ok b) => readHoles fs pk sp values used c ds (if b then holes.insert code else holes)

/-- con-leche: ConLeche/Driver/Compare.lean:82-89 holeRecord
**A theorem read as the hole it is** (`--olean --compare`): a theorem whose value is one of
`holes` (`readHoles`) is the axiom of its statement; a theorem at a built-in axiom's name keeps
its own check, every other record is itself. -/
def holeRecord (holes : Std.HashSet Nat) (d : IDeclaration) : AM IDeclaration :=
  match d with
  | .thmDecl cv v => do
    if ← builtinAxiomName cv.name then pure d
    else
      match Olean.valueCode (← get).store v with
      | some code => if holes.contains code then pure (.axiomDecl cv) else pure d
      | none => pure d
  | _ => pure d

/-- con-leche: ConLeche/Driver/Compare.lean:153-159 chalRecords
The cited `recs.map (holeRecord holes)`: every record through `holeRecord`, onto `out`. -/
def holeRecordsGo (holes : Std.HashSet Nat) (out : List IDeclaration) :
    List IDeclaration → AM (List IDeclaration)
  | [] => pure out
  | d :: ds => do
    let d' ← holeRecord holes d
    holeRecordsGo holes (out ++ [d']) ds

/-- con-leche: ConLeche/Driver/Compare.lean:161-250 compareG
The cited `rdC.valueCodes.filter (!holeCodes.contains ·)`: the references the holes' reading has
not read. -/
def otherCodes (holes : Std.HashSet Nat) (codes : Array Nat) : Array Nat :=
  codes.filter (!holes.contains ·)

/-- con-leche: ConLeche/Driver/Compare.lean:124-131 foreignConstant
`homes[c]? != some challenge`: `c` is not a declaration of the challenge module. -/
def foreignAt (homes : Std.HashMap NIdx NIdx) (challenge c : NIdx) : Bool :=
  homes[c]? != some challenge

/-- con-leche: none — the Rust's `view::name_text`: a name for a message, `?` for a dangling
handle -/
def nameText (h : NIdx) : AM String := do
  match denoteN (← get).store.ns h with
  | some x => pure (toString x)
  | none => pure "?"

/-- con-leche: ConLeche/Driver/Compare.lean:124-131 foreignConstant
`(← r.constants).find? (homes[·]? != some r.challenge)`: the first named constant that is no
declaration of the challenge module. -/
def foreignOf (constants : Option (Array NIdx)) (challenge : NIdx)
    (homes : Std.HashMap NIdx NIdx) : Option NIdx :=
  constants.bind (·.find? (foreignAt homes challenge))

/-- con-leche: ConLeche/Driver/Compare.lean:124-131 foreignConstant
**A `--constant` name that is no declaration of the challenge module**, and why; `homes` the
challenge closure's (`homesOf`). -/
def foreignConstant (constants : Option (Array NIdx)) (challenge : NIdx)
    (homes : Std.HashMap NIdx NIdx) : AM (Option String) :=
    match foreignOf constants challenge homes with
    | none => pure none
    | some c => do
      let t := s!"--constant={← nameText c}: not a declaration of the challenge module \
        {← nameText challenge}"
      match homes[c]? with
      | some h => pure (some (t ++ s!" (it is {← nameText h}'s)"))
      | none => pure (some (t ++ " (no module of its closure declares it)"))

end ConRon.Arena.Frontend
