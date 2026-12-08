/-
# `ConRon.Arena.Frontend.Olean.Header` — imports off the start of a file (task #142)

The twin of `olean/header.rs`.  `HdrWalk`, `wordUp`, `hdrAdv` and `hdrWalk` are
upstream's own: they read bytes.  What names an import interns.
-/
module

public import ConLeche.Frontend.Olean.Header
public import ConRon.Arena.Frontend.Olean.Spec

@[expose] public section

namespace ConRon.Arena.Frontend.Olean

open ConLeche
open ConLeche.Frontend.Olean (Region ImportF importSkel hdrWalk dataStart rdU64 tagArray rdU8 Part
  safeModName modNameProblem)

/-- con-leche: ConLeche/Frontend/Olean/Header.lean:116-122 importsRaw
`imps.mapM fun i => importSkel r i >>= ImportF.mapM (nameP r)`. -/
def importsRead (pk : OleanPins) (r : Region) (imps : Array Nat) : AM (Option (Array ImportRec)) :=
  (imps.mapM (m := OptionT AM) fun i => do
    let sk ← OptionT.mk (pure (importSkel r i))
    sk.mapM (m := OptionT AM) fun v => OptionT.mk (nameP pk r v)).run

/-- con-leche: ConLeche/Frontend/Olean/Header.lean:116-122 importsRaw
The imports array at location `c` of a region, decoded, whatever their names. -/
def importsRaw (pk : OleanPins) (r : Region) (c : Nat) : AM (Option (Array ImportRec)) :=
  if r.tag c == tagArray then
    let n := (rdU64 r.bytes (c + 8)).toNat
    if c + 24 + 8 * n ≤ r.fileEnd c then
      match r.objArrayGo c (c + 24) n 0 (Array.mkEmpty n) with
      | none => pure none
      | some imps => importsRead pk r imps
    else pure none
  else pure none

/-- con-leche: none — `imps.all (safeModName ·.module)`, each name read back from its handle
in order, the first that is not safe the answer, a handle that does not read back
`readName`'s error (the Rust's `header::imports_safe`). -/
def importsSafeL (s : AState) : List ImportRec → Except CheckError Bool
  | [] => .ok true
  | i :: is =>
    match denoteN s.store.ns i.module with
    | none => .error (.internal "arena: dangling name handle")
    | some n => if safeModName n then importsSafeL s is else .ok false

/-- con-leche: none — `importsSafeL` over the array, in `AM`: the state unchanged. -/
def importsSafe (imps : Array ImportRec) : AM Bool := fun s =>
  (importsSafeL s imps.toList).map (·, s)

/-- con-leche: ConLeche/Frontend/Olean/Header.lean:124-129 importsIn
**The imports array at location `c` of a region, decoded**, each import's module name a
`safeModName`. -/
def importsIn (pk : OleanPins) (r : Region) (c : Nat) : AM (Option (Array ImportRec)) := do
  match ← importsRaw pk r c with
  | none => pure none
  | some imps => if ← importsSafe imps then pure (some imps) else pure none

/-- con-leche: ConLeche/Frontend/Olean/Header.lean:131-140 importsPre
-- con-leche: CHANGED since 1dd13d8c — re-port, re-test, re-prove Header.importsPre_bridge, then delete this line
**A module's imports from the start of its exported file**: the walk to the imports
array, and the array decoded in the region of the bytes up to its end. -/
def importsPre (pk : OleanPins) (b : ByteArray) : AM (Option (Array ImportRec)) :=
  match hdrWalk b dataStart with
  | .found c e =>
    let pre := b.extract 0 e
    importsIn pk (Region.single ⟨rdU64 pre 80, pre⟩) c
  | _ => pure none

/-- con-leche: none — `imps.findSome? fun i => modNameProblem i.module`, each name read back
from its handle; a name that does not read back has nothing to say (the Rust's
`header::imports_problem`). -/
def importsProblem (imps : Array ImportRec) : AM (Option String) := fun s =>
  .ok (imps.findSome? fun i => (denoteN s.store.ns i.module).bind modNameProblem, s)

/-- con-leche: ConLeche/Frontend/Olean/Header.lean:151-159 importsDiag
-- con-leche: CHANGED since 1dd13d8c — re-port, re-test, re-prove Header.importsDiag_bridge, then delete this line
**Why the start of a file gives no imports, where an import's module name is the reason**
(`modNameProblem`); `none` for every other reason. -/
def importsDiag (pk : OleanPins) (b : ByteArray) : AM (Option String) :=
  match hdrWalk b dataStart with
  | .found c e =>
    let pre := b.extract 0 e
    fun s => match importsRaw pk (Region.single ⟨rdU64 pre 80, pre⟩) c s with
      | .ok (some imps, s') => importsProblem imps s'
      | _ => .ok (none, s)
  | _ => pure none

end ConRon.Arena.Frontend.Olean
