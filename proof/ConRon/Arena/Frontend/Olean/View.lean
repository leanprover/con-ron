/-
# `ConRon.Arena.Frontend.Olean.View` — a module's views (task #142)

The twin of `olean/view.rs`.  `OLeanLevel`, `ModFiles`, `ModFiles.isModule`,
`ModFiles.viewRegion`, `ModFiles.upTo` are upstream's own: files and bytes.
`decodeModuleSpec` is `noncomputable` upstream and Theorem 1 cites it.
-/
module

public import ConLeche.Frontend.Olean.View
public import ConRon.Arena.Frontend.Olean.Header
public import ConRon.Arena.Frontend.Olean.Reads

@[expose] public section

namespace ConRon.Arena.Frontend.Olean

open ConLeche
open ConLeche.Frontend.Olean (Region CEntryF CKindF OLeanLevel ModFiles Part importsAtStart)

/-- con-leche: ConLeche/Frontend/Olean/View.lean:88-93 parseView
`unless importsAtStart f.exported && importsPre f.exported.bytes == some d.imports do none`,
with `d`: the layout checked first (upstream task #648). -/
def checkImportsPre (pk : OleanPins) (f : ModFiles) (d : ModDecoded) : AM (Option ModDecoded) := do
  if !importsAtStart f.exported then return none
  match ← importsPre pk f.exported.bytes with
  | some pre => if pre == d.imports then pure (some d) else pure none
  | none => pure none

/-- con-leche: ConLeche/Frontend/Olean/View.lean:88-93 parseView
**One view**, fast: what it reaches, each object once. -/
def parseView (pk : OleanPins) (f : ModFiles) (level : OLeanLevel) : AM (Option ModDecoded) := do
  match f.viewRegion level with
  | none => pure none
  | some (r, a) =>
    match ← parseAt pk r a with
    | none => pure none
    | some d => checkImportsPre pk f d

/-- con-leche: ConLeche/Frontend/Olean/View.lean:95-99 AllViews
All three views of a module. -/
structure AllViews where
  exported : ModDecoded
  server : ModDecoded
  «private» : ModDecoded

/-- con-leche: ConLeche/Frontend/Olean/View.lean:101-124 parseAllViews
The module-system arm: one memo over all three files. -/
def parseAllViewsModule (pk : OleanPins) (f : ModFiles) (s p : Part) : AM (Option AllViews) := do
  let ae := f.exported.moduleDataAddr
  let as' := s.moduleDataAddr
  let ap := p.moduleDataAddr
  unless ((Region.single f.exported).loc ae).isSome do return none
  match Region.ofParts #[f.exported, s] with
  | .error _ => return none
  | .ok r2 =>
    unless (r2.loc as').isSome do return none
    match Region.ofParts #[f.exported, s, p] with
    | .error _ => return none
    | .ok r =>
      match ← parseMany pk r [ae, as', ap] with
      | some [de, ds, dp] =>
        if !importsAtStart f.exported then return none
        match ← importsPre pk f.exported.bytes with
        | some pre =>
          if pre == de.imports && pre == ds.imports && pre == dp.imports then
            pure (some ⟨de, ds, dp⟩)
          else pure none
        | none => pure none
      | _ => pure none

/-- con-leche: ConLeche/Frontend/Olean/View.lean:101-124 parseAllViews
**All three views, each object once**, whatever views reach it. -/
def parseAllViews (pk : OleanPins) (f : ModFiles) : AM (Option AllViews) := do
  if f.isModule then
    match f.server, f.private with
    | some s, some p => parseAllViewsModule pk f s p
    | _, _ => pure none
  else
    match ← parseView pk f .exported with
    | none => pure none
    | some d => pure (some ⟨d, d, d⟩)

/-- con-leche: ConLeche/Frontend/Olean/View.lean:126-130 AllViews.at
A view at a level. -/
def AllViews.at (v : AllViews) : OLeanLevel → ModDecoded
  | .exported => v.exported
  | .server => v.server
  | .private => v.private

/-- con-leche: ConLeche/Frontend/Olean/View.lean:147-151 readNamePositions
**Per constant of a view, its position, name, kind and filter.** -/
def readNamePositions (pk : OleanPins) (f : ModFiles) (level : OLeanLevel) :
    AM (Option NamePositions) := do
  match f.viewRegion level with
  | none => pure none
  | some (r, a) => namePositionsAt pk r a

/-- con-leche: ConLeche/Frontend/Olean/View.lean:153-156 readEntry
**The constant at a position of a view**, read with a memo of its own. -/
def readEntry (pk : OleanPins) (f : ModFiles) (level : OLeanLevel) (c : Nat) :
    AM (Option (CEntryF NIdx EIdx)) := do
  match f.viewRegion level with
  | none => pure none
  | some (r, _) => entryAt pk r c

/-- con-leche: ConLeche/Frontend/Olean/View.lean:158-161 readStmts
**The statements of the constants at some positions of a view**, read together. -/
def readStmts (pk : OleanPins) (f : ModFiles) (level : OLeanLevel) (cs : List Nat) :
    AM (Option (List StmtRec)) := do
  match f.viewRegion level with
  | none => pure none
  | some (r, _) => stmtsAt pk r cs

/-- con-leche: ConLeche/Frontend/Olean/View.lean:170-175 readKinds
**The kinds of the constants at some positions of a view**, their expressions left out. -/
def readKinds (pk : OleanPins) (f : ModFiles) (level : OLeanLevel) (cs : List Nat) :
    AM (Option (List (CKindF NIdx Unit))) := do
  match f.viewRegion level with
  | none => pure none
  | some (r, _) =>
    (cs.mapM (m := OptionT AM) fun c => OptionT.mk (kindNamesAt pk r c)).run

/-- con-leche: ConLeche/Frontend/Olean/View.lean:179-182 undecodable
The module's files do not decode. -/
def undecodable (m : Name) : CheckError :=
  .internal s!"module {m}: malformed .olean data (an object of the wrong shape, or a \
    pointer that does not point below its object)"

/-- con-leche: ConLeche/Frontend/Olean/View.lean:184-189 undecodableAs
**A failed read, and why**: `readsLossy` says whether the same read succeeds
where a string's bytes that are not UTF-8 are read as some string
(`Region.lossy`).  Then a string the read needs is not UTF-8: invalid input, as
such a string in an export is.  Else malformed.  (The lossy re-reads are the
callers'; an error in one counts as `false`, as the Rust's `Err(_)`.) -/
def undecodableAs (m : Name) (readsLossy : Bool) : CheckError :=
  if readsLossy then .invalid s!"module {m}: a string in its .olean is not UTF-8"
  else undecodable m

/-- con-leche: ConLeche/Frontend/Olean/View.lean:191-211 viewError
Why a view does not read. -/
def viewError (pk : OleanPins) (m : Name) (f : ModFiles) (level : OLeanLevel) : AM CheckError := do
  match f.viewRegion level with
  | none => pure (.internal s!"module {m}: the .olean files of a module overlap")
  | some (r, a) =>
    if ← constNamesOk pk r a then
      match ← parseAt pk r a with
      | some _ =>
        match ← importsDiag pk f.exported.bytes with
        | some why => pure (.invalid s!"{why} (imported by {m})")
        | none =>
          if importsAtStart f.exported then
            pure (.internal s!"module {m}: the {repr level} part's imports are not those at the \
              start of its .olean")
          else
            pure (.notImplemented s!"module {m}: its {m}.olean is not laid out as Lean writes \
              it: the imports its root names are not the file's first array, where con-leche \
              reads them")
      | none => do
        -- read again, strings that are not UTF-8 read lossily (`undecodableAs`)
        let lossy ← try (do pure (← parseAt pk r.lossy a).isSome) catch _ => pure false
        pure (undecodableAs m lossy)
    else if ← (try constNamesOk pk r.lossy a catch _ => pure false) then
      pure (undecodableAs m true)
    else
      pure (.internal s!"module {m}: the {repr level} part's name table (constNames) does not list \
        its constants' names, each once")

end ConRon.Arena.Frontend.Olean
