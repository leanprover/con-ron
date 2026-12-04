/-
# `ConRon.Refine2.Frontend.SpecInd` — `validateIndD`'s loops, transcribed

**Task #97-T2-LOCKSTEP lane Frontend, ruling F12.**  `validateIndD`
(`Arena/Frontend/ExportC.lean`) is one `do` block with two `for`/`mut` loops,
each able to `return` a verdict from inside; the port writes each loop and
each loop body as its own function (`check_one_ctor`, `order_type_ctors`,
`order_block_ctors`, `check_rec_indices`, `check_one_rec`,
and `check_rec_records`).

These are their twin sides, in `Refine2/Frontend/Spec.lean`'s pattern (one
transcription per port split, and an `_unfold` saying the twin IS their
composition), transcribed clause for clause — every guard and every `readName`
of a message, in the twin's order.  They keep the twin's own loop encoding:
a `for` loop IS `forIn` over the twin's `Option _ × σ` state, and an
early `return v` out of a loop is `some v` in the state's first component, so
the `_unfold` is a statement about `do` blocks and not about loop semantics.
What the port's loop functions are stated against is exactly these `forIn`s.

`VRes` is `validateIndD`'s own result type; a check that fails carries
`some (.inl verdict)`, one that passes carries `none`.
-/
import ConRon.Refine2.Frontend.Spec

open Aeneas Aeneas.Std Result

namespace ConRon.Refine2.Frontend

open ConRon.Arena
open ConRon.Arena.Frontend
open ConLeche.Frontend (IndTypeRec IndCtorRec IndRecRec)

/-- `validateIndD`'s result type. -/
abbrev VRes := RecordVerdict ⊕ (List (IndCtorRec × NIdx) × Nat)

/-- The first loop's body at one listed constructor `n` of type former `T`,
past the two index probes: the `cidx`, `induct` and `numFields` checks. -/
def checkOneCtorD (st : StateD) (fuel : Nat) (T n : NIdx) (c : IndCtorRec)
    (j nPd : Nat) : AM (Option VRes) := do
  if let some ci := c.cidx then
    unless ci == j do
      return some (.inl (.invalid s!"constructor {← readName n} declares cidx {ci}; it is \
        constructor {j} of {← readName T}"))
  if let some iw := c.induct then
    let iwn ← st.name iw
    unless iwn == T do
      return some (.inl (.invalid s!"constructor {← readName n} declares induct \
        {← readName iwn}; it is a constructor of {← readName T}"))
  let cty ← getDeclD st c.cv.type
  let tele ← indPiTeleLen fuel cty
  unless (← addWord nPd c.numFields) == tele do
    return some (.inl (.invalid s!"constructor {← readName n} declares {c.numFields} \
      fields at {nPd} parameters; its type has {tele} binders"))
  pure none

/-- One step of the first loop's inner `for n in ns`: the two index probes,
the three checks, the push — the twin's loop body as it stands, so that
`validateIndD_unfold` is definitional.  `orderCtorStepD_eq` splits it at
`checkOneCtorD`. -/
def orderCtorStepD (st : StateD) (fuel : Nat) (T : NIdx)
    (ctorIx : Std.HashMap NIdx Nat) (ctsA : Array IndCtorRec) (nPd : Nat)
    (n : NIdx) (j : Nat) (ordered : Array (IndCtorRec × NIdx)) :
    AM (ForInStep (Option VRes × Array (IndCtorRec × NIdx) × Nat)) := do
  let some k := ctorIx[n]? | return .done (some (.inl (.invalid
    s!"No such constructor {← readName n}")), ordered, j)
  let some c := ctsA[k]? | return .done (some (.inl (.invalid
    s!"No such constructor {← readName n}")), ordered, j)
  if let some ci := c.cidx then
    unless ci == j do
      return .done (some (.inl (.invalid s!"constructor {← readName n} declares cidx {ci}; \
        it is constructor {j} of {← readName T}")), ordered, j)
  if let some iw := c.induct then
    let iwn ← st.name iw
    unless iwn == T do
      return .done (some (.inl (.invalid s!"constructor {← readName n} declares induct \
        {← readName iwn}; it is a constructor of {← readName T}")), ordered, j)
  let cty ← getDeclD st c.cv.type
  let tele ← indPiTeleLen fuel cty
  unless (← addWord nPd c.numFields) == tele do
    return .done (some (.inl (.invalid s!"constructor {← readName n} declares \
      {c.numFields} fields at {nPd} parameters; its type has {tele} binders")), ordered, j)
  pure (.yield (none, ordered.push (c, T), j + 1))

/-- The first loop's inner `for n in ns`, at one type former `T`, from
constructor position `j` onto `out`. -/
def orderTypeCtorsD (st : StateD) (fuel : Nat) (T : NIdx)
    (ctorIx : Std.HashMap NIdx Nat) (ctsA : Array IndCtorRec) (nPd : Nat)
    (ns : List NIdx) (j : Nat) (out : Array (IndCtorRec × NIdx)) :
    AM (Option VRes × Array (IndCtorRec × NIdx) × Nat) :=
  forIn ns (none, out, j) fun n r => orderCtorStepD st fuel T ctorIx ctsA nPd n r.2.2 r.2.1

/-- One step of the first loop, at one `(T, ns)`. -/
def orderBlockStepD (st : StateD) (fuel : Nat) (ctorIx : Std.HashMap NIdx Nat)
    (ctsA : Array IndCtorRec) (nPd : Nat) (tn : NIdx × List NIdx) (out : Array (IndCtorRec × NIdx)) :
    AM (ForInStep (Option VRes × Array (IndCtorRec × NIdx))) :=
  match tn with
  | (T, ns) => do
    let r ← orderTypeCtorsD st fuel T ctorIx ctsA nPd ns 0 out
    match r.2 with
    | (ordered, _) =>
      match r.1 with
      | none => pure (.yield (none, ordered))
      | some a => pure (.done (some a, ordered))

/-- The first loop, `for tn in tyNames.zip listed`: the constructors in the
block's own order. -/
def orderBlockCtorsD (st : StateD) (fuel : Nat) (ctorIx : Std.HashMap NIdx Nat)
    (ctsA : Array IndCtorRec) (nPd : Nat) (l : List (NIdx × List NIdx))
    (out : Array (IndCtorRec × NIdx)) : AM (Option VRes × Array (IndCtorRec × NIdx)) :=
  forIn l (none, out) fun tn r => orderBlockStepD st fuel ctorIx ctsA nPd tn r.2

/-- One step of the second loop's inner `for tt in tyNames.zip tyTypes`. -/
def recIndexStepD (fuel : Nat) (rn T : NIdx) (numIndices nPd : Nat) (tt : NIdx × EIdx) :
    AM (ForInStep (Option VRes × Unit)) := do
  if tt.1 == T then
    match ← piSortTeleLen? fuel tt.2 with
    | some n =>
      if (← addWord nPd numIndices) == n then pure (.yield (none, ()))
      else
        pure (.done (some (.inl (.invalid s!"recursor {← readName rn} declares \
          {numIndices} indices; {← readName T} has {n - nPd} at {nPd} parameters")),
          ()))
    | none => pure (.yield (none, ()))
  else pure (.yield (none, ()))

/-- The second loop's inner `for tt in tyNames.zip tyTypes`: `numIndices` of
`T.rec` against `T`'s own telescope. -/
def checkRecIndicesD (fuel : Nat) (rn T : NIdx) (numIndices nPd : Nat)
    (l : List (NIdx × EIdx)) : AM (Option VRes × Unit) :=
  forIn l (none, ()) fun tt _ => recIndexStepD fuel rn T numIndices nPd tt

/-- The second loop's body at one recursor record: the three count checks and `numIndices` against the type former's telescope. -/
def checkOneRecD (st : StateD) (fuel : Nat) (tyNames : List NIdx) (tyTypes : List EIdx)
    (nPd nTypes nCtors : Nat) (r : IndRecRec) :
    AM (Option VRes) := do
  let rn ← st.name r.cv.name
  unless r.numParams == nPd do
    return some (.inl (.invalid s!"recursor {← readName rn} declares {r.numParams} \
      parameters; the block declares {nPd}"))
  unless r.numMotives == nTypes do
    return some (.inl (.invalid s!"recursor {← readName rn} declares {r.numMotives} \
      motives; the block has {nTypes} inductive types"))
  unless r.numMinors == nCtors do
    return some (.inl (.invalid s!"recursor {← readName rn} declares {r.numMinors} \
      minor premises; the block has {nCtors} constructors"))
  match ← viewN rn with
  | .str T "rec" =>
    let r ← checkRecIndicesD fuel rn T r.numIndices nPd (tyNames.zip tyTypes)
    pure r.1
  | _ => pure none

/-- The second loop's body at one recursor record, as the twin's loop body
stands (`recStepD_eq` splits it at `checkOneRecD`). -/
def recStepD (st : StateD) (fuel : Nat) (tyNames : List NIdx) (tyTypes : List EIdx)
    (nPd nTypes nCtors : Nat) (r : IndRecRec) :
    AM (ForInStep (Option VRes × Unit)) := do
  let rn ← st.name r.cv.name
  unless r.numParams == nPd do
    return .done (some (.inl (.invalid s!"recursor {← readName rn} declares {r.numParams} \
      parameters; the block declares {nPd}")), ())
  unless r.numMotives == nTypes do
    return .done (some (.inl (.invalid s!"recursor {← readName rn} declares {r.numMotives} \
      motives; the block has {nTypes} inductive types")), ())
  unless r.numMinors == nCtors do
    return .done (some (.inl (.invalid s!"recursor {← readName rn} declares {r.numMinors} \
      minor premises; the block has {nCtors} constructors")), ())
  match ← viewN rn with
  | .str T "rec" =>
    let r ← checkRecIndicesD fuel rn T r.numIndices nPd (tyNames.zip tyTypes)
    match r.1 with
    | none => pure (.yield (none, ()))
    | some a => pure (.done (some a, ()))
  | _ => pure (.yield (none, ()))

/-- The second loop, `for r in rcs`. -/
def checkRecRecordsD (st : StateD) (fuel : Nat) (tyNames : List NIdx) (tyTypes : List EIdx)
    (nPd nTypes nCtors : Nat) (rcs : List IndRecRec) :
    AM (Option VRes × Unit) :=
  forIn rcs (none, ()) fun r _ =>
    recStepD st fuel tyNames tyTypes nPd nTypes nCtors r

/-- A loop and its continuation, compared step by step (task #201). -/
theorem forIn_bind_congr {α σ β : Type} {l : List α} {b : σ} {f g : α → σ → AM (ForInStep σ)}
    {k k' : σ → AM β} (hf : ∀ a s, f a s = g a s) (hk : ∀ s, k s = k' s) :
    forIn l b f >>= k = forIn l b g >>= k' := by
  rw [show f = g from funext fun a => funext (hf a), show k = k' from funext hk]

/-- **`validateIndD` IS its transcription composed.** -/
theorem validateIndD_unfold (st : StateD) (tys : List IndTypeRec) (cts : List IndCtorRec)
    (rcs : List IndRecRec) :
    validateIndD st tys cts rcs = (do
      if tys.any (·.isUnsafe) then
        return .inl (.declined "unsafe inductive declaration")
      if let some msg := blockFlagsErrD tys then
        return .inl (.invalid msg)
      let nPs := tys.map (·.numParams)
      let nPd := nPs.head?.getD 0
      unless nPs.all (· == nPd) do
        return .inl (.declined "inductive block whose type records disagree on numParams")
      let tyNames ← tys.mapM fun t => st.name t.cv.name
      if let some e ← allMismatchD st tyNames tys rcs then
        return .inl (.invalid e)
      let tyTypes ← tys.mapM fun t => getDeclD st t.cv.type
      let listed ← tys.mapM fun t => t.ctors.mapM st.name
      let ctorNames ← cts.mapM fun c => st.name c.cv.name
      let flat := listed.flatten
      unless flat.Nodup do
        return .inl (.invalid "duplicate constructor name in an inductive type's ctors")
      unless flat.length == cts.length do
        return .inl (.invalid s!"the inductive block lists {flat.length} constructors \
          and carries {cts.length} constructor records")
      let ctorIx : Std.HashMap NIdx Nat :=
        (ctorNames.foldl (fun (mi : Std.HashMap NIdx Nat × Nat) n =>
          (mi.1.insert n mi.2, mi.2 + 1)) ({}, 0)).1
      let fuel ← storeFuel
      let r ← orderBlockCtorsD st fuel ctorIx cts.toArray nPd (tyNames.zip listed) #[]
      match r.1 with
      | none =>
        let ctsO := r.2.toList
        let r2 ← checkRecRecordsD st fuel tyNames tyTypes nPd tys.length ctsO.length
          (if tys.any (·.numNested != 0) then [] else rcs)
        match r2.1 with
        | none => pure (.inr (ctsO, nPd))
        | some a => pure a
      | some a => pure a) := by
  -- task #201: the twin's matches and these are different matchers now (each
  -- declaration has its own `_sparseCasesOn`, and the new `do` elaborator's
  -- loop exits are `Break.runK`'s), which `rfl` cannot unify on a variable
  -- discriminant: each one is cased instead, down to the constructors
  unfold validateIndD orderBlockCtorsD checkRecRecordsD
  split
  · rfl
  dsimp only
  rcases blockFlagsErrD tys with _ | msg
  swap
  · rfl
  dsimp only
  split
  swap
  · rfl
  refine bind_congr fun tyNames => ?_
  refine bind_congr fun d => ?_
  rcases d with _ | e
  swap
  · rfl
  refine bind_congr fun tyTypes => ?_
  refine bind_congr fun listed => ?_
  refine bind_congr fun ctorNames => ?_
  split
  swap
  · rfl
  split
  swap
  · rfl
  generalize (List.foldl (fun (mi : Std.HashMap NIdx Nat × Nat) n => (mi.1.insert n mi.2, mi.2 + 1))
    (∅, 0) ctorNames).1 = ctorIx
  generalize cts.toArray = ctsA
  refine bind_congr fun fuel => ?_
  refine forIn_bind_congr (fun tn s => ?_) (fun s => ?_)
  · unfold orderBlockStepD orderTypeCtorsD
    rcases tn with ⟨T, ns⟩
    refine forIn_bind_congr (fun n s => ?_) (fun s => by rcases s with ⟨_ | _, _⟩ <;> rfl)
    unfold orderCtorStepD
    rcases ctorIx[n]? with _ | k
    · rfl
    rcases ctsA[k]? with _ | c
    · rfl
    rcases c with ⟨cv, isU, nF, nP, cidx, induct⟩
    rcases cidx with _ | ci <;> rcases induct with _ | iw <;> rfl
  rcases s with ⟨_ | a, ordered⟩
  swap
  · rfl
  refine forIn_bind_congr (fun r s => ?_) (fun s => by rcases s with ⟨_ | _, _⟩ <;> rfl)
  unfold recStepD
  refine bind_congr fun rn => ?_
  split
  swap
  · rfl
  split
  swap
  · rfl
  split
  swap
  · rfl
  refine bind_congr fun v => ?_
  split <;> split
  · rename_i heq
    cases heq
    unfold checkRecIndicesD
    refine forIn_bind_congr (fun tt s => ?_) (fun s => by rcases s with ⟨_ | _, _⟩ <;> rfl)
    unfold recIndexStepD
    split
    swap
    · rfl
    refine bind_congr fun o => ?_
    rcases o with _ | n <;> rfl
  · rename_i h
    exact (h _ rfl).elim
  · rename_i h
    exact (h _ rfl).elim
  · rfl

theorem ite_bind' {m : Type → Type} [Monad m] {α β : Type} (c : Prop) [Decidable c]
    (a b : m α) (f : α → m β) :
    (if c then a else b) >>= f = if c then a >>= f else b >>= f := by
  split <;> rfl

/-- The inner loop's step, split at `checkOneCtorD`. -/
theorem orderCtorStepD_eq (st : StateD) (fuel : Nat) (T : NIdx)
    (ctorIx : Std.HashMap NIdx Nat) (ctsA : Array IndCtorRec) (nPd : Nat)
    (n : NIdx) (j : Nat) (ordered : Array (IndCtorRec × NIdx)) :
    orderCtorStepD st fuel T ctorIx ctsA nPd n j ordered =
      (match ctorIx[n]? with
      | some k =>
        match ctsA[k]? with
        | some c => do
          match ← checkOneCtorD st fuel T n c j nPd with
          | some a => pure (.done (some a, ordered, j))
          | none => pure (.yield (none, ordered.push (c, T), j + 1))
        | none => do
          pure (.done (some (.inl (.invalid s!"No such constructor {← readName n}")), ordered, j))
      | none => do
        pure (.done (some (.inl (.invalid s!"No such constructor {← readName n}")), ordered, j))) := by
  unfold orderCtorStepD checkOneCtorD
  rcases ctorIx[n]? with _ | k
  · rfl
  dsimp only
  rcases ctsA[k]? with _ | c
  · rfl
  dsimp only
  rcases c with ⟨cv, isU, nF, nP, cidx, induct⟩
  dsimp only
  rcases cidx with _ | ci <;> rcases induct with _ | iw <;>
    simp only [bind_assoc, pure_bind, ite_bind']

/-- The recursor loop's step, split at `checkOneRecD`. -/
theorem recStepD_eq (st : StateD) (fuel : Nat) (tyNames : List NIdx) (tyTypes : List EIdx)
    (nPd nTypes nCtors : Nat) (r : IndRecRec) :
    recStepD st fuel tyNames tyTypes nPd nTypes nCtors r = (do
      match ← checkOneRecD st fuel tyNames tyTypes nPd nTypes nCtors r with
      | some a => pure (.done (some a, ()))
      | none => pure (.yield (none, ()))) := by
  unfold recStepD checkOneRecD
  simp only [bind_assoc]
  refine bind_congr fun rn => ?_
  simp only [bind_assoc, pure_bind, ite_bind']
  split_ifs
  all_goals try simp only
  refine bind_congr fun v => ?_
  split
  all_goals simp only [bind_assoc, pure_bind]
  exact bind_congr fun x => by rcases x with ⟨_ | _, _⟩ <;> rfl

/-- `allMismatchD`'s first loop body at one type record, as a check: its
`all`, resolved, against the block's type names; the message on a mismatch. -/
def checkTyAllD (st : StateD) (tyNames : List NIdx) (t : IndTypeRec) :
    AM (Option String) := do
  let an ← List.mapM st.name t.all
  if (an == tyNames) = true then pure none
  else do
    let n ← st.name t.cv.name
    let n ← readName n
    let a ← readNames an
    let ts ← readNames tyNames
    pure (some (toString "inductive type " ++ toString n ++ toString " lists " ++
      toString a ++ toString " in its all field; the block's types are " ++ toString ts))

/-- The second loop's body at one recursor record, as `checkTyAllD`. -/
def checkRecAllD (st : StateD) (tyNames : List NIdx) (r : IndRecRec) :
    AM (Option String) := do
  let an ← List.mapM st.name r.all
  if (an == tyNames) = true then pure none
  else do
    let n ← st.name r.cv.name
    let n ← readName n
    let a ← readNames an
    let ts ← readNames tyNames
    pure (some (toString "recursor " ++ toString n ++ toString " lists " ++
      toString a ++ toString " in its all field; the block's types are " ++ toString ts))

/-- A check as a loop step: a message stops the loop with it. -/
def allStepD (c : AM (Option String)) :
    AM (ForInStep (Option (Option String) × Unit)) := do
  match ← c with
  | some m => pure (.done (some (some m), ()))
  | none => pure (.yield (none, ()))

/-- `allMismatchD`'s first loop, `for t in tys`. -/
def allMismatchTysD (st : StateD) (tyNames : List NIdx) (tys : List IndTypeRec) :
    AM (Option (Option String) × Unit) :=
  forIn tys (none, ()) fun t _ => allStepD (checkTyAllD st tyNames t)

/-- `allMismatchD`'s second loop, `for r in rcs`. -/
def allMismatchRecsD (st : StateD) (tyNames : List NIdx) (rcs : List IndRecRec) :
    AM (Option (Option String) × Unit) :=
  forIn rcs (none, ()) fun r _ => allStepD (checkRecAllD st tyNames r)

/-- **`allMismatchD` IS its transcription composed.** -/
theorem allMismatchD_unfold (st : StateD) (tyNames : List NIdx) (tys : List IndTypeRec)
    (rcs : List IndRecRec) :
    allMismatchD st tyNames tys rcs = (do
      let r ← allMismatchTysD st tyNames tys
      match r.1 with
      | none =>
        let r2 ← allMismatchRecsD st tyNames rcs
        match r2.1 with
        | none => pure none
        | some a => pure a
      | some a => pure a) := by
  unfold allMismatchD allMismatchTysD allMismatchRecsD allStepD checkTyAllD checkRecAllD
  simp only [bind_assoc, pure_bind, ite_bind']
  congr 1
  funext r
  rcases r with ⟨_ | _, _⟩
  · exact bind_congr fun r2 => by rcases r2 with ⟨_ | _, _⟩ <;> rfl
  · rfl

end ConRon.Refine2.Frontend
