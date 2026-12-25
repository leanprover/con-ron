/-
# `ConRon.Bridge.Core.Walks.PropRead` — the head-symbol prop-ness readers

`Arena/PropRead.lean` is nine state-only readers (`peelNeverPis`, `numArgs`,
`residualPW`, `headTypePW`, `typeSortPW`, `headProofPW`, `proofPW`,
`notProofFast`, `isProofFast`), shaped as `Walks/Nat.lean`'s walks: no knot,
no fuel on the pure side, each an EQUATION with the con-leche function of the same name at
`find? := env.find?`.  This module is that, then the three walks that
stand on it (`propIrrel`, `annotPwPi`, `annotPwLam`).

## The shape

* **The three view-only readers** (`peelNeverPis`, `numArgs`, `residualPW`)
  leave the state alone: `s' = s₀`.
* **The four that read a constant's stored type** (`headTypePW`,
  `typeSortPW`, `headProofPW`, `proofPW`) and the two arms above them may
  run `readNamesM` / `readLevelsM`, which move the two readback memos — so
  their postcondition is `CheckOK mode knot env fe s' ∧ s'.store = s₀.store ∧
  s'.pins = s₀.pins`, the frame `Walks/Frame.lean`'s `ReadbackFrame`
  delivers.  The store EQUATION is stronger than `Ext` and is what these
  readers actually satisfy (nothing is interned: `toConstantVal` is pure).
* **Every reader is stated in ANSWER shape**: each one is reached, inside
  this file or from a caller, through another call's answer (`getAppFn`'s
  head, `peelPisW`'s residual, `toConstantVal`'s stored type, the knot's
  `whnfCore` answers).  None carries well-scopedness: the readers look at
  head shape only.

## The index lookup

`fe.find? I` against `env.find? nm` is `Bridge/Grind.lean` §8's `IndexAt`:
the stored record denotes the environment's, and `toConstantVal` is pure.
The has-parameters cutoff (DESIGN, task #97-P6-10) is con-leche's own
`Level.substPW_eq_self`.

## The proofs

Every reader is `sym only [bridge_grind, …] => vcgen [f, callee specs…] <;>
finish`.  The readers are stated with their answer
as an EQUATION through `Option.map` of the con-leche function at whatever the
subject denotes (`(denoteE s₀.store h).map (Expr.binderDom k) = …`), or at a
given denotation where the caller names it (`headTypePW_specX`,
`headProofPW_specX`); con-leche's functions are each ONE equation over tags
and projections, passed locally to the walk that unfolds them (they are
recursive, so a registered rule would unfold them at every call); the
`view*` projections are facts keyed by the projection and the denotation
(`BindAt`, `AppAt`, …); the index at a constant is `Bridge/Grind.lean` §8's
`IndexAt`.  `substPWAt`'s cutoff and `rawNatLit?`'s literal arm
meet the same `grind` limitation (`_tmp/corpus/vcgen-grind/
nested-ctor-fallthrough-hyp.lean`) and the same workaround: `vcgen` runs on
the twin with the nested pattern as a `Bool` test (`substPWAt_split`).
-/
module

import ConRon.Bridge.Core.Walks.Proj
public import ConRon.Bridge.Grind
import ConRon.Bridge.Core.Walks.Spine
import ConRon.Bridge.Core.Walks.Cached
public import ConRon.Bridge.Core.Walks.Spec
import ConRon.Bridge.Core.Memo
public import ConRon.Bridge.Core.Knot
public import ConLeche.Verify.Knot
import ConRon.Bridge.SpecsL
import ConRon.Bridge.Specs
import ConRon.Bridge.GrindAttr

public section

namespace ConRon.Bridge.Core

set_option autoImplicit false
set_option experimental.vcgen true
set_option maxHeartbeats 1000000

open ConLeche ConRon.Arena ConRon.Bridge Std.WP
open scoped Lean.Order

variable {mode : CheckMode} {knot : KnotInv} {env : Env} {fe : IFEnv}

/-! ## 1. Facts the readers need and no tier had -/

/-- con-leche: ConLeche/Kernel/Level.lean:203-205 Level.substPW — **the
cutoff** of the arena's `substPWAt` (DESIGN, task #97-P6-10): a datum that names no
parameter (`never`, or `ifAllZero []`) is its own substitution, so answering
`pw` without the two readbacks is con-leche's `map`. -/
theorem substPW_cutoff {ks : List ConLeche.Name} {vs : List Level}
    {pw : PropWhen} (h : ∀ a as, pw ≠ .ifAllZero (a :: as)) :
    Level.substPW ks vs pw = pw := by
  cases pw with
  | never => rfl
  | ifAllZero ps =>
    cases ps with
    | nil => rfl
    | cons a as => exact absurd rfl (h a as)

/-- con-leche: none — `viewConstName` reads the store and moves nothing. -/
theorem viewConstName_spec (s₀ : AState) (h : EIdx) :
    ⦃fun s => s = s₀⦄ viewConstName h
    ⦃fun r s' => s' = s₀ ∧ r = s₀.store.viewConstName h; ⊤⦄ := by
  vcgen [viewConstName] with finish

/-! ## The readers' vocabulary

The `view*` projections the readers read are `Bridge/Grind.lean` §6's
(`view_of_view*`, guarded at the read).  Here: a stored
projection entry's body; a handle list read at an index; the readbacks at the
tier's invariant. -/

/-- con-leche: none — a stored projection entry's body denotes the entry's. -/
def EntryAt (st : EStore) (en : IProjEntry) : Option ProjEntry → Prop
  | some p => denoteE st en.body = some p.body
  | none => True

/-- con-leche: none — `denoteProjEntry`'s body field, at the denotation. -/
theorem entryAt (st : EStore) (en : IProjEntry) : EntryAt st en (denoteProjEntry st en) := by
  cases h : denoteProjEntry st en with
  | none => trivial
  | some p => exact (denoteProjEntry_inv h).2.2.2.1
grind_pattern [bridge_grind] entryAt => denoteProjEntry st en

/-- con-leche: none — a projection entry, or a default. -/
@[expose] def projOf : Option ProjEntry → ProjEntry | some p => p | none => default

/-- con-leche: none — the index's projection-table answer against the
environment's: found together, and a found entry's body denotes. -/
def ProjFound (st : EStore) : Option IProjEntry → Option ProjEntry → Prop
  | some en, some p => denoteE st en.body = some p.body
  | none, none => True
  | _, _ => False

/-- con-leche: none — `ProjFound` at a found entry: the environment found one
too, and its body is the entry's. -/
theorem ProjFound.some {st : EStore} {en : IProjEntry} {o : Option ProjEntry}
    (H : ProjFound st (some en) o) :
    o = some (projOf o) ∧ denoteE st en.body = some (projOf o).body := by
  cases o with
  | none => exact H.elim
  | some p => exact ⟨rfl, H⟩
grind_pattern [bridge_grind] ProjFound.some => ProjFound st (some en) o

/-- con-leche: none — `ProjFound` at a miss: the environment missed too. -/
theorem ProjFound.none {st : EStore} {o : Option ProjEntry} (H : ProjFound st none o) :
    o = none := by
  cases o with
  | none => rfl
  | some p => exact H.elim
grind_pattern [bridge_grind] ProjFound.none => ProjFound st none o

/-- con-leche: none — `readLevelsM` at the tier's invariant. -/
theorem readLevelsM_specC (s₀ : AState) (h : LsIdx) (hok : CheckOK knot env fe s₀) :
    ⦃fun s => s = s₀⦄ readLevelsM h
    ⦃fun us s' => CheckOK knot env fe s' ∧ s'.store = s₀.store ∧ s'.pins = s₀.pins ∧
        denoteLs s₀.store.lss h = some us; ⊤⦄ :=
  triple_mono (readLevelsM_spec s₀ h hok.caches.readLs)
    (fun _ _ ⟨hst, hm, hp, hc, hd, hLs⟩ =>
      ⟨CheckOK.ofReadbackFrame hok (ReadbackFrame.ofReadLs hst hm hp hc hLs), hst, hp, hd⟩)

/-! ### `Option` readings of con-leche's answers -/

/-! ## 2. con-leche's readers as equations over tags and projections

One equation per function (per arm of its structural argument); each is
recursive, so each is passed to the walk that unfolds it, not registered. -/

/-! ## 3. The view-only readers

`peelPis` is `Walks/Proj.lean`'s `peelPis_spec` (the recursor's and the
projection certificate's arity read it too). -/

/-! ## 3b. The identity-like wrappers (con-leche's task #342) -/

/-! ## 4. The head readers -/

/-- con-leche: ConLeche/Kernel/FEnv.lean:256-260 FEnv.findProj? —
`findProjAt` with its answer as `ProjFound` (found together, and a found
entry's body denotes the environment's). -/
theorem projFoundAt {s : AState} {T : NIdx} {i : Nat} {Tn : ConLeche.Name}
    (hok : CheckOK knot env fe s) (hT : denoteN s.store.ns T = some Tn) :
    ProjFound s.store (fe.findProj? T i) (env.findProj? Tn i) := by
  obtain ⟨hsome, hnone⟩ := IFEnv.findProj?_spec T i Tn hok hT
  cases hr : fe.findProj? T i with
  | some en =>
    obtain ⟨p, hp1, hp2⟩ := hsome en hr
    rw [hp2]
    have h := entryAt s.store en
    rw [hp1] at h
    exact h
  | none => rw [hnone hr]; trivial

/-- con-leche: none — `ProjFound` at a handle's denotation, so that the lookup's
fact is keyed by the arena's lookup alone (`IndexAt`'s shape). -/
def ProjFoundAt (env : Env) (st : EStore) (r : Option IProjEntry) (i : Nat) :
    Option ConLeche.Name → Prop
  | some Tn => ProjFound st r (env.findProj? Tn i)
  | none => True

/-- con-leche: none — `projFoundAt` keyed by the invariant and the arena's
lookup. -/
theorem projFoundAt' {s : AState} (hok : CheckOK knot env fe s) (T : NIdx) (i : Nat) :
    ProjFoundAt env s.store (fe.findProj? T i) i (denoteN s.store.ns T) := by
  cases hT : denoteN s.store.ns T with
  | none => trivial
  | some Tn => exact projFoundAt hok hT
grind_pattern [bridge_grind] projFoundAt' => CheckOK knot env fe s, fe.findProj? T i

/-- con-leche: none — `ProjFoundAt` at a denoting handle. -/
theorem ProjFoundAt.some {st : EStore} {r : Option IProjEntry} {i : Nat}
    {Tn : ConLeche.Name} (H : ProjFoundAt env st r i (some Tn)) :
    ProjFound st r (env.findProj? Tn i) := H
grind_pattern [bridge_grind] ProjFoundAt.some => ProjFoundAt env st r i (some Tn)

/-! ## 5. The two arms

Both decide a GUARD of `propIrrel`, so each states BOTH Bool outcomes: the
answer is an equation with con-leche's `Bool`, which is the negative half as
much as the positive one. -/

/-! ### `propIrrel`'s pure side at its five exits -/

/-! ### `propIrrel` -/

/-! ## 6. The axiom census -/

section Census

#print axioms substPW_cutoff
/-! **The readers.** -/
/-! **The walk that waited on them.** -/

end Census

end ConRon.Bridge.Core
