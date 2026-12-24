/-
# `ConRon.Bridge.Core.Memo` — the memo wrappers of the knot's slots

DESIGN §8.2, and `_tmp/t97/conleche-arena-history.md` §2.3's middle piece:
between the body walks (`Bridge/Core/Arms/*.lean`) and the fuel induction
(`Bridge/Core/Induction.lean`) sit **the memo wrapper steps** — con-leche's
`Verify/Cached/KnotC.lean`, whose `memoEI_*_sim` / `memoBI_defeq_sim`
theorems are the same as this module's wrapper steps.  The `whnfCore` slot
has no wrapper: it is the loop itself, which follows official `whnf_core`'s
memo policy step by step (con-leche's task #572; `Arms/WhnfCore.lean`), and
`memoWhnfCore_step` is its body spec.  The eager slot is the `defeq`
wrapper at `eager := true` on the eager tower's own memos, swapped in and back
out around it (`memoDefeqE_step`, at the end of the module).

A slot of `Arena/Core.lean`'s `coreKnot` at `fuel + 1` is

```lean
fun d e => do
  if whnfStuckTag e then pure e              -- the stuck-tag lever (DESIGN, task #97-P6-7)
  else match (← get).caches.whnfC[e]? with
  | some x => pure x                          -- the HIT
  | none   => do let x ← whnfBody …; whnfSet e x; pure x
```

so the wrapper has **three** branches where con-leche's `memoEI` has two, and
the extra one is the arena's own: the head kinds the body returns unchanged
are read off the handle's tag without touching the store at all (the
`whnfCore` loop makes the same test at each step).  Its obligation is that the
body answers those tags with themselves — below, as
`denote_stuck_of_whnfStuckTag` / `whnf_of_stuck` and, for the loop,
`denote_stuck_of_whnfCoreStuckTag` / `whnfCore_of_stuck` — and it is where
DESIGN §8.3's "index inequality IS structural inequality" is cashed for the
first time in the Core tier.

The other two branches are con-leche's:

* **the hit** consumes `CacheOK`'s clause at the query key.  The clause is
  depth-universal (`∀ d, a.wscopedB d → op d a = .ok b`, the history
  report's lesson 8), so it yields the pure run at the CALL's depth with no
  further work — which is the whole reason the depth is not in the key;
* **the miss** runs the body walk and re-inserts, and the insert is where the
  run has to be made depth-universal again.  con-leche's own
  depth-invariance theorems (`Verify/Deep.lean:3066-3120`) are what does it,
  and they are the reason this module imports con-leche's `Verify` tier at
  all.

## The proofs: `vcgen` and `grind`

Each wrapper is `sym only [bridge_grind] => vcgen [the body's spec] <;> finish`:
`vcgen` generates the verification conditions inside `grind`'s symbolic
state, and `finish` closes each in the same E-graph from the three arm lemmas
of §3 (registered with `@[bridge_grind]`) and `Bridge/Grind.lean`'s
vocabulary (the store order, the state invariant's projections).  No custom
tactic, no addressing of a condition.

## No cap

The tables have no size cap (con-leche's `memoEI` has none): a setter is a
plain insert.
-/
module

public import ConRon.Bridge.Core.Knot
public import ConRon.Bridge.Grind
import ConLeche.Verify.Deep
public import ConLeche.Verify.EnvWF
import ConRon.Bridge.Specs
import ConRon.Bridge.GrindAttr

public section

namespace ConRon.Bridge.Core

set_option autoImplicit false
set_option experimental.vcgen true
set_option maxHeartbeats 1000000

open ConLeche ConRon.Arena ConRon.Bridge Std.WP
open scoped Lean.Order

/-! ## 1. The knot's slots, unfolded once

A definition the verification condition generator would rewrite forever
needs its clauses as lemmas (DESIGN, task #97-P3-0, rule 9).  `coreKnot`
recurses on the fuel, so one `rfl` per slot at `fuel + 1` unfolds it exactly once — and,
because the arena's knot carries its memo probes INLINE (DESIGN, task #97c,
deviation 6), these equations are also the only place in the bridge where
the probe's shape is written down. -/

/-- con-leche: ConLeche/Cached/CoreC.lean:1918-1923 whnfCoreI — the
`whnfCore` slot at `fuel + 1`: the loop itself, which reads and writes the
memo (`Arms/WhnfCore.lean`). -/
theorem coreKnot_whnfCore_succ (mode : CheckMode) (eager : Bool) (fe : IFEnv) (fuel : Nat)
    (c : Bool) (d : Nat) (i : EIdx) :
    (coreKnot mode eager fe id (fuel + 1)).whnfCore c d i =
      whnfCoreBody mode (coreKnot mode eager fe id fuel) fe c d i := by
  rw [ConRon.Arena.coreKnot]; rfl

/-- con-leche: ConLeche/Cached/CoreC.lean:1916-1979 coreKnotI — the `whnf`
slot at `fuel + 1`. -/
theorem coreKnot_whnf_succ (mode : CheckMode) (eager : Bool) (fe : IFEnv) (fuel d : Nat)
    (i : EIdx) :
    (coreKnot mode eager fe id (fuel + 1)).whnf d i =
      (do
        if whnfStuckTag i then pure i
        else
        match (← get).caches.whnfC[i]? with
        | some x => pure x
        | none => do
          let x ← whnfBody (coreKnot mode eager fe id fuel) fe d i
          whnfSet i x
          pure x) := rfl

/-- con-leche: ConLeche/Cached/CoreC.lean:1916-1979 coreKnotI — the `infer`
slot at `fuel + 1`. -/
theorem coreKnot_infer_succ (mode : CheckMode) (eager : Bool) (fe : IFEnv) (fuel d : Nat)
    (i : EIdx) :
    (coreKnot mode eager fe id (fuel + 1)).infer d i =
      (do
        match (← get).caches.inferC[i]? with
        | some x => pure x
        | none => do
          let x ← inferBody (coreKnot mode eager fe id fuel) fe d i
          inferSet i x
          pure x) := rfl

/-- con-leche: ConLeche/Cached/CoreC.lean:1893-1906 memoBI — the `defeq` slot
at `fuel + 1`, keyed on the ORDERED pair with the verdict. -/
theorem coreKnot_defeq_succ (mode : CheckMode) (eager : Bool) (fe : IFEnv) (fuel d : Nat)
    (a b : EIdx) :
    (coreKnot mode eager fe id (fuel + 1)).defeq d a b =
      (do
        match (← get).caches.defeqC[(a, b)]? with
        | some x => pure x
        | none => do
          let x ← defeqBody mode eager (coreKnot mode eager fe id fuel) fe d a b
          defeqSet a b x
          pure x) := rfl

/-- con-leche: ConLeche/Cached/CoreC.lean:1488-1561 coreKnotI — the eager
slot at `fuel + 1`: the `defeq` memo at `eager := true` over the knot at
`eager := true` one level down, between entering the eager tower's memos and
leaving them (con-leche's `withEagerMemos`). -/
theorem coreKnot_defeqE_succ (mode : CheckMode) (eager : Bool) (fe : IFEnv) (fuel d : Nat)
    (a b : EIdx) :
    (coreKnot mode eager fe id (fuel + 1)).defeqE d a b =
      (do
        let saved ← enterEager eager
        match (← get).caches.defeqC[(a, b)]? with
        | some x => do
          leaveEager saved
          pure x
        | none => do
          let x ← defeqBody mode true (coreKnot mode true fe id fuel) fe d a b
          defeqSet a b x
          leaveEager saved
          pure x) := rfl

/-- con-leche: ConLeche/Cached/CoreC.lean:1966-1979 coreKnotI — the `inferIO`
slot at `fuel + 1`: the io body under the io-grade view of the knot one
level down, at every mode (con-leche task #346). -/
theorem coreKnot_inferIO_succ (mode : CheckMode) (eager : Bool) (fe : IFEnv) (fuel d : Nat)
    (i : EIdx) :
    (coreKnot mode eager fe id (fuel + 1)).inferIO d i =
      (do
        match (← get).caches.inferIOC[i]? with
        | some x => pure x
        | none => do
          let x ← inferBodyIO (CoreFnsA.ioView (coreKnot mode eager fe id fuel)) fe d i
          inferIOSet i x
          pure x) := rfl

/-! ## 2. The six cache setters' specs

One equation each, a plain insert.  Stated as a whole
`AState` equality rather than as a table equation plus thirteen frames: the
setter is one `set` of one record update, so the equation IS the spec and
every frame condition a caller needs falls out of it by `simp`. -/

/-! ## 3. The cache invariant under an insert

con-leche's `CSOK.insert*` (`Verify/Cached/KnotC.lean:51-174`), through the
generic lemma so that the six per-table versions are one line each. -/

/-! ### The six per-table versions

Each rebuilds `CacheOK` from the thirteen clauses that did not move plus the
one that did.  `CacheOK` is a flat fourteen-field structure, so the pattern is
mechanical; the reason it is not one generic lemma is that the field being
updated is different in each. -/

/-! ### `CheckOK` past a cache insert

The store, the pins and the environment index do not move, so the whole
invariant follows from the cache clause alone. -/

/-- con-leche: none — `CheckOK` from `CacheOK` at a state whose store, pins
and index are the old ones. -/
theorem CheckOK.ofCache {knot knot' : KnotInv} {env : Env} {fe : IFEnv}
    {s s' : AState} (h : CheckOK knot' env fe s) (hc : CacheOK knot env s')
    (hst : s'.store = s.store) (hp : s'.pins = s.pins) :
    CheckOK knot env fe s' where
  state := ⟨hst ▸ h.state.wf⟩
  caches := hc
  pins := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp only [hst, hp] <;>
      first
        | exact h.pins.ready | exact h.pins.names | exact h.pins.reserved
        | exact h.pins.emptyLevels | exact h.pins.zeroLevel
        | exact h.pins.sortOne | exact h.pins.anon
  ienv := by
    refine ⟨?_, ?_, ?_, ?_, h.ienv.flags, ?_⟩ <;> simp only [hst]
    · exact h.ienv.hit
    · exact h.ienv.cover
    · exact h.ienv.tblHit
    · exact h.ienv.tblCover
    · exact h.ienv.lits


/-! ### The three arms of a memo wrapper, as lemmas

Every wrapper of §5 has the same three exits — the stuck tag, the cache hit,
the miss re-inserted — and each is one lemma here, stated in the shape the
verification condition has and registered with `@[bridge_grind]`, so that
each wrapper's proof is `vcgen` with `finish` (`Bridge/Grind.lean`), not a
list of arms.  Every variable of a registered lemma occurs in its pattern: the
miss lemmas take the body's answer as ONE premise (`SimE`/`SimV`, the
callee's own postcondition atom) instead of its parts, whose answer
`grind` could not bind; the hit lemmas' patterns name the state invariant and
the table probe besides the answer.
`row_of_run` is the depth-universal row from one run at the query's depth
(the history report's lesson 8). -/

/-- con-leche: ConLeche/Verify/SimI.lean:250 RelE — **a `SimE` answer, opened**:
the answer handle's denotation, its scope and the run, for a
caller that composes the answer with another walk's. -/
theorem SimE.inv {op : Nat → Expr → CheckM Expr} {d : Nat} {e : Expr}
    {st : EStore} {r : EIdx} (h : SimE op d e st r) :
    ∃ v, denoteE st r = some v ∧ Expr.WScoped d v ∧ op d e = .ok v := h
grind_pattern [bridge_grind] SimE.inv => SimE op d e st r

/-! ## 4. The stuck-tag branch (DESIGN, task #97-P6-7)

The arena's third branch, which con-leche's `memoEI` has no counterpart for:
six head kinds are answered off the handle word alone, with neither a store
read nor a memo probe.  Its soundness obligation is that con-leche's own body
returns those six unchanged, and DESIGN §8.3's licence for reading the kind
off the tag is `EStore.tagOf_of_view` (`Bridge/Rel.lean`) — a handle carries
the tag of its own view on a well-formed store. -/

/-! ## 5. The six memo-wrapper steps

con-leche's `Verify/Cached/KnotC.lean:175-529`, one per slot: from the body
walk at fuel `f`, the SLOT at fuel `f + 1`. -/

/-! ## 6. The dispatch step

Every body of the knot opens with `match ← view e with …`.  The body theorems
are proved as a case split on the tag, with one child per group of that
dispatch, and each child starts here: at a state whose store views the
handle as `v`, the program `view i >>= f` is `f v`. -/

/-- con-leche: none — **sequencing at a pinned state**: a triple for `x`
whose postcondition names its facts, and one for the continuation at every
state those facts hold of, make a triple for `x >>= f`.  This is what lets
a long arm be proved stage by stage, each stage's facts introduced by NAME,
instead of as one `vcgen` whose verification conditions carry forty
inaccessible hypotheses. -/
theorem triple_seq {α β : Type} {x : AM α} {f : α → AM β} {s₀ : AState}
    {Q : α → AState → Prop} {R : β → AState → Prop}
    (hx : ⦃fun s => s = s₀⦄ x ⦃fun a s => Q a s; ⊤⦄)
    (hf : ∀ a s₁, Q a s₁ → ⦃fun s => s = s₁⦄ f a ⦃fun b s => R b s; ⊤⦄) :
    ⦃fun s => s = s₀⦄ (x >>= f) ⦃fun b s => R b s; ⊤⦄ := by
  exact Triple.bind x f (fun a s => Q a s) hx fun a =>
    ⟨fun s hs => (hf a s hs).le_wp s rfl⟩


/-- con-leche: none — **the `view` dispatch**: `view i` reads the store and
touches nothing, so a triple for the arm the store selects is a triple for
the whole dispatch.  `view_spec` names the view the store decodes, which is
`v` (`triple_seq`, no verification conditions). -/
theorem view_bind_triple {α : Type} {s₀ : AState} {i : EIdx} {v : ENodeView}
    (hv : s₀.store.view i = some v) {f : ENodeView → AM α}
    {Q : α → AState → Prop}
    (h : ⦃fun s => s = s₀⦄ f v ⦃fun r s' => Q r s'; ⊤⦄) :
    ⦃fun s => s = s₀⦄ (view i >>= f) ⦃fun r s' => Q r s'; ⊤⦄ :=
  triple_seq (view_spec s₀ i) fun _ _ ⟨hs, hv'⟩ => by
    subst hs; cases hv.symm.trans hv'; exact h

/-- con-leche: none — **`view_bind_triple` behind the tag-first twin's test**:
the twin tests the handle's TAG before it reads the node wherever the Rust
does, `if i.tag == t then (view i >>= f) else e`.
At a handle whose view is known the test is decided by the view's own tag
(`EStore.tagOf_of_view`), and on the `else` side the continuation's
catch-all arm IS `e`, so a proof of the view-first form carries over. -/
theorem tag_view_bind_triple {α : Type} {s₀ : AState} {i : EIdx} {v : ENodeView}
    {t : UInt32} (hv : s₀.store.view i = some v) {f : ENodeView → AM α}
    {e : AM α} {Q : α → AState → Prop}
    (h : ⦃fun s => s = s₀⦄ f v ⦃fun r s' => Q r s'; ⊤⦄)
    (he : v.tagOf ≠ t → f v = e) :
    ⦃fun s => s = s₀⦄ (if i.tag == t then (view i >>= f) else e)
      ⦃fun r s' => Q r s'; ⊤⦄ := by
  by_cases ht : (i.tag == t) = true
  · rw [ite_eq_left ht]; exact view_bind_triple hv h
  · rw [ite_eq_right ht, ← he (by rw [← EStore.tagOf_of_view hv]; simpa using ht)]
    exact h

/-- con-leche: none — `tag_view_bind_triple` when the tag test's `else`
branch is NOT the view match's own fallthrough (the `.proj` arm of
a walk whose dangling view and non-constant head fail with different
errors): each branch is given its own triple. -/
theorem tag_view_bind_triple_else {α : Type} {s₀ : AState} {i : EIdx}
    {v : ENodeView} {t : UInt32} (hv : s₀.store.view i = some v)
    {f : ENodeView → AM α} {e : AM α} {Q : α → AState → Prop}
    (h : ⦃fun s => s = s₀⦄ f v ⦃fun r s' => Q r s'; ⊤⦄)
    (he : v.tagOf ≠ t → ⦃fun s => s = s₀⦄ e ⦃fun r s' => Q r s'; ⊤⦄) :
    ⦃fun s => s = s₀⦄ (if i.tag == t then (view i >>= f) else e)
      ⦃fun r s' => Q r s'; ⊤⦄ := by
  by_cases ht : (i.tag == t) = true
  · rw [ite_eq_left ht]; exact view_bind_triple hv h
  · rw [ite_eq_right ht]
    exact he (by rw [← EStore.tagOf_of_view hv]; simpa using ht)

/-- con-leche: none — **the consequence rule at a pinned state**, for the
same reason as `triple_seq`: a callee's published postcondition, read by
name. -/
theorem triple_mono {α : Type} {x : AM α} {s₀ : AState}
    {Q Q' : α → AState → Prop}
    (h : ⦃fun s => s = s₀⦄ x ⦃fun r s => Q r s; ⊤⦄)
    (hq : ∀ r s, Q r s → Q' r s) :
    ⦃fun s => s = s₀⦄ x ⦃fun r s => Q' r s; ⊤⦄ := by
  exact ⟨Triple.entails_wp_of_post h hq⟩


/-- con-leche: none — **a `pure` exit** at a pinned state. -/
theorem triple_pure_post {α : Type} {s₀ : AState} {v : α}
    {Q : α → AState → Prop} (h : Q v s₀) :
    ⦃fun s => s = s₀⦄ (pure v : AM α) ⦃fun r s => Q r s; ⊤⦄ := by
  vcgen
  subst_vars; exact h

/-- con-leche: none — **a failure claims nothing** (exception postcondition `⊤`), at any pinned
state and any postcondition: every throwing exit of a staged arm is this. -/
theorem triple_fail {α : Type} {s₀ : AState} {e : ConRon.Arena.CheckError}
    {Q : α → AState → Prop} :
    ⦃fun s => s = s₀⦄ (fail e : AM α) ⦃fun r s => Q r s; ⊤⦄ := by
  -- `fail`'s native spec has a schematic postcondition: no verification
  -- condition at all
  vcgen

/-- con-leche: none — the same at the expression store. -/
theorem triple_failDanglingE {α : Type} {s₀ : AState}
    {Q : α → AState → Prop} :
    ⦃fun s => s = s₀⦄ (failDanglingE : AM α) ⦃fun r s => Q r s; ⊤⦄ :=
  triple_fail (Q := Q)


/-! ### The eager slot (con-leche's `withEagerMemos`)

The eager slot swaps the eager tower's stored memos in for the comparison and
back out after it.  The invariant follows the swap, as con-leche's
`CSOK.enterEager`/`CSOK.leaveEager`: the entered state is `CheckOK` at
`eager := true` (its six fields are the stored set, backed there by
`CacheOK.eager`; its eager slot is empty), and the left state takes its six
fields from the caller's saved set and its eager set — the run's six fields —
from the run's state at `eager := true`.  At `eager := true` nothing moves.
What `enterEager` hands to `leaveEager` is stated by `SavedOK`. -/

end ConRon.Bridge.Core
