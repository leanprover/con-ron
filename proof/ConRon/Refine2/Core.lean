/-
# `ConRon.Refine2.Core` — Theorem 2 for `arena::core`

**Task #97-P5-Core.**  The checker core's refinement: `arena::core`'s six knot
entries against `Arena/Core.lean`'s `coreKnot` and `Arena/CoreIO.lean`'s
`coreKnotIO` (the gated knot went with con-leche's modeled route, task #105).

| file | what | closed |
|---|---|---|
| `Core/Probes.lean` | the eight `Caches` probes and the eight writes the knot's slots and the delta step call (the cheap `whnfCore` memo, task #109, is the eighth) | all |
| `Core/KnotRel.lean` | `laneKnot` / `laneKnotAt` (the port's `u32` lane and `bool` io flag as the twin's record), `CoreCtx`, and the two relations `KnotRel f` / `BodyRel f` | — |
| `Core/Induction.lean` | `knotRel_zero`, the six `knotRel_succ_*` fields, `knotRel_succ : BodyRel f → KnotRel (f + 1)` and the fuel induction `knot_rel` | all |
| `Core/Entries.lean` | the six fueled entry points, from `KnotRel` — what the Checker tier consumes | all |
| `Core/Arms.lean` | the tier index, `bodyRel_of_knot : ∀ f, KnotRel f → BodyRel f` and the census of the ≈ 95 helpers under it | **open** |
| `Core/Arms/Sort.lean` | the `view`/tag agreement — the ten-way `EStore_view_tagOf` and the `sort` projection — and `ensure_sort_refines` | all |
| `Core/Arms/Delta.lean` | the environment index's reader `ifenv_find_abs`, the level-list length, `ExprOpsHyp` (task #97-P5-Core-2) | all |
| `Core/LS/Unfold.lean` | the delta step with its β steps, **`unfold_definition_ls`**, in lockstep (task #230) | all |
| `Core/Arms/Loops.lean` | the `whnf` loop's second fuel dimension — `whnf_step`/`whnf_loop`/`whnf_body`; `defeq_body_refines` (its two lazy-delta loops recurse on their own budget, `Core/LS/Defeq.lean`) | all |
| `Core/Arms/Batched.lean` | the five batched clauses of tasks #97-P6-9, -11, -12 and -14 | 0 of 5 |
| `Core/Bracket.lean` | **the per-declaration bracket** (task #97-P5-Bracket): `ScratchClosed`, `ext_bracket`, and `flush_caches` / `enter_scratch` / `drop_scratch` — one bracket lemma with a side condition, because `drop_scratch` cannot be a `SimS` | all |

**The tier's one idea** is `KnotRel`: §3.4 forbids the port a record of
closures, so `arena::core` dispatches on a `lane : u32` where the twin picks a
`CoreFnsA` field, and the refinement's job is to make those two the same
thing at every fuel.  Written before any `core` lemma, as task #97-P5-1 asked.
-/
import ConRon.Refine2.Core.Probes
import ConRon.Refine2.Core.KnotRel
import ConRon.Refine2.Core.Induction
import ConRon.Refine2.Core.Entries
import ConRon.Refine2.Core.Arms
import ConRon.Refine2.Core.Bracket
