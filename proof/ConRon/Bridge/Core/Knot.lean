/-
# `ConRon.Bridge.Core.Knot` — Theorem 1's statement for the checker core

DESIGN §8.2's **Theorem 1** at the knot: the slots of the arena twin's
`coreKnot` at fuel `f` refine con-leche's own entry points on
well-scoped inputs.  This module holds the STATEMENT (`KnotSpec`), the answer
relations it is phrased with, and the fuel-zero base case; the per-body arm
lemmas are `Bridge/Core/Arms/*.lean`, the memo-wrapper steps are
`Bridge/Core/Memo.lean`, and the induction that ties them is
`Bridge/Core/Induction.lean`.

## The shape, and where it comes from

con-leche built exactly this tower twice — once over its own arena
(`Verify/SimIKnot.lean`'s `SSimI`, quoted in
`_tmp/t97/conleche-arena-history.md` §2.3) and once over its cached tier
(`Verify/Cached/KnotC.lean`'s `SSimC`) — and the architecture is the same
three pieces both times: **one walk per twin body, five memo wrapper steps,
one knot induction**.  `KnotSpec` is `SSimC` with

| con-leche | here |
|---|---|
| `CSOK mode eager env s` | `CheckOK (.backed lim eager) env fe s` (`Bridge/StateOK.lean`) |
| `RelC i e` (the cached tier's erasure) | `denoteE s₀.store i = some e` |
| `SimC mode env s₀ (RelEC d) c p` | the `Std.WP` triple `⦃fun s => s = s₀⦄ c ⦃fun r s' => …; ⊤⦄` |
| `(pureFns .verified eager env).whnfCore d e` | `ConLeche.whnfCore (.verified lim) eager env d e = .ok v` |

Only the twin has fuel.  con-leche's pure knot is a least fixed point
(`ConLeche/Kernel/TypeChecker.lean`, unfolded by `Verify/Knot.lean`'s
`*_unfold`), so the induction is on the twin's level `f` alone, and every
level's answers are the fixed point's.

## Why the exception postcondition is `⊤`

Partial correctness (`⦃P⦄ c ⦃Q; ⊤⦄`), as everywhere in this library: a (B)
function may fail and Theorem 1 claims nothing then — con-leche's `SimAt`
(`Verify/SimI.lean:244`) has the same shape, and DESIGN §8.2's statement of
Theorem 1 is an implication out of `= .ok …`.

## Why the pure side is an equation

DESIGN §8.2: the bridge delivers `ConLeche.checkDecl (.verified lim) (pureOps (.verified lim)) … = .ok …`,
and `checkDeclsPure_inv` consumes it.  Until con-leche's fuel-free pure tier
the answer relations carried an `∃ F`, merged by `max` and fuel monotonicity
wherever a walk combined two answers; now an answer is the equation
`op d e = .ok v` and two answers combine by rewriting.  A cache row is used at
the query's depth rather than the insert's, so `CacheOK`'s clause is
depth-universal, `∀ d, a.wscopedB d → op d a = .ok b` (`Bridge/StateOK.lean`).
-/
module

public import ConLeche.Verify.Shift
public import ConRon.Bridge.Grind
import ConRon.Bridge.GrindAttr
public import ConRon.Arena.Core

public section

namespace ConRon.Bridge.Core

set_option autoImplicit false
set_option experimental.vcgen true

open ConLeche ConRon.Arena ConRon.Bridge Std.WP
open scoped Lean.Order

variable {lim : Nat}

/-! ## The answer relations

Two shapes, because the slots have two result types: four answer a handle
and `defeq`/`defeqE` answer a `Bool`.  Both are `Bridge/Rel.lean`'s `RelE`/`RelV`
pattern with the pure side's equation and the well-scopedness of the
answer folded in — the two extra facts every CALLER of a slot needs and that
con-leche's `RelEC` carries for the same reason. -/

/-- con-leche: ConLeche/Verify/SimI.lean:250 RelE — **the handle-valued
answer relation of a core entry point**: the answer handle denotes a
well-scoped `v` that con-leche's own operation answers.

The `WScoped d v` conjunct is not decoration: the memo insert
(`Bridge/Core/Memo.lean`) needs it to restate the run in `CacheOK`'s
depth-universal form, and every caller that feeds an answer back into another
slot needs it as that call's precondition. -/
@[expose] def SimE (op : Nat → Expr → CheckM Expr) (d : Nat) (e : Expr)
    (st' : EStore) (r : EIdx) : Prop :=
  ∃ v, denoteE st' r = some v ∧ Expr.WScoped d v ∧ op d e = .ok v

/-- con-leche: ConLeche/Verify/SimI.lean:252 RelV — the `Bool`-valued answer
relation, for the `defeq` slot.  No store and no scope check: the answer names
no handle. -/
@[expose] def SimV (op : Nat → Expr → Expr → CheckM Bool) (d : Nat)
    (a b : Expr) (x : Bool) : Prop :=
  op d a b = .ok x

/-! ## The knot statement

The slots of `ConRon.Arena.coreKnot .verified eager fe id f` — which is
`Arena/Core.lean`'s `pureFnsA .verified eager fe f`, the MEMOIZED knot (deviation 5 of
task #97c: the arena has one knot and the memo probes are inline in its
slots) — against con-leche's entry points of
`ConLeche/Kernel/TypeChecker.lean`; the eager slot against the eager tower's
`isDefEqCore` (`eager := true`, con-leche's `defeqE_def`). -/

/-- con-leche: ConLeche/Verify/Cached/DiscC1.lean:34 SSimC
con-leche: ConLeche/Verify/SimIKnot.lean:28 SSimI
**THEOREM 1 AT THE KNOT.**  At fuel `f`, every slot of the arena's memoized
knot refines con-leche's corresponding entry point on inputs that
denote and are well scoped at the query's depth.

The record is what makes the arms writable: a body's theorem takes
`KnotSpec f` as a hypothesis and `hsim.whnfCore` goes into `vcgen`'s spec
list like any other `@[spec]` theorem (DESIGN `### Task #97s`,
rule 8 — "the record of knot hypotheses costs nothing"). -/
structure KnotSpec (lim : Nat) (eager : Bool) (env : Env) (fe : IFEnv) (f : Nat) :
    Prop where
  /-- Head normalization without delta, in either mode (`c` is the official
  kernel's `cheap_proj`; con-leche's claims generalize the same way). -/
  whnfCore : ∀ {c : Bool} (s₀ : AState) (d : Nat) (i : EIdx) (e : Expr),
    CheckOK (.backed lim eager) env fe s₀ → denoteE s₀.store i = some e →
    Expr.WScoped d e →
    ⦃fun s => s = s₀⦄ (coreKnot .verified eager fe id f).whnfCore c d i
    ⦃fun r s' => CheckOK (.backed lim eager) env fe s' ∧ Ext s₀.store s'.store ∧
        s'.pins = s₀.pins ∧
        SimE (fun d e => ConLeche.whnfCore (.verified lim) eager env d e c) d e s'.store r; ⊤⦄
  /-- The full reduction loop. -/
  whnf : ∀ (s₀ : AState) (d : Nat) (i : EIdx) (e : Expr),
    CheckOK (.backed lim eager) env fe s₀ → denoteE s₀.store i = some e →
    Expr.WScoped d e →
    ⦃fun s => s = s₀⦄ (coreKnot .verified eager fe id f).whnf d i
    ⦃fun r s' => CheckOK (.backed lim eager) env fe s' ∧ Ext s₀.store s'.store ∧
        s'.pins = s₀.pins ∧
        SimE (ConLeche.whnf (.verified lim) eager env) d e s'.store r; ⊤⦄
  /-- Full-grade type inference. -/
  infer : ∀ (s₀ : AState) (d : Nat) (i : EIdx) (e : Expr),
    CheckOK (.backed lim eager) env fe s₀ → denoteE s₀.store i = some e →
    Expr.WScoped d e →
    ⦃fun s => s = s₀⦄ (coreKnot .verified eager fe id f).infer d i
    ⦃fun r s' => CheckOK (.backed lim eager) env fe s' ∧ Ext s₀.store s'.store ∧
        s'.pins = s₀.pins ∧
        SimE (ConLeche.inferTypeCore (.verified lim) eager env) d e s'.store r; ⊤⦄
  /-- Definitional equality, at the ORDERED pair the memo is keyed by. -/
  defeq : ∀ (s₀ : AState) (d : Nat) (i j : EIdx) (a b : Expr),
    CheckOK (.backed lim eager) env fe s₀ → denoteE s₀.store i = some a →
    denoteE s₀.store j = some b →
    Expr.WScoped d a → Expr.WScoped d b →
    ⦃fun s => s = s₀⦄ (coreKnot .verified eager fe id f).defeq d i j
    ⦃fun x s' => CheckOK (.backed lim eager) env fe s' ∧ Ext s₀.store s'.store ∧
        s'.pins = s₀.pins ∧
        SimV (ConLeche.isDefEqCore (.verified lim) eager env) d a b x; ⊤⦄
  /-- The eager slot: definitional equality in the eager tower, i.e. the knot
  at `eager := true` (con-leche's `defeqE_def`: the slot IS the eager tower's
  `isDefEqCore`), run on the eager tower's own memos and leaving the
  caller's invariant at its flag. -/
  defeqE : ∀ (s₀ : AState) (d : Nat) (i j : EIdx) (a b : Expr),
    CheckOK (.backed lim eager) env fe s₀ → denoteE s₀.store i = some a →
    denoteE s₀.store j = some b →
    Expr.WScoped d a → Expr.WScoped d b →
    ⦃fun s => s = s₀⦄ (coreKnot .verified eager fe id f).defeqE d i j
    ⦃fun x s' => CheckOK (.backed lim eager) env fe s' ∧ Ext s₀.store s'.store ∧
        s'.pins = s₀.pins ∧
        SimV (ConLeche.isDefEqCore (.verified lim) true env) d a b x; ⊤⦄
  /-- The io grade (con-leche's task #170): its own body, its own table. -/
  inferIO : ∀ (s₀ : AState) (d : Nat) (i : EIdx) (e : Expr),
    CheckOK (.backed lim eager) env fe s₀ → denoteE s₀.store i = some e →
    Expr.WScoped d e →
    ⦃fun s => s = s₀⦄ (coreKnot .verified eager fe id f).inferIO d i
    ⦃fun r s' => CheckOK (.backed lim eager) env fe s' ∧ Ext s₀.store s'.store ∧
        s'.pins = s₀.pins ∧
        SimE (ConLeche.inferTypeIO (.verified lim) eager env) d e s'.store r; ⊤⦄

/-! ## The base case

At fuel `0` every slot of `coreKnot` is `fail (.internal "fuel exhausted: …")`
and a `fail` never returns, so under the `⊤` exception postcondition the whole postcondition is
vacuous — con-leche's `ssimC_zero`, which is six `SimC.throw`s. -/

end ConRon.Bridge.Core
