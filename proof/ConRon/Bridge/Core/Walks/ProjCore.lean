/-
# `ConRon.Bridge.Core.Walks.ProjCore` — the projection rule on a reduced scrutinee

con-leche's `reduceProjCore` (the official kernel's `reduce_proj_core`) is
the projection rule on a reduced scrutinee, shared by `whnfCoreBody`'s
`.proj` clause and the definitional equality's `lazyDeltaProjReduction`.  The
twin ports it as one walk, and this module proves it once, as a standalone
walk theorem both callers apply.

| theorem | what it is |
|---|---|
| `projRuleFn`, `reduceProjCore_eq` | con-leche's function as the literal projection, else ONE equation over tags and projections |
| `ProjCoreAns.of_lit`, `ProjCoreAns.of_rule` | the walk's two exits, as `grind` lemmas |
| `reduceProjCore_specA` | the walk, `sym … vcgen … finish`, answer `ProjCoreAns` |
| `reduceProjCore_spec` | **THEOREM 1 for `reduceProjCore`**, in `SimOOp` form |

The walk's callees: `litProj?_spec`, `projAnsAt`,
`getAppFn_spec`, the head's `view`, `getAppArgs_spec`, `viewLsLen`,
`internE (.bvar 0)`, `projCertAt_specA`.
-/
module

public import ConRon.Bridge.Core.Walks.ProjLit
import ConLeche.Verify.BetaSpine
import ConLeche.Verify.InferLemmas
import ConRon.Bridge.Core.Walks.IotaLeaves
import ConRon.Bridge.Core.Walks.Nat
import ConRon.Bridge.Core.Walks.Proj
import ConRon.Bridge.Core.Walks.Spine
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

variable {mode : CheckMode} {eager : Bool} {env : Env} {fe : IFEnv}

/-! ## 1. con-leche's `reduceProjCore` as one equation

The table's rule is a pure function of the scrutinee (`projRuleFn`), written over
the tag and projections `grind` reads, so that the walk's answer is ONE equation
(`reduceProjCore_eq`) after the literal projection (`litProj?`). -/

/-- con-leche: ConLeche/Kernel/Core.lean:1056-1084 reduceProjCore — the rule on
the expanded scrutinee `v`: the table entry for `(nm, k)`, the head
constant's guards, the certificate, the selected field. -/
def projRuleFn (mode : CheckMode) (env : Env) (nm : Name) (k : Nat) (v : Expr) :
    Option Expr :=
  if (env.findProj? nm k).isSome = true ∧ exprTag v.getAppFn = ETag.const ∧
      exprConstName v.getAppFn = (projOf (env.findProj? nm k)).ctor ∧
      k < (projOf (env.findProj? nm k)).numFields ∧
      v.getAppArgs.length = (projOf (env.findProj? nm k)).numParams +
        (projOf (env.findProj? nm k)).numFields ∧
      (exprConstLevels v.getAppFn).length = (projOf (env.findProj? nm k)).levelParams.length ∧
      ConLeche.projCertAt env mode.verifiedChecks (exprConstName v.getAppFn) v.getAppArgs = true
  then some (v.getAppArgs.getD ((projOf (env.findProj? nm k)).numParams + k) (.bvar 0))
  else none
attribute [bridge_grind =] projRuleFn

/-- con-leche: ConLeche/Kernel/Core.lean:1056-1084 reduceProjCore — the first of two
answers. -/
@[expose] def orElseO : Option Expr → Option Expr → Option Expr
  | some e, _ => some e
  | none, o => o
attribute [bridge_grind =] orElseO

/-- con-leche: ConLeche/Kernel/Core.lean:1056-1084 reduceProjCore — the function is the
literal projection, else `projRuleFn`. -/
theorem reduceProjCore_eq (nm : Name) (k : Nat) (c : Expr) :
    ConLeche.reduceProjCore mode env nm k c =
      orElseO (ConLeche.litProj? env nm k c) (projRuleFn mode env nm k c) := by
  simp only [ConLeche.reduceProjCore]
  cases ConLeche.litProj? env nm k c with
  | some e => rfl
  | none =>
    simp only [orElseO, projRuleFn]
    cases hf : env.findProj? nm k with
    | none => simp
    | some p =>
      simp only [projOf, Option.isSome_some, true_and]
      cases hg : c.getAppFn with
      | const n us =>
        simp only [exprTag, exprConstName, exprConstLevels, true_and]
        by_cases hgd : n = p.ctor ∧ k < p.numFields ∧
            c.getAppArgs.length = p.numParams + p.numFields ∧
            us.length = p.levelParams.length
        · cases ConLeche.projCertAt env mode.verifiedChecks n c.getAppArgs <;>
            simp [hgd]
        · have hgd' : ¬ (n = p.ctor ∧ k < p.numFields ∧
              c.getAppArgs.length = p.numParams + p.numFields ∧
              us.length = p.levelParams.length ∧
              ConLeche.projCertAt env mode.verifiedChecks n c.getAppArgs = true) :=
            fun h => hgd ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩
          simp only [hgd, hgd', ite_false]
      | _ => simp [exprTag, ETag.const, ETag.bvar, ETag.fvar, ETag.sort,
          ETag.app, ETag.lam, ETag.forallE, ETag.letE, ETag.lit, ETag.proj]

/-! ## 2. The answer and the callees in answer shape -/

/-- con-leche: ConLeche/Kernel/Core.lean:1056-1084 reduceProjCore — **the
answer** of the walk (a named predicate: `SimOOp` at the pure function, its
`fun` hidden from `grind`). -/
def ProjCoreAns (mode : CheckMode) (env : Env) (d : Nat) (nm : Name) (k : Nat) (c : Expr)
    (st : EStore) (r : Option EIdx) : Prop :=
  SimOOp (.ok (ConLeche.reduceProjCore mode env nm k c)) d st r

/-- con-leche: ConLeche/Kernel/Core.lean:1056-1084 reduceProjCore — the literal exit: the
literal projection answered. -/
theorem ProjCoreAns.of_lit {d : Nat} {nm : Name} {k : Nat} {c : Expr} {st : EStore}
    {r : Option EIdx}
    (hr : denoteEO st r = some (ConLeche.litProj? env nm k c))
    (hs : (ConLeche.litProj? env nm k c).isSome = true) :
    ProjCoreAns mode env d nm k c st r := by
  obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp hs
  refine ⟨_, hr, fun z hz => ?_, ?_⟩
  · rw [hy] at hz; cases hz; exact litProj?_WScoped hy
  · rw [reduceProjCore_eq, hy]; rfl
grind_pattern [bridge_grind] ProjCoreAns.of_lit =>
  ProjCoreAns mode env d nm k c st r, ConLeche.litProj? env nm k c

/-- con-leche: ConLeche/Kernel/Core.lean:1056-1084 reduceProjCore — the table exit: no
literal projection, and the walk's answer denotes `projRuleFn`. -/
theorem ProjCoreAns.of_rule {d : Nat} {nm : Name} {k : Nat} {c : Expr} {st : EStore}
    {r : Option EIdx} (hw : Expr.WScoped d c)
    (hl : ConLeche.litProj? env nm k c = none)
    (hr : denoteEO st r = some (projRuleFn mode env nm k c)) :
    ProjCoreAns mode env d nm k c st r := by
  refine ⟨_, hr, fun y hy => ?_, ?_⟩
  · simp only [projRuleFn] at hy
    split at hy
    · cases hy
      rename_i hg
      have hj : (projOf (env.findProj? nm k)).numParams + k < c.getAppArgs.length := by
        omega
      simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]
      exact Expr.WScoped.getAppArgs hw _ (List.getElem_mem _)
    · cases hy
  · rw [reduceProjCore_eq, hl]; rfl
grind_pattern [bridge_grind] ProjCoreAns.of_rule =>
  ProjCoreAns mode env d nm k c st r, ConLeche.litProj? env nm k c

/-- con-leche: ConLeche/Kernel/Core.lean:890-892 projCertAt — the
certificate at optional subjects (one equation at `some`). -/
@[expose] def projCertAtO (env : Env) (verified : Bool) : Option Name → Option (List Expr) → Bool
  | some cn, some xs => ConLeche.projCertAt env verified cn xs
  | _, _ => false

/-- con-leche: none — `projCertAtO` at denoting subjects. -/
@[bridge_grind =] theorem projCertAtO_some (verified : Bool) (cn : Name) (xs : List Expr) :
    projCertAtO env verified (some cn) (some xs) = ConLeche.projCertAt env verified cn xs := rfl

/-- con-leche: ConLeche/Kernel/Core.lean:890-892 projCertAt — `projCertAt_spec`
in answer shape: the certificate at whatever the handles denote. -/
theorem projCertAt_specA (s₀ : AState) (hok : CheckOK eager env fe s₀)
    (verified : Bool) (c : NIdx) (args : List EIdx)
    (hc : (denoteN s₀.store.ns c).isSome = true)
    (hargs : (Frontend.denoteEList s₀.store args).isSome = true) :
    ⦃fun s => s = s₀⦄ ConRon.Arena.projCertAt fe verified c args
    ⦃fun b s' => s' = s₀ ∧ b = projCertAtO env verified (denoteN s₀.store.ns c)
        (Frontend.denoteEList s₀.store args); ⊤⦄ := by
  obtain ⟨cn, hcn⟩ := Option.isSome_iff_exists.mp hc
  obtain ⟨xs, hxs⟩ := Option.isSome_iff_exists.mp hargs
  rw [hcn, hxs]
  exact projCertAt_spec s₀ hok verified c args cn xs hcn hxs

/-! ## 3. The walk theorem -/

section Walk

/-! The guard compares the head's constant handle with the entry's: the name
handles as `idxOfName` (`Bridge/Grind.lean` §6), for this walk only. -/

local grind_pattern [bridge_grind] nameIdx => denoteN st.ns n
local grind_pattern [bridge_grind] NameIdx.some => NameIdx st n (some nm)

/-- con-leche: ConLeche/Kernel/Core.lean:1056-1084 reduceProjCore — the walk
in answer shape (`ProjCoreAns`). -/
theorem reduceProjCore_specA (s₀ : AState) (d : Nat) (sn : NIdx) (k : Nat) (c : EIdx)
    (nm : Name) (ce : Expr)
    (hok : CheckOK eager env fe s₀) (hsn : denoteN s₀.store.ns sn = some nm)
    (hden : denoteE s₀.store c = some ce) (hw : Expr.WScoped d ce) :
    ⦃fun s => s = s₀⦄
      ConRon.Arena.reduceProjCore .verified fe sn k c
    ⦃fun r s' => CheckOK eager env fe s' ∧ Ext s₀.store s'.store ∧
        s'.pins = s₀.pins ∧ ProjCoreAns .verified env d nm k ce s'.store r; ⊤⦄ := by
  sym only [bridge_grind, Option.getD_some] =>
    vcgen [ConRon.Arena.reduceProjCore,
      litProj?_spec (eager := eager) (env := env) (fe := fe) (nm := nm) (x := ce),
      ExprOps.getAppFn_spec, ExprOps.getAppArgs_spec, viewLsLen_spec,
      internE_specC (eager := eager) (env := env) (fe := fe),
      projCertAt_specA (eager := eager) (env := env) (fe := fe)] <;>
    -- `ematch := 8`: the certificate's head name is read behind the literal projection's
    -- run and the spine's, past the default e-matching rounds
    finish (ematch := 8)

end Walk

/-- con-leche: ConLeche/Kernel/Core.lean:1056-1084 reduceProjCore — **THEOREM
1 for `reduceProjCore`**: at a scrutinee handle `c` denoting a well-scoped
`ce` and a structure name `sn` denoting `nm`, the twin's projection rule
answers what con-leche's `reduceProjCore` answers — the literal projection
(`litProj?`), else `none` when the table's rule does not fire and otherwise the
selected field, well-scoped.  Outside the knot, as con-leche's.  The walk both
`whnfCoreBody`'s `.proj` clause and `lazyDeltaProjReduction` consume
(`ProjCoreAns` is `SimOOp` at the pure function). -/
theorem reduceProjCore_spec
    (s₀ : AState) (d : Nat) (sn : NIdx) (k : Nat) (c : EIdx)
    (nm : Name) (ce : Expr)
    (hok : CheckOK eager env fe s₀) (hsn : denoteN s₀.store.ns sn = some nm)
    (hden : denoteE s₀.store c = some ce) (hw : Expr.WScoped d ce) :
    ⦃fun s => s = s₀⦄
      ConRon.Arena.reduceProjCore .verified fe sn k c
    ⦃fun r s' => CheckOK eager env fe s' ∧ Ext s₀.store s'.store ∧
        s'.pins = s₀.pins ∧
        SimOOp (.ok (ConLeche.reduceProjCore .verified env nm k ce)) d s'.store r; ⊤⦄ :=
  reduceProjCore_specA s₀ d sn k c nm ce hok hsn hden hw

section Census

#print axioms reduceProjCore_eq
#print axioms reduceProjCore_specA
#print axioms reduceProjCore_spec

end Census

end ConRon.Bridge.Core
