/-
# `ConRon.Bridge.Core.Walks.IotaMajor` — the ι major's preparation

`litMajorToCtor`, the stuck-major rescue `majorToCtor` (K, η, the pinned
`And`) and `prepareMajor`, which runs them in the official kernel's order
(lean4#15351): the η rescue is uncertified, K and `And` check the fabricated
constructor's type and, at the verified mode, proof irrelevance.

Every walk is `sym only [bridge_grind, …] => vcgen [f, callee specs…] <;>
finish`.  The knot slots and the callees are in answer shape
(`Core/Knot.lean`'s `KnotSpec.whnfS`/`inferIOS`/`defeqS`): a subject's
denotation goes in as the term `denoteE s₀.store i` (`DenWS`), the answer
comes out as a named predicate on the denotation terms (`SlotAns`, which is
`SlotRes` at the answer's denotation, `PairAns`, `ScopeAns`, …), the pure
run inside a `RunE`/`Runs` atom (an equation), never an `∃` in a post.  The
pure side is con-leche's text at its exits: one `Runs` lemma per exit of a
named pure op (`mtcKOp`, `mtcEtaOp`, `mtcAndOp`, `majorToCtorOp`,
`litMajorOp`, `prepOp`), which chains the callees' answers by rewriting.  The twin's three rescue blocks are named programs
(`majorKA`, `majorEtaA`, `majorAndA`, `majorToCtor_one` by `rfl`), and the
two literal matches run on equations one constructor deep
(`litMajorToCtor_split`, `isStrLit_split`).
-/
module

import ConRon.Bridge.Core.Walks.IotaLeaves
public import ConRon.Bridge.Core.Walks.Former
public import ConRon.Bridge.Core.Walks.Stuck
import ConRon.Bridge.Core.Walks.Eta
import ConRon.Bridge.Core.Walks.Proj
import ConRon.Bridge.Core.Walks.StrLit
import ConRon.Bridge.Core.Walks.StrCtor
import ConRon.Bridge.ExprOps.Subst
import ConRon.Bridge.Core.Walks.Spine
import ConRon.Bridge.Core.Memo
import ConLeche.Verify.InferLemmas
import ConRon.Bridge.Specs
import ConRon.Bridge.GrindAttr
import ConRon.Bridge.Core.Walks.ProjLit -- shake: keep (its `grind_pattern [bridge_grind] strLitToConstructor_WScoped`; shake records the lemma, not the pattern)

public section

namespace ConRon.Bridge.Core

set_option autoImplicit false
set_option experimental.vcgen true
set_option maxHeartbeats 1000000

open ConLeche ConRon.Arena ConRon.Bridge Std.WP
open scoped Lean.Order

variable {mode : CheckMode} {eager : Bool} {env : Env} {fe : IFEnv}

local grind_pattern [bridge_grind] nidx_eq_of_denote => StoreWF st, denoteN st.ns a, denoteN st.ns b where
  guard denoteN st.ns a = denoteN st.ns b
  a =/= b

/-! ## The answers as atoms

The knot slots' and the walks' answers with the pure run inside a
`RunE`/`Runs` atom: a slot's `SimE` (`Core/Knot.lean`'s `SlotAns` at a
denoting subject) is `SlotRes` at the answer's denotation term, a walk's
`SimEOp` is `OutE` there — no `∃` reaches `grind`. -/

/-- a pure run reaches `v` -/
@[expose] def Runs {α : Type} (P : CheckM α) (v : α) : Prop := P = .ok v

/-- a knot slot's pure run at a subject reaches `v` -/
def RunE (op : Nat → Expr → CheckM Expr) (d : Nat) (e v : Expr) : Prop :=
  op d e = .ok v

/-- a knot slot's result at the answer's denotation: well scoped, and the
pure run's value -/
@[expose] def SlotRes (op : Nat → Expr → CheckM Expr) (d : Nat) (e : Expr) : Option Expr → Prop
  | some v => Expr.WScoped d v ∧ RunE op d e v
  | none => False

/-- con-leche: none — `SlotRes` at a denoting answer. -/
@[bridge_grind =] theorem SlotRes.some_eq (op : Nat → Expr → CheckM Expr) (d : Nat)
    (e v : Expr) : SlotRes op d e (some v) = (Expr.WScoped d v ∧ RunE op d e v) := rfl

/-- con-leche: none — a knot slot's answer denotes. -/
theorem SlotRes.isSome {op : Nat → Expr → CheckM Expr} {d : Nat} {e : Expr}
    {o : Option Expr} (h : SlotRes op d e o) : o.isSome = true := by
  cases o with
  | none => exact h.elim
  | some _ => rfl
grind_pattern [bridge_grind] SlotRes.isSome => SlotRes op d e o

/-- con-leche: none — a slot's `SimE` answer IS `SlotRes` at the answer's
denotation term. -/
@[bridge_grind =] theorem simE_eq_slotRes (op : Nat → Expr → CheckM Expr) (d : Nat)
    (e : Expr) (st : EStore) (r : EIdx) : SimE op d e st r = SlotRes op d e (denoteE st r) := by
  unfold SimE; cases denoteE st r <;> simp [SlotRes, RunE]

/-- a walk's answer at its result denotation -/
@[expose] def OutE (P : CheckM Expr) (d : Nat) : Option Expr → Prop
  | some v => Expr.WScoped d v ∧ Runs P v
  | none => False

/-- con-leche: none — `OutE` at a denoting answer. -/
@[bridge_grind =] theorem OutE.some_eq (P : CheckM Expr) (d : Nat) (v : Expr) :
    OutE P d (some v) = (Expr.WScoped d v ∧ Runs P v) := rfl

/-- con-leche: none — a walk's answer denotes. -/
theorem OutE.isSome {P : CheckM Expr} {d : Nat} {o : Option Expr} (h : OutE P d o) :
    o.isSome = true := by
  cases o with
  | none => exact h.elim
  | some _ => rfl
grind_pattern [bridge_grind] OutE.isSome => OutE P d o

/-- con-leche: none — `SimEOp` IS `OutE` at the answer's denotation term. -/
@[bridge_grind =] theorem simEOp_eq (P : CheckM Expr) (d : Nat) (st : EStore) (r : EIdx) :
    SimEOp P d st r = OutE P d (denoteE st r) := by
  unfold SimEOp; cases h : denoteE st r <;> simp [OutE, Runs]

/-- the fabricated spine's scope check -/
def scopeOkFn (d : Nat) (ef em : Expr) : Bool :=
  ef.wscopedB d && ef.looseBVarsBounded 0 && ef.fvarLeaves.all (fun l => em.fvarLeaves.contains l)

/-- con-leche: none — `fabScopeOk`'s answer at two optional subjects. -/
@[expose] def ScopeAns (d : Nat) (r : Bool) : Option Expr → Option Expr → Prop
  | some ef, some em => r = scopeOkFn d ef em
  | _, _ => True

/-- con-leche: none — `ScopeAns` at two denoting subjects. -/
@[bridge_grind =] theorem ScopeAns.some_eq (d : Nat) (r : Bool) (ef em : Expr) :
    ScopeAns d r (some ef) (some em) = (r = scopeOkFn d ef em) := rfl

/-- con-leche: ConLeche/Kernel/Core.lean:513-662 majorToCtor — `fabScopeOk_spec` in answer shape. -/
theorem fabScopeOk_specS (s₀ : AState) (d : Nat) (fab major : EIdx)
    (hok : CheckOK eager env fe s₀)
    (hf : (denoteE s₀.store fab).isSome = true) (hm : (denoteE s₀.store major).isSome = true) :
    ⦃fun s => s = s₀⦄ ConRon.Arena.fabScopeOk d fab major
    ⦃fun r s' => CheckOK eager env fe s' ∧ s'.store = s₀.store ∧ s'.pins = s₀.pins ∧
        ScopeAns d r (denoteE s₀.store fab) (denoteE s₀.store major); ⊤⦄ := by
  obtain ⟨ef, hef⟩ := Option.isSome_iff_exists.mp hf
  obtain ⟨em, hem⟩ := Option.isSome_iff_exists.mp hm
  rw [hef, hem]
  exact fabScopeOk_spec s₀ d fab major ef em hok hef hem

/-- con-leche: none — a fabrication that passes the scope check is well-scoped. -/
theorem scopeOk_wscoped {d : Nat} {ef em : Expr} (h : scopeOkFn d ef em = true) :
    Expr.WScoped d ef := by
  simp only [scopeOkFn, Bool.and_eq_true] at h
  exact Expr.WScoped.of_wscopedB h.1.1
grind_pattern [bridge_grind] scopeOk_wscoped => scopeOkFn d ef em

/-- con-leche: none — a prefix of a handle list denotes the prefix of its denotation. -/
theorem denoteEList_take_rel (st : EStore) (hs : List EIdx) (n : Nat) :
    MapRel (List.take n) (Frontend.denoteEList st hs) (Frontend.denoteEList st (hs.take n)) := by
  cases h : Frontend.denoteEList st hs with
  | none => trivial
  | some xs => exact ExprOps.denoteEList_take n hs xs h
grind_pattern [bridge_grind] denoteEList_take_rel => Frontend.denoteEList st (hs.take n)

/-- con-leche: none — a suffix of a handle list denotes the suffix of its denotation. -/
theorem denoteEList_drop_rel (st : EStore) (hs : List EIdx) (n : Nat) :
    MapRel (List.drop n) (Frontend.denoteEList st hs) (Frontend.denoteEList st (hs.drop n)) := by
  cases h : Frontend.denoteEList st hs with
  | none => trivial
  | some xs => exact ExprOps.denoteEList_drop _ _ _ h
grind_pattern [bridge_grind] denoteEList_drop_rel => Frontend.denoteEList st (hs.drop n)

/-! ## The pure side: con-leche's text at its exits -/

/-- con-leche: ConLeche/Kernel/Core.lean:728-740 litMajorToCtor — every
major but a string literal takes the `Nat` conversion. -/
theorem litMajorToCtorP_nstr {d : Nat} {x : Expr}
    (hx : ∀ str, x ≠ .lit (.strVal str)) :
    ConLeche.litMajorToCtor (ConLeche.pureFns mode eager env) env d x =
      .ok (ConLeche.litToCtorIfNat env x) := by
  cases x with
  | lit l =>
    cases l with
    | strVal str => exact absurd rfl (hx str)
    | natVal n => rfl
  | _ => rfl

/-! ### `majorToCtor`'s pure side, one function per rescue branch

con-leche's `majorToCtor` at `pureFns mode eager env`, past the shared prefix
(not a constructor application, a single rule, its constructor's inductive),
split into the three branches — each a copy of the con-leche text that
`majorToCtorP_pre` ties to the original by `rfl`, so the copies cannot
drift. -/

/-- con-leche: ConLeche/Kernel/Core.lean:513-662 majorToCtor — the K branch. -/
@[expose] def mtcK (mode : CheckMode) (eager : Bool) (env : Env) (d : Nat) (rl : RecRule)
    (cvj : ConstantVal) (cnP : Nat) (T : ConLeche.Name) (major : Expr) :
    CheckM Expr :=
  (ConLeche.pureFns mode eager env).inferIO d major >>= fun tm =>
  (ConLeche.pureFns mode eager env).whnf d tm >>= fun tmaj =>
  match tmaj.getAppFn with
  | .const T' ust =>
    if T' = T ∧ cvj.levelParams.length = ust.length then
      if cnP ≤ tmaj.getAppArgs.length then
        let fab := Expr.mkAppN (.const rl.ctor ust) (tmaj.getAppArgs.take cnP)
        if fab.wscopedB d && fab.looseBVarsBounded 0 &&
            fab.fvarLeaves.all (fun l => major.fvarLeaves.contains l) then
          (ConLeche.pureFns mode eager env).inferIO d fab >>= fun tfab =>
          (ConLeche.pureFns mode eager env).defeq d tmaj tfab >>= fun rd =>
          if rd then
            (if mode.verifiedChecks then
              ConLeche.proofIrrel (ConLeche.pureFns mode eager env) d fab major
            else pure true) >>= fun r => if r then pure fab else pure major
          else pure major
        else pure major
      else pure major
    else pure major
  | _ => pure major

/-- con-leche: ConLeche/Kernel/Core.lean:513-675 majorToCtor — the η branch
(no certificate on the fabricated spine, con-leche's task #342 L11b; the
never-zero test, the stored fact first, `familyNeverZeroAt`). -/
@[expose] def mtcEta (mode : CheckMode) (eager : Bool) (env : Env) (d : Nat) (cvT : ConstantVal)
    (caps : IndCaps) (tbl : ProjTable) (T : ConLeche.Name) (major : Expr) : CheckM Expr :=
  (ConLeche.pureFns mode eager env).inferIO d major >>= fun tm =>
  (ConLeche.pureFns mode eager env).whnf d tm >>= fun tmaj =>
  match tmaj.getAppFn with
  | .const T' ust =>
    if T' = T ∧ tmaj.getAppArgs.length = tbl.numParams ∧
        ust.length = cvT.levelParams.length then
      familyNeverZeroAt (ConLeche.pureFns mode eager env).whnf cvT caps ust >>= fun nz =>
      if nz then
        let fab := Expr.mkAppN (.const tbl.ctor ust)
          (ConLeche.etaFabArgsE T tmaj.getAppArgs major tbl.numFields)
        if fab.wscopedB d && fab.looseBVarsBounded 0 &&
            fab.fvarLeaves.all (fun l => major.fvarLeaves.contains l) then
          pure fab
        else pure major
      else pure major
    else pure major
  | _ => pure major

/-- con-leche: ConLeche/Kernel/Core.lean:513-662 majorToCtor — the pinned
`And` branch. -/
@[expose] def mtcAnd (mode : CheckMode) (eager : Bool) (env : Env) (d : Nat) (rl : RecRule)
    (cvj : ConstantVal) (cnP : Nat) (T : ConLeche.Name) (major : Expr) :
    CheckM Expr :=
  (ConLeche.pureFns mode eager env).inferIO d major >>= fun tm =>
  (ConLeche.pureFns mode eager env).whnf d tm >>= fun tmaj =>
  match tmaj.getAppFn with
  | .const T' ust =>
    if T' = T ∧ tmaj.getAppArgs.length = cnP ∧
        cvj.levelParams.length = ust.length ∧
        ConLeche.andRescueSlots env rl.ctor cnP = true then
      let fab := Expr.mkAppN (.const rl.ctor ust)
        (tmaj.getAppArgs ++ [.proj T 0 major, .proj T 1 major])
      if fab.wscopedB d && fab.looseBVarsBounded 0 &&
          fab.fvarLeaves.all (fun l => major.fvarLeaves.contains l) then
        (ConLeche.pureFns mode eager env).inferIO d fab >>= fun tfab =>
        (ConLeche.pureFns mode eager env).defeq d tmaj tfab >>= fun rd =>
        if rd then
          (if mode.verifiedChecks then
            ConLeche.proofIrrel (ConLeche.pureFns mode eager env) d fab major
          else pure true) >>= fun r => if r then pure fab else pure major
        else pure major
      else pure major
    else pure major
  | _ => pure major

/-- con-leche: ConLeche/Kernel/Core.lean:544-726 majorToCtor — the prefix:
past it, the three branches. -/
theorem majorToCtorP_pre {d : Nat} {cn : ConLeche.Name} {isK : Bool} {rl : RecRule}
    {x : Expr} {cvj cvT : ConstantVal} {cnP cnF : Nat} {T : ConLeche.Name}
    {caps : IndCaps}
    (hnc : ConLeche.isCtorApp env x = false)
    (hfj : env.find? rl.ctor = some (.ctorInfo cvj cnP cnF T))
    (hfT : env.find? T = some (.indInfo cvT caps)) :
    ConLeche.majorToCtor mode (ConLeche.pureFns mode eager env) env d cn isK [rl] x =
      if isK = true then mtcK mode eager env d rl cvj cnP T x
      else match ConLeche.etaRescueTable? (env.findTable? T) rl.ctor cvj cvT caps with
      | some tbl => mtcEta mode eager env d cvT caps tbl T x
      | none => if T = ConLeche.andName then mtcAnd mode eager env d rl cvj cnP T x
        else pure x := by
  simp only [ConLeche.majorToCtor, hnc, hfj,
    hfT, Bool.false_eq_true, ite_false]
  rfl

/-- con-leche: ConLeche/Kernel/Core.lean:544-726 majorToCtor — a constructor
application stays. -/
theorem majorToCtorP_ctor {d : Nat} {cn : ConLeche.Name} {isK : Bool}
    {rules : List RecRule} {x : Expr} (h : ConLeche.isCtorApp env x = true) :
    ConLeche.majorToCtor mode (ConLeche.pureFns mode eager env) env d cn isK rules x = .ok x := by
  simp only [ConLeche.majorToCtor, h, ite_true]; rfl

/-- con-leche: ConLeche/Kernel/Core.lean:782-834 prepareMajor — at a
K-flagged recursor whose rescue produced a constructor application: the
literal conversion of the rescued major. -/
theorem prepareMajorP_k {d : Nat} {cn : ConLeche.Name}
    {isK : Bool} {rules' : List RecRule} {x m1 m3 : Expr}
    (hk : isK = true)
    (h1 : ConLeche.majorToCtor mode (ConLeche.pureFns mode eager env) env d cn isK rules' x = .ok m1)
    (hc : ConLeche.isCtorApp env m1 = true)
    (h3 : ConLeche.litMajorToCtor (ConLeche.pureFns mode eager env) env d m1 = .ok m3) :
    ConLeche.prepareMajor mode (ConLeche.pureFns mode eager env) env d cn isK rules' x = .ok m3 := by
  subst hk
  have e1 : ConLeche.majorToCtor mode (ConLeche.pureFns mode eager env) env d cn
      true rules' x = .ok m1 := h1
  have e3 : ConLeche.litMajorToCtor (ConLeche.pureFns mode eager env) env d m1 =
      .ok m3 := h3
  simp only [ConLeche.prepareMajor, ite_true,
    e1, hc, e3, bind, Except.bind]

/-- con-leche: ConLeche/Kernel/Core.lean:782-834 prepareMajor — at a
K-flagged recursor whose rescue did not produce a constructor application:
the major as the rescue left it (con-leche task #334). -/
theorem prepareMajorP_kStuck {d : Nat} {cn : ConLeche.Name}
    {isK : Bool} {rules' : List RecRule} {x m1 : Expr}
    (hk : isK = true)
    (h1 : ConLeche.majorToCtor mode (ConLeche.pureFns mode eager env) env d cn isK rules' x = .ok m1)
    (hc : ConLeche.isCtorApp env m1 = false) :
    ConLeche.prepareMajor mode (ConLeche.pureFns mode eager env) env d cn isK rules' x = .ok m1 := by
  subst hk
  have e1 : ConLeche.majorToCtor mode (ConLeche.pureFns mode eager env) env d cn
      true rules' x = .ok m1 := h1
  simp only [ConLeche.prepareMajor, ite_true,
    e1, hc, Bool.false_eq_true, ite_false, bind, Except.bind]
  rfl

/-- con-leche: ConLeche/Kernel/Core.lean:751-769 prepareMajor — elsewhere,
the structure rescues on the major AS FOUND (lean4#15351; a `String` literal
skips them) produced a constructor application: that is the major. -/
theorem prepareMajorP_nkCtor {d : Nat} {cn : ConLeche.Name}
    {isK : Bool} {rules' : List RecRule} {x mE : Expr}
    (hk : isK = false)
    (h0 : (if x.isStrLit then .ok x
      else ConLeche.majorToCtor mode (ConLeche.pureFns mode eager env) env d cn isK rules' x : CheckM Expr)
        = .ok mE)
    (hc : ConLeche.isCtorApp env mE = true) (hn : mE.isNatSuccApp = false) :
    ConLeche.prepareMajor mode (ConLeche.pureFns mode eager env) env d cn isK rules' x = .ok mE := by
  subst hk
  simp only [ConLeche.prepareMajor,
    Bool.false_eq_true, ite_false]
  cases hs : x.isStrLit
  · simp only [hs, Bool.false_eq_true, ite_false] at h0
    have e0 : ConLeche.majorToCtor mode (ConLeche.pureFns mode eager env) env d cn
        false rules' x = .ok mE := h0
    simp only [Bool.false_eq_true, ite_false, e0, hc, hn, Bool.not_false, Bool.and_self,
      ite_true, bind, Except.bind]
    rfl
  · simp only [hs, ite_true] at h0
    cases h0
    simp only [ite_true, hc, hn, Bool.not_false, Bool.and_self, bind, Except.bind, pure,
      Except.pure]

/-- con-leche: ConLeche/Kernel/Core.lean:751-769 prepareMajor — elsewhere,
no constructor yet: `whnf`, the literal conversion, then the rescues once
more on the reduct. -/
theorem prepareMajorP_nk {d : Nat} {cn : ConLeche.Name}
    {isK : Bool} {rules' : List RecRule} {x mE m1 m2 m3 : Expr}
    (hk : isK = false)
    (h0 : (if x.isStrLit then .ok x
      else ConLeche.majorToCtor mode (ConLeche.pureFns mode eager env) env d cn isK rules' x : CheckM Expr)
        = .ok mE)
    (hc : (ConLeche.isCtorApp env mE && !mE.isNatSuccApp) = false)
    (hp : ConLeche.majorIsProof (ConLeche.pureFns mode eager env) env d rules' mE = .ok false)
    (h1 : ConLeche.whnf mode eager env d mE = .ok m1)
    (h2 : ConLeche.litMajorToCtor (ConLeche.pureFns mode eager env) env d m1 = .ok m2)
    (h3 : ConLeche.majorToCtor mode (ConLeche.pureFns mode eager env) env d cn isK rules' m2 = .ok m3) :
    ConLeche.prepareMajor mode (ConLeche.pureFns mode eager env) env d cn isK rules' x = .ok m3 := by
  subst hk
  have e1 : (ConLeche.pureFns mode eager env).whnf d mE = .ok m1 := h1
  have e2 : ConLeche.litMajorToCtor (ConLeche.pureFns mode eager env) env d m1 =
      .ok m2 := h2
  have e3 : ConLeche.majorToCtor mode (ConLeche.pureFns mode eager env) env d cn
      false rules' m2 = .ok m3 := h3
  simp only [ConLeche.prepareMajor,
    Bool.false_eq_true, ite_false]
  cases hs : x.isStrLit
  · simp only [hs, Bool.false_eq_true, ite_false] at h0
    have e0 : ConLeche.majorToCtor mode (ConLeche.pureFns mode eager env) env d cn
        false rules' x = .ok mE := h0
    simp only [Bool.false_eq_true, ite_false, e0, hc, hp, e1, e2, e3, bind,
      Except.bind]
  · simp only [hs, ite_true] at h0
    cases h0
    simp only [ite_true, hc, hp, Bool.false_eq_true, ite_false, e1, e2, e3, bind,
      Except.bind, pure, Except.pure]

/-- con-leche: ConLeche/Kernel/Core.lean:880-890 prepareMajor — elsewhere, no
constructor yet (or `Nat.succ x`), and the major is a proof (`majorIsProof`,
con-leche task #658): the major as the first attempt left it, the redex stuck. -/
theorem prepareMajorP_nkProof {d : Nat} {cn : ConLeche.Name}
    {isK : Bool} {rules' : List RecRule} {x mE : Expr}
    (hk : isK = false)
    (h0 : (if x.isStrLit then .ok x
      else ConLeche.majorToCtor mode (ConLeche.pureFns mode eager env) env d cn isK rules' x : CheckM Expr)
        = .ok mE)
    (hc : (ConLeche.isCtorApp env mE && !mE.isNatSuccApp) = false)
    (hp : ConLeche.majorIsProof (ConLeche.pureFns mode eager env) env d rules' mE = .ok true) :
    ConLeche.prepareMajor mode (ConLeche.pureFns mode eager env) env d cn isK rules' x = .ok mE := by
  subst hk
  simp only [ConLeche.prepareMajor,
    Bool.false_eq_true, ite_false]
  cases hs : x.isStrLit
  · simp only [hs, Bool.false_eq_true, ite_false] at h0
    have e0 : ConLeche.majorToCtor mode (ConLeche.pureFns mode eager env) env d cn
        false rules' x = .ok mE := h0
    simp only [Bool.false_eq_true, ite_false, e0, hc, hp, bind, Except.bind, ite_true]
    rfl
  · simp only [hs, ite_true] at h0
    cases h0
    simp only [ite_true, hc, hp, Bool.false_eq_true, ite_false, bind,
      Except.bind, pure, Except.pure]

/-! ## `majorToCtor`: the arena's three rescue blocks as named programs -/

/-- the twin's K rescue block (`majorToCtor`'s `isK` arm) -/
@[expose] def majorKA (mode : CheckMode) (r : CoreFnsA) (fe : IFEnv) (depth : Nat) (rl : IRecRule)
    (cvj : IConstantVal) (cnP : Nat) (T : NIdx) (major : EIdx) : AM EIdx := do
  let tmaj ← r.whnf depth (← r.inferIO depth major)
  let hh ← getAppFn coreWalkFuel tmaj
  if hh.tag == ETag.const then
    match ← view hh with
    | .const T' ust => do
      let ustl ← viewLs ust
      if T' = T ∧ cvj.levelParams.length = ustl.length then do
        let targs ← getAppArgs coreWalkFuel tmaj
        if cnP ≤ targs.length then do
          let hd ← internE (.const rl.ctor ust)
          let fab ← mkAppN hd (targs.take cnP)
          if ← fabScopeOk depth fab major then do
            if ← r.defeq depth tmaj (← r.inferIO depth fab) then do
              let irK ←
                if mode.verifiedChecks then ConRon.Arena.proofIrrel r fe depth fab major
                else pure true
              if irK then pure fab else pure major
            else pure major
          else pure major
        else pure major
      else pure major
    | _ => pure major
  else pure major

/-- the twin's η rescue block (`majorToCtor`'s `etaRescueTable?` arm) -/
@[expose] def majorEtaA (r : CoreFnsA) (depth : Nat) (cvT : IConstantVal) (caps : IIndCaps)
    (tbl : IProjTable) (T : NIdx) (major : EIdx) : AM EIdx := do
  let tmaj ← r.whnf depth (← r.inferIO depth major)
  let hh ← getAppFn coreWalkFuel tmaj
  if hh.tag == ETag.const then
    match ← view hh with
    | .const T' ust => do
      let ustl ← viewLs ust
      let targs ← getAppArgs coreWalkFuel tmaj
      if T' = T ∧ targs.length = tbl.numParams ∧
          ustl.length = cvT.levelParams.length then do
        if ← familyNeverZeroAt r cvT caps ust then do
          let fabArgs ← etaFabArgsE T targs major tbl.numFields
          let hd ← internE (.const tbl.ctor ust)
          let fab ← mkAppN hd fabArgs
          if ← fabScopeOk depth fab major then pure fab
          else pure major
        else pure major
      else pure major
    | _ => pure major
  else pure major

/-- the twin's `And` rescue block (`majorToCtor`'s pinned-`And` arm) -/
@[expose] def majorAndA (mode : CheckMode) (r : CoreFnsA) (fe : IFEnv) (depth : Nat) (rl : IRecRule)
    (cvj : IConstantVal) (cnP : Nat) (T : NIdx) (major : EIdx) : AM EIdx := do
  let tmaj ← r.whnf depth (← r.inferIO depth major)
  let hh ← getAppFn coreWalkFuel tmaj
  if hh.tag == ETag.const then
    match ← view hh with
    | .const T' ust => do
      match ← viewLsLen ust with
      | none => failDanglingLs
      | some ustl =>
      let targs ← getAppArgs coreWalkFuel tmaj
      let ars ← andRescueSlots fe rl.ctor cnP
      if T' = T ∧ targs.length = cnP ∧
          cvj.levelParams.length = ustl ∧ ars = true then do
        let p0 ← internE (.proj T 0 major)
        let p1 ← internE (.proj T 1 major)
        let fabArgs := targs ++ [p0, p1]
        let hd ← internE (.const rl.ctor ust)
        let fab ← mkAppN hd fabArgs
        if ← fabScopeOk depth fab major then do
          if ← r.defeq depth tmaj (← r.inferIO depth fab) then do
            let irA ←
              if mode.verifiedChecks then ConRon.Arena.proofIrrel r fe depth fab major
              else pure true
            if irA then pure fab else pure major
          else pure major
        else pure major
      else pure major
    | _ => pure major
  else pure major

/-- the twin's `majorToCtorRescue` at a single rule, its three rescues named -/
theorem majorToCtorRescue_one (mode : CheckMode) (r : CoreFnsA) (fe : IFEnv) (depth : Nat)
    (c : NIdx) (isK : Bool) (rl : IRecRule) (major : EIdx) :
    ConRon.Arena.majorToCtorRescue mode r fe depth c isK [rl] major = (do
      match fe.find? rl.ctor with
      | some (.ctorInfo cvj cnP _cnF T) => do
            match fe.find? T with
            | some (.indInfo cvT caps) =>
              if isK = true then majorKA mode r fe depth rl cvj cnP T major
              else do
                match ← etaRescueTable? (fe.findTable? T) rl.ctor cvj cvT caps with
                | some tbl => majorEtaA r depth cvT caps tbl T major
                | none => do
                  let an ← pinAnd
                  if T = an then majorAndA mode r fe depth rl cvj cnP T major
                  else pure major
            | _ => pure major
      | _ => pure major) := rfl

/-! ## The K rescue -/

/-- `mtcK` past its two knot calls, as a function of the head-normalised type -/
@[expose] def mtcKT (mode : CheckMode) (eager : Bool) (env : Env) (d : Nat) (rl : RecRule)
    (cvj : ConstantVal) (cnP : Nat) (T : ConLeche.Name) (major tmaj : Expr) :
    CheckM Expr :=
  match tmaj.getAppFn with
  | .const T' ust =>
    if T' = T ∧ cvj.levelParams.length = ust.length then
      if cnP ≤ tmaj.getAppArgs.length then
        let fab := Expr.mkAppN (.const rl.ctor ust) (tmaj.getAppArgs.take cnP)
        if fab.wscopedB d && fab.looseBVarsBounded 0 &&
            fab.fvarLeaves.all (fun l => major.fvarLeaves.contains l) then
          (ConLeche.pureFns mode eager env).inferIO d fab >>= fun tfab =>
          (ConLeche.pureFns mode eager env).defeq d tmaj tfab >>= fun rd =>
          if rd then
            (if mode.verifiedChecks then
              ConLeche.proofIrrel (ConLeche.pureFns mode eager env) d fab major
            else pure true) >>= fun r => if r then pure fab else pure major
          else pure major
        else pure major
      else pure major
    else pure major
  | _ => pure major

/-- con-leche: ConLeche/Kernel/Core.lean:513-662 majorToCtor — the K branch: its two
knot calls, then `mtcKT`. -/
theorem mtcK_eq (mode : CheckMode) (eager : Bool) (env : Env) (d : Nat) (rl : RecRule)
    (cvj : ConstantVal) (cnP : Nat) (T : ConLeche.Name) (major : Expr) :
    mtcK mode eager env d rl cvj cnP T major =
      ((ConLeche.pureFns mode eager env).inferIO d major >>= fun tm =>
       (ConLeche.pureFns mode eager env).whnf d tm >>= fun tmaj =>
       mtcKT mode eager env d rl cvj cnP T major tmaj) := rfl

/-- the K fabrication -/
def kFab (rl : RecRule) (cnP : Nat) (tmaj : Expr) : Expr :=
  Expr.mkAppN (.const rl.ctor (exprConstLevels tmaj.getAppFn)) (tmaj.getAppArgs.take cnP)

/-- con-leche: ConLeche/Kernel/Core.lean:513-662 majorToCtor — the K branch, as a pure run. -/
def mtcKOp (mode : CheckMode) (eager : Bool) (env : Env) (d : Nat) (rl : RecRule) (cvj : ConstantVal)
    (cnP : Nat) (T : ConLeche.Name) (x : Expr) : CheckM Expr :=
  mtcK mode eager env d rl cvj cnP T x

/-- the run of `mtcK` through its prefix: the tail -/
theorem mtcK_runs {d : Nat} {rl : RecRule} {cvj : ConstantVal} {cnP : Nat}
    {T : ConLeche.Name} {x tm tmaj v : Expr}
    (h1 : RunE (ConLeche.inferTypeIO mode eager env) d x tm)
    (h2 : RunE (ConLeche.whnf mode eager env) d tm tmaj)
    (h3 : mtcKT mode eager env d rl cvj cnP T x tmaj = .ok v) :
    Runs (mtcKOp mode eager env d rl cvj cnP T x) v := by
  have hF1 := h1
  have hF2 := h2
  have hF3 := h3
  have e1 : (ConLeche.pureFns mode eager env).inferIO d x = .ok tm :=
    hF1
  have e2 : (ConLeche.pureFns mode eager env).whnf d tm = .ok tmaj :=
    hF2
  simp only [mtcKOp, mtcK_eq, e1, e2, bind, Except.bind]
  exact hF3

/-- con-leche: ConLeche/Kernel/Core.lean:513-662 majorToCtor — the K branch: the type's
head is not a constant. -/
theorem mtcK_nohead {d : Nat} {rl : RecRule} {cvj : ConstantVal} {cnP : Nat}
    {T : ConLeche.Name} {x tm tmaj : Expr}
    (h1 : RunE (ConLeche.inferTypeIO mode eager env) d x tm)
    (h2 : RunE (ConLeche.whnf mode eager env) d tm tmaj)
    (hg : (exprTag tmaj.getAppFn == ETag.const) = false) :
    Runs (mtcKOp mode eager env d rl cvj cnP T x) x := by
  refine mtcK_runs h1 h2 ?_
  unfold mtcKT
  generalize tmaj.getAppFn = g at hg ⊢
  cases g <;> first | rfl | (simp [exprTag] at hg)
grind_pattern [bridge_grind] mtcK_nohead =>
  mtcKOp mode eager env d rl cvj cnP T x, RunE (ConLeche.inferTypeIO mode eager env) d x tm,
    RunE (ConLeche.whnf mode eager env) d tm tmaj

/-- con-leche: ConLeche/Kernel/Core.lean:513-662 majorToCtor — the K branch past a
constant head, its guards named. -/
theorem mtcKT_const {d : Nat} {rl : RecRule} {cvj : ConstantVal} {cnP : Nat}
    {T : ConLeche.Name} {x tmaj : Expr}
    (hg : exprTag tmaj.getAppFn = ETag.const) :
    mtcKT mode eager env d rl cvj cnP T x tmaj =
      if exprConstName tmaj.getAppFn = T ∧
          cvj.levelParams.length = (exprConstLevels tmaj.getAppFn).length then
        if cnP ≤ tmaj.getAppArgs.length then
          if scopeOkFn d (kFab rl cnP tmaj) x then
            (ConLeche.pureFns mode eager env).inferIO d (kFab rl cnP tmaj) >>= fun tfab =>
            (ConLeche.pureFns mode eager env).defeq d tmaj tfab >>= fun rd =>
            if rd then
              (if mode.verifiedChecks then
                ConLeche.proofIrrel (ConLeche.pureFns mode eager env) d (kFab rl cnP tmaj) x
              else pure true) >>= fun r => if r then pure (kFab rl cnP tmaj) else pure x
            else pure x
          else pure x
        else pure x
      else pure x := by
  unfold mtcKT kFab scopeOkFn
  generalize tmaj.getAppFn = g at hg ⊢
  cases g <;> first | rfl | exact absurd hg (by simp only [exprTag]; decide)

/-- con-leche: ConLeche/Kernel/Core.lean:513-662 majorToCtor — the K branch: a guard or
the scope check fails. -/
theorem mtcK_guard {d : Nat} {rl : RecRule} {cvj : ConstantVal} {cnP : Nat}
    {T : ConLeche.Name} {x tm tmaj : Expr}
    (h1 : RunE (ConLeche.inferTypeIO mode eager env) d x tm)
    (h2 : RunE (ConLeche.whnf mode eager env) d tm tmaj)
    (hg : exprTag tmaj.getAppFn = ETag.const)
    (hc : ¬ (exprConstName tmaj.getAppFn = T ∧
          cvj.levelParams.length = (exprConstLevels tmaj.getAppFn).length ∧
          cnP ≤ tmaj.getAppArgs.length ∧ scopeOkFn d (kFab rl cnP tmaj) x = true)) :
    Runs (mtcKOp mode eager env d rl cvj cnP T x) x := by
  refine mtcK_runs h1 h2 ?_
  rw [mtcKT_const hg]
  by_cases a : exprConstName tmaj.getAppFn = T ∧
      cvj.levelParams.length = (exprConstLevels tmaj.getAppFn).length
  · rw [ite_eq_left a]
    by_cases b : cnP ≤ tmaj.getAppArgs.length
    · rw [ite_eq_left b]
      have c : scopeOkFn d (kFab rl cnP tmaj) x = false := by
        cases h : scopeOkFn d (kFab rl cnP tmaj) x
        · rfl
        · exact absurd ⟨a.1, a.2, b, h⟩ hc
      rw [c]; rfl
    · rw [ite_eq_right b]; rfl
  · rw [ite_eq_right a]; rfl
grind_pattern [bridge_grind] mtcK_guard =>
  mtcKOp mode eager env d rl cvj cnP T x, RunE (ConLeche.inferTypeIO mode eager env) d x tm,
    RunE (ConLeche.whnf mode eager env) d tm tmaj

/-- con-leche: ConLeche/Kernel/Core.lean:513-662 majorToCtor — the K branch past its
guards, as a function of the two verdicts. -/
theorem mtcK_fireR {d : Nat} {rl : RecRule} {cvj : ConstantVal} {cnP : Nat}
    {T : ConLeche.Name} {x tm tmaj tf : Expr} {b5 b6 : Bool}
    (h1 : RunE (ConLeche.inferTypeIO .verified eager env) d x tm)
    (h2 : RunE (ConLeche.whnf .verified eager env) d tm tmaj)
    (hg : exprTag tmaj.getAppFn = ETag.const)
    (hc : exprConstName tmaj.getAppFn = T ∧
          cvj.levelParams.length = (exprConstLevels tmaj.getAppFn).length ∧
          cnP ≤ tmaj.getAppArgs.length ∧ scopeOkFn d (kFab rl cnP tmaj) x = true)
    (h4 : RunE (ConLeche.inferTypeIO .verified eager env) d (kFab rl cnP tmaj) tf)
    (h5 : SimV (ConLeche.isDefEqCore .verified eager env) d tmaj tf b5)
    (h6 : b5 = true → PIrrelE .verified eager env d (kFab rl cnP tmaj) x b6) :
    Runs (mtcKOp .verified eager env d rl cvj cnP T x) (if b5 && b6 then kFab rl cnP tmaj else x) := by
  have hF4 := h4
  have hF5 := h5
  have h6' : b5 = true →
      ConLeche.proofIrrel (ConLeche.pureFns .verified eager env) d (kFab rl cnP tmaj) x = .ok b6 := by
    cases b5
    · exact nofun
    · have hF6 := h6 rfl; exact fun _ => hF6
  have hF6 := h6'
  refine mtcK_runs h1 h2 ?_
  obtain ⟨ha, hb, hb', hs⟩ := hc
  rw [mtcKT_const hg, ite_eq_left ⟨ha, hb⟩, ite_eq_left hb', ite_eq_left hs]
  have e4 : (ConLeche.pureFns .verified eager env).inferIO d (kFab rl cnP tmaj) = .ok tf :=
    hF4
  have e5 : (ConLeche.pureFns .verified eager env).defeq d tmaj tf = .ok b5 :=
    hF5
  simp only [e4, e5, bind, Except.bind]
  cases b5
  · rfl
  · have e6 : ConLeche.proofIrrel (ConLeche.pureFns .verified eager env) d (kFab rl cnP tmaj) x = .ok b6 :=
      (hF6 rfl)
    simp only [ite_true, CheckMode.verifiedChecks, e6]
    cases b6 <;> rfl

/-- con-leche: ConLeche/Kernel/Core.lean:513-662 majorToCtor — the K branch: the
fabrication's type is not the major's. -/
theorem mtcK_df {d : Nat} {rl : RecRule} {cvj : ConstantVal} {cnP : Nat}
    {T : ConLeche.Name} {x tm tmaj tf : Expr}
    (h1 : RunE (ConLeche.inferTypeIO .verified eager env) d x tm)
    (h2 : RunE (ConLeche.whnf .verified eager env) d tm tmaj)
    (hg : exprTag tmaj.getAppFn = ETag.const)
    (hc : exprConstName tmaj.getAppFn = T ∧
          cvj.levelParams.length = (exprConstLevels tmaj.getAppFn).length ∧
          cnP ≤ tmaj.getAppArgs.length ∧ scopeOkFn d (kFab rl cnP tmaj) x = true)
    (h4 : RunE (ConLeche.inferTypeIO .verified eager env) d (kFab rl cnP tmaj) tf)
    (h5 : SimV (ConLeche.isDefEqCore .verified eager env) d tmaj tf false) :
    Runs (mtcKOp .verified eager env d rl cvj cnP T x) x :=
  mtcK_fireR (b6 := false) h1 h2 hg hc h4 h5 nofun
grind_pattern [bridge_grind] mtcK_df =>
  mtcKOp .verified eager env d rl cvj cnP T x, RunE (ConLeche.whnf .verified eager env) d tm tmaj,
    SimV (ConLeche.isDefEqCore .verified eager env) d tmaj tf false

/-- con-leche: ConLeche/Kernel/Core.lean:513-662 majorToCtor — the K branch: the type
check passed, proof irrelevance decides. -/
theorem mtcK_pi {d : Nat} {rl : RecRule} {cvj : ConstantVal} {cnP : Nat}
    {T : ConLeche.Name} {x tm tmaj tf : Expr} {b6 : Bool}
    (h1 : RunE (ConLeche.inferTypeIO .verified eager env) d x tm)
    (h2 : RunE (ConLeche.whnf .verified eager env) d tm tmaj)
    (hg : exprTag tmaj.getAppFn = ETag.const)
    (hc : exprConstName tmaj.getAppFn = T ∧
          cvj.levelParams.length = (exprConstLevels tmaj.getAppFn).length ∧
          cnP ≤ tmaj.getAppArgs.length ∧ scopeOkFn d (kFab rl cnP tmaj) x = true)
    (h4 : RunE (ConLeche.inferTypeIO .verified eager env) d (kFab rl cnP tmaj) tf)
    (h5 : SimV (ConLeche.isDefEqCore .verified eager env) d tmaj tf true)
    (h6 : PIrrelE .verified eager env d (kFab rl cnP tmaj) x b6) :
    Runs (mtcKOp .verified eager env d rl cvj cnP T x) (if b6 then kFab rl cnP tmaj else x) := by
  have := mtcK_fireR (b5 := true) h1 h2 hg hc h4 h5 (fun _ => h6)
  simpa using this
grind_pattern [bridge_grind] mtcK_pi =>
  mtcKOp .verified eager env d rl cvj cnP T x, RunE (ConLeche.whnf .verified eager env) d tm tmaj,
    SimV (ConLeche.isDefEqCore .verified eager env) d tmaj tf true,
    PIrrelE .verified eager env d (kFab rl cnP tmaj) x b6

/-- con-leche: ConLeche/Kernel/Core.lean:571-617 majorToCtor — **the K rescue**
(`to_cnstr_when_K`): the parameters-only constructor application fabricated
from the major's type, certified by the type check and, at the verified mode,
proof irrelevance.  The answer arrives through the twelve states of the
block, each a transport step for the denotations it carries, hence
`gen := 16`. -/
theorem majorK_spec {fuel : Nat}
    (hsim : KnotSpec eager env fe fuel)
    (s₁ : AState) (d : Nat) (rl : IRecRule) (rl' : RecRule) (major : EIdx)
    (x : Expr) (icvj : IConstantVal) (dcvj : ConstantVal) (cnP : Nat)
    (T : NIdx) (Tn : ConLeche.Name)
    (hok : CheckOK eager env fe s₁) (hrl' : Frontend.denoteRule s₁.store rl = some rl')
    (hmaj : denoteE s₁.store major = some x) (hw : Expr.WScoped d x)
    (hdcvj : Frontend.denoteCV s₁.store icvj = some dcvj)
    (hT : denoteN s₁.store.ns T = some Tn) :
    ⦃fun s => s = s₁⦄
      majorKA .verified (coreKnot .verified eager fe id fuel) fe d rl icvj cnP T major
    ⦃fun r s' => CheckOK eager env fe s' ∧ Ext s₁.store s'.store ∧
        s'.pins = s₁.pins ∧
        SimEOp (mtcKOp .verified eager env d rl' dcvj cnP Tn x) d s'.store r; ⊤⦄ := by
  have hrc := (rule_denote hrl').2.1
  sym (gen := 16) only [bridge_grind, kFab, ← viewOK_const, CheckMode.verifiedChecks] =>
    vcgen [majorKA, hsim.inferIOS, hsim.whnfS, ExprOps.getAppFn_spec, ExprOps.getAppArgs_spec,
      internE_specC (eager := eager) (env := env) (fe := fe),
      mkAppN_specC (eager := eager) (env := env) (fe := fe),
      fabScopeOk_specS (eager := eager) (env := env) (fe := fe), hsim.defeqS,
      proofIrrel_specA hsim] <;> finish

/-! ## The η rescue -/

/-- con-leche: ConLeche/Kernel/Core.lean:612-700 majorToCtor — the η branch past its two
knot calls. -/
@[expose] def mtcEtaT (mode : CheckMode) (eager : Bool) (env : Env) (d : Nat) (cvT : ConstantVal)
    (caps : IndCaps) (tbl : ProjTable) (T : ConLeche.Name) (major tmaj : Expr) : CheckM Expr :=
  match tmaj.getAppFn with
  | .const T' ust =>
    if T' = T ∧ tmaj.getAppArgs.length = tbl.numParams ∧
        ust.length = cvT.levelParams.length then
      familyNeverZeroAt (ConLeche.pureFns mode eager env).whnf cvT caps ust >>= fun nz =>
      if nz then
        let fab := Expr.mkAppN (.const tbl.ctor ust)
          (ConLeche.etaFabArgsE T tmaj.getAppArgs major tbl.numFields)
        if fab.wscopedB d && fab.looseBVarsBounded 0 &&
            fab.fvarLeaves.all (fun l => major.fvarLeaves.contains l) then
          pure fab
        else pure major
      else pure major
    else pure major
  | _ => pure major

/-- con-leche: ConLeche/Kernel/Core.lean:612-700 majorToCtor — the η branch: its two
knot calls, then `mtcEtaT`. -/
theorem mtcEta_eq (mode : CheckMode) (eager : Bool) (env : Env) (d : Nat) (cvT : ConstantVal)
    (caps : IndCaps) (tbl : ProjTable) (T : ConLeche.Name) (major : Expr) :
    mtcEta mode eager env d cvT caps tbl T major =
      ((ConLeche.pureFns mode eager env).inferIO d major >>= fun tm =>
       (ConLeche.pureFns mode eager env).whnf d tm >>= fun tmaj =>
       mtcEtaT mode eager env d cvT caps tbl T major tmaj) := rfl

/-- the η fabrication: the table's constructor at the major type's levels -/
def etaFab (tbl : ProjTable) (T : ConLeche.Name) (x tmaj : Expr) : Expr :=
  Expr.mkAppN (.const tbl.ctor (exprConstLevels tmaj.getAppFn))
    (ConLeche.etaFabArgsE T tmaj.getAppArgs x tbl.numFields)

/-- the η rescue's syntactic guards, at the head-normalised type -/
def etaGuardOk (cvT : ConstantVal) (tbl : ProjTable) (T : ConLeche.Name)
    (tmaj : Expr) : Bool :=
  exprConstName tmaj.getAppFn == T && tmaj.getAppArgs.length == tbl.numParams &&
    (exprConstLevels tmaj.getAppFn).length == cvT.levelParams.length

/-- con-leche: ConLeche/Kernel/Core.lean:612-700 majorToCtor — the η branch, as a pure run. -/
def mtcEtaOp (mode : CheckMode) (eager : Bool) (env : Env) (d : Nat) (cvT : ConstantVal) (caps : IndCaps)
    (tbl : ProjTable) (T : ConLeche.Name) (x : Expr) : CheckM Expr :=
  mtcEta mode eager env d cvT caps tbl T x

/-- con-leche: ConLeche/Kernel/Core.lean:612-700 majorToCtor — the η branch through its
prefix: the tail. -/
theorem mtcEta_runs {d : Nat} {cvT : ConstantVal} {caps : IndCaps} {tbl : ProjTable}
    {T : ConLeche.Name} {x tm tmaj v : Expr}
    (h1 : RunE (ConLeche.inferTypeIO mode eager env) d x tm)
    (h2 : RunE (ConLeche.whnf mode eager env) d tm tmaj)
    (h3 : mtcEtaT mode eager env d cvT caps tbl T x tmaj = .ok v) :
    Runs (mtcEtaOp mode eager env d cvT caps tbl T x) v := by
  have hF1 := h1
  have hF2 := h2
  have hF3 := h3
  have e1 : (ConLeche.pureFns mode eager env).inferIO d x = .ok tm :=
    hF1
  have e2 : (ConLeche.pureFns mode eager env).whnf d tm = .ok tmaj :=
    hF2
  simp only [mtcEtaOp, mtcEta_eq, e1, e2, bind, Except.bind]
  exact hF3

/-- con-leche: ConLeche/Kernel/Core.lean:612-700 majorToCtor — the η branch past a
constant head, its guards named. -/
theorem mtcEtaT_const {d : Nat} {cvT : ConstantVal} {caps : IndCaps} {tbl : ProjTable}
    {T : ConLeche.Name} {x tmaj : Expr} (hg : exprTag tmaj.getAppFn = ETag.const) :
    mtcEtaT mode eager env d cvT caps tbl T x tmaj =
      if etaGuardOk cvT tbl T tmaj then
        familyNeverZeroAt (ConLeche.pureFns mode eager env).whnf cvT caps
            (exprConstLevels tmaj.getAppFn) >>= fun nz =>
        if nz then
          (if scopeOkFn d (etaFab tbl T x tmaj) x then pure (etaFab tbl T x tmaj) else pure x)
        else pure x
      else pure x := by
  unfold mtcEtaT etaGuardOk etaFab scopeOkFn
  generalize tmaj.getAppFn = g at hg ⊢
  cases g <;> first
    | exact absurd hg (by simp only [exprTag]; decide)
    | skip
  rename_i T' ust
  dsimp +instances only [exprConstName, exprConstLevels]
  by_cases h1 : T' = T ∧ tmaj.getAppArgs.length = tbl.numParams ∧
      ust.length = cvT.levelParams.length
  · rw [ite_eq_left h1]
    obtain ⟨a, b, c⟩ := h1
    subst a
    simp only [beq_self_eq_true, b, c, Bool.true_and, ite_true]
  · rw [ite_eq_right h1]
    have hb : (T' == T && tmaj.getAppArgs.length == tbl.numParams &&
        ust.length == cvT.levelParams.length) = false :=
      Bool.eq_false_iff.mpr fun h => h1 (by
        simp only [Bool.and_eq_true, beq_iff_eq] at h
        exact ⟨h.1.1, h.1.2, h.2⟩)
    simp only [hb, Bool.false_eq_true, ite_false]

/-- con-leche: ConLeche/Kernel/Core.lean:612-700 majorToCtor — the η branch, no constant
head: the major stays. -/
theorem mtcEta_nohead {d : Nat} {cvT : ConstantVal} {caps : IndCaps} {tbl : ProjTable}
    {T : ConLeche.Name} {x tm tmaj : Expr}
    (h1 : RunE (ConLeche.inferTypeIO mode eager env) d x tm)
    (h2 : RunE (ConLeche.whnf mode eager env) d tm tmaj)
    (hg : (exprTag tmaj.getAppFn == ETag.const) = false) :
    Runs (mtcEtaOp mode eager env d cvT caps tbl T x) x := by
  refine mtcEta_runs h1 h2 ?_
  unfold mtcEtaT
  generalize tmaj.getAppFn = g at hg ⊢
  cases g <;> first | rfl | (simp [exprTag] at hg)
grind_pattern [bridge_grind] mtcEta_nohead =>
  mtcEtaOp mode eager env d cvT caps tbl T x, RunE (ConLeche.inferTypeIO mode eager env) d x tm,
    RunE (ConLeche.whnf mode eager env) d tm tmaj

/-- con-leche: ConLeche/Kernel/Core.lean:612-700 majorToCtor — the η branch, a guard
fails: the major stays. -/
theorem mtcEta_guard {d : Nat} {cvT : ConstantVal} {caps : IndCaps} {tbl : ProjTable}
    {T : ConLeche.Name} {x tm tmaj : Expr}
    (h1 : RunE (ConLeche.inferTypeIO mode eager env) d x tm)
    (h2 : RunE (ConLeche.whnf mode eager env) d tm tmaj)
    (hg : exprTag tmaj.getAppFn = ETag.const)
    (hn : etaGuardOk cvT tbl T tmaj = false) :
    Runs (mtcEtaOp mode eager env d cvT caps tbl T x) x := by
  refine mtcEta_runs h1 h2 ?_
  rw [mtcEtaT_const hg, hn]; rfl
grind_pattern [bridge_grind] mtcEta_guard =>
  mtcEtaOp mode eager env d cvT caps tbl T x, RunE (ConLeche.inferTypeIO mode eager env) d x tm,
    RunE (ConLeche.whnf mode eager env) d tm tmaj

/-- con-leche: ConLeche/Kernel/Core.lean:612-700 majorToCtor — the η branch past its
guards: the never-zero test decides, then the scope check. -/
theorem mtcEta_nz {d : Nat} {cvT : ConstantVal} {caps : IndCaps} {tbl : ProjTable}
    {T : ConLeche.Name} {x tm tmaj : Expr} {b : Bool}
    (h1 : RunE (ConLeche.inferTypeIO .verified eager env) d x tm)
    (h2 : RunE (ConLeche.whnf .verified eager env) d tm tmaj)
    (hg : exprTag tmaj.getAppFn = ETag.const)
    (hc : etaGuardOk cvT tbl T tmaj = true)
    (hb : FNZ eager env cvT caps (exprConstLevels tmaj.getAppFn) b) :
    Runs (mtcEtaOp .verified eager env d cvT caps tbl T x)
      (if b && scopeOkFn d (etaFab tbl T x tmaj) x then etaFab tbl T x tmaj else x) := by
  have hF3 := hb
  unfold FNZ at hF3
  refine mtcEta_runs h1 h2 ?_
  rw [mtcEtaT_const hg, hc]
  simp only [ite_true, hF3, bind, Except.bind]
  cases b <;> cases scopeOkFn d (etaFab tbl T x tmaj) x <;> rfl
grind_pattern [bridge_grind] mtcEta_nz =>
  mtcEtaOp .verified eager env d cvT caps tbl T x, RunE (ConLeche.whnf .verified eager env) d tm tmaj,
    FNZ eager env cvT caps (exprConstLevels tmaj.getAppFn) b

/-- con-leche's η spine arguments at a fixed family, major and field count -/
def etaArgsFn (T : ConLeche.Name) (x : Expr) (nF : Nat) (ts : List Expr) : List Expr :=
  ConLeche.etaFabArgsE T ts x nF

/-- con-leche: ConLeche/Kernel/CoreDefs.lean:739-743 etaFabArgsE — `etaFabArgsE_spec` at
whatever the type's arguments denote. -/
theorem etaFabArgsE_specS (s₀ : AState) (T : NIdx) (targs : List EIdx) (major : EIdx) (nF : Nat)
    (Tn : ConLeche.Name) (x : Expr)
    (hok : CheckOK eager env fe s₀) (hT : denoteN s₀.store.ns T = some Tn)
    (hts : (Frontend.denoteEList s₀.store targs).isSome = true)
    (hx : denoteE s₀.store major = some x) :
    ⦃fun s => s = s₀⦄ ConRon.Arena.etaFabArgsE T targs major nF
    ⦃fun r s' => CheckOK eager env fe s' ∧ Ext s₀.store s'.store ∧ s'.pins = s₀.pins ∧
        MapRel (etaArgsFn Tn x nF) (Frontend.denoteEList s₀.store targs)
          (Frontend.denoteEList s'.store r); ⊤⦄ := by
  obtain ⟨ts, h1⟩ := Option.isSome_iff_exists.mp hts
  rw [h1]
  exact etaFabArgsE_spec s₀ T targs major nF Tn ts x hok hT h1 hx

section EtaExt

/-! The family record and its capabilities are read at the block's first state
and handed to the never-zero test at its tenth: their denotations transport. -/

/-- con-leche: none — `denoteCV_ext` as an equation. -/
theorem denoteCV_ext_eq {st st' : EStore} {cv : IConstantVal} (hx : Ext st st')
    (h : (Frontend.denoteCV st cv).isSome = true) :
    Frontend.denoteCV st' cv = Frontend.denoteCV st cv := by
  obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp h
  rw [hc, denoteCV_ext hc hx]
local grind_pattern [bridge_grind] denoteCV_ext_eq => Frontend.denoteCV st cv, Ext st st'

/-- con-leche: ConLeche/Kernel/Core.lean:612-700 majorToCtor — **the η rescue**
(`to_cnstr_when_structure`): the never-zero test at the use's levels, the
stored fact first (`familyNeverZeroAt`, else a knot walk), at a closed stored
family; the constructor
and the counts are the family's projection table's.  The answer arrives through
the twelve states of the block, each a transport step for the denotations it
carries, hence `gen := 16`. -/
theorem majorEta_spec {fuel : Nat}
    (hsim : KnotSpec eager env fe fuel)
    (s₁ : AState) (d : Nat) (major : EIdx) (x : Expr)
    (icvT : IConstantVal) (dcvT : ConstantVal) (icaps : IIndCaps)
    (dcaps : IndCaps) (itbl : IProjTable) (dtbl : ProjTable) (T : NIdx) (Tn : ConLeche.Name)
    (hok : CheckOK eager env fe s₁)
    (hmaj : denoteE s₁.store major = some x) (hw : Expr.WScoped d x)
    (hdcvT : Frontend.denoteCV s₁.store icvT = some dcvT)
    (hcaps : Frontend.denoteCaps s₁.store icaps = some dcaps)
    (htbl : Frontend.denoteProjTable s₁.store itbl = some dtbl)
    (hT : denoteN s₁.store.ns T = some Tn) (hcl : dcvT.type.hasFvar = false) :
    ⦃fun s => s = s₁⦄
      majorEtaA (coreKnot .verified eager fe id fuel) d icvT icaps itbl T major
    ⦃fun r s' => CheckOK eager env fe s' ∧ Ext s₁.store s'.store ∧
        s'.pins = s₁.pins ∧
        SimEOp (mtcEtaOp .verified eager env d dcvT dcaps dtbl Tn x) d s'.store r; ⊤⦄ := by
  obtain ⟨hnF, hnP⟩ := denoteProjTable_fields htbl
  have hctor := denoteProjTable_ctor htbl
  sym (gen := 16) only [bridge_grind, etaFab, etaGuardOk, etaArgsFn, ← viewOK_const] =>
    vcgen [majorEtaA, hsim.inferIOS, hsim.whnfS, ExprOps.getAppFn_spec, ExprOps.getAppArgs_spec,
      familyNeverZeroAt_specA hsim (cvTP := dcvT) (capsP := dcaps),
      etaFabArgsE_specS (eager := eager) (env := env) (fe := fe) (Tn := Tn) (x := x),
      internE_specC (eager := eager) (env := env) (fe := fe),
      mkAppN_specC (eager := eager) (env := env) (fe := fe),
      fabScopeOk_specS (eager := eager) (env := env) (fe := fe)] <;> finish

/-- con-leche: none — the η rescue's answer at the twin table's optional
denotation (the answer shape `majorToCtor_spec`'s `grind` reads). -/
@[expose] def EtaAns (eager : Bool) (env : Env) (d : Nat) (cvT : ConstantVal) (caps : IndCaps)
    (T : ConLeche.Name) (x : Expr) (st : EStore) (r : EIdx) : Option ProjTable → Prop
  | some tbl => SimEOp (mtcEtaOp .verified eager env d cvT caps tbl T x) d st r
  | none => True

/-- con-leche: none — `EtaAns` at a denoting table. -/
@[bridge_grind =] theorem EtaAns.some_eq (d : Nat) (cvT : ConstantVal) (caps : IndCaps)
    (T : ConLeche.Name) (x : Expr) (st : EStore) (r : EIdx) (tbl : ProjTable) :
    EtaAns eager env d cvT caps T x st r (some tbl) =
      SimEOp (mtcEtaOp .verified eager env d cvT caps tbl T x) d st r := rfl

/-- con-leche: ConLeche/Kernel/Core.lean:612-700 majorToCtor — `majorEta_spec` at the
twin table's denotation. -/
theorem majorEta_specA {fuel : Nat}
    (hsim : KnotSpec eager env fe fuel)
    (s₁ : AState) (d : Nat) (major : EIdx) (x : Expr)
    (icvT : IConstantVal) (dcvT : ConstantVal) (icaps : IIndCaps)
    (dcaps : IndCaps) (itbl : IProjTable) (T : NIdx) (Tn : ConLeche.Name)
    (hok : CheckOK eager env fe s₁)
    (hmaj : denoteE s₁.store major = some x) (hw : Expr.WScoped d x)
    (hdcvT : Frontend.denoteCV s₁.store icvT = some dcvT)
    (hcaps : Frontend.denoteCaps s₁.store icaps = some dcaps)
    (htbl : (Frontend.denoteProjTable s₁.store itbl).isSome = true)
    (hT : denoteN s₁.store.ns T = some Tn) (hcl : dcvT.type.hasFvar = false) :
    ⦃fun s => s = s₁⦄
      majorEtaA (coreKnot .verified eager fe id fuel) d icvT icaps itbl T major
    ⦃fun r s' => CheckOK eager env fe s' ∧ Ext s₁.store s'.store ∧
        s'.pins = s₁.pins ∧
        EtaAns eager env d dcvT dcaps Tn x s'.store r
          (Frontend.denoteProjTable s₁.store itbl); ⊤⦄ := by
  obtain ⟨dtbl, hd⟩ := Option.isSome_iff_exists.mp htbl
  rw [hd]
  exact majorEta_spec hsim s₁ d major x icvT dcvT icaps dcaps itbl dtbl T Tn hok hmaj hw
    hdcvT hcaps hd hT hcl

end EtaExt

/-! ## The `And` rescue -/

/-- con-leche: ConLeche/Kernel/Core.lean:513-662 majorToCtor — the `And` branch past its
two knot calls. -/
@[expose] def mtcAndT (mode : CheckMode) (eager : Bool) (env : Env) (d : Nat) (rl : RecRule)
    (cvj : ConstantVal) (cnP : Nat) (T : ConLeche.Name) (major tmaj : Expr) :
    CheckM Expr :=
  match tmaj.getAppFn with
  | .const T' ust =>
    if T' = T ∧ tmaj.getAppArgs.length = cnP ∧
        cvj.levelParams.length = ust.length ∧
        ConLeche.andRescueSlots env rl.ctor cnP = true then
      let fab := Expr.mkAppN (.const rl.ctor ust)
        (tmaj.getAppArgs ++ [.proj T 0 major, .proj T 1 major])
      if fab.wscopedB d && fab.looseBVarsBounded 0 &&
          fab.fvarLeaves.all (fun l => major.fvarLeaves.contains l) then
        (ConLeche.pureFns mode eager env).inferIO d fab >>= fun tfab =>
        (ConLeche.pureFns mode eager env).defeq d tmaj tfab >>= fun rd =>
        if rd then
          (if mode.verifiedChecks then
            ConLeche.proofIrrel (ConLeche.pureFns mode eager env) d fab major
          else pure true) >>= fun r => if r then pure fab else pure major
        else pure major
      else pure major
    else pure major
  | _ => pure major

/-- con-leche: ConLeche/Kernel/Core.lean:513-662 majorToCtor — the `And` branch: its two
knot calls, then `mtcAndT`. -/
theorem mtcAnd_eq (mode : CheckMode) (eager : Bool) (env : Env) (d : Nat) (rl : RecRule)
    (cvj : ConstantVal) (cnP : Nat) (T : ConLeche.Name) (major : Expr) :
    mtcAnd mode eager env d rl cvj cnP T major =
      ((ConLeche.pureFns mode eager env).inferIO d major >>= fun tm =>
       (ConLeche.pureFns mode eager env).whnf d tm >>= fun tmaj =>
       mtcAndT mode eager env d rl cvj cnP T major tmaj) := rfl

/-- the `And` fabrication -/
def andFab (rl : RecRule) (T : ConLeche.Name) (x tmaj : Expr) : Expr :=
  Expr.mkAppN (.const rl.ctor (exprConstLevels tmaj.getAppFn))
    (tmaj.getAppArgs ++ [.proj T 0 x, .proj T 1 x])

/-- the `And` rescue's syntactic guards and scope check -/
def andRescueOk (env : Env) (d : Nat) (rl : RecRule) (cvj : ConstantVal) (cnP : Nat)
    (T : ConLeche.Name) (x tmaj : Expr) : Bool :=
  exprConstName tmaj.getAppFn == T && tmaj.getAppArgs.length == cnP &&
    cvj.levelParams.length == (exprConstLevels tmaj.getAppFn).length &&
    ConLeche.andRescueSlots env rl.ctor cnP &&
    scopeOkFn d (andFab rl T x tmaj) x

/-- con-leche: ConLeche/Kernel/Core.lean:513-662 majorToCtor — the `And` branch, as a
pure run. -/
def mtcAndOp (mode : CheckMode) (eager : Bool) (env : Env) (d : Nat) (rl : RecRule) (cvj : ConstantVal)
    (cnP : Nat) (T : ConLeche.Name) (x : Expr) : CheckM Expr :=
  mtcAnd mode eager env d rl cvj cnP T x

/-- con-leche: ConLeche/Kernel/Core.lean:513-662 majorToCtor — the `And` branch through
its prefix: the tail. -/
theorem mtcAnd_runs {d : Nat} {rl : RecRule} {cvj : ConstantVal} {cnP : Nat}
    {T : ConLeche.Name} {x tm tmaj v : Expr}
    (h1 : RunE (ConLeche.inferTypeIO mode eager env) d x tm)
    (h2 : RunE (ConLeche.whnf mode eager env) d tm tmaj)
    (h3 : mtcAndT mode eager env d rl cvj cnP T x tmaj = .ok v) :
    Runs (mtcAndOp mode eager env d rl cvj cnP T x) v := by
  have hF1 := h1
  have hF2 := h2
  have hF3 := h3
  have e1 : (ConLeche.pureFns mode eager env).inferIO d x = .ok tm :=
    hF1
  have e2 : (ConLeche.pureFns mode eager env).whnf d tm = .ok tmaj :=
    hF2
  simp only [mtcAndOp, mtcAnd_eq, e1, e2, bind, Except.bind]
  exact hF3

/-- con-leche: ConLeche/Kernel/Core.lean:513-662 majorToCtor — the `And` branch past a
constant head, its guards named. -/
theorem mtcAndT_const {d : Nat} {rl : RecRule} {cvj : ConstantVal} {cnP : Nat}
    {T : ConLeche.Name} {x tmaj : Expr}
    (hg : exprTag tmaj.getAppFn = ETag.const) :
    mtcAndT mode eager env d rl cvj cnP T x tmaj =
      if andRescueOk env d rl cvj cnP T x tmaj then
        (ConLeche.pureFns mode eager env).inferIO d (andFab rl T x tmaj) >>= fun tfab =>
        (ConLeche.pureFns mode eager env).defeq d tmaj tfab >>= fun rd =>
        if rd then
          (if mode.verifiedChecks then
            ConLeche.proofIrrel (ConLeche.pureFns mode eager env) d (andFab rl T x tmaj) x
          else pure true) >>= fun r => if r then pure (andFab rl T x tmaj) else pure x
        else pure x
      else pure x := by
  unfold mtcAndT andRescueOk andFab scopeOkFn
  generalize tmaj.getAppFn = g at hg ⊢
  cases g <;> first
    | exact absurd hg (by simp only [exprTag]; decide)
    | skip
  rename_i T' ust
  simp only [exprConstName, exprConstLevels]
  by_cases h1 : T' = T ∧ tmaj.getAppArgs.length = cnP ∧ cvj.levelParams.length = ust.length ∧
      ConLeche.andRescueSlots env rl.ctor cnP = true
  · rw [ite_eq_left h1]
    obtain ⟨a, b, c, e⟩ := h1
    subst a b
    simp only [beq_self_eq_true, c, e, Bool.true_and]
  · rw [ite_eq_right h1]
    have hb : (T' == T && tmaj.getAppArgs.length == cnP &&
        cvj.levelParams.length == ust.length &&
        ConLeche.andRescueSlots env rl.ctor cnP) = false :=
      Bool.eq_false_iff.mpr fun h => h1 (by
        simp only [Bool.and_eq_true, beq_iff_eq] at h; exact ⟨h.1.1.1, h.1.1.2, h.1.2, h.2⟩)
    simp only [hb, Bool.false_and, Bool.false_eq_true, ite_false]

/-- con-leche: ConLeche/Kernel/Core.lean:513-662 majorToCtor — the `And` branch: the
type's head is not a constant. -/
theorem mtcAnd_nohead {d : Nat} {rl : RecRule} {cvj : ConstantVal} {cnP : Nat}
    {T : ConLeche.Name} {x tm tmaj : Expr}
    (h1 : RunE (ConLeche.inferTypeIO mode eager env) d x tm)
    (h2 : RunE (ConLeche.whnf mode eager env) d tm tmaj)
    (hg : (exprTag tmaj.getAppFn == ETag.const) = false) :
    Runs (mtcAndOp mode eager env d rl cvj cnP T x) x := by
  refine mtcAnd_runs h1 h2 ?_
  unfold mtcAndT
  generalize tmaj.getAppFn = g at hg ⊢
  cases g <;> first | rfl | (simp [exprTag] at hg)
grind_pattern [bridge_grind] mtcAnd_nohead =>
  mtcAndOp mode eager env d rl cvj cnP T x, RunE (ConLeche.inferTypeIO mode eager env) d x tm,
    RunE (ConLeche.whnf mode eager env) d tm tmaj

/-- con-leche: ConLeche/Kernel/Core.lean:513-662 majorToCtor — the `And` branch: a guard
or the scope check fails. -/
theorem mtcAnd_guard {d : Nat} {rl : RecRule} {cvj : ConstantVal} {cnP : Nat}
    {T : ConLeche.Name} {x tm tmaj : Expr}
    (h1 : RunE (ConLeche.inferTypeIO mode eager env) d x tm)
    (h2 : RunE (ConLeche.whnf mode eager env) d tm tmaj)
    (hg : exprTag tmaj.getAppFn = ETag.const)
    (hc : andRescueOk env d rl cvj cnP T x tmaj = false) :
    Runs (mtcAndOp mode eager env d rl cvj cnP T x) x := by
  refine mtcAnd_runs h1 h2 ?_
  rw [mtcAndT_const hg, hc]; rfl
grind_pattern [bridge_grind] mtcAnd_guard =>
  mtcAndOp mode eager env d rl cvj cnP T x, RunE (ConLeche.inferTypeIO mode eager env) d x tm,
    RunE (ConLeche.whnf mode eager env) d tm tmaj

/-- con-leche: ConLeche/Kernel/Core.lean:513-662 majorToCtor — the `And` branch past its
guards, as a function of the two verdicts. -/
theorem mtcAnd_fireR {d : Nat} {rl : RecRule} {cvj : ConstantVal} {cnP : Nat}
    {T : ConLeche.Name} {x tm tmaj tf : Expr} {b5 b6 : Bool}
    (h1 : RunE (ConLeche.inferTypeIO .verified eager env) d x tm)
    (h2 : RunE (ConLeche.whnf .verified eager env) d tm tmaj)
    (hg : exprTag tmaj.getAppFn = ETag.const)
    (hc : andRescueOk env d rl cvj cnP T x tmaj = true)
    (h4 : RunE (ConLeche.inferTypeIO .verified eager env) d (andFab rl T x tmaj) tf)
    (h5 : SimV (ConLeche.isDefEqCore .verified eager env) d tmaj tf b5)
    (h6 : b5 = true → PIrrelE .verified eager env d (andFab rl T x tmaj) x b6) :
    Runs (mtcAndOp .verified eager env d rl cvj cnP T x) (if b5 && b6 then andFab rl T x tmaj else x) := by
  have hF4 := h4
  have hF5 := h5
  have h6' : b5 = true →
      ConLeche.proofIrrel (ConLeche.pureFns .verified eager env) d (andFab rl T x tmaj) x = .ok b6 := by
    cases b5
    · exact nofun
    · have hF6 := h6 rfl; exact fun _ => hF6
  have hF6 := h6'
  refine mtcAnd_runs h1 h2 ?_
  rw [mtcAndT_const hg, hc]
  have e4 : (ConLeche.pureFns .verified eager env).inferIO d (andFab rl T x tmaj) = .ok tf :=
    hF4
  have e5 : (ConLeche.pureFns .verified eager env).defeq d tmaj tf = .ok b5 :=
    hF5
  simp only [e4, e5, bind, Except.bind, ite_true]
  cases b5
  · rfl
  · have e6 : ConLeche.proofIrrel (ConLeche.pureFns .verified eager env) d (andFab rl T x tmaj) x =
        .ok b6 := (hF6 rfl)
    simp only [ite_true, CheckMode.verifiedChecks, e6]
    cases b6 <;> rfl

/-- con-leche: ConLeche/Kernel/Core.lean:513-662 majorToCtor — the `And` branch: the
fabrication's type is not the major's. -/
theorem mtcAnd_df {d : Nat} {rl : RecRule} {cvj : ConstantVal} {cnP : Nat}
    {T : ConLeche.Name} {x tm tmaj tf : Expr}
    (h1 : RunE (ConLeche.inferTypeIO .verified eager env) d x tm)
    (h2 : RunE (ConLeche.whnf .verified eager env) d tm tmaj)
    (hg : exprTag tmaj.getAppFn = ETag.const)
    (hc : andRescueOk env d rl cvj cnP T x tmaj = true)
    (h4 : RunE (ConLeche.inferTypeIO .verified eager env) d (andFab rl T x tmaj) tf)
    (h5 : SimV (ConLeche.isDefEqCore .verified eager env) d tmaj tf false) :
    Runs (mtcAndOp .verified eager env d rl cvj cnP T x) x :=
  mtcAnd_fireR (b6 := false) h1 h2 hg hc h4 h5 nofun
grind_pattern [bridge_grind] mtcAnd_df =>
  mtcAndOp .verified eager env d rl cvj cnP T x, RunE (ConLeche.whnf .verified eager env) d tm tmaj,
    SimV (ConLeche.isDefEqCore .verified eager env) d tmaj tf false

/-- con-leche: ConLeche/Kernel/Core.lean:513-662 majorToCtor — the `And` branch: the
type check passed, proof irrelevance decides. -/
theorem mtcAnd_pi {d : Nat} {rl : RecRule} {cvj : ConstantVal} {cnP : Nat}
    {T : ConLeche.Name} {x tm tmaj tf : Expr} {b6 : Bool}
    (h1 : RunE (ConLeche.inferTypeIO .verified eager env) d x tm)
    (h2 : RunE (ConLeche.whnf .verified eager env) d tm tmaj)
    (hg : exprTag tmaj.getAppFn = ETag.const)
    (hc : andRescueOk env d rl cvj cnP T x tmaj = true)
    (h4 : RunE (ConLeche.inferTypeIO .verified eager env) d (andFab rl T x tmaj) tf)
    (h5 : SimV (ConLeche.isDefEqCore .verified eager env) d tmaj tf true)
    (h6 : PIrrelE .verified eager env d (andFab rl T x tmaj) x b6) :
    Runs (mtcAndOp .verified eager env d rl cvj cnP T x) (if b6 then andFab rl T x tmaj else x) := by
  have := mtcAnd_fireR (b5 := true) h1 h2 hg hc h4 h5 (fun _ => h6)
  simpa using this
grind_pattern [bridge_grind] mtcAnd_pi =>
  mtcAndOp .verified eager env d rl cvj cnP T x, RunE (ConLeche.whnf .verified eager env) d tm tmaj,
    SimV (ConLeche.isDefEqCore .verified eager env) d tmaj tf true,
    PIrrelE .verified eager env d (andFab rl T x tmaj) x b6

/-- con-leche: ConLeche/Kernel/Core.lean:659-721 majorToCtor — **the pinned `And`
rescue**, certified the K branch's way. Sixteen states, hence `gen := 16`.
`opt2_isSome_of_eq_some` is erased here: the fabrication's denotation is an
`opt2` chain (`Expr.const`, the `++`, the two `List.cons` cells) restated at each
later state, so the rule fires on every cell at every state and each `isSome` it
derives opens a fresh witness (`denote_some_of_isSome`,
`denoteEList_some_of_isSome`) for a denotation the callees' posts already name;
it proves nothing this walk needs and makes its search 2.5× as expensive. -/
theorem majorAnd_spec {fuel : Nat}
    (hsim : KnotSpec eager env fe fuel)
    (s₁ : AState) (d : Nat) (rl : IRecRule) (rl' : RecRule) (major : EIdx)
    (x : Expr) (icvj : IConstantVal) (dcvj : ConstantVal) (cnP : Nat)
    (T : NIdx) (Tn : ConLeche.Name)
    (hok : CheckOK eager env fe s₁) (hrl' : Frontend.denoteRule s₁.store rl = some rl')
    (hmaj : denoteE s₁.store major = some x) (hw : Expr.WScoped d x)
    (hdcvj : Frontend.denoteCV s₁.store icvj = some dcvj)
    (hT : denoteN s₁.store.ns T = some Tn) :
    ⦃fun s => s = s₁⦄
      majorAndA .verified (coreKnot .verified eager fe id fuel) fe d rl icvj cnP T major
    ⦃fun r s' => CheckOK eager env fe s' ∧ Ext s₁.store s'.store ∧
        s'.pins = s₁.pins ∧
        SimEOp (mtcAndOp .verified eager env d rl' dcvj cnP Tn x) d s'.store r; ⊤⦄ := by
  have hrc := (rule_denote hrl').2.1
  sym (gen := 16) only [bridge_grind, -opt2_isSome_of_eq_some, andFab, andRescueOk, CheckMode.verifiedChecks,
      denoteEList_append_eq, ← viewOK_const] =>
    vcgen [majorAndA, hsim.inferIOS, hsim.whnfS, ExprOps.getAppFn_spec, ExprOps.getAppArgs_spec,
      andRescueSlots_spec (eager := eager) (env := env) (fe := fe) (cn := rl'.ctor),
      internE_specC (eager := eager) (env := env) (fe := fe),
      mkAppN_specC (eager := eager) (env := env) (fe := fe),
      fabScopeOk_specS (eager := eager) (env := env) (fe := fe), hsim.defeqS,
      proofIrrel_specA hsim] <;> finish

/-! ## `litMajorToCtor` -/

/-- the twin's `litMajorToCtor` with its literal match one constructor deep -/
theorem litMajorToCtor_split (r : CoreFnsA) (d : Nat) (h : EIdx) :
    ConRon.Arena.litMajorToCtor r fe d h =
      (if h.tag == ETag.lit then do
        let v ← view h
        if (litStr? (nodeLit v)).isSome && v.tagOf == ETag.lit then do
          if fe.strLit then do
            let c ← strLitToConstructor ((litStr? (nodeLit v)).getD "")
            r.whnf d c
          else pure h
        else litToCtorIfNat fe h
      else litToCtorIfNat fe h) := by
  unfold ConRon.Arena.litMajorToCtor
  split
  · congr 1; funext v
    cases v <;> try rfl
    rename_i l; cases l <;> rfl
  · rfl

/-- con-leche: ConLeche/Kernel/Core.lean:728-740 litMajorToCtor — as a pure run. -/
def litMajorOp (mode : CheckMode) (eager : Bool) (env : Env) (d : Nat) (x : Expr) : CheckM Expr :=
  ConLeche.litMajorToCtor (ConLeche.pureFns mode eager env) env d x

/-- con-leche: ConLeche/Kernel/Core.lean:728-740 litMajorToCtor — every major but a
string literal takes the `Nat` conversion. -/
theorem litMajor_nstr {d : Nat} {x : Expr} (h : x.isStrLit = false) :
    Runs (litMajorOp mode eager env d x) (ConLeche.litToCtorIfNat env x) :=
  (litMajorToCtorP_nstr (fun s hs => by subst hs; cases h))
grind_pattern [bridge_grind] litMajor_nstr => litMajorOp mode eager env d x

/-- con-leche: ConLeche/Kernel/Core.lean:728-740 litMajorToCtor — an unsupported string
literal stays. -/
theorem litMajor_unsup {d : Nat} {x : Expr} (h : x.isStrLit = true)
    (hs : ConLeche.strLitStored env = false) : Runs (litMajorOp mode eager env d x) x := by
  cases x with
  | lit l => cases l with
    | strVal s => simp [litMajorOp, ConLeche.litMajorToCtor, hs]; rfl
    | natVal => cases h
  | _ => cases h
grind_pattern [bridge_grind] litMajor_unsup => litMajorOp mode eager env d x

/-- con-leche: ConLeche/Kernel/Core.lean:728-740 litMajorToCtor — a supported string
literal, reduced. -/
theorem litMajor_str {d : Nat} {x v : Expr} (h : x.isStrLit = true)
    (hs : ConLeche.strLitStored env = true)
    (hw : RunE (ConLeche.whnf mode eager env) d
      (ConLeche.strLitToConstructor ((litStr? (exprLit x)).getD "")) v) :
    Runs (litMajorOp mode eager env d x) v := by
  have hF := hw
  cases x with
  | lit l => cases l with
    | strVal s =>
      simp only [litMajorOp, ConLeche.litMajorToCtor, hs, ite_true]
      exact hF
    | natVal => cases h
  | _ => cases h
grind_pattern [bridge_grind] litMajor_str =>
  litMajorOp mode eager env d x,
  RunE (ConLeche.whnf mode eager env) d (ConLeche.strLitToConstructor ((litStr? (exprLit x)).getD "")) v

/-- con-leche: ConLeche/Kernel/Core.lean:728-740 litMajorToCtor — **THEOREM 1 for
`litMajorToCtor`**: a `Nat` literal one layer, a supported `String` literal to its
reduced constructor form. -/
theorem litMajorToCtor_spec {fuel : Nat} (hsim : KnotSpec eager env fe fuel)
    (s₀ : AState) (d : Nat) (h : EIdx) (x : Expr)
    (hok : CheckOK eager env fe s₀) (hden : denoteE s₀.store h = some x)
    (hw : Expr.WScoped d x) :
    ⦃fun s => s = s₀⦄
      ConRon.Arena.litMajorToCtor (coreKnot .verified eager fe id fuel) fe d h
    ⦃fun r s' => CheckOK eager env fe s' ∧ Ext s₀.store s'.store ∧
        s'.pins = s₀.pins ∧ SimEOp (litMajorOp .verified eager env d x) d s'.store r; ⊤⦄ := by
  sym only [bridge_grind, isStrLit_eq, Option.getD_some, ConLeche.litToCtorIfNat_WScoped, hok.strLitEq] =>
    vcgen [litMajorToCtor_split, strLitToConstructor_spec (eager := eager) (env := env) (fe := fe), hsim.whnfS,
      litToCtorIfNat_spec (x := x)] <;> finish

/-! ## `majorToCtor`'s pure side -/

/-- con-leche: ConLeche/Kernel/Core.lean:513-662 majorToCtor — as a pure run. -/
def majorToCtorOp (mode : CheckMode) (eager : Bool) (env : Env) (d : Nat) (cn : ConLeche.Name)
    (isK : Bool) (rules : List RecRule) (x : Expr) : CheckM Expr :=
  ConLeche.majorToCtor mode (ConLeche.pureFns mode eager env) env d cn isK rules x

/-- the constructor's family name, its stored `induct` -/
def mtcFam (env : Env) (rl : RecRule) : ConLeche.Name :=
  cCtorInduct (env.find? rl.ctor)

/-- the η rescue's table: the family's projection table, if the rule's
constructor is its η constructor (`etaRescueTable?`) -/
def mtcTbl (env : Env) (rl : RecRule) : Option ProjTable :=
  ConLeche.etaRescueTable? (env.findTable? (mtcFam env rl)) rl.ctor (cCtorVal (env.find? rl.ctor))
    (cIndVal (env.find? (mtcFam env rl))) (cIndCaps (env.find? (mtcFam env rl)))

/-- the prefix every rescue shares: a stored constructor whose family is a
stored inductive -/
def mtcPrefixOk (env : Env) (rl : RecRule) : Bool :=
  cCtor? (env.find? rl.ctor) && cInd? (env.find? (mtcFam env rl))

/-- con-leche: ConLeche/Kernel/Core.lean:513-662 majorToCtor — at a single rule that is
not a constructor application, the prefix and the three branches as one equation over
the lookups' projections. -/
theorem majorToCtorP_one {d : Nat} {cn : ConLeche.Name} {isK : Bool} {rl : RecRule} {x : Expr}
    (hnc : ConLeche.isCtorApp env x = false) :
    ConLeche.majorToCtor mode (ConLeche.pureFns mode eager env) env d cn isK [rl] x =
      if mtcPrefixOk env rl then
        if isK = true then
          mtcK mode eager env d rl (cCtorVal (env.find? rl.ctor)) (cCtorNP (env.find? rl.ctor))
            (mtcFam env rl) x
        else match mtcTbl env rl with
        | some tbl =>
          mtcEta mode eager env d (cIndVal (env.find? (mtcFam env rl)))
            (cIndCaps (env.find? (mtcFam env rl))) tbl (mtcFam env rl) x
        | none =>
          if mtcFam env rl = ConLeche.andName then
            mtcAnd mode eager env d rl (cCtorVal (env.find? rl.ctor)) (cCtorNP (env.find? rl.ctor))
              (mtcFam env rl) x
          else .ok x
      else .ok x := by
  unfold mtcPrefixOk mtcTbl mtcFam
  cases hf : env.find? rl.ctor with
  | none =>
    simp only [ConLeche.majorToCtor, hnc, hf, cCtor?,
      Bool.false_eq_true, ite_false, Bool.false_and]; rfl
  | some ci =>
    cases ci with
    | ctorInfo cvj cnP cnF T =>
      simp only [cCtor?, cCtorVal, cCtorNP, cCtorInduct, Bool.true_and]
      cases hT : env.find? T with
      | none =>
        simp only [ConLeche.majorToCtor, hnc, hf, hT, cInd?,
          Bool.false_eq_true, ite_false]; rfl
      | some ti =>
        cases ti with
        | indInfo cvT caps =>
          have := majorToCtorP_pre (d := d) (cn := cn) (isK := isK) (mode := mode)
            (eager := eager) hnc hf hT
          simp only [cInd?, cIndVal, cIndCaps, ite_true]
          rw [this]; rfl
        | _ =>
          simp only [ConLeche.majorToCtor, hnc, hf, hT, cInd?,
            Bool.false_eq_true, ite_false]; rfl
    | _ =>
      simp only [ConLeche.majorToCtor, hnc, hf, cCtor?,
        Bool.false_eq_true, ite_false, Bool.false_and]; rfl

/-- con-leche: ConLeche/Kernel/Core.lean:513-662 majorToCtor — a constructor application stays. -/
theorem mtc_isCtor {d : Nat} {cn : ConLeche.Name} {isK : Bool} {rules : List RecRule} {x : Expr}
    (h : ConLeche.isCtorApp env x = true) : Runs (majorToCtorOp mode eager env d cn isK rules x) x :=
  (majorToCtorP_ctor (mode := mode) (eager := eager) (cn := cn) (rules := rules) (d := d) h)
grind_pattern [bridge_grind] mtc_isCtor => majorToCtorOp mode eager env d cn isK rules x

/-- con-leche: ConLeche/Kernel/Core.lean:513-662 majorToCtor — no rule: the major stays. -/
theorem mtc_nil {d : Nat} {cn : ConLeche.Name} {isK : Bool} {x : Expr}
    (h : ConLeche.isCtorApp env x = false) : Runs (majorToCtorOp mode eager env d cn isK [] x) x :=
  (by
    show ConLeche.majorToCtor mode (ConLeche.pureFns mode eager env) env d cn isK [] x = .ok x
    simp only [ConLeche.majorToCtor, h, Bool.false_eq_true,
      ite_false]; rfl)
grind_pattern [bridge_grind] mtc_nil => majorToCtorOp mode eager env d cn isK [] x

/-- con-leche: ConLeche/Kernel/Core.lean:513-662 majorToCtor — several rules: the major stays. -/
theorem mtc_many {d : Nat} {cn : ConLeche.Name} {isK : Bool} {a b : RecRule} {cs : List RecRule} {x : Expr}
    (h : ConLeche.isCtorApp env x = false) :
    Runs (majorToCtorOp mode eager env d cn isK (a :: b :: cs) x) x :=
  (by
    show ConLeche.majorToCtor mode (ConLeche.pureFns mode eager env) env d cn isK (a :: b :: cs) x = .ok x
    simp only [ConLeche.majorToCtor, h, Bool.false_eq_true,
      ite_false]; rfl)
grind_pattern [bridge_grind] mtc_many => majorToCtorOp mode eager env d cn isK (a :: b :: cs) x

/-- con-leche: ConLeche/Kernel/Core.lean:513-662 majorToCtor — the prefix fails: the major stays. -/
theorem mtc_skip {d : Nat} {cn : ConLeche.Name} {isK : Bool} {rl : RecRule} {x : Expr}
    (h : ConLeche.isCtorApp env x = false) (hp : mtcPrefixOk env rl = false) :
    Runs (majorToCtorOp mode eager env d cn isK [rl] x) x :=
  (by simp only [Runs, majorToCtorOp, majorToCtorP_one h, hp, Bool.false_eq_true, ite_false])
grind_pattern [bridge_grind] mtc_skip => majorToCtorOp mode eager env d cn isK [rl] x

/-- con-leche: ConLeche/Kernel/Core.lean:513-662 majorToCtor — the K rescue's answer. -/
theorem mtc_K {d : Nat} {cn : ConLeche.Name} {isK : Bool} {rl : RecRule} {x v : Expr}
    (h : ConLeche.isCtorApp env x = false) (hp : mtcPrefixOk env rl = true) (hk : isK = true)
    (H : Runs (mtcKOp mode eager env d rl (cCtorVal (env.find? rl.ctor)) (cCtorNP (env.find? rl.ctor))
      (mtcFam env rl) x) v) :
    Runs (majorToCtorOp mode eager env d cn isK [rl] x) v :=
  let hF := H
  (by simp only [Runs, majorToCtorOp, majorToCtorP_one h, hp, hk, ite_true]; exact hF)
grind_pattern [bridge_grind] mtc_K => majorToCtorOp mode eager env d cn isK [rl] x,
  Runs (mtcKOp mode eager env d rl (cCtorVal (env.find? rl.ctor)) (cCtorNP (env.find? rl.ctor))
      (mtcFam env rl) x) v

/-- con-leche: ConLeche/Kernel/Core.lean:612-700 majorToCtor — the η rescue's answer. -/
theorem mtc_Eta {d : Nat} {cn : ConLeche.Name} {isK : Bool} {rl : RecRule} {x v : Expr}
    {tbl : ProjTable}
    (h : ConLeche.isCtorApp env x = false) (hp : mtcPrefixOk env rl = true) (hk : isK = false)
    (he : mtcTbl env rl = some tbl)
    (H : Runs (mtcEtaOp mode eager env d (cIndVal (env.find? (mtcFam env rl)))
      (cIndCaps (env.find? (mtcFam env rl))) tbl (mtcFam env rl) x) v) :
    Runs (majorToCtorOp mode eager env d cn isK [rl] x) v :=
  let hF := H
  (by simp only [Runs, majorToCtorOp, majorToCtorP_one h, hp, hk, he, ite_true,
    Bool.false_eq_true, ite_false]; exact hF)
grind_pattern [bridge_grind] mtc_Eta => majorToCtorOp mode eager env d cn isK [rl] x,
  Runs (mtcEtaOp mode eager env d (cIndVal (env.find? (mtcFam env rl)))
      (cIndCaps (env.find? (mtcFam env rl))) tbl (mtcFam env rl) x) v

/-- con-leche: ConLeche/Kernel/Core.lean:612-700 majorToCtor — the `And` rescue's answer. -/
theorem mtc_And {d : Nat} {cn : ConLeche.Name} {isK : Bool} {rl : RecRule} {x v : Expr}
    (h : ConLeche.isCtorApp env x = false) (hp : mtcPrefixOk env rl = true) (hk : isK = false)
    (he : mtcTbl env rl = none) (hT : mtcFam env rl = ConLeche.andName)
    (H : Runs (mtcAndOp mode eager env d rl (cCtorVal (env.find? rl.ctor)) (cCtorNP (env.find? rl.ctor))
      (mtcFam env rl) x) v) :
    Runs (majorToCtorOp mode eager env d cn isK [rl] x) v :=
  let hF := H
  (by simp only [Runs, majorToCtorOp, majorToCtorP_one h, hp, hk, he, ite_true,
    Bool.false_eq_true, ite_false]; rw [ite_eq_left hT]; exact hF)
grind_pattern [bridge_grind] mtc_And => majorToCtorOp mode eager env d cn isK [rl] x,
  Runs (mtcAndOp mode eager env d rl (cCtorVal (env.find? rl.ctor)) (cCtorNP (env.find? rl.ctor))
      (mtcFam env rl) x) v

/-- con-leche: ConLeche/Kernel/Core.lean:612-700 majorToCtor — no rescue applies: the
major stays. -/
theorem mtc_none {d : Nat} {cn : ConLeche.Name} {isK : Bool} {rl : RecRule} {x : Expr}
    (h : ConLeche.isCtorApp env x = false) (hp : mtcPrefixOk env rl = true) (hk : isK = false)
    (he : mtcTbl env rl = none) (hT : ¬ mtcFam env rl = ConLeche.andName) :
    Runs (majorToCtorOp mode eager env d cn isK [rl] x) x :=
  (by simp only [Runs, majorToCtorOp, majorToCtorP_one h, hp, hk, he, ite_true,
    Bool.false_eq_true, ite_false]; rw [ite_eq_right hT])
grind_pattern [bridge_grind] mtc_none => majorToCtorOp mode eager env d cn isK [rl] x

/-- con-leche: ConLeche/Kernel/FEnv.lean:248-254 findTable? — the table lookups,
side by side, as `TblAns` (`findTable?_at`). -/
theorem findTable?_tblAns {s : AState} {T : NIdx} {Tn : ConLeche.Name}
    (hck : CheckOK eager env fe s) (hT : denoteN s.store.ns T = some Tn) :
    TblAns s.store (fe.findTable? T) (env.findTable? Tn) := by
  obtain ⟨hhit, hmiss⟩ := findTable?_at hck hT
  cases h : fe.findTable? T with
  | none => rw [hmiss h]; trivial
  | some t =>
    obtain ⟨pt, hpt, he, -⟩ := hhit t h
    rw [he]; exact hpt
grind_pattern [bridge_grind] findTable?_tblAns =>
  CheckOK eager env fe s, TblAns s.store (fe.findTable? T) (env.findTable? Tn) where
  guard denoteN s.store.ns T = some Tn

/-- con-leche: ConLeche/Kernel/Core.lean:544-726 majorToCtor — **THEOREM 1 for
`majorToCtorRescue`**, at a major that is no constructor application: K, η and the
pinned `And`.  The rule list is split structurally; at a
single rule the twin's three blocks are the named `majorKA`/`majorEtaA`/`majorAndA`
(`majorToCtor_one`), the global projection equations with a wildcard arm are erased
(each one a case split) for the per-constructor ones, and the rescues' answers arrive
through ten states, hence `gen := 10`. -/
theorem majorToCtorRescue_spec {fuel : Nat}
    (hsim : KnotSpec eager env fe fuel) (henv : EnvWF env)
    (s₀ : AState) (d : Nat) (c : NIdx) (isK : Bool) (rules : List IRecRule) (major : EIdx)
    (cn : ConLeche.Name) (rules' : List RecRule) (x : Expr)
    (hok : CheckOK eager env fe s₀)
    (hr : Frontend.denoteRules s₀.store rules = some rules')
    (hden : denoteE s₀.store major = some x) (hw : Expr.WScoped d x)
    (hnc : ConLeche.isCtorApp env x = false) :
    ⦃fun s => s = s₀⦄
      ConRon.Arena.majorToCtorRescue .verified (coreKnot .verified eager fe id fuel) fe d c isK rules major
    ⦃fun r s' => CheckOK eager env fe s' ∧ Ext s₀.store s'.store ∧
        s'.pins = s₀.pins ∧ SimEOp (majorToCtorOp .verified eager env d cn isK rules' x) d s'.store r; ⊤⦄ := by
  match rules, rules', hr with
  | [], rules', hr =>
    obtain rfl : rules' = [] := by simpa [Frontend.denoteRules] using hr.symm
    sym only [bridge_grind] =>
      vcgen [ConRon.Arena.majorToCtorRescue] <;> finish
  | [rl], rules', hr =>
    obtain ⟨rl', hrl', rfl⟩ : ∃ rl', Frontend.denoteRule s₀.store rl = some rl' ∧
        rules' = [rl'] := by
      simp only [Frontend.denoteRules] at hr
      split at hr
      · rename_i y ys hy hys
        simp only [Option.some.injEq] at hys
        subst hys
        cases hr
        exact ⟨y, hy, rfl⟩
      · simp at hr
    obtain ⟨_, hrlc, _, _⟩ := rule_denote hrl'
    have hcl := indVal_closed henv (mtcFam env rl')
    sym (gen := 10) only [bridge_grind, mtcPrefixOk, mtcFam, mtcTbl] =>
      vcgen [majorToCtorRescue_one,
        ConRon.Arena.pinAnd, pinAt_specE,
        etaRescueTable?_spec (eager := eager) (env := env) (fe := fe) (cn := rl'.ctor)
          (tblP? := env.findTable? (mtcFam env rl'))
          (cvjP := cCtorVal (env.find? rl'.ctor)) (cvTP := cIndVal (env.find? (mtcFam env rl')))
          (capsP := cIndCaps (env.find? (mtcFam env rl'))),
        majorK_spec hsim (rl' := rl') (x := x) (dcvj := cCtorVal (env.find? rl'.ctor))
          (Tn := mtcFam env rl'),
        majorEta_specA hsim (x := x) (dcvT := cIndVal (env.find? (mtcFam env rl')))
          (dcaps := cIndCaps (env.find? (mtcFam env rl'))) (Tn := mtcFam env rl'),
        majorAnd_spec hsim (rl' := rl') (x := x) (dcvj := cCtorVal (env.find? rl'.ctor))
          (Tn := mtcFam env rl')] <;> finish
  | r1 :: r2 :: rs, rules', hr =>
    obtain ⟨a, b, cs, rfl⟩ : ∃ a b cs, rules' = a :: b :: cs := by
      have hl := denoteRules_len hr
      match rules', hl with
      | a :: b :: cs, _ => exact ⟨a, b, cs, rfl⟩
    sym only [bridge_grind] =>
      vcgen [ConRon.Arena.majorToCtorRescue] <;> finish

/-- the major classified (`MajorView`), at the pure run's answer -/
@[expose] def SimVOp (P : CheckM Expr) (d : Nat) (env : Env) (fe : IFEnv) (st : EStore)
    (v : MajorView) : Prop :=
  ∃ y, MajorViewRel env fe st v y ∧ Expr.WScoped d y ∧ Runs P y

/-- con-leche: ConLeche/Kernel/Core.lean:544-726 majorToCtor
con-leche: ConLeche/Cached/CoreC.lean:850-953 majorToCtorI — **THEOREM 1 for
`majorToCtor`**: the major classified once (`ctorView_spec`); a constructor
application stays (`mtc_isCtor`); otherwise the rescue
(`majorToCtorRescue_spec`), whose answer is the stuck major itself, classified
`.stuck` with no lookup, or the fabricated spine, classified by `ctorView`. -/
theorem majorToCtor_spec {fuel : Nat}
    (hsim : KnotSpec eager env fe fuel) (henv : EnvWF env)
    (s₀ : AState) (d : Nat) (c : NIdx) (isK : Bool) (rules : List IRecRule) (major : EIdx)
    (cn : ConLeche.Name) (rules' : List RecRule) (x : Expr)
    (hok : CheckOK eager env fe s₀)
    (hr : Frontend.denoteRules s₀.store rules = some rules')
    (hden : denoteE s₀.store major = some x) (hw : Expr.WScoped d x) :
    ⦃fun s => s = s₀⦄
      ConRon.Arena.majorToCtor .verified (coreKnot .verified eager fe id fuel) fe d c isK rules major
    ⦃fun v s' => CheckOK eager env fe s' ∧ Ext s₀.store s'.store ∧
        s'.pins = s₀.pins ∧ SimVOp (majorToCtorOp .verified eager env d cn isK rules' x) d env fe
          s'.store v; ⊤⦄ := by
  unfold ConRon.Arena.majorToCtor
  refine triple_seq (ctorView_spec s₀ major x hok hden) ?_
  rintro v s1 ⟨rfl, -, hrel⟩
  cases hc : v.isCtor
  · simp only [Bool.false_eq_true, ite_false]
    have hnc : ConLeche.isCtorApp env x = false := by rw [hrel.isCtor, hc]
    refine triple_seq (majorToCtorRescue_spec hsim henv s1 d c isK rules major cn rules' x hok hr
      hden hw hnc) ?_
    rintro r s2 ⟨hok2, hx2, hp2, y, hy, hwy, hR⟩
    by_cases hrm : (r == major) = true
    · rw [ite_eq_left hrm]
      have hrm' : r = major := by simpa using hrm
      subst hrm'
      have hyx : y = x := by
        rw [denote_ext hden hx2] at hy; exact (Option.some.inj hy).symm
      subst hyx
      exact triple_pureS ⟨hok2, hx2, hp2, y, ⟨hy, hnc⟩, hwy, hR⟩
    · rw [ite_eq_right hrm]
      refine triple_mono (ctorView_spec s2 r y hok2 hy) ?_
      rintro v' s3 ⟨rfl, -, hrel'⟩
      exact ⟨hok2, hx2, hp2, y, hrel', hwy, hR⟩
  · simp only [ite_true]
    exact triple_pureS ⟨hok, Ext.refl _, rfl, x, hrel, hw, mtc_isCtor (by rw [hrel.isCtor, hc])⟩

/-! ## `isStrLit` -/

/-- the twin's `isStrLit` with its literal match one constructor deep -/
theorem isStrLit_split (h : EIdx) :
    ConRon.Arena.isStrLit h =
      (if h.tag == ETag.lit then do
        match ← viewLit h with
        | none => failDanglingE
        | some l => pure (litStr? l).isSome
      else pure false) := by
  unfold ConRon.Arena.isStrLit
  split
  · congr 1; funext o
    cases o with
    | none => rfl
    | some l => cases l <;> rfl
  · rfl

/-- con-leche: ConLeche/Kernel/Core.lean:687-691 Expr.isStrLit — **THEOREM 1 for the
twin's `isStrLit`**: a read-only test that agrees with the denotation's. -/
theorem isStrLit_spec (s₀ : AState) (h : EIdx) (x : Expr)
    (hok : CheckOK eager env fe s₀) (hden : denoteE s₀.store h = some x) :
    ⦃fun s => s = s₀⦄ ConRon.Arena.isStrLit h
    ⦃fun b s' => s' = s₀ ∧ b = x.isStrLit; ⊤⦄ := by
  sym only [bridge_grind, isStrLit_eq] =>
    vcgen [isStrLit_split, ConRon.Arena.viewLit] <;> finish

/-! ## `majorIsProof` -/

/-- con-leche: ConLeche/Kernel/CoreDefs.lean:106-118 rulesNeverZero — **THEOREM 1
for `rulesNeverZero`**: the first rule's constructor, its family and the family's
record are read at the same names on both sides, so the two answers are equal. -/
theorem rulesNeverZero_rel {s : AState} (hok : CheckOK eager env fe s) :
    ∀ {rules : List IRecRule} {rules' : List RecRule},
      Frontend.denoteRules s.store rules = some rules' →
      ConRon.Arena.rulesNeverZero fe rules = ConLeche.rulesNeverZero env.find? rules'
  | [], rules', hr => by
    obtain rfl : rules' = [] := by simpa [Frontend.denoteRules] using hr.symm
    rfl
  | rl :: rs, rules', hr => by
    obtain ⟨rl', rs', hrl, rfl⟩ : ∃ rl' rs', Frontend.denoteRule s.store rl = some rl' ∧
        rules' = rl' :: rs' := by
      simp only [Frontend.denoteRules] at hr
      split at hr
      · rename_i y ys hy hys
        simp only [Option.some.injEq] at hr
        exact ⟨y, ys, hy, hr.symm⟩
      · simp at hr
    obtain ⟨_, hct, _, _⟩ := rule_denote hrl
    have hfind := optCI_find hok hct
    simp only [ConRon.Arena.rulesNeverZero, ConLeche.rulesNeverZero]
    generalize fe.find? rl.ctor = oi at hfind
    generalize env.find? rl'.ctor = oc at hfind
    cases oi with
    | none => subst hfind; rfl
    | some ci =>
      obtain ⟨c, hci, rfl⟩ := hfind
      cases ci with
      | ctorInfo v nP nF T =>
        obtain ⟨cv, t, _, hT, rfl⟩ := denoteCI_ctorInfo_some hci
        have hfam := ctorFamily_rel hok hT
        simp only
        generalize ConRon.Arena.ctorFamily fe T = a at hfam
        generalize ConLeche.ctorFamily env.find? t = b at hfam
        cases a with
        | none => subst hfam; rfl
        | some p =>
          obtain ⟨cvT, caps⟩ := p
          cases b with
          | none => exact hfam.elim
          | some q =>
            obtain ⟨cvP, capsP⟩ := q
            obtain ⟨_, hcaps⟩ := hfam
            simp only
            exact (denoteCaps_neverZero hcaps).symm
      | axiomInfo v =>
        simp only [Frontend.denoteCI, Option.map_eq_some_iff] at hci
        obtain ⟨_, _, rfl⟩ := hci; rfl
      | thmInfo v =>
        simp only [Frontend.denoteCI, Option.map_eq_some_iff] at hci
        obtain ⟨_, _, rfl⟩ := hci; rfl
      | defnInfo v e h =>
        simp only [Frontend.denoteCI] at hci
        split at hci
        · cases hci; rfl
        · cases hci
      | indInfo v caps =>
        simp only [Frontend.denoteCI] at hci
        split at hci
        · cases hci; rfl
        · cases hci
      | recInfo v mI rP k rs =>
        simp only [Frontend.denoteCI] at hci
        split at hci
        · cases hci; rfl
        · cases hci

/-- con-leche: ConLeche/Kernel/Core.lean:430-443 majorIsProof — as a pure run. -/
@[expose] def mipOp (mode : CheckMode) (eager : Bool) (env : Env) (d : Nat) (rules : List RecRule)
    (x : Expr) : CheckM Bool :=
  ConLeche.majorIsProof (ConLeche.pureFns mode eager env) env d rules x

/-- con-leche: ConLeche/Kernel/Core.lean:430-443 majorIsProof — the family's sort
is never zero: not a proof. -/
theorem mip_never {d : Nat} {rules : List RecRule} {x : Expr}
    (h : ConLeche.rulesNeverZero env.find? rules = true) :
    SimBOp (mipOp mode eager env d rules x) false := by
  simp only [SimBOp, mipOp, ConLeche.majorIsProof, h, ite_true]; rfl

/-- con-leche: ConLeche/Kernel/Core.lean:430-443 majorIsProof — `notProofFast`. -/
theorem mip_notFast {d : Nat} {rules : List RecRule} {x : Expr}
    (h0 : ConLeche.rulesNeverZero env.find? rules = false)
    (h1 : ConLeche.notProofFast env.find? env.findTable? x = true) :
    SimBOp (mipOp mode eager env d rules x) false := by
  simp only [SimBOp, mipOp, ConLeche.majorIsProof, h0, h1, Bool.false_eq_true, ite_false, ite_true]
  rfl

/-- con-leche: ConLeche/Kernel/Core.lean:430-443 majorIsProof — `isProofFast`. -/
theorem mip_isFast {d : Nat} {rules : List RecRule} {x : Expr}
    (h0 : ConLeche.rulesNeverZero env.find? rules = false)
    (h1 : ConLeche.notProofFast env.find? env.findTable? x = false)
    (h2 : ConLeche.isProofFast env.find? env.findTable? x = true) :
    SimBOp (mipOp mode eager env d rules x) true := by
  simp only [SimBOp, mipOp, ConLeche.majorIsProof, h0, h1, h2, Bool.false_eq_true, ite_false,
    ite_true]
  rfl

/-- con-leche: ConLeche/Kernel/Core.lean:430-443 majorIsProof — the major's
io-inferred type is tested by `isPropType`. -/
theorem mip_prop {d : Nat} {rules : List RecRule} {x t : Expr} {r : Bool}
    (h0 : ConLeche.rulesNeverZero env.find? rules = false)
    (h1 : ConLeche.notProofFast env.find? env.findTable? x = false)
    (h2 : ConLeche.isProofFast env.find? env.findTable? x = false)
    (ht : ConLeche.inferTypeIO mode eager env d x = .ok t)
    (hp : PropE mode eager env d t r) :
    SimBOp (mipOp mode eager env d rules x) r := by
  have e1 : (ConLeche.pureFns mode eager env).inferIO d x = .ok t := ht
  have hp' : ConLeche.isPropType (ConLeche.pureFns mode eager env) d t = .ok r := hp
  simp only [SimBOp, mipOp, ConLeche.majorIsProof, h0, h1, h2, Bool.false_eq_true, ite_false,
    e1, hp', bind, Except.bind]

/-- con-leche: ConLeche/Kernel/Core.lean:430-443 majorIsProof
con-leche: ConLeche/Cached/CoreC.lean:717-726 majorIsProofI — **THEOREM 1 for
`majorIsProof`**: the rules' family, the two head-symbol readers, then the
major's io-inferred type through `isPropType`. -/
theorem majorIsProof_spec {fuel : Nat}
    (hsim : KnotSpec eager env fe fuel)
    (s₀ : AState) (d : Nat) (rules : List IRecRule) (major : EIdx)
    (rules' : List RecRule) (x : Expr)
    (hok : CheckOK eager env fe s₀)
    (hr : Frontend.denoteRules s₀.store rules = some rules')
    (hden : denoteE s₀.store major = some x) (hw : Expr.WScoped d x) :
    ⦃fun s => s = s₀⦄
      ConRon.Arena.majorIsProof (coreKnot .verified eager fe id fuel) fe d rules major
    ⦃fun r s' => CheckOK eager env fe s' ∧ Ext s₀.store s'.store ∧ s'.pins = s₀.pins ∧
        SimBOp (mipOp .verified eager env d rules' x) r; ⊤⦄ := by
  unfold ConRon.Arena.majorIsProof
  rw [rulesNeverZero_rel hok hr]
  by_cases h0 : ConLeche.rulesNeverZero env.find? rules' = true
  · rw [ite_eq_left h0]
    exact triple_pureR ⟨hok, Ext.refl _, rfl, mip_never h0⟩
  have h0' : ConLeche.rulesNeverZero env.find? rules' = false := by simpa using h0
  rw [ite_eq_right h0]
  refine triple_seq (notProofFast_specA coreWalkFuel s₀ major hok (by rw [hden]; rfl)) ?_
  rintro nf s1 ⟨hok1, hx1, hp1, hnf⟩
  have hN : nf = ConLeche.notProofFast env.find? env.findTable? x := map_eq_some_at hnf hden
  by_cases hNT : nf = true
  · rw [ite_eq_left hNT]
    exact triple_pureR ⟨hok1, hx1, hp1, mip_notFast h0' (hN ▸ hNT)⟩
  have hNF : ConLeche.notProofFast env.find? env.findTable? x = false := by
    rw [← hN]; simpa using hNT
  rw [ite_eq_right hNT]
  refine triple_seq (isProofFast_specA coreWalkFuel s1 major hok1
    (by rw [denote_ext hden hx1]; rfl)) ?_
  rintro isf s2 ⟨hok2, hx2, hp2, hisf⟩
  have hI : isf = ConLeche.isProofFast env.find? env.findTable? x :=
    map_eq_some_at hisf (denote_ext hden hx1)
  have hx12 := hx1.trans hx2
  have hp12 : s2.pins = s₀.pins := hp2.trans hp1
  by_cases hIT : isf = true
  · rw [ite_eq_left hIT]
    exact triple_pureR ⟨hok2, hx12, hp12, mip_isFast h0' hNF (hI ▸ hIT)⟩
  have hIF : ConLeche.isProofFast env.find? env.findTable? x = false := by
    rw [← hI]; simpa using hIT
  rw [ite_eq_right hIT]
  refine triple_seq (hsim.inferIO s2 d major x hok2 (denote_ext hden hx12) hw) ?_
  rintro th s3 ⟨hok3, hx3, hp3, vt, hvt, hwvt, hF⟩
  refine triple_mono (isPropType_specA hsim s3 d th hok3 (by rw [hvt]; exact hwvt)) ?_
  rintro r s4 ⟨hok4, hx4, hp4, hq⟩
  rw [hvt, OneAns.some_eq] at hq
  exact ⟨hok4, hx12.trans (hx3.trans hx4), hp4.trans (hp3.trans hp12),
    mip_prop h0' hNF hIF hF hq⟩

/-! ## `prepareMajor` -/

/-- con-leche: ConLeche/Kernel/Core.lean:751-834 prepareMajor — as a pure run. -/
@[expose] def prepOp (mode : CheckMode) (eager : Bool) (env : Env) (d : Nat) (cn : ConLeche.Name)
    (isK : Bool) (rules : List RecRule)
    (x : Expr) : CheckM Expr :=
  ConLeche.prepareMajor mode (ConLeche.pureFns mode eager env) env d cn isK rules x

/-- con-leche: ConLeche/Kernel/Core.lean:751-834 prepareMajor — K: the rescue produced a
constructor application, its literal converted. -/
theorem prep_k {d : Nat} {cn : ConLeche.Name} {isK : Bool} {rules : List RecRule} {x m1 m3 : Expr}
    (hk : isK = true)
    (h1 : Runs (majorToCtorOp mode eager env d cn isK rules x) m1)
    (hc : ConLeche.isCtorApp env m1 = true) (h3 : Runs (litMajorOp mode eager env d m1) m3) :
    Runs (prepOp mode eager env d cn isK rules x) m3 :=
  let hF1 := h1
  let hF3 := h3
  (prepareMajorP_k hk (hF1) hc
    (hF3))
grind_pattern [bridge_grind] prep_k => prepOp mode eager env d cn isK rules x,
  Runs (majorToCtorOp mode eager env d cn isK rules x) m1, Runs (litMajorOp mode eager env d m1) m3

/-- con-leche: ConLeche/Kernel/Core.lean:751-834 prepareMajor — K: the rescue produced
no constructor application. -/
theorem prep_kStuck {d : Nat} {cn : ConLeche.Name} {isK : Bool} {rules : List RecRule} {x m1 : Expr}
    (hk : isK = true)
    (h1 : Runs (majorToCtorOp mode eager env d cn isK rules x) m1)
    (hc : ConLeche.isCtorApp env m1 = false) :
    Runs (prepOp mode eager env d cn isK rules x) m1 :=
  let hF1 := h1
  (prepareMajorP_kStuck hk hF1 hc)
grind_pattern [bridge_grind] prep_kStuck => prepOp mode eager env d cn isK rules x,
  Runs (majorToCtorOp mode eager env d cn isK rules x) m1

/-- the major as the structure rescues on it as found leave it (a `String`
literal skips them) -/
def PrepE (mode : CheckMode) (eager : Bool) (env : Env) (d : Nat) (cn : ConLeche.Name)
    (isK : Bool) (rules : List RecRule)
    (x mE : Expr) : Prop :=
  (if x.isStrLit then .ok x
    else ConLeche.majorToCtor mode (ConLeche.pureFns mode eager env) env d cn isK rules x : CheckM Expr) = .ok mE

/-- con-leche: ConLeche/Kernel/Core.lean:751-834 prepareMajor — a `String` literal skips
the first rescue attempt. -/
theorem prepE_str {d : Nat} {cn : ConLeche.Name} {isK : Bool} {rules : List RecRule} {x : Expr}
    (h : x.isStrLit = true) : PrepE mode eager env d cn isK rules x x := (by simp [PrepE, h])
grind_pattern [bridge_grind] prepE_str => prepOp mode eager env d cn isK rules x

/-- con-leche: ConLeche/Kernel/Core.lean:751-834 prepareMajor — elsewhere the first
rescue attempt runs on the major as found. -/
theorem prepE_mtc {d : Nat} {cn : ConLeche.Name} {isK : Bool} {rules : List RecRule} {x mE : Expr}
    (h : x.isStrLit = false) (h1 : Runs (majorToCtorOp mode eager env d cn isK rules x) mE) :
    PrepE mode eager env d cn isK rules x mE :=
  let hF := h1
  (by simp only [PrepE, h, Bool.false_eq_true, ite_false]; exact hF)
grind_pattern [bridge_grind] prepE_mtc => prepOp mode eager env d cn isK rules x,
  Runs (majorToCtorOp mode eager env d cn isK rules x) mE

/-- con-leche: ConLeche/Kernel/Core.lean:751-834 prepareMajor — elsewhere: the first
attempt produced a constructor application. -/
theorem prep_nkCtor {d : Nat} {cn : ConLeche.Name} {isK : Bool} {rules : List RecRule} {x mE : Expr}
    (hk : isK = false) (hE : PrepE mode eager env d cn isK rules x mE)
    (hc : ConLeche.isCtorApp env mE = true) (hn : mE.isNatSuccApp = false) :
    Runs (prepOp mode eager env d cn isK rules x) mE :=
  let hF := hE
  (prepareMajorP_nkCtor hk hF hc hn)
grind_pattern [bridge_grind] prep_nkCtor => prepOp mode eager env d cn isK rules x, PrepE mode eager env d cn isK rules x mE

/-- con-leche: ConLeche/Kernel/Core.lean:751-834 prepareMajor — elsewhere: `whnf`, the
literal conversion and the rescues once more. -/
theorem prep_nk {d : Nat} {cn : ConLeche.Name} {isK : Bool} {rules : List RecRule} {x mE m1 m2 m3 : Expr}
    (hk : isK = false) (hE : PrepE mode eager env d cn isK rules x mE)
    (hc : (ConLeche.isCtorApp env mE && !mE.isNatSuccApp) = false)
    (hp : SimBOp (mipOp mode eager env d rules mE) false)
    (h1 : RunE (ConLeche.whnf mode eager env) d mE m1)
    (h2 : Runs (litMajorOp mode eager env d m1) m2)
    (h3 : Runs (majorToCtorOp mode eager env d cn isK rules m2) m3) :
    Runs (prepOp mode eager env d cn isK rules x) m3 := by
  have hF0 := hE
  unfold PrepE at hF0
  have hF1 := h1
  have hF2 := h2
  have hF3 := h3
  refine prepareMajorP_nk hk ?_ hc hp hF1 hF2 hF3
  cases hs : x.isStrLit
  · simp only [hs, Bool.false_eq_true, ite_false] at hF0 ⊢
    exact hF0
  · simp only [hs, ite_true] at hF0 ⊢
    exact hF0
grind_pattern [bridge_grind] prep_nk => prepOp mode eager env d cn isK rules x, PrepE mode eager env d cn isK rules x mE,
  SimBOp (mipOp mode eager env d rules mE) false,
  RunE (ConLeche.whnf mode eager env) d mE m1, Runs (litMajorOp mode eager env d m1) m2,
  Runs (majorToCtorOp mode eager env d cn isK rules m2) m3

/-- con-leche: ConLeche/Kernel/Core.lean:880-890 prepareMajor — elsewhere: the
major is a proof (con-leche task #658), left as the first attempt found it. -/
theorem prep_nkProof {d : Nat} {cn : ConLeche.Name} {isK : Bool} {rules : List RecRule}
    {x mE : Expr}
    (hk : isK = false) (hE : PrepE mode eager env d cn isK rules x mE)
    (hc : (ConLeche.isCtorApp env mE && !mE.isNatSuccApp) = false)
    (hp : SimBOp (mipOp mode eager env d rules mE) true) :
    Runs (prepOp mode eager env d cn isK rules x) mE :=
  prepareMajorP_nkProof hk hE hc hp
grind_pattern [bridge_grind] prep_nkProof => prepOp mode eager env d cn isK rules x,
  PrepE mode eager env d cn isK rules x mE, SimBOp (mipOp mode eager env d rules mE) true

/-- con-leche: ConLeche/Kernel/Core.lean:759-771 litMajorToCtor — the literal
conversion of a constructor application is the identity. -/
theorem litMajor_ctor {d : Nat} {m : Expr} (h : ConLeche.isCtorApp env m = true) :
    Runs (litMajorOp mode eager env d m) m := by
  cases m with
  | lit l => exact absurd h (by simp [ConLeche.isCtorApp, Expr.getAppFn])
  | _ => rfl

/-- con-leche: ConLeche/Kernel/CoreDefs.lean:58-65 isCtorApp — a `String`
literal is no constructor application. -/
theorem isCtorApp_of_isStrLit {e : Expr} (h : e.isStrLit = true) :
    ConLeche.isCtorApp env e = false := by
  cases e with
  | lit _ => rfl
  | _ => simp [Expr.isStrLit] at h

/-- con-leche: ConLeche/Kernel/Core.lean:795-874 prepareMajor
con-leche: ConLeche/Cached/CoreC.lean:979-1000 prepareMajorI — **THEOREM 1 for
`prepareMajorWhnf`**: `whnf`, the literal conversion, the rescues once more on
the reduct, the answer classified. -/
theorem prepareMajorWhnf_spec {fuel : Nat}
    (hsim : KnotSpec eager env fe fuel) (henv : EnvWF env)
    (s₀ : AState) (d : Nat) (c : NIdx) (isK : Bool) (rules : List IRecRule) (majorE : EIdx)
    (cn : ConLeche.Name) (rules' : List RecRule) (mE : Expr)
    (hok : CheckOK eager env fe s₀)
    (hr : Frontend.denoteRules s₀.store rules = some rules')
    (hden : denoteE s₀.store majorE = some mE) (hw : Expr.WScoped d mE) :
    ⦃fun s => s = s₀⦄
      ConRon.Arena.prepareMajorWhnf .verified (coreKnot .verified eager fe id fuel) fe d c isK
        rules majorE
    ⦃fun v s' => CheckOK eager env fe s' ∧ Ext s₀.store s'.store ∧ s'.pins = s₀.pins ∧
        ∃ m1 m2 m3, RunE (ConLeche.whnf .verified eager env) d mE m1 ∧
          Runs (litMajorOp .verified eager env d m1) m2 ∧
          MajorViewRel env fe s'.store v m3 ∧ Expr.WScoped d m3 ∧
          Runs (majorToCtorOp .verified eager env d cn isK rules' m2) m3; ⊤⦄ := by
  unfold ConRon.Arena.prepareMajorWhnf
  refine triple_seq (hsim.whnf s₀ d majorE mE hok hden hw) ?_
  rintro w s1 ⟨hok1, hx1, hp1, m1, hm1, hwm1, hF1⟩
  refine triple_seq (litMajorToCtor_spec hsim s1 d w m1 hok1 hm1 hwm1) ?_
  rintro l s2 ⟨hok2, hx2, hp2, m2, hm2, hwm2, hR2⟩
  have hr2 : Frontend.denoteRules s2.store rules = some rules' :=
    denoteRules_ext (hx1.trans hx2) _ _ hr
  refine triple_mono (majorToCtor_spec hsim henv s2 d c isK rules l cn rules' m2 hok2 hr2 hm2
    hwm2) ?_
  rintro v s3 ⟨hok3, hx3, hp3, m3, hrel, hwm3, hR3⟩
  exact ⟨hok3, hx1.trans (hx2.trans hx3), hp3.trans (hp2.trans hp1), m1, m2, m3, (hF1),
    hR2, hrel, hwm3, hR3⟩

/-- con-leche: ConLeche/Kernel/Core.lean:880-890 prepareMajor
con-leche: ConLeche/Cached/CoreC.lean:979-1000 prepareMajorI — **THEOREM 1 for
`prepareMajorProof`**: a major that is a proof stays as the first attempt left it
(the redex stuck); any other is head-normalized (`prepareMajorWhnf_spec`). -/
theorem prepareMajorProof_spec {fuel : Nat}
    (hsim : KnotSpec eager env fe fuel) (henv : EnvWF env)
    (s₀ : AState) (d : Nat) (c : NIdx) (rules : List IRecRule) (vE : MajorView)
    (cn : ConLeche.Name) (rules' : List RecRule) (x mE : Expr)
    (hok : CheckOK eager env fe s₀)
    (hr : Frontend.denoteRules s₀.store rules = some rules')
    (hrel : MajorViewRel env fe s₀.store vE mE) (hw : Expr.WScoped d mE)
    (hE : PrepE .verified eager env d cn false rules' x mE)
    (hc : (ConLeche.isCtorApp env mE && !mE.isNatSuccApp) = false) :
    ⦃fun s => s = s₀⦄
      ConRon.Arena.prepareMajorProof .verified (coreKnot .verified eager fe id fuel) fe d c false
        rules vE
    ⦃fun v s' => CheckOK eager env fe s' ∧ Ext s₀.store s'.store ∧
        s'.pins = s₀.pins ∧ SimVOp (prepOp .verified eager env d cn false rules' x) d env fe
          s'.store v; ⊤⦄ := by
  have hve := hrel.expr
  unfold ConRon.Arena.prepareMajorProof
  refine triple_seq (majorIsProof_spec hsim s₀ d rules vE.expr rules' mE hok hr hve hw) ?_
  rintro b s1 ⟨hok1, hx1, hp1, hb⟩
  cases b
  · simp only [Bool.false_eq_true, ite_false]
    have hr1 : Frontend.denoteRules s1.store rules = some rules' := denoteRules_ext hx1 _ _ hr
    refine triple_mono (prepareMajorWhnf_spec hsim henv s1 d c false rules vE.expr cn rules'
      mE hok1 hr1 (denote_ext hve hx1) hw) ?_
    rintro v s3 ⟨hok3, hx3, hp3, m1, m2, m3, h1, h2, hrel3, hw3, h3⟩
    exact ⟨hok3, hx1.trans hx3, hp3.trans hp1, m3, hrel3, hw3,
      prep_nk rfl hE hc hb h1 h2 h3⟩
  · simp only [ite_true]
    exact triple_pureS ⟨hok1, hx1, hp1, mE, (hrel.ext hx1), hw,
      prep_nkProof rfl hE hc hb⟩

/-- con-leche: ConLeche/Kernel/Core.lean:795-874 prepareMajor
con-leche: ConLeche/Cached/CoreC.lean:979-1000 prepareMajorI — **THEOREM 1 for
`prepareMajor`**, the answer classified (`SimVOp`).  K: the rescue's answer is
final, con-leche's literal conversion of a constructor application being the
identity (`litMajor_ctor`).  Elsewhere: the rescue on the major as found (a
`String` literal skips it, `.stuck`), then by the classification's flag either
that answer or `prepareMajorWhnf`. -/
theorem prepareMajor_spec {fuel : Nat}
    (hsim : KnotSpec eager env fe fuel) (henv : EnvWF env)
    (s₀ : AState) (d : Nat) (c : NIdx) (isK : Bool) (rules : List IRecRule) (major : EIdx)
    (cn : ConLeche.Name) (rules' : List RecRule) (x : Expr)
    (hok : CheckOK eager env fe s₀)
    (hr : Frontend.denoteRules s₀.store rules = some rules')
    (hden : denoteE s₀.store major = some x) (hw : Expr.WScoped d x) :
    ⦃fun s => s = s₀⦄
      ConRon.Arena.prepareMajor .verified (coreKnot .verified eager fe id fuel) fe d c isK rules major
    ⦃fun v s' => CheckOK eager env fe s' ∧ Ext s₀.store s'.store ∧
        s'.pins = s₀.pins ∧ SimVOp (prepOp .verified eager env d cn isK rules' x) d env fe
          s'.store v; ⊤⦄ := by
  unfold ConRon.Arena.prepareMajor
  cases isK
  · simp only [Bool.false_eq_true, ite_false]
    refine triple_seq (isStrLit_spec s₀ major x hok hden) ?_
    rintro b s1 ⟨rfl, rfl⟩
    have hcont : ∀ vE s2, (CheckOK eager env fe s2 ∧ Ext s1.store s2.store ∧
        s2.pins = s1.pins ∧ ∃ mE, MajorViewRel env fe s2.store vE mE ∧ Expr.WScoped d mE ∧
          PrepE .verified eager env d cn false rules' x mE) →
        ⦃fun s => s = s2⦄
          (if vE.isCtor = true then do
              let n ← ConRon.Arena.isNatSuccApp vE.expr
              if n = true then
                ConRon.Arena.prepareMajorProof .verified (coreKnot .verified eager fe id fuel) fe d c
                  false rules vE
              else pure vE
            else
              ConRon.Arena.prepareMajorProof .verified (coreKnot .verified eager fe id fuel) fe d c
                false rules vE)
        ⦃fun v s' => CheckOK eager env fe s' ∧ Ext s1.store s'.store ∧
            s'.pins = s1.pins ∧ SimVOp (prepOp .verified eager env d cn false rules' x) d env fe
              s'.store v; ⊤⦄ := by
      rintro vE s2 ⟨hok2, hx2, hp2, mE, hrel, hwm, hE⟩
      have hve := hrel.expr
      have hr2 : Frontend.denoteRules s2.store rules = some rules' := denoteRules_ext hx2 _ _ hr
      cases hc : vE.isCtor
      · simp only [Bool.false_eq_true, ite_false]
        exact triple_mono (prepareMajorProof_spec hsim henv s2 d c rules vE cn rules' x mE hok2
          hr2 hrel hwm hE (by rw [hrel.isCtor, hc]; rfl))
          fun _ _ ⟨h1, h2, h3, h4⟩ => ⟨h1, hx2.trans h2, h3.trans hp2, h4⟩
      · simp only [ite_true]
        refine triple_seq (isNatSuccApp_spec s2 vE.expr mE hok2 hve) ?_
        rintro n s3 ⟨hs3, rfl⟩
        rw [hs3]
        cases hn : mE.isNatSuccApp
        · simp only [Bool.false_eq_true, ite_false]
          exact triple_pureS ⟨hok2, hx2, hp2, mE, hrel, hwm,
            prep_nkCtor rfl hE (by rw [hrel.isCtor, hc]) hn⟩
        · simp only [ite_true]
          exact triple_mono (prepareMajorProof_spec hsim henv s2 d c rules vE cn rules' x mE hok2
            hr2 hrel hwm hE (by rw [hrel.isCtor, hc, hn]; rfl))
            fun _ _ ⟨h1, h2, h3, h4⟩ => ⟨h1, hx2.trans h2, h3.trans hp2, h4⟩
    cases hs : x.isStrLit
    · simp only [Bool.false_eq_true, ite_false]
      refine triple_seq (majorToCtor_spec hsim henv s1 d c false rules major cn rules' x hok
        hr hden hw) ?_
      rintro v s2 ⟨h1, h2, h3, mE, hrel, hwm, hR⟩
      exact hcont v s2 ⟨h1, h2, h3, mE, hrel, hwm, prepE_mtc hs hR⟩
    · simp only [ite_true, pure_bind]
      exact hcont _ s1 ⟨hok, Ext.refl _, rfl, x, ⟨hden, isCtorApp_of_isStrLit hs⟩, hw,
        prepE_str hs⟩
  · simp only [ite_true]
    refine triple_mono (majorToCtor_spec hsim henv s₀ d c true rules major cn rules' x hok hr
      hden hw) ?_
    rintro v s' ⟨h1, h2, h3, m1, hrel, hwm, hR⟩
    refine ⟨h1, h2, h3, m1, hrel, hwm, ?_⟩
    cases hc : ConLeche.isCtorApp env m1
    · exact prep_kStuck rfl hR hc
    · exact prep_k rfl hR hc (litMajor_ctor hc)

end ConRon.Bridge.Core
