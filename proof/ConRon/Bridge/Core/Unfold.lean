/-
# `ConRon.Bridge.Core.Unfold` — `unfoldDefinition`

Against con-leche's cached `unfoldDefinitionI`, with no hypothesis but the state
relation: the unfolding with its β steps at the value's leading λs taken at
once (con-leche task #703), its three arms and the two helpers of the first
(`headRedex`, `headBeta`).
-/
module

public import ConRon.Bridge.Core.Sim.Steps
public import ConRon.Bridge.Core.LoopBase
public import ConRon.Bridge.Core.Major
import ConRon.Bridge.Core.LoopMark
import ConLeche.Verify.PropRead

public section

namespace ConRon.Bridge.Core

set_option autoImplicit false

open ConLeche ConRon.Arena ConRon.Bridge

variable {env : Env} {fe : IFEnv} {s : AState} {cs : Cached.CState}

/-- con-leche: ConLeche/Kernel/ExprOps.lean:871-874 leadingLams — the leading λs, counted up to `m`. -/
theorem lamsUpto_sim : ∀ (m : Nat) {h : EIdx} {e : Expr} {s cs}, CRel env fe s cs →
    DenE s.store h e → Sim env fe EqV s cs (Arena.lamsUpto m h) (pure (min e.leadingLams m)) := by
  intro m
  induction m with
  | zero => intro h e s cs hs hd; unfold Arena.lamsUpto; exact Sim.pure hs (by simp [EqV])
  | succ m ih =>
    intro h e s cs hs hd
    unfold Arena.lamsUpto
    rw [hd.tag hs]
    cases e with
    | lam t b =>
      refine Sim.read (viewLam_rd hs hd) fun o ho => ?_
      obtain ⟨t', b', rfl, -, hb⟩ := ho
      dsimp only
      refine Sim.twin (ih hs hb) fun k s₁ hk hs₁ _ _ => ?_
      cases hk
      exact Sim.pure hs₁ (by simp [EqV, Expr.leadingLams, Nat.add_min_add_right])
    | _ => exact Sim.pure hs (by simp [EqV, Expr.leadingLams])

attribute [sim] lamsUpto_sim

/-- con-leche: none — the bulk substitution clamps its range's end to the array itself. -/
@[sim_simp] theorem instantiateRevRange_clamp (fuel : Nat) (t : EIdx) (as : Array EIdx) (a i d : Nat) :
    instantiateRevRange fuel t as a (clampTo i as.size) d = instantiateRevRange fuel t as a i d := by
  unfold instantiateRevRange
  have : (if clampTo i as.size < as.size then clampTo i as.size else as.size) =
      if i < as.size then i else as.size := by
    rw [clampTo_eq_min]
    by_cases h : i < as.size
    · rw [Nat.min_eq_left (Nat.le_of_lt h)]
    · rw [Nat.min_eq_right (by omega), ite_eq_right h]; simp
  simp only [this]

/-- con-leche: none — an application range that starts past the array's end is empty. -/
@[sim_simp] theorem mkAppRange_clamp_lo (f : EIdx) (as : Array EIdx) (i j : Nat) :
    Arena.mkAppRange f as (clampTo i as.size) j = Arena.mkAppRange f as i j := by
  by_cases h : i < as.size
  · rw [clampTo_eq_min, Nat.min_eq_left (Nat.le_of_lt h)]
  · rw [clampTo_eq_min, Nat.min_eq_right (by omega)]
    unfold Arena.mkAppRange
    rw [dite_eq_right (by omega), dite_eq_right (by omega)]

/-- `instantiateRevRange_clamp` at an array made from a list, as `sim_simp` leaves it. -/
@[sim_simp] theorem instantiateRevRange_clamp_list (fuel : Nat) (t : EIdx) (l : List EIdx)
    (a i d : Nat) :
    instantiateRevRange fuel t l.toArray a (clampTo i l.length) d =
      instantiateRevRange fuel t l.toArray a i d := by
  simpa using instantiateRevRange_clamp fuel t l.toArray a i d

/-- `mkAppRange_clamp_lo` at an array made from a list. -/
@[sim_simp] theorem mkAppRange_clamp_lo_list (f : EIdx) (l : List EIdx) (i j : Nat) :
    Arena.mkAppRange f l.toArray (clampTo i l.length) j = Arena.mkAppRange f l.toArray i j := by
  simpa using mkAppRange_clamp_lo f l.toArray i j

/-- `mkAppRange_clamp` at an array made from a list. -/
@[sim_simp] theorem mkAppRange_clamp_list (f : EIdx) (l : List EIdx) (i j : Nat) :
    Arena.mkAppRange f l.toArray i (clampTo j l.length) = Arena.mkAppRange f l.toArray i j := by
  simpa using mkAppRange_clamp f l.toArray i j

/-- con-leche: ConLeche/Cached/CoreC.lean:42-48 headBetaC -/
@[sim] theorem headBeta_sim (hs : CRel env fe s cs) {i : EIdx} {e : Expr} (hi : DenE s.store i e) :
    Sim env fe DenE s cs (Arena.headBeta i) (pure (Cached.headBetaC e)) := by
  unfold Arena.headBeta Cached.headBetaC
  refine Sim.read (getAppFn_rd _ hs hi) fun v hv => ?_
  refine Sim.read (getAppArgs_rd _ hs hi) fun as has => ?_
  have ha := argsArr_rel has
  dsimp only
  simp only [instantiateRevRange_clamp, mkAppRange_clamp_lo]
  rw [ha.size]
  refine Sim.twin (lamsUpto_sim _ hs hv) fun j s₁ hj hs₁ hx _ => ?_
  cases hj
  have ha := (RelMono.mono hx ha : ArrRel DenE _ _ _)
  split
  · exact Sim.pure hs₁ (RelMono.mono hx hi)
  · refine Sim.read (lamBody_rd hs₁ (RelMono.mono hx hv) _) fun b hb => ?_
    refine Sim.twin (instantiateRevRange_sim hs₁ hb ha 0 _) fun r s₂ hr hs₂ hx _ => ?_
    exact mkAppRange_sim' hs₂ hr (RelMono.mono hx ha) _ _

/-- con-leche: ConLeche/Cached/CoreC.lean:50-55 headRedexC -/
@[sim] theorem headRedex_sim (hs : CRel env fe s cs) (opn : Bool) {v r : EIdx} {v' r' : Expr}
    (hv : DenE s.store v v') (hr : DenE s.store r r') :
    Sim env fe DenE s cs (Arena.headRedex opn v r) (pure (Cached.headRedexC opn v' r')) := by
  unfold Arena.headRedex Cached.headRedexC
  rw [hv.tag hs]
  cases v' with
  | app f a =>
    cases opn with
    | true => exact Sim.pure hs hr
    | false => exact headBeta_sim hs hr
  | _ => exact Sim.pure hs hr

/-- con-leche: ConLeche/Cached/CoreC.lean:64-90 unfoldDefinitionI — the openness test of a prefix. -/
@[sim] theorem prefixOpen_sim (hs : CRel env fe s cs) (opn : Bool) (k : Nat) {i : EIdx} {e : Expr}
    (hi : DenE s.store i e) :
    Sim env fe EqV s cs (Arena.prefixOpen opn k i) (pure (opn && Cached.isOpen (e.dropArgs k))) := by
  unfold Arena.prefixOpen
  cases opn with
  | false => exact Sim.pure hs (by simp [EqV])
  | true =>
    refine Sim.read (dropArgs_rd hs hi k) fun p hp => ?_
    exact isOpen_sim hs hp

attribute [local sim_simp] Expr.numArgs_eq_length

/-- con-leche: ConLeche/Cached/LoopSpec.lean:62-64 instRevRangeAt — at closed values, the plain bulk
substitution.  By `by rfl`, not `rfl`: a `simp` step through an `rfl` lemma leaves no trace in the proof
term, and the dead-census gate then counts the lemma unused. -/
@[sim_simp] theorem instRevRangeAt_closed (t : Expr) (A : Array Expr) (a b : Nat) :
    Cached.instRevRangeAt false t A a b = t.instantiateRevRange A a b := by rfl

/-- con-leche: none — con-leche's last arm tests inside its answer, the twin's before it. -/
theorem pure_some_ite {c : Prop} [Decidable c] (a b : Expr) :
    (pure (some (if c then a else b)) : Cached.CheckCM (Option Expr)) =
      if c then pure (some a) else pure (some b) := by
  split <;> rfl

attribute [local sim_simp] pure_some_ite

/-- con-leche: ConLeche/Cached/CoreC.lean:64-90 unfoldDefinitionI — **the δ step**, with its β steps. -/
@[sim] theorem unfoldDefinition_sim (hs : CRel env fe s cs) (opn : Bool) {i : EIdx} {e : Expr}
    (hi : DenE s.store i e) :
    Sim env fe (OptRel DenE) s cs (Arena.unfoldDefinition fe opn i)
      (Cached.unfoldDefinitionI (mkFEnv env) opn e) := by
  unfold Arena.unfoldDefinition Arena.unfoldDefinitionAt Cached.unfoldDefinitionI
  sim

end ConRon.Bridge.Core
