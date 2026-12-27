/-
# `ConRon.Bridge.Core.LoopAnswer` — what the loops read off an answer

The tests of an open major premise, of the major premises that are head-normalised first, and of an
answer of `whnf`'s loop (`isWhnfAnswer`); `whnf` of an operation's argument inside the loop.
-/
module

public import ConRon.Bridge.Core.Major
public import ConRon.Bridge.Core.LoopBracket
public import ConRon.Bridge.Core.LoopOut

public section

namespace ConRon.Bridge.Core

set_option autoImplicit false

open ConLeche ConRon.Arena ConRon.Bridge

variable {env : Env} {fe : IFEnv} {s : AState} {cs : Cached.CState} {r : CoreFnsA}
  {rc : Cached.CoreFnsC}

@[simrel] theorem headNormalisedFirst_rel (hs : CRel env fe s cs) {rs : List IRecRule}
    {rs' : List RecRule} (h : ListRel DenRule s.store rs rs') :
    EqV s.store (Arena.headNormalisedFirst fe rs) (Cached.headNormalisedFirst (mkFEnv env) rs') := by
  have h0 : Arena.rulesNeverZero fe rs = _ := rulesNeverZero_rel hs h
  unfold Arena.headNormalisedFirst Cached.headNormalisedFirst
  have hf : (mkFEnv env).find? = env.find? := funext fun _ => mkFEnv_find? ..
  have hT : (mkFEnv env).findTable? = env.findTable? := funext (mkFEnv_findTable? env)
  simp only [h0, hf, hT, EqV]
  cases ConLeche.rulesNeverZero env.find? rs' with
  | false => rfl
  | true =>
    simp only [ite_true, Bool.true_and]
    cases h with
    | nil => rfl
    | cons h1 hrest =>
      cases hrest with
      | cons _ _ => rfl
      | nil =>
      unfold Arena.headNormalisedOne
      dsimp only
      have h2 := find?_rel hs h1.ctor
      generalize fe.find? _ = a at h2 ⊢; generalize env.find? _ = b at h2 ⊢
      cases h2 with
      | none => rfl
      | some h2 =>
        cases h2 with
        | ctorInfo hcv hT =>
          dsimp only
          have h3 := find?_rel hs hT
          generalize fe.find? _ = a at h3 ⊢; generalize env.find? _ = b at h3 ⊢
          cases h3 with
          | none => rfl
          | some h3 =>
            cases h3 with
            | indInfo hc hcaps =>
              dsimp only
              have h4 := etaRescueTable?_rel hs (findTable?_rel hs hT) h1.ctor hcv hc hcaps
              revert h4
              generalize Arena.etaRescueTable? _ _ _ _ _ = a
              generalize ConLeche.etaRescueTable? _ _ _ _ _ = b
              intro h4; cases h4 <;> rfl
            | _ => rfl
        | _ => rfl

@[sim] theorem isAppliedLit_sim (hs : CRel env fe s cs) {i : EIdx} {e : Expr} (hi : DenE s.store i e) :
    Sim env fe EqV s cs (Arena.isAppliedLit i) (pure (Cached.isAppliedLit e)) := by
  unfold Arena.isAppliedLit Cached.isAppliedLit; sim

@[sim] theorem isOpenCtor_sim (hs : CRel env fe s cs) (nv : Option Nat) {i : EIdx} {e : Expr}
    (hi : DenE s.store i e) :
    Sim env fe EqV s cs (Arena.isOpenCtor nv i) (pure (Cached.isOpenCtor nv e)) := by
  unfold Arena.isOpenCtor Cached.isOpenCtor
  refine Sim.twin (isNatSuccApp_sim hs hi) fun b s₁ hb hs₁ hx _ => ?_
  cases hb
  have hi := (RelMono.mono hx hi : DenE _ _ _)
  cases h : e.isNatSuccApp with
  | false => sim
  | true =>
    cases e with
    | app f a =>
      simp only [ite_true]
      refine Sim.read (viewApp_rd hs₁ hi) fun o ⟨f', a', ho, _, ha⟩ => ?_
      subst ho
      dsimp only
      rw [ha.tag hs₁]
      cases a with
      | bvar i =>
        refine Sim.read (viewBVar_rd hs₁ ha) fun o ho => ?_
        subst ho
        cases nv <;> exact Sim.pure hs₁ rfl
      | _ => exact Sim.pure hs₁ rfl
    | _ => exact absurd h (by simp [Expr.isNatSuccApp])

@[sim] theorem openMajorView_sim (hs : CRel env fe s cs) {v : Arena.MajorView} {v' : Cached.MajorView}
    (h : DenMaj env s.store v v') :
    Sim env fe (DenMaj env) s cs (Arena.openMajorView v) (Cached.openMajorView v') := by
  unfold Arena.openMajorView Cached.openMajorView
  refine Sim.get ?_
  rw [hs.loops.natVar]
  sim

@[sim] theorem specNatVar_sim (hs : CRel env fe s cs) {sr : ISpecRec} {sr' : Cached.SpecRec}
    {rl : IRecRule} {rl' : RecRule} (h : DenSpec s.store sr sr') (hl : DenRule s.store rl rl') :
    Sim env fe EqV s cs (Arena.specNatVar fe sr rl) (pure (sr'.natVar (mkFEnv env) rl')) := by
  unfold Arena.specNatVar Cached.SpecRec.natVar
  rw [show Arena.headNormalisedFirst fe sr.rules = _ from headNormalisedFirst_rel hs h.rules, h.isK]
  exact ruleNatVar_sim hs _ hl.ctor

@[sim] theorem isWhnfAnswer_sim (hs : CRel env fe s cs) {i : EIdx} {e : Expr} (hi : DenE s.store i e) :
    Sim env fe EqV s cs (Arena.isWhnfAnswer fe i) (pure (Cached.isWhnfAnswer (mkFEnv env) e)) := by
  unfold Arena.isWhnfAnswer Cached.isWhnfAnswer; sim

/-! ## An operation's argument -/

/-- con-leche: ConLeche/Cached/CoreC.lean:537-548 whnfArgI — `spd`: inside `whnf`'s loop. -/
@[sim] theorem whnfArg_sim (K : KnotRel env fe r rc) (hs : CRel env fe s cs) {spd : Bool}
    {at' : Cached.CoreAt} (hh : at'.inLoops = spd) (d : Nat) {i : EIdx} {e : Expr}
    (hi : DenE s.store i e) :
    Sim env fe DenE s cs (Arena.whnfArg r fe spd d i) (Cached.whnfArgI (mkFEnv env) rc at' d e) := by
  unfold Arena.whnfArg Cached.whnfArgI
  subst hh
  cases at'.inLoops with
  | false => exact K.whnf d hs hi
  | true =>
    unfold Arena.whnfArgIn
    simp only [Bool.not_true, Bool.false_eq_true, ite_false]
    refine Sim.bind (K.whnfIn d hs hi) fun w w' s₁ cs₁ hw hs₁ hx _ => ?_
    have hi := (RelMono.mono hx hi : DenE _ _ _)
    have hlit : (w.tag == ETag.lit) = w'.isLit := by rw [hw.tag hs₁]; cases w' <;> rfl
    rw [hlit]
    by_cases hl : w'.isLit = true
    · simp only [hl, Bool.true_or, ite_true]; exact Sim.pure hs₁ hw
    · simp only [hl, Bool.false_or, Bool.false_eq_true, ite_false]
      refine Sim.twin (isOpen_sim hs₁ hi) fun o s₂ ho hs₂ hx₂ _ => ?_
      cases ho
      have hi := (RelMono.mono hx₂ hi : DenE _ _ _)
      have hw := (RelMono.mono hx₂ hw : DenE _ _ _)
      by_cases hl : Cached.isOpen e = true
      · simp only [hl, Bool.true_or, ite_true]; exact Sim.pure hs₂ hw
      · simp only [hl, Bool.false_or, Bool.false_eq_true, ite_false]
        refine Sim.twin (isWhnfAnswer_sim hs₂ hw) fun o s₃ ho hs₃ hx₃ _ => ?_
        cases ho
        have hi := (RelMono.mono hx₃ hi : DenE _ _ _)
        have hw := (RelMono.mono hx₃ hw : DenE _ _ _)
        split
        · exact Sim.pure hs₃ hw
        · refine Sim.bind (unspec_sim hs₃ hi) fun out out' s₄ cs₄ ho hs₄ hx₄ _ => ?_
          exact Sim.outsideTail hs₄ (fun s₅ cs₅ hs₅ hst => K.whnf d hs₅ (hst ▸ ho))

end ConRon.Bridge.Core
