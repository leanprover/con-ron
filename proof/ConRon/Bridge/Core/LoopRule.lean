/-
# `ConRon.Bridge.Core.LoopRule` — the ι step of a specialised recursor

The normalisation of the bodies that are stored (`normBody`, `normUnderLams`, `normRule`), the rule of
a specialised recursor, and its ι step; the second round of a loop.
-/
module

public import ConRon.Bridge.Core.LoopIota
public import ConRon.Bridge.Core.Unfold
import ConRon.Bridge.ExprOps.Subst

public section

namespace ConRon.Bridge.Core

set_option autoImplicit false

open ConLeche ConRon.Arena ConRon.Bridge

variable {env : Env} {fe : IFEnv} {s : AState} {cs : Cached.CState} {r : CoreFnsA}
  {rc : Cached.CoreFnsC} {mode : CheckMode}

theorem mkFEnv_find : (mkFEnv env).find? = env.find? := funext fun _ => mkFEnv_find? ..

/-! ## Bodies that are stored -/

/-- con-leche: ConLeche/Cached/CoreC.lean:1237-1246 normBodyI -/
@[sim] theorem normBody_sim (K : KnotRel env fe r rc) (hs : CRel env fe s cs) (d : Nat) (v : Option Nat)
    {b : EIdx} {b' : Expr} (hb : DenE s.store b b') :
    Sim env fe DenE s cs (Arena.normBody r fe d v b) (Cached.normBodyI (mkFEnv env) rc d v b') := by
  unfold Arena.normBody Cached.normBodyI
  rw [mkFEnv_find]
  exact Sim.inBody hs (fun s₁ cs₁ hs₁ hst => K.whnfRule d hs₁ (hst ▸ hb))
    fun w w' s₁ cs₁ hw hs₁ _ _ => by sim

@[sim_simp] theorem underLam_eq (v : Option Nat) : underLam v = v.map (· + 1) := rfl

@[sim] theorem normExtra_sim (K : KnotRel env fe r rc) (d : Nat) (ex : Nat) :
    ∀ {v : Option Nat} {b : EIdx} {b' : Expr} {s cs}, CRel env fe s cs → DenE s.store b b' →
      Sim env fe DenE s cs (Arena.normExtra r fe d ex v b)
        (Cached.normUnderLamsI (mkFEnv env) rc d v 0 ex b') := by
  induction ex with
  | zero => intro v b b' s cs hs hb; unfold Arena.normExtra; rw [Cached.normUnderLamsI.eq_def]; sim
  | succ ex ih =>
    intro v b b' s cs hs hb
    unfold Arena.normExtra
    rw [Cached.normUnderLamsI.eq_def]
    cases b' <;> sim

/-- con-leche: ConLeche/Cached/CoreC.lean:1248-1257 normUnderLamsI -/
@[sim] theorem normUnderLams_sim (K : KnotRel env fe r rc) (d : Nat) (v : Option Nat) (ex n : Nat) :
    ∀ {b : EIdx} {b' : Expr} {s cs}, CRel env fe s cs → DenE s.store b b' →
      Sim env fe DenE s cs (Arena.normUnderLams r fe d v ex n b)
        (Cached.normUnderLamsI (mkFEnv env) rc d v n ex b') := by
  induction n with
  | zero => intro b b' s cs hs hb; unfold Arena.normUnderLams; sim
  | succ n ih =>
    intro b b' s cs hs hb
    unfold Arena.normUnderLams
    rw [Cached.normUnderLamsI.eq_def]
    cases b' <;> sim

/-- con-leche: ConLeche/Cached/CoreC.lean:1259-1270 normRuleI -/
@[sim] theorem normRule_sim (K : KnotRel env fe r rc) (hs : CRel env fe s cs) (d i : Nat) {c : NIdx}
    {c' : ConLeche.Name} (hc : DenN s.store c c') (ex : Nat) (v : Option Nat) (n : Nat) {b : EIdx}
    {b' : Expr} (hb : DenE s.store b b') :
    Sim env fe DenE s cs (Arena.normRule r fe d i c ex v n b)
      (Cached.normRuleI (mkFEnv env) rc d (i, c', ex) v n b') := by
  unfold Arena.normRule Cached.normRuleI
  refine Sim.twin (closeLamsN_sim hs n hb) fun raw s₁ hraw hs₁ hx _ => ?_
  have hc := (RelMono.mono hx hc : DenN _ _ _)
  have hb := (RelMono.mono hx hb : DenE _ _ _)
  refine Sim.bind (ruleCSet_sim hs₁ hc hraw) fun _ _ s₂ cs₂ _ hs₂ hx _ => ?_
  have hc := (RelMono.mono hx hc : DenN _ _ _)
  have hb := (RelMono.mono hx hb : DenE _ _ _)
  sim

/-! ## The rules -/

@[sim] theorem specRuleRoot_sim (K : KnotRel env fe r rc) (hs : CRel env fe s cs) (d i : Nat)
    {sr : ISpecRec} {sr' : Cached.SpecRec} {rl : IRecRule} {rl' : RecRule}
    (hr : DenSpec s.store sr sr') (hl : DenRule s.store rl rl') (ex : Nat) :
    Sim env fe DenE s cs (Arena.specRuleRoot r fe d i sr rl ex)
      (Cached.specRuleRootI (mkFEnv env) rc d i sr' rl' ex) := by
  unfold Arena.specRuleRoot Cached.specRuleRootI
  refine Sim.conGet (Sim.read (ruleCProbe_rd _) fun o ho => ?_)
  subst ho
  have h := ruleC_rel hs (a := i) (b := ex) hl.ctor
  generalize s.caches.loops.ruleC[(i, rl.ctor, ex)]? = a at h ⊢
  generalize cs.loops.ruleC[(i, rl'.ctor, ex)]? = b at h ⊢
  cases h with
  | some h => exact Sim.pure hs h
  | none =>
    refine Sim.bind (specRuleBody_sim hs i hr hl) fun b b' s₁ cs₁ hb hs₁ hx _ => ?_
    have hr := (RelMono.mono hx hr : DenSpec _ _ _)
    have hl := (RelMono.mono hx hl : DenRule _ _ _)
    refine Sim.twin (specNatVar_sim hs₁ hr hl) fun v s₂ hv hs₂ hx _ => ?_
    cases hv
    have hr := (RelMono.mono hx hr : DenSpec _ _ _)
    have hl := (RelMono.mono hx hl : DenRule _ _ _)
    have hb := (RelMono.mono hx hb : DenE _ _ _)
    rw [hr.k, hl.nfields]
    exact normRule_sim K hs₂ d i hl.ctor ex _ _ hb

/-- con-leche: ConLeche/Cached/CoreC.lean:1283-1297 specRuleI -/
@[sim] theorem specRule_sim (K : KnotRel env fe r rc) (hs : CRel env fe s cs) (d i : Nat)
    {sr : ISpecRec} {sr' : Cached.SpecRec} {rl : IRecRule} {rl' : RecRule}
    (hr : DenSpec s.store sr sr') (hl : DenRule s.store rl rl') (ex : Nat) :
    Sim env fe DenE s cs (Arena.specRule r fe d i sr rl ex)
      (Cached.specRuleI (mkFEnv env) rc d i sr' rl' ex) := by
  unfold Arena.specRule Cached.specRuleI
  refine Sim.conGet (Sim.read (ruleCProbe_rd _) fun o ho => ?_)
  subst ho
  have h := ruleC_rel hs (a := i) (b := ex) hl.ctor
  have hroot : Sim env fe DenE s cs (Arena.specRuleRoot r fe d i sr rl ex)
      (Cached.specRuleRootI (mkFEnv env) rc d i sr' rl' ex) := specRuleRoot_sim K hs d i hr hl ex
  -- a rule that is there is what the root's rule would be
  have hhit : ∀ {x}, s.caches.loops.ruleC[(i, rl.ctor, ex)]? = some x →
      Arena.specRuleRoot r fe d i sr rl ex s = .ok (x, s) := by
    intro x hx
    unfold Arena.specRuleRoot
    simp only [bind, StateT.bind, Except.bind, ruleCProbe, get, getThe, MonadStateOf.get, StateT.get,
      pure, StateT.pure, Except.pure, hx]
  have hps := hr.projs
  have hrt := hr.root
  have hsp := specs_rel hs sr.root
  rw [hrt] at hsp ⊢
  cases hx : s.caches.loops.ruleC[(i, rl.ctor, ex)]? with
  | some x =>
    have key : Sim env fe DenE s cs (pure x) (Cached.specRuleRootI (mkFEnv env) rc d i sr' rl' ex) := by
      intro y s' hy; cases hy; exact hroot _ _ (hhit hx)
    rw [hx] at h
    generalize hcr : cs.loops.ruleC[(i, rl'.ctor, ex)]? = b at h
    cases h with | some h =>
    dsimp only
    split
    · refine Sim.conGet ?_
      rw [hcr]; exact Sim.pure hs h
    · exact key
  | none =>
    rw [hx] at h
    generalize hcr : cs.loops.ruleC[(i, rl'.ctor, ex)]? = b at h
    cases h
    dsimp only
    generalize sr.projs = ps at hps ⊢
    generalize hps' : sr'.projs = ps' at hps ⊢
    cases hps with
    | nil => exact hroot
    | @cons p p' ps ps' h1 h2 =>
      simp only [List.length_cons, Nat.add_eq_zero_iff, Nat.succ_ne_self, and_false, ite_false]
      refine Sim.read (specAt_rd _) fun o ho => ?_
      subst ho
      generalize s.caches.loops.specs[sr'.root]? = a at hsp ⊢
      generalize cs.loops.specs[sr'.root]? = b at hsp ⊢
      cases hsp with
      | none => exact hroot
      | some hroot' =>
        dsimp only
        refine Sim.conGet ?_
        rw [hcr]
        dsimp only
        unfold Arena.specRuleProj
        rw [hr.k, hl.nfields, hrt]
        refine Sim.bind (specRuleRoot_sim K hs d sr'.root hroot' hl 0) fun b b' s₁ cs₁ hb hs₁ hx _ => ?_
        have hr := (RelMono.mono hx hr : DenSpec _ _ _)
        have hl := (RelMono.mono hx hl : DenRule _ _ _)
        refine Sim.read (lamBody_rd hs₁ hb _) fun b₁ hb₁ => ?_
        refine Sim.twin (mkProjs_sim hs₁ hb₁ hr.projs) fun body s₂ hbody hs₂ hx _ => ?_
        have hr := (RelMono.mono hx hr : DenSpec _ _ _)
        have hl := (RelMono.mono hx hl : DenRule _ _ _)
        refine Sim.twin (specNatVar_sim hs₂ hr hl) fun v s₃ hv hs₃ hx _ => ?_
        cases hv
        have hl := (RelMono.mono hx hl : DenRule _ _ _)
        have hbody := (RelMono.mono hx hbody : DenE _ _ _)
        rw [hps'] at hbody
        exact normRule_sim K hs₃ d i hl.ctor ex _ _ hbody

/-! ## The rule a major premise fires -/

/-- con-leche: ConLeche/Cached/CoreC.lean:1305-1320 ruleAtMajor — a rule, with the arguments of its
constructor. -/
@[expose] def DenFired (st : EStore) (p : IRecRule × Array EIdx) (p' : RecRule × Array Expr) : Prop :=
  DenRule st p.1 p'.1 ∧ ArrRel DenE st p.2 p'.2

instance : RelMono DenFired := ⟨fun hx h => ⟨RelMono.mono hx h.1, RelMono.mono hx h.2⟩⟩

theorem viewLit_rd (hs : CRel env fe s cs) {h : EIdx} {l : ConLeche.Literal}
    (hd : DenE s.store h (.lit l)) : Rd s (viewLit h) (fun r => r = some l) := by
  intro r s' hr; cases hr
  refine ⟨rfl, ?_⟩
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (view_isSome_of_denote hd)
  have h1 := ViewRel.of_view hs hd hv
  cases h1 with
  | lit =>
    have key : ∀ t : ETables, t.get h = some (.lit l) → t.getLit h = some l := by
      intro t h
      simp only [ETables.get] at h
      repeat' split at h
      all_goals grind [ETables.getLit, Option.map_eq_some_iff]
    simp only [EStore.view, EStore.viewLit, EStore.persGetLit] at hv ⊢
    repeat' split at hv
    all_goals simp_all

@[sim] theorem ruleAtMajor_sim (hs : CRel env fe s cs) {sr : ISpecRec} {sr' : Cached.SpecRec}
    (hr : DenSpec s.store sr sr') {i : EIdx} {e : Expr} (hi : DenE s.store i e) :
    Sim env fe (OptRel DenFired) s cs (Arena.ruleAtMajor sr i) (pure (Cached.ruleAtMajor sr' e)) := by
  unfold Arena.ruleAtMajor Cached.ruleAtMajor
  refine Sim.read (getAppFn_rd _ hs hi) fun h hh => ?_
  rw [hh.tag hs]
  cases hf : e.getAppFn with
  | const cj us =>
    rw [hf] at hh
    refine Sim.read (viewConstName_rd hs hh) fun o ⟨cj', ho, hcj⟩ => ?_
    subst ho
    dsimp only
    have hfd := findRule_rel hs hcj hr.rules
    rw [show (fun r' : RecRule => r'.ctor == cj) = fun r' => decide (r'.ctor = cj) from
      funext fun _ => by rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff]] at hfd
    simp only [Cached.nameIsC_eq]
    revert hfd
    generalize Arena.findRule sr.rules cj' = o
    generalize List.find? (fun r => decide (r.ctor = cj)) sr'.rules = o'
    intro hfd
    cases hfd with
    | none => exact Sim.pure hs .none
    | some hfd =>
      obtain ⟨hl, _⟩ := hfd
      dsimp only
      refine Sim.read (getAppArgs_rd _ hs hi) fun ms hms => ?_
      have hms := argsArr_rel hms
      have hmz := hms.size
      rw [hmz, hr.nP, hl.nfields]
      split
      · rename_i hsz
        refine Sim.read (pinNatSucc_rd hs) fun ns hns => ?_
        have hcj' : (cj' == ns) = decide (cj = natSuccName) := by
          rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff]
          exact ⟨fun h => DenN.fun _ _ _ hcj (h ▸ hns), fun h => DenN.inj hs.state.wf _ _ _ hcj (h ▸ hns)⟩
        rw [hcj']
        cases hq : decide (cj = natSuccName) with
        | false =>
          simp only [hsz, Bool.not_false, Bool.true_or, and_self, ite_true]
          exact Sim.pure hs (.some ⟨hl, hms⟩)
        | true =>
          simp only [ite_true]
          refine Sim.twin (isNatSuccApp_sim hs hi) fun b s₁ hb hs₁ hx _ => ?_
          cases hb
          cases e.isNatSuccApp with
          | false => simp; exact Sim.pure hs₁ .none
          | true =>
            simp only [ite_true, hsz, true_and, Bool.not_true, Bool.false_or, Bool.true_and, beq_iff_eq]
            split
            · exact Sim.pure hs₁ (.some ⟨RelMono.mono hx hl, RelMono.mono hx hms⟩)
            · exact Sim.pure hs₁ .none
      · rename_i hsz
        simp only [hsz, false_and, ite_false]
        exact Sim.pure hs .none
  | _ => exact Sim.pure hs .none

@[sim] theorem ruleAtNat_sim (hs : CRel env fe s cs) {sr : ISpecRec} {sr' : Cached.SpecRec}
    (hr : DenSpec s.store sr sr') (n : Nat) :
    Sim env fe (OptRel DenFired) s cs (Arena.ruleAtNat sr n) (pure (Cached.ruleAtNat sr' n)) := by
  have hgen : Sim env fe (OptRel DenFired) s cs (do
      let m ← Arena.natLitToConstructor n
      Arena.ruleAtMajor sr m) (pure (Cached.ruleAtMajor sr' (natLitToConstructor n))) :=
    Sim.twin (natLitToConstructor_sim hs n) fun m s₁ hm hs₁ hx _ =>
      ruleAtMajor_sim hs₁ (RelMono.mono hx hr) hm
  have hnat := hr.isNat; have hrs := hr.rules
  unfold Arena.ruleAtNat Cached.ruleAtNat
  revert hgen
  rw [hnat]
  generalize Cached.ruleAtMajor sr' (natLitToConstructor n) = R
  generalize (do let m ← Arena.natLitToConstructor n; Arena.ruleAtMajor sr m) = M
  generalize sr.rules = rs at hrs ⊢; generalize sr'.rules = rs' at hrs ⊢
  intro hgen
  cases sr'.isNat with
  | false => exact hgen
  | true =>
    cases hrs with
    | nil => cases n <;> exact hgen
    | cons h1 h2 =>
      cases n with
      | zero => exact Sim.pure hs (.some ⟨h1, .nil⟩)
      | succ n =>
        cases h2 with
        | nil => exact hgen
        | cons h2 _ =>
          dsimp only
          have hl : Sim env fe DenE s cs (internLitE (.natVal n)) (pure (.lit (.natVal n))) := by sim
          refine Sim.twin hl fun l s₁ hl hs₁ hx _ => ?_
          exact Sim.pure hs₁ (.some ⟨RelMono.mono hx h2, .cons hl .nil⟩)

@[sim] theorem ruleAtAnswer_sim (hs : CRel env fe s cs) {sr : ISpecRec} {sr' : Cached.SpecRec}
    (hr : DenSpec s.store sr sr') {i : EIdx} {e : Expr} (hi : DenE s.store i e) :
    Sim env fe (OptRel DenFired) s cs (Arena.ruleAtAnswer fe sr i)
      (pure (Cached.ruleAtAnswer (mkFEnv env) sr' e)) := by
  have hgen : (∀ l, e ≠ .lit l) → Sim env fe (OptRel DenFired) s cs (do
      match ← Arena.ruleAtMajor sr i with
      | none => pure none
      | some x =>
        if x.2.size = 0 then pure (some x)
        else if ← Arena.isAppliedLit i then pure none
        else pure (some x)) (pure (match Cached.ruleAtMajor sr' e with
        | some (rl, margs) => if margs.isEmpty || !Cached.isAppliedLit e then some (rl, margs) else none
        | none => none)) := by
    intro _
    refine Sim.twin (ruleAtMajor_sim hs hr hi) fun o s₁ ho hs₁ hx _ => ?_
    generalize Cached.ruleAtMajor sr' e = o' at ho ⊢
    cases ho with
    | none => exact Sim.pure hs₁ .none
    | @some p p' hp =>
      obtain ⟨rl, ms⟩ := p; obtain ⟨rl', M⟩ := p'
      have hsz : ms.size = M.size := ArrRel.size hp.2
      dsimp only
      by_cases h0 : ms.size = 0
      · rw [ite_eq_left h0, ite_eq_left (by
          rw [Array.isEmpty_iff_size_eq_zero.mpr (hsz ▸ h0)]; rfl)]
        exact Sim.pure hs₁ (.some hp)
      · have : M.isEmpty = false := by
          rw [Bool.eq_false_iff]; intro h; exact h0 (hsz.trans (Array.isEmpty_iff_size_eq_zero.mp h))
        rw [ite_eq_right h0, this, Bool.false_or]
        refine Sim.twin (isAppliedLit_sim hs₁ (RelMono.mono hx hi)) fun b s₂ hb hs₂ hx₂ _ => ?_
        cases hb
        cases Cached.isAppliedLit e with
        | true => exact Sim.pure hs₂ .none
        | false => exact Sim.pure hs₂ (.some (RelMono.mono hx₂ hp))
  unfold Arena.ruleAtAnswer
  rw [hi.tag hs]
  cases e with
  | lit l =>
    refine Sim.read (viewLit_rd hs hi) fun o ho => ?_
    subst ho
    cases l with
    | natVal n =>
      unfold Cached.ruleAtAnswer
      rw [← show fe.natLit = _ from natLit_rel hs]
      dsimp only
      split
      · exact ruleAtNat_sim hs hr n
      · exact Sim.pure hs .none
    | _ => exact Sim.pure hs .none
  | _ => exact hgen (fun _ h => nomatch h)

end ConRon.Bridge.Core
