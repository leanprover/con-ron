/-
# `ConRon.Bridge.Core.LoopMark` — markers

The terms that a stored body leaves unevaluated become markers (`markStored`), and so do the closed
λ-expressions with which a loop is entered (`markEntry`), against con-leche's `markStoredM` and `markEntryM`:
**the same number for the same term**, as for the specialised recursors, whose numbers they share.
-/
module

public import ConRon.Bridge.Core.LoopBracket
public import ConRon.Bridge.Core.Major
import ConRon.Bridge.Pers
import ConRon.Bridge.Specs
import ConLeche.Verify.PropRead

public section

namespace ConRon.Bridge.Core

set_option autoImplicit false

open ConLeche ConRon.Arena ConRon.Bridge

variable {env : Env} {fe : IFEnv} {s : AState} {cs : Cached.CState}

/-! ## The marker of a term -/

/-- con-leche: none — the anonymous name. -/
theorem internAnon_sim (hs : CRel env fe s cs) :
    Sim env fe DenN s cs (internNNode .anonymous) (pure .anonymous) :=
  .of_triple (internNNode_spec s .anonymous hs.state.wf (by intro c hc; simp [NNodeView.children] at hc)) hs
    fun _ _ ⟨h1, h2, _, _, _, _, h3, h4, _, h5⟩ => ⟨⟨h1⟩, h2, h3, h4, h5⟩

/-- con-leche: ConLeche/Cached/LoopSpec.lean:529-539 getMarkM -/
theorem getMark_sim (hs : CRel env fe s cs) {b : EIdx} {b' : Expr} (hb : DenE s.store b b') (k : Nat) :
    Sim env fe EqV s cs (Arena.getMark b k) (Cached.getMarkM b' k) := by
  unfold Arena.getMark Cached.getMarkM
  refine Sim.conGet (Sim.read (markIxProbe_rd _) fun o ho => ?_)
  subst ho
  have hl := markIx_rel hs (a := k) hb
  generalize s.caches.loops.markIx[(b, k)]? = a at hl ⊢
  generalize cs.loops.markIx[(b', k)]? = a' at hl ⊢
  cases hl with
  | some h => cases h; exact Sim.pure hs rfl
  | none =>
    dsimp only
    refine Sim.bind (unspec_sim hs hb) fun out out' s₁ cs₁ ho hs₁ hx₁ _ => ?_
    refine Sim.twin (internAnon_sim hs₁) fun nm s₂ hn hs₂ hx₂ _ => ?_
    refine Sim.read (emptyLevels_rd hs₂) fun us hus => ?_
    have hb := (RelMono.mono (hx₁.trans hx₂) hb : DenE _ _ _)
    have ho := (RelMono.mono hx₂ ho : DenE _ _ _)
    intro r s' hr
    cases hr
    have hsz : s₂.caches.loops.specs.size = cs₁.loops.specs.size := hs₂.loops.specs.size
    refine ⟨_, _, newSpecM_run _ _ _, hsz, hs₂.setLoops ?_ rfl, .of_store rfl rfl⟩
    exact { hs₂.loops with
      specs := DenSpec.push hs₂.loops.specs ⟨hn, hus, rfl, .nil, ho, rfl, rfl, rfl, .nil, rfl, rfl, .nil, hsz,
        .some hb, fun _ => rfl⟩
      markIx := hs₂.loops.markIx.insert DenEK.fun (DenEK.inj hs₂.state.wf) ⟨hb, rfl⟩ hsz }

theorem appVars_sim' (ps : List Nat) : ∀ {f : EIdx} {f' : Expr} {s cs}, CRel env fe s cs →
    DenE s.store f f' → Sim env fe DenE s cs (Arena.appVars f ps)
      (pure (ps.foldl (fun f j => Expr.app f (.mkBvar j)) f')) := by
  induction ps with
  | nil => intro f f' s cs hs hf; exact Sim.pure hs hf
  | cons j ps ih =>
    intro f f' s cs hs hf
    unfold Arena.appVars
    refine Sim.twin (internBVar_sim hs j) fun b s₁ hb hs₁ hx _ => ?_
    refine Sim.twin (internApp_sim hs₁ (RelMono.mono hx hf) hb) fun g s₂ hg hs₂ _ _ => ?_
    rw [List.foldl_cons, Expr.mkBvar_eq]
    exact ih hs₂ hg

theorem abstractVars_size (pre : Array Expr) : (Cached.abstractVars pre).2.size = pre.size := by
  unfold Cached.abstractVars
  split
  · rfl
  · dsimp only; split <;> simp

/-- con-leche: ConLeche/Cached/LoopSpec.lean:541-546 markM -/
@[sim] theorem markOf_sim (hs : CRel env fe s cs) {i : EIdx} {e : Expr} (hi : DenE s.store i e) :
    Sim env fe DenE s cs (Arena.markOf i) (Cached.markM e) := by
  unfold Arena.markOf Cached.markM
  have h1 : ArrRel DenE s.store #[i] #[e] := .cons hi .nil
  have hsz := abstractVars_size #[e]
  refine Sim.twin (abstractVars_sim hs h1) fun p s₁ hp hs₁ hx _ => ?_
  obtain ⟨ps, pre⟩ := p
  generalize Cached.abstractVars #[e] = p' at hp hsz ⊢
  obtain ⟨ps', P⟩ := p'
  obtain ⟨h2, hp⟩ := hp
  dsimp only at h2 hp hsz ⊢
  subst h2
  have hb : DenE s₁.store (pre.getD 0 i) (Cached.spineArg P 0) := by
    have hsz' : 0 < pre.size := by rw [hp.size, hsz]; exact Nat.zero_lt_one
    obtain ⟨x, h3, h4⟩ := hp.getElem hsz'
    simpa [Cached.spineArg, Array.getD_eq_getD_getElem?, h3, hsz'] using h4
  refine Sim.bind (getMark_sim hs₁ hb ps.length) fun k k' s₂ cs₂ hk hs₂ _ _ => ?_
  cases hk
  refine Sim.twin (specConst_sim hs₂ k) fun f s₃ hf hs₃ _ _ => ?_
  exact appVars_sim' ps hs₃ hf

/-! ## What stays in a rule -/

@[sim] theorem isDirect_sim (n : Nat) : ∀ {i : EIdx} {e : Expr} {s cs}, CRel env fe s cs →
    DenE s.store i e → Sim env fe EqV s cs (Arena.isDirect n i) (pure (Cached.isDirect e)) := by
  induction n with
  | zero => intros; exact Sim.fail
  | succ n ih => intro i e s cs hs hi; unfold Arena.isDirect; cases e <;> (unfold Cached.isDirect; sim)

/-- con-leche: ConLeche/Cached/LoopSpec.lean:556-564 keepsHead — its test of a constant. -/
theorem isFormer_rel (hs : CRel env fe s cs) {n : NIdx} {n' : ConLeche.Name} (hn : DenN s.store n n') :
    Arena.isFormer fe n = match env.find? n' with
      | some (.ctorInfo ..) | some (.indInfo ..) => true
      | _ => false := by
  unfold Arena.isFormer
  have := find?_rel hs hn
  revert this
  generalize fe.find? n = a; generalize env.find? n' = b
  intro h
  cases h with
  | none => rfl
  | some h => cases h <;> rfl

@[sim] theorem keepsHead_sim (hs : CRel env fe s cs) {i : EIdx} {e : Expr} (hi : DenE s.store i e) :
    Sim env fe EqV s cs (Arena.keepsHead fe i) (pure (Cached.keepsHead env.find? e)) := by
  unfold Arena.keepsHead Cached.keepsHead
  refine Sim.read (getAppFn_rd _ hs hi) fun h hh => ?_
  rw [hh.tag hs]
  cases hf : e.getAppFn with
  | const c us =>
    rw [hf] at hh
    refine Sim.read (viewConstName_rd hs hh) fun o ⟨n, ho, hn⟩ => ?_
    subst ho
    exact Sim.pure hs (isFormer_rel hs hn)
  | _ => rw [hf] at hh; exact isDirect_sim _ hs hh

@[sim] theorem isCode_sim (n : Nat) : ∀ {i : EIdx} {e : Expr} {s cs}, CRel env fe s cs →
    DenE s.store i e → Sim env fe EqV s cs (Arena.isCode fe n i) (pure (Cached.isCode env.find? e)) := by
  induction n with
  | zero => intros; exact Sim.fail
  | succ n ih =>
    intro i e s cs hs hi
    unfold Arena.isCode
    cases e with
    | lam t b => cases b <;> (unfold Cached.isCode; sim)
    | _ => unfold Cached.isCode; sim

/-! ## Rebuilding -/

theorem updApp_eq (f a f' a' : Expr) : Cached.updApp (.app f a) f a f' a' = .app f' a' := by
  unfold Cached.updApp
  split
  · rename_i h; simp only [Bool.and_eq_true, beq_iff_eq] at h; rw [h.1, h.2]
  · rfl

theorem updProj_eq (sn : ConLeche.Name) (j : Nat) (b b' : Expr) :
    Cached.updProj (.proj sn j b) sn j b b' = .proj sn j b' := by
  unfold Cached.updProj
  split
  · rename_i h; rw [eq_of_beq h]
  · rfl

@[sim] theorem updApp_sim (hs : CRel env fe s cs) {i f a f' a' : EIdx} {F A F' A' : Expr}
    (hi : DenE s.store i (.app F A)) (hf : DenE s.store f F) (ha : DenE s.store a A)
    (hf' : DenE s.store f' F') (ha' : DenE s.store a' A') :
    Sim env fe DenE s cs (Arena.updApp i f a f' a') (pure (Cached.updApp (.app F A) F A F' A')) := by
  rw [updApp_eq]
  unfold Arena.updApp
  split
  · rename_i h
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨rfl, rfl⟩ := h
    obtain rfl := DenE.fun _ _ _ hf hf'
    obtain rfl := DenE.fun _ _ _ ha ha'
    exact Sim.pure hs hi
  · exact internApp_sim hs hf' ha'

@[sim] theorem updProj_sim (hs : CRel env fe s cs) {i b b' : EIdx} {n : NIdx} {n' : ConLeche.Name} {j : Nat}
    {B B' : Expr} (hi : DenE s.store i (.proj n' j B)) (hn : DenN s.store n n') (hb : DenE s.store b B)
    (hb' : DenE s.store b' B') :
    Sim env fe DenE s cs (Arena.updProj i n j b b') (pure (Cached.updProj (.proj n' j B) n' j B B')) := by
  rw [updProj_eq]
  unfold Arena.updProj
  split
  · rename_i h
    obtain rfl := eq_of_beq h
    obtain rfl := DenE.fun _ _ _ hb hb'
    exact Sim.pure hs hi
  · sim

/-! ## The walk over an argument -/

/-- con-leche: ConLeche/Cached/LoopSpec.lean:593-619 markArgM, markArgsM — the walks' statements, at a
fuel. -/
structure MarkArgOK (env : Env) (fe : IFEnv) (n : Nat) : Prop where
  arg : ∀ {i : EIdx} {e : Expr} {s cs}, CRel env fe s cs → DenE s.store i e →
    Sim env fe DenE s cs (Arena.markArg fe n i) (Cached.markArgM env.find? e)
  app : ∀ {i : EIdx} {f a : Expr} {s cs}, CRel env fe s cs → DenE s.store i (.app f a) →
    Sim env fe DenE s cs (Arena.markArgApp fe n i) (do
      if Cached.keepsHead env.find? f then
        pure (Cached.updApp (.app f a) f a (← Cached.markArgsM env.find? f) (← Cached.markArgM env.find? a))
      else Cached.markM (.app f a))
  args : ∀ {i : EIdx} {e : Expr} {s cs}, CRel env fe s cs → DenE s.store i e →
    Sim env fe DenE s cs (Arena.markArgs fe n i) (Cached.markArgsM env.find? e)

theorem markArg_all (n : Nat) : MarkArgOK env fe n := by
  induction n with
  | zero => constructor <;> (intros; exact Sim.fail)
  | succ n ih =>
    obtain ⟨ih1, ih2, ih3⟩ := ih
    constructor
    · intro i e s cs hs hi
      unfold Arena.markArg
      cases e with
      | app f a =>
        have h1 := fun {s cs} (hs : CRel env fe s cs) hi => ih2 (i := i) (f := f) (a := a) (s := s) (cs := cs) hs hi
        rw [Cached.markArgM.eq_def]
        refine Sim.twin (isOpen_sim hs hi) fun b s₁ hb hs₁ hx _ => ?_
        cases hb
        have hi := (RelMono.mono hx hi : DenE _ _ _)
        cases Cached.isOpen (.app f a) with
        | false => exact Sim.pure hs₁ hi
        | true =>
          simp only [ite_true, Bool.not_true, Bool.false_eq_true, ite_false, Cached.memoMark]
          rw [hi.tag hs₁]
          change Sim env fe DenE s₁ cs (do
            match ← markCProbe i with
            | some r => pure r
            | none => do
              let r ← markArgApp fe n i
              markCSet i r
              pure r) _
          refine Sim.conGet (Sim.read (markCProbe_rd _) fun o ho => ?_)
          subst ho
          have h := markC_rel hs₁ hi
          generalize s₁.caches.loops.markC[i]? = x at h ⊢
          generalize cs.loops.markC[Expr.app f a]? = y at h ⊢
          cases h with
          | some h => exact Sim.pure hs₁ h
          | none =>
            refine Sim.bind (h1 hs₁ hi) fun r r' s₂ cs₂ hr hs₂ hx₂ _ => ?_
            refine Sim.bind (markCSet_sim hs₂ (RelMono.mono hx₂ hi) hr) fun _ _ s₃ cs₃ _ hs₃ hx₃ _ => ?_
            exact Sim.pure hs₃ (RelMono.mono hx₃ hr)
      | _ => rw [Cached.markArgM.eq_def]; sim
    · intro i f a s cs hs hi
      unfold Arena.markArgApp
      have hk : Cached.keepsHead env.find? (.app f a) = Cached.keepsHead env.find? f := rfl
      refine Sim.twin (keepsHead_sim hs hi) fun b s₁ hb hs₁ hx _ => ?_
      cases hb
      rw [hk]
      have hi := (RelMono.mono hx hi : DenE _ _ _)
      cases Cached.keepsHead env.find? f with
      | false => exact markOf_sim hs₁ hi
      | true =>
        have := ih3 hs₁ hi
        rwa [Cached.markArgsM.eq_def] at this
    · intro i e s cs hs hi
      unfold Arena.markArgs
      cases e <;> (rw [Cached.markArgsM.eq_def]; sim)

@[sim] theorem markArg_sim (n : Nat) (hs : CRel env fe s cs) {i : EIdx} {e : Expr} (hi : DenE s.store i e) :
    Sim env fe DenE s cs (Arena.markArg fe n i) (Cached.markArgM env.find? e) := (markArg_all n).arg hs hi

/-! ## The walk over a body -/

/-- con-leche: ConLeche/Cached/LoopSpec.lean:623-641 markBodyM — the position from the end of the argument
that the head is stuck on. -/
@[expose] def stuckOnC (find? : ConLeche.Name → Option ConstantInfo) (e : Expr) : Cached.CheckCM (Option Nat) := do
  match Expr.getAppFn e with
  | .const c _ =>
    match find? c with
    | some (.recInfo _ mI _ _ _) => pure (Arena.stuckArg mI (Cached.iotaNumArgs e 0))
    | _ => pure none
  | .fvar .. => do
    match ← Cached.specHeadM e with
    | some (_, sr) => pure (Arena.stuckArg sr.majorPos (Cached.iotaNumArgs e 0))
    | none => pure none
  | _ => pure none

theorem markBodyM_eq (find? : ConLeche.Name → Option ConstantInfo) (e : Expr) :
    Cached.markBodyM find? e = (stuckOnC find? e >>= Cached.markSpineM find? e) := by
  rw [Cached.markBodyM.eq_def]
  unfold stuckOnC Arena.stuckArg
  cases e.getAppFn with
  | const c us =>
    dsimp only
    cases find? c with
    | none => simp only [pure_bind]
    | some ci => cases ci <;> simp only [pure_bind]
  | fvar =>
    simp only [bind_assoc]
    refine bind_congr fun o => ?_
    cases o <;> simp only [pure_bind]
  | _ => simp only [pure_bind]

theorem numArgs_iota (e : Expr) : e.numArgs = Cached.iotaNumArgs e 0 := by
  rw [Cached.iotaNumArgs_eq_length, ← Expr.numArgs_eq_length]

theorem stuckOn_sim (hs : CRel env fe s cs) {i h : EIdx} {e : Expr} (hi : DenE s.store i e)
    (hh : DenE s.store h e.getAppFn) :
    Sim env fe EqV s cs (Arena.stuckOn fe h i) (stuckOnC env.find? e) := by
  unfold Arena.stuckOn stuckOnC
  rw [hh.tag hs]
  have hn := fun {s cs} (hs : CRel env fe s cs) (hi : DenE s.store i e) => numArgs_sim coreWalkFuel hs hi
  simp only [numArgs_iota] at hn
  cases hf : e.getAppFn with
  | const c us =>
    rw [hf] at hh
    refine Sim.read (viewConstName_rd hs hh) fun o ⟨n, ho, hc⟩ => ?_
    subst ho
    dsimp only
    have h := find?_rel hs hc
    revert h
    generalize fe.find? n = a; generalize env.find? c = b
    intro h
    cases h with
    | none => exact Sim.pure hs rfl
    | some h =>
      cases h with
      | recInfo => exact Sim.twin (hn hs hi) fun k s₁ hk hs₁ _ _ => Sim.pure hs₁ (by cases hk; rfl)
      | _ => exact Sim.pure hs rfl
  | fvar =>
    refine Sim.bind (specHead_sim hs hi) fun o o' s₁ cs₁ ho hs₁ hx _ => ?_
    cases ho with
    | none => exact Sim.pure hs₁ rfl
    | some h =>
      refine Sim.twin (hn hs₁ (RelMono.mono hx hi)) fun k s₂ hk hs₂ _ _ => Sim.pure hs₂ ?_
      cases hk
      rw [h.2.majorPos]; rfl
  | _ => exact Sim.pure hs rfl

/-- con-leche: ConLeche/Cached/LoopSpec.lean:643-652 markForcedM — is the term marked as an argument is? -/
@[expose] def forcedArg (find? : ConLeche.Name → Option ConstantInfo) (e : Expr) : Bool :=
  match Expr.getAppFn e with
  | .const c _ =>
    match find? c with
    | some (.defnInfo ..) => (Cached.litOpArity? c).isNone
    | _ => false
  | .lam .. | .letE .. => true
  | _ => false

theorem markForcedM_eq (find? : ConLeche.Name → Option ConstantInfo) (e : Expr) :
    Cached.markForcedM find? e = match forcedArg find? e with
      | true => Cached.markArgM find? e
      | false => Cached.markBodyM find? e := by
  rw [Cached.markForcedM.eq_def]
  unfold forcedArg
  cases e.getAppFn with
  | const c us =>
    dsimp only
    cases find? c with
    | none => rfl
    | some ci => cases ci <;> first | rfl | (cases Cached.litOpArity? c <;> rfl)
  | _ => rfl

theorem isForcedArg_sim (hs : CRel env fe s cs) {h : EIdx} {e : Expr} (hh : DenE s.store h e.getAppFn) :
    Sim env fe EqV s cs (Arena.isForcedArg fe h) (pure (forcedArg env.find? e)) := by
  unfold Arena.isForcedArg forcedArg
  rw [hh.tag hs]
  cases hf : e.getAppFn with
  | const c us =>
    rw [hf] at hh
    refine Sim.read (viewConstName_rd hs hh) fun o ⟨n, ho, hc⟩ => ?_
    subst ho
    dsimp only
    have h := find?_rel hs hc
    revert h
    generalize fe.find? n = a; generalize env.find? c = b
    intro h
    cases h with
    | none => exact Sim.pure hs rfl
    | some h =>
      cases h with
      | defnInfo => exact Sim.twin (litOpArity?_sim hs hc) fun k s₁ hk hs₁ _ _ => Sim.pure hs₁ (by cases hk; rfl)
      | _ => exact Sim.pure hs rfl
  | _ => exact Sim.pure hs rfl

/-- con-leche: ConLeche/Cached/LoopSpec.lean:621-665 markBodyM, markForcedM, markSpineM — the walks'
statements, at a fuel. -/
structure MarkBodyOK (env : Env) (fe : IFEnv) (n : Nat) : Prop where
  body : ∀ {i : EIdx} {e : Expr} {s cs}, CRel env fe s cs → DenE s.store i e →
    Sim env fe DenE s cs (Arena.markBody fe n i) (Cached.markBodyM env.find? e)
  forced : ∀ {i : EIdx} {e : Expr} {s cs}, CRel env fe s cs → DenE s.store i e →
    Sim env fe DenE s cs (Arena.markForced fe n i) (Cached.markForcedM env.find? e)
  spine : ∀ {i : EIdx} {e : Expr} {k : Option Nat} {s cs}, CRel env fe s cs → DenE s.store i e →
    Sim env fe DenE s cs (Arena.markSpine fe n i k) (Cached.markSpineM env.find? e k)

theorem markBody_all (n : Nat) : MarkBodyOK env fe n := by
  induction n with
  | zero => constructor <;> (intros; exact Sim.fail)
  | succ n ih =>
    obtain ⟨ih1, ih2, ih3⟩ := ih
    constructor
    · intro i e s cs hs hi
      unfold Arena.markBody
      rw [markBodyM_eq]
      refine Sim.read (getAppFn_rd _ hs hi) fun h hh => ?_
      refine Sim.bind (stuckOn_sim hs hi hh) fun k k' s₁ cs₁ hk hs₁ hx _ => ?_
      cases hk
      exact ih3 hs₁ (RelMono.mono hx hi)
    · intro i e s cs hs hi
      unfold Arena.markForced
      rw [markForcedM_eq]
      refine Sim.read (getAppFn_rd _ hs hi) fun h hh => ?_
      refine Sim.twin (isForcedArg_sim hs hh) fun b s₁ hb hs₁ hx _ => ?_
      cases hb
      have hi := (RelMono.mono hx hi : DenE _ _ _)
      cases forcedArg env.find? e with
      | true => exact markArg_sim _ hs₁ hi
      | false => exact ih1 hs₁ hi
    · intro i e k s cs hs hi
      unfold Arena.markSpine
      cases e with
      | app f a =>
        rw [Cached.markSpineM.eq_def]
        cases k with
        | none => simp only [Arena.stuckPred]; sim
        | some k => cases k <;> (simp only [Arena.stuckPred]; sim)
      | _ => rw [Cached.markSpineM.eq_def]; sim

/-- con-leche: ConLeche/Cached/LoopSpec.lean:667-672 markStoredM -/
@[sim] theorem markStored_sim (hs : CRel env fe s cs) {i : EIdx} {e : Expr} (hi : DenE s.store i e) :
    Sim env fe DenE s cs (Arena.markStored fe i) (Cached.markStoredM env.find? e) := by
  unfold Arena.markStored Cached.markStoredM
  refine Sim.bind ((markBody_all _).body hs hi) fun r r' s₁ cs₁ hr hs₁ _ _ => ?_
  have := Sim.bind (g := fun _ => (pure r' : Cached.CheckCM _)) (markCClear_sim hs₁)
    (f := fun _ => pure r) (dw := DenE) fun _ _ s₂ cs₂ _ hs₂ hx _ => Sim.pure hs₂ (RelMono.mono hx hr)
  simp only [bind_assoc] at this
  refine cast (congrArg _ (bind_congr fun st => ?_)) this
  split <;> simp only [pure_bind]

/-! ## The arguments of a loop -/

theorem markCodeOne_sim (hs : CRel env fe s cs) {i : EIdx} {e : Expr} (hi : DenE s.store i e) :
    Sim env fe DenE s cs (Arena.markCodeOne fe i)
      (if Cached.isCode env.find? e && !Cached.isOpen e then Cached.markM e else pure e) := by
  unfold Arena.markCodeOne
  refine Sim.twin (isCode_sim _ hs hi) fun b s₁ hb hs₁ hx _ => ?_
  cases hb
  have hi := (RelMono.mono hx hi : DenE _ _ _)
  cases Cached.isCode env.find? e with
  | false => exact Sim.pure hs₁ hi
  | true =>
    simp only [ite_true, Bool.true_and]
    refine Sim.twin (isOpen_sim hs₁ hi) fun b s₂ hb hs₂ hx _ => ?_
    cases hb
    have hi := (RelMono.mono hx hi : DenE _ _ _)
    cases Cached.isOpen e with
    | true => exact Sim.pure hs₂ hi
    | false => exact markOf_sim hs₂ hi

theorem markCode_sim {as : Array EIdx} (n : Nat) : ∀ {i : Nat} {out : Array EIdx} {l O : List Expr} {s cs},
    as.size - i ≤ n → CRel env fe s cs → ListRel DenE s.store (as.toList.drop i) l → ArrL s.store out O →
    Sim env fe ArrL s cs (Arena.markCode fe as i out) (do pure (O ++ (← Cached.markCodeM env.find? l))) := by
  induction n with
  | zero =>
    intro i out l O s cs hn hs h ho
    unfold Arena.markCode
    rw [dite_eq_right (by omega), ListRel.drop_nil (by omega) h, Cached.markCodeM, pure_bind]
    exact Sim.pure hs (by simpa using ho)
  | succ n ih =>
    intro i out l O s cs hn hs h ho
    unfold Arena.markCode
    by_cases hi : i < as.size
    · obtain ⟨x, l, rfl, h1, h2⟩ := ListRel.drop_getElem hi h
      rw [dite_eq_left hi, Cached.markCodeM]
      have key : ∀ (E : Cached.CheckCM (List Expr)), E = ((if Cached.isCode env.find? x && !Cached.isOpen x then
          Cached.markM x else pure x) >>= fun y => do pure (O ++ (y :: (← Cached.markCodeM env.find? l)))) →
          Sim env fe ArrL s cs (do let x ← markCodeOne fe as[i]; markCode fe as (i + 1) (out.push x)) E := ?_
      · refine key _ ?_
        cases Cached.isCode env.find? x && !Cached.isOpen x <;> simp
      rintro _ rfl
      refine Sim.bind (markCodeOne_sim hs h1) fun y y' s₁ cs₁ hy hs₁ hx _ => ?_
      have := ih (i := i + 1) (out := out.push y) (O := O ++ [y']) (by omega) hs₁ (RelMono.mono hx h2) (by
        unfold ArrL; rw [Array.toList_push]
        exact (RelMono.mono hx ho : ListRel DenE _ _ _).append (.cons hy .nil))
      simpa using this
    · rw [dite_eq_right hi, ListRel.drop_nil hi h, Cached.markCodeM, pure_bind]
      exact Sim.pure hs (by simpa using ho)

theorem anyCode_sim {as : Array EIdx} (n : Nat) : ∀ {i : Nat} {l : List Expr} {s cs}, as.size - i ≤ n →
    CRel env fe s cs → ListRel DenE s.store (as.toList.drop i) l →
    Sim env fe EqV s cs (Arena.anyCode fe as i) (pure (l.any (Cached.isCode env.find?))) := by
  induction n with
  | zero =>
    intro i l s cs hn hs h
    unfold Arena.anyCode
    rw [dite_eq_right (by omega), ListRel.drop_nil (by omega) h]; exact Sim.pure hs rfl
  | succ n ih =>
    intro i l s cs hn hs h
    unfold Arena.anyCode
    by_cases hi : i < as.size
    · obtain ⟨x, l, rfl, h1, h2⟩ := ListRel.drop_getElem hi h
      rw [dite_eq_left hi, List.any_cons]
      clear h
      sim
    · rw [dite_eq_right hi, ListRel.drop_nil hi h]; exact Sim.pure hs rfl

/-- con-leche: ConLeche/Cached/LoopSpec.lean:681-685 markEntryM -/
theorem markEntry_sim (hs : CRel env fe s cs) {as : Array EIdx} {A : Array Expr} (n : Nat)
    (ha : ArrRel DenE s.store as (A.extract n A.size)) :
    Sim env fe (ArrRel DenE) s cs (Arena.markEntry fe as) (Cached.markEntryM env.find? A n) := by
  unfold Arena.markEntry Cached.markEntryM
  rw [pure_bind]
  generalize A.extract n A.size = B at ha ⊢
  refine Sim.twin (anyCode_sim _ (Nat.le_refl _) (i := 0) hs ha) fun b s₁ hb hs₁ hx _ => ?_
  have ha := (RelMono.mono hx ha : ArrRel DenE _ _ _)
  cases hb
  rw [Array.any_toList]
  cases B.any (Cached.isCode env.find?) with
  | false => exact Sim.pure hs₁ ha
  | true =>
    simp only [ite_true]
    have := Sim.bind (markCode_sim _ (Nat.le_refl _) (i := 0) (out := #[]) (O := []) hs₁ ha .nil)
      (f := pure) (g := fun l => (pure l.toArray : Cached.CheckCM _)) (dw := ArrRel DenE)
      fun a b s₂ cs₂ h hs₂ _ _ => Sim.pure (b := b.toArray) hs₂ (by
        have h : ListRel DenE _ a.toList b := h
        simpa [ArrRel] using h)
    simpa using this

/-- con-leche: ConLeche/Cached/CoreC.lean:1457-1478 loopIotaI — the parameters of a specialised recursor. -/
theorem pushBVars_sim (ps : List Nat) : ∀ {out : Array EIdx} {O : List Expr} {s cs}, CRel env fe s cs →
    ArrL s.store out O → Sim env fe ArrL s cs (Arena.pushBVars ps out) (pure (O ++ ps.map Expr.mkBvar)) := by
  induction ps with
  | nil => intro out O s cs hs h; exact Sim.pure hs (by simpa using h)
  | cons j ps ih =>
    intro out O s cs hs h
    unfold Arena.pushBVars
    refine Sim.twin (internBVar_sim hs j) fun b s₁ hb hs₁ hx _ => ?_
    have := ih (out := out.push b) (O := O ++ [.mkBvar j]) hs₁ (by
      unfold ArrL; rw [Array.toList_push]
      exact (RelMono.mono hx h : ListRel DenE _ _ _).append (.cons (by rwa [Expr.mkBvar_eq]) .nil))
    simpa using this

end ConRon.Bridge.Core
