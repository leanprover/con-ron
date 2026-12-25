/-
# `ConRon.Bridge.Core.Major` — the head-symbol readers and
`prepareMajor`

The hypothesis `PrepRel` of the ι step, proved over the record of entry points.
-/
module

public import ConRon.Bridge.Core.Iota
import ConRon.Bridge.Core.Walks.PropRead
import ConRon.Bridge.ExprOps.Guards
import ConRon.Bridge.Specs
import ConLeche.Verify.Cached.GuardsC

public section

namespace ConRon.Bridge.Core

set_option autoImplicit false

open ConLeche ConRon.Arena ConRon.Bridge

variable {env : Env} {fe : IFEnv} {s : AState} {cs : Cached.CState} {r : CoreFnsA}
  {rc : Cached.CoreFnsC} {mode : CheckMode}

/-! ## Readers -/

section Readers

theorem viewLam_rd (hs : CRel env fe s cs) {h : EIdx} {t b : Expr}
    (hd : DenE s.store h (.lam t b)) : Rd s (viewBind h)
      (fun r => ∃ t' b', r = some (t', b') ∧ DenE s.store t' t ∧ DenE s.store b' b) := by
  intro r s' hr; cases hr
  refine ⟨rfl, ?_⟩
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (view_isSome_of_denote hd)
  have h1 := ViewRel.of_view hs hd hv
  cases h1 with
  | lam h1 h2 => exact ⟨_, _, viewBind_of_view hv (.inl rfl), h1, h2⟩

theorem viewApp_rd (hs : CRel env fe s cs) {h : EIdx} {f a : Expr}
    (hd : DenE s.store h (.app f a)) : Rd s (viewApp h)
      (fun r => ∃ f' a', r = some (f', a') ∧ DenE s.store f' f ∧ DenE s.store a' a) := by
  intro r s' hr; cases hr
  refine ⟨rfl, ?_⟩
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (view_isSome_of_denote hd)
  have h1 := ViewRel.of_view hs hd hv
  cases h1 with
  | @app f' _ a' _ h1 h2 =>
    refine ⟨_, _, ?_, h1, h2⟩
    have key : ∀ t : ETables, t.get h = some (.app f' a') → t.getApp h = some (f', a') := by
      intro t h
      simp only [ETables.get] at h
      repeat' split at h
      all_goals simp_all [ETables.getApp, Option.map_eq_some_iff]
    simp only [EStore.view, EStore.viewApp, EStore.persGetApp] at hv ⊢
    repeat' split at hv
    all_goals simp_all

attribute [sim] viewLam_rd viewApp_rd

@[sim] theorem numArgs_sim (fuel : Nat) : ∀ {h : EIdx} {e : Expr} {s cs}, CRel env fe s cs →
    DenE s.store h e → Sim env fe EqV s cs (Arena.numArgs fuel h) (pure e.numArgs) := by
  induction fuel with
  | zero => intro h e s cs hs hd; exact Sim.fail
  | succ n ih => intro h e s cs hs hd; unfold Arena.numArgs; cases e <;> sim

@[sim] theorem binderDom_sim (k : Nat) : ∀ {h : EIdx} {e : Expr} {s cs}, CRel env fe s cs →
    DenE s.store h e → Sim env fe (OptRel DenE) s cs (Arena.binderDom k h) (pure (e.binderDom k)) := by
  induction k with
  | zero => intro h e s cs hs hd; unfold Arena.binderDom; cases e <;> sim
  | succ n ih => intro h e s cs hs hd; unfold Arena.binderDom; cases e <;> sim

@[sim] theorem viewBVar_rd (hs : CRel env fe s cs) {h : EIdx} {i : Nat}
    (hd : DenE s.store h (.bvar i)) : Rd s (viewBVar h) (fun r => r = some i) := by
  intro r s' hr; cases hr
  refine ⟨rfl, ?_⟩
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (view_isSome_of_denote hd)
  have h1 := ViewRel.of_view hs hd hv
  cases h1 with
  | bvar =>
    have key : ∀ t : ETables, t.get h = some (.bvar i) → t.getBVar h = some i := by
      intro t h
      simp only [ETables.get] at h
      repeat' split at h
      all_goals simp_all [ETables.getBVar, Option.map_eq_some_iff]
    simp only [EStore.view, EStore.viewBVar, EStore.persGetBVar] at hv ⊢
    repeat' split at hv
    all_goals simp_all

@[sim] theorem viewConstName_rd (hs : CRel env fe s cs) {h : EIdx} {n : ConLeche.Name}
    {us : List Level} (hd : DenE s.store h (.const n us)) :
    Rd s (viewConstName h) (fun r => ∃ n', r = some n' ∧ DenN s.store n' n) := by
  intro r s' hr; cases hr
  refine ⟨rfl, ?_⟩
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (view_isSome_of_denote hd)
  have h1 := ViewRel.of_view hs hd hv
  cases h1 with
  | @const n' _ us' _ h1 h2 =>
    refine ⟨n', ?_, h1⟩
    have key : ∀ t : ETables, t.get h = some (.const n' us') → t.getConstName h = some n' := by
      intro t h
      simp only [ETables.get] at h
      repeat' split at h
      all_goals grind [ETables.getConstName, Option.map_eq_some_iff]
    simp only [EStore.view, EStore.viewConstName, EStore.persGetConstName] at hv ⊢
    repeat' split at hv
    all_goals simp_all

@[sim] theorem lamProj?_sim (fuel : Nat) : ∀ {k : Nat} {h : EIdx} {e : Expr} {s cs},
    CRel env fe s cs → DenE s.store h e →
    Sim env fe EqV s cs (Arena.lamProj? fuel k h) (pure (ConLeche.lamProj? k e)) := by
  induction fuel with
  | zero => intro k h e s cs hs hd; exact Sim.fail
  | succ n ih => intro k h e s cs hs hd; unfold Arena.lamProj?; cases e <;> sim

@[sim] theorem unwrapIdDefs_sim (fuel n : Nat) : ∀ {h : EIdx} {e : Expr} {s cs}, CRel env fe s cs →
    DenE s.store h e → Sim env fe DenE s cs (Arena.unwrapIdDefs fe fuel n h)
      (pure (ConLeche.unwrapIdDefs env.find? n e)) := by
  induction n with
  | zero => intro h e s cs hs hd; unfold Arena.unwrapIdDefs ConLeche.unwrapIdDefs; sim
  | succ n ih => intro h e s cs hs hd; unfold Arena.unwrapIdDefs ConLeche.unwrapIdDefs; sim

@[sim] theorem peelPisW_sim (fuel n : Nat) : ∀ {h : EIdx} {e : Expr} {s cs}, CRel env fe s cs →
    DenE s.store h e → Sim env fe (OptRel DenE) s cs (Arena.peelPisW fe fuel n h)
      (pure (ConLeche.peelPisW env.find? n e)) := by
  induction n with
  | zero => intro h e s cs hs hd; unfold Arena.peelPisW ConLeche.peelPisW; sim
  | succ n ih =>
    intro h e s cs hs hd; unfold Arena.peelPisW; cases e <;> unfold ConLeche.peelPisW <;> sim

@[sim] theorem readLevel_rd {u : LIdx} {u' : Level} (hu : DenL s.store u u') :
    Rd s (readLevel u) (fun r => r = u') :=
by
  intro r s' hr
  simp only [readLevel, bind, StateT.bind, Except.bind, get, getThe, MonadStateOf.get, StateT.get,
    Pure.pure, Except.pure, show denoteL s.store.ls u = some u' from hu] at hr
  cases hr; exact ⟨rfl, rfl⟩

@[sim] theorem residualPW_sim (hs : CRel env fe s cs) {o : Option EIdx} {o' : Option Expr}
    (h : OptRel DenE s.store o o') :
    Sim env fe EqV s cs (Arena.residualPW o) (pure (ConLeche.residualPW o')) := by
  cases h with
  | none => exact Sim.pure hs rfl
  | @some a b h => unfold Arena.residualPW ConLeche.residualPW; cases b <;> sim

@[sim] theorem substPWAt_sim (hs : CRel env fe s cs) {ks : List NIdx} {ks' : List ConLeche.Name}
    {us : LsIdx} {us' : List Level} (hk : ListRel DenN s.store ks ks') (hu : DenLs s.store us us')
    (pw : PropWhen) :
    Sim env fe EqV s cs (Arena.substPWAt ks us pw) (pure (some (Level.substPW ks' us' pw))) := by
  unfold Arena.substPWAt
  split
  · sim
  · rename_i h
    rw [substPW_cutoff fun a as he => h a as he]; sim

@[sim] theorem headTypePW_sim (fuel : Nat) (hs : CRel env fe s cs) {root h : EIdx} {root' e : Expr}
    (hr : DenE s.store root root') (hd : DenE s.store h e) (d n : Nat) :
    Sim env fe EqV s cs (Arena.headTypePW fe fuel root d h n)
      (pure (ConLeche.headTypePW env.find? root' d e n)) := by
  unfold Arena.headTypePW; cases e <;> unfold ConLeche.headTypePW <;> sim

@[sim] theorem typeSortPWGo_sim (n : Nat) : ∀ {root h : EIdx} {root' e : Expr} {d : Nat} {s cs},
    CRel env fe s cs → DenE s.store root root' → DenE s.store h e →
    Sim env fe EqV s cs (Arena.typeSortPWGo fe root n h d)
      (pure (ConLeche.typeSortPWGo env.find? root' e d)) := by
  induction n with
  | zero => intros; exact Sim.fail
  | succ n ih =>
    intro root h root' e d s cs hs hr hd
    unfold Arena.typeSortPWGo; cases e <;> unfold ConLeche.typeSortPWGo <;> sim

@[sim] theorem typeSortPW_sim (fuel : Nat) (hs : CRel env fe s cs) {h : EIdx} {e : Expr}
    (hd : DenE s.store h e) : Sim env fe EqV s cs (Arena.typeSortPW fe fuel h)
      (pure (ConLeche.typeSortPW env.find? e)) := typeSortPWGo_sim _ hs hd hd

@[sim] theorem headProofPW_sim (fuel : Nat) (hs : CRel env fe s cs) {h : EIdx} {e : Expr}
    (hd : DenE s.store h e) : Sim env fe EqV s cs (Arena.headProofPW fe fuel h)
      (pure (ConLeche.headProofPW env.find? env.findTable? e)) := by
  -- con-leche's reader looks the table up itself
  have ht : ∀ (T : NIdx) (i : Nat), fe.findProj? T i = match fe.findTable? T with
    | some tbl => if i < tbl.numFields then some (tbl.entry i) else none
    | none => none := fun _ _ => rfl
  unfold Arena.headProofPW; simp only [ht]; cases e <;> unfold ConLeche.headProofPW <;> sim

@[sim] theorem viewLet_rd (hs : CRel env fe s cs) {h : EIdx} {t v b : Expr}
    (hd : DenE s.store h (.letE t v b)) : Rd s (viewLet h) (fun r => ∃ t' v' b',
      r = some (t', v', b') ∧ DenE s.store t' t ∧ DenE s.store v' v ∧ DenE s.store b' b) := by
  intro r s' hr; cases hr
  refine ⟨rfl, ?_⟩
  obtain ⟨w, hv⟩ := Option.isSome_iff_exists.mp (view_isSome_of_denote hd)
  have h1 := ViewRel.of_view hs hd hv
  cases h1 with
  | @letE t' _ v' _ b' _ h1 h2 h3 =>
    refine ⟨t', v', b', ?_, h1, h2, h3⟩
    have key : ∀ t : ETables, t.get h = some (.letE t' v' b') → t.getLet h = some (t', v', b') := by
      intro t h
      simp only [ETables.get] at h
      repeat' split at h
      all_goals grind [ETables.getLet, Option.map_eq_some_iff]
    simp only [EStore.view, EStore.viewLet, EStore.persGetLet] at hv ⊢
    repeat' split at hv
    all_goals simp_all

@[sim] theorem proofPW_sim (n : Nat) : ∀ {h : EIdx} {e : Expr} {s cs}, CRel env fe s cs →
    DenE s.store h e → Sim env fe EqV s cs (Arena.proofPW fe n h)
      (pure (ConLeche.proofPW env.find? env.findTable? e)) := by
  induction n with
  | zero => intros; exact Sim.fail
  | succ n ih =>
    intro h e s cs hs hd
    unfold Arena.proofPW; cases e <;> unfold ConLeche.proofPW <;> sim

@[sim] theorem notProofFast_sim (fuel : Nat) (hs : CRel env fe s cs) {h : EIdx} {e : Expr}
    (hd : DenE s.store h e) : Sim env fe EqV s cs (Arena.notProofFast fe fuel h)
      (pure (ConLeche.notProofFast env.find? env.findTable? e)) := by
  unfold Arena.notProofFast ConLeche.notProofFast; sim

@[sim] theorem isProofFast_sim (fuel : Nat) (hs : CRel env fe s cs) {h : EIdx} {e : Expr}
    (hd : DenE s.store h e) : Sim env fe EqV s cs (Arena.isProofFast fe fuel h)
      (pure (ConLeche.isProofFast env.find? env.findTable? e)) := by
  unfold Arena.isProofFast ConLeche.isProofFast; sim

end Readers

/-! ## Is the major premise a proof? -/

@[sim] theorem zeroLevel_rd (hs : CRel env fe s cs) :
    Rd s Arena.zeroLevel (fun r => DenL s.store r .zero) :=
  .of_triple (pinZeroLevel_spec s hs.pins) fun _ h => h

@[sim] theorem emptyLevels_rd (hs : CRel env fe s cs) :
    Rd s Arena.emptyLevels (fun r => DenLs s.store r []) :=
  .of_triple (pinEmptyLevels_spec s hs.pins) fun _ h => h

@[sim] theorem pinNatSucc_rd (hs : CRel env fe s cs) :
    Rd s pinNatSucc (fun r => DenN s.store r natSuccName) :=
  .of_triple (pinAt_spec s _ hs.pins) fun _ h => h _ rfl

@[sim] theorem pinNatZero_rd (hs : CRel env fe s cs) :
    Rd s pinNatZero (fun r => DenN s.store r natZeroName) :=
  .of_triple (pinAt_spec s _ hs.pins) fun _ h => h _ rfl

@[sim] theorem isPropType_sim (K : KnotRel env fe r rc) (hs : CRel env fe s cs) (d : Nat)
    {h : EIdx} {e : Expr} (hd : DenE s.store h e) :
    Sim env fe EqV s cs (Arena.isPropType r d h) (Cached.isPropTypeI rc d e) := by
  unfold Arena.isPropType Cached.isPropTypeI; sim

@[simrel] theorem rulesNeverZero_rel (hs : CRel env fe s cs) {rs : List IRecRule}
    {rs' : List RecRule} (h : ListRel DenRule s.store rs rs') :
    EqV s.store (Arena.rulesNeverZero fe rs) (ConLeche.rulesNeverZero env.find? rs') := by
  cases h with
  | nil => rfl
  | cons h1 hrest =>
    cases hrest with
    | cons _ _ => rfl
    | nil =>
    unfold Arena.rulesNeverZero ConLeche.rulesNeverZero
    dsimp only
    have h2 := find?_rel hs h1.ctor
    generalize fe.find? _ = a at h2 ⊢; generalize env.find? _ = b at h2 ⊢
    cases h2 with
    | none => rfl
    | some h2 =>
      cases h2 with
      | ctorInfo _ hT =>
        dsimp only
        have h3 := ctorFamily_rel hs hT
        generalize Arena.ctorFamily fe _ = a at h3 ⊢
        generalize ConLeche.ctorFamily env.find? _ = b at h3 ⊢
        cases h3 with
        | none => rfl
        | some h3 => exact h3.2.neverZero
      | _ => rfl

@[sim] theorem majorIsProof_sim (K : KnotRel env fe r rc) (hs : CRel env fe s cs) (d : Nat)
    {rs : List IRecRule} {rs' : List RecRule} (hr : ListRel DenRule s.store rs rs')
    {h : EIdx} {e : Expr} (hd : DenE s.store h e) :
    Sim env fe EqV s cs (Arena.majorIsProof r fe d rs h)
      (Cached.majorIsProofI (mkFEnv env) rc d rs' e) := by
  unfold Arena.majorIsProof Cached.majorIsProofI; sim

/-! ## Classification and the literal's constructor -/

@[sim] theorem ctorView_sim (hs : CRel env fe s cs) {h : EIdx} {e : Expr} (hd : DenE s.store h e) :
    Sim env fe (DenMaj env) s cs (Arena.ctorView fe h) (pure (Cached.ctorViewC (mkFEnv env) e)) := by
  unfold Arena.ctorView Cached.ctorViewC; sim

@[simrel] theorem DenMaj.expr {st : EStore} {v : Arena.MajorView} {v' : Cached.MajorView}
    (h : DenMaj env st v v') : DenE st v.expr v'.expr := by cases h <;> assumption

@[simrel] theorem DenMaj.isCtor {st : EStore} {v : Arena.MajorView} {v' : Cached.MajorView}
    (h : DenMaj env st v v') : EqV st v.isCtor v'.isCtor := by cases h <;> rfl

theorem DenMaj.isCtor_eq {st : EStore} {v : Arena.MajorView} {v' : Cached.MajorView}
    (h : DenMaj env st v v') : v.isCtor = v'.isCtor := h.isCtor

attribute [sim_grind →] DenMaj.isCtor_eq

@[sim] theorem isNatSuccApp_sim (hs : CRel env fe s cs) {h : EIdx} {e : Expr}
    (hd : DenE s.store h e) :
    Sim env fe EqV s cs (Arena.isNatSuccApp h) (pure e.isNatSuccApp) := by
  unfold Arena.isNatSuccApp Expr.isNatSuccApp; sim

@[sim] theorem constE_sim (hs : CRel env fe s cs) {n : NIdx} {n' : ConLeche.Name}
    (hn : DenN s.store n n') : Sim env fe DenE s cs (constE n) (pure (.const n' [])) := by
  unfold constE; sim

@[sim] theorem natLitToConstructor_sim (hs : CRel env fe s cs) (n : Nat) :
    Sim env fe DenE s cs (Arena.natLitToConstructor n) (pure (ConLeche.natLitToConstructor n)) := by
  cases n <;> unfold Arena.natLitToConstructor ConLeche.natLitToConstructor <;> sim

@[sim] theorem litToCtorIfNat_sim (hs : CRel env fe s cs) {h : EIdx} {e : Expr}
    (hd : DenE s.store h e) :
    Sim env fe DenE s cs (Arena.litToCtorIfNat fe h) (Cached.litToCtorIfNatI (mkFEnv env) e) := by
  unfold Arena.litToCtorIfNat Cached.litToCtorIfNatI; sim

/-! ## The rescues -/

@[sim] theorem proofIrrel_sim (K : KnotRel env fe r rc) (hs : CRel env fe s cs) (d : Nat)
    {a b : EIdx} {a' b' : Expr} (ha : DenE s.store a a') (hb : DenE s.store b b') :
    Sim env fe EqV s cs (Arena.proofIrrel r fe d a b) (Cached.proofIrrelI rc d a' b') := by
  unfold Arena.proofIrrel Cached.proofIrrelI; sim

@[sim] theorem wscopedBFast_rd (hs : CRel env fe s cs) (d : Nat) {f : EIdx} {f' : Expr}
    (hf : DenE s.store f f') :
    Rd s (wscopedBFast coreWalkFuel d f) (fun r => r = Expr.wscopedBC d f') :=
  .of_triple (ExprOps.wscopedBFast_spec coreWalkFuel d s f hs.state (by rw [hf]; rfl))
    fun _ h => (h _ hf).trans Expr.wscopedBC_spec.symm

@[sim] theorem leafGuard_rd (hs : CRel env fe s cs) {f m : EIdx} {f' m' : Expr}
    (hf : DenE s.store f f') (hm : DenE s.store m m') :
    Rd s (leafGuard coreWalkFuel f m) (fun r => r = Expr.leafGuard f' m') :=
  .of_triple (ExprOps.leafGuard_spec coreWalkFuel s f m hs.state (by rw [hf]; rfl)
    (by rw [hm]; rfl)) fun _ h => (h _ hm _ hf).trans (Cached.leafGuard_eq f' m').symm

@[sim] theorem fabScopeOk_sim (hs : CRel env fe s cs) (d : Nat) {f m : EIdx} {f' m' : Expr}
    (hf : DenE s.store f f') (hm : DenE s.store m m') :
    Sim env fe EqV s cs (Arena.fabScopeOk d f m)
      (pure (Expr.wscopedBC d f' && Expr.looseBVarsBounded 0 f' && Expr.leafGuard f' m')) := by
  unfold Arena.fabScopeOk; sim

@[sim_simp] theorem projNodesI_eq (T : ConLeche.Name) (b : Expr) : ∀ is : List Nat,
    Cached.projNodesI T b is = pure (is.map fun i => .proj T i b)
  | [] => rfl
  | i :: is => by unfold Cached.projNodesI; rw [projNodesI_eq T b is]; rfl

theorem projNodesGo_sim {T : NIdx} {T' : ConLeche.Name} {b : EIdx} {b' : Expr} (n : Nat) :
    ∀ {j : Nat} {s cs}, CRel env fe s cs → DenN s.store T T' → DenE s.store b b' →
      Sim env fe (ListRel DenE) s cs (projNodesGo T b n j)
        (pure ((List.range' j n).map fun i => .proj T' i b')) := by
  induction n with
  | zero => intro j s cs hs _ _; unfold projNodesGo; exact Sim.pure hs .nil
  | succ n ih =>
    intro j s cs hs hT hb
    unfold projNodesGo; rw [List.range'_succ]; sim

@[sim] theorem etaFabArgsE_sim (hs : CRel env fe s cs) {T : NIdx} {T' : ConLeche.Name}
    {as : List EIdx} {as' : List Expr} {b : EIdx} {b' : Expr} (hT : DenN s.store T T')
    (ha : ListRel DenE s.store as as') (hb : DenE s.store b b') (n : Nat) :
    Sim env fe (ListRel DenE) s cs (Arena.etaFabArgsE T as b n)
      (pure (as' ++ (List.range n).map fun i => .proj T' i b')) := by
  have h := fun {s cs} => projNodesGo_sim (env := env) (fe := fe) (T := T) (T' := T') (b := b)
    (b' := b') n (j := 0) (s := s) (cs := cs)
  rw [List.range_eq_range']
  unfold Arena.etaFabArgsE Arena.etaProjs; sim

@[simrel] theorem etaRescueTable?_rel (hs : CRel env fe s cs) {o : Option IProjTable}
    {o' : Option ProjTable} {c : NIdx} {c' : ConLeche.Name} {cj cT : IConstantVal}
    {cj' cT' : ConstantVal} {cp : IIndCaps} {cp' : IndCaps} (ho : OptRel DenTbl s.store o o')
    (hc : DenN s.store c c') (hj : DenCV s.store cj cj') (hT : DenCV s.store cT cT')
    (hp : DenCaps s.store cp cp') :
    OptRel DenTbl s.store (Arena.etaRescueTable? o c cj cT cp)
      (ConLeche.etaRescueTable? o' c' cj' cT' cp') := by
  cases ho with
  | none => exact .none
  | some h =>
    have h1 := DenN.beq_eq hs h.ctor hc
    have h2 := DenNs.eq_iff hs hj.lps hT.lps
    unfold Arena.etaRescueTable? ConLeche.etaRescueTable?
    simp only [hp.eta, h1, Bool.and_eq_true, beq_iff_eq, h2]
    split
    · exact .some h
    · exact .none

/-! ## The preparation -/

/-- con-leche: ConLeche/Cached/CoreC.lean:951-1018 majorToCtorI — the twin's last step:
it classifies a rescue's answer, and answers `.stuck` for the major itself without
a lookup; con-leche classifies what it fabricated. -/
@[sim] theorem reclassify_sim (hs : CRel env fe s cs) {x m : EIdx} {x' m' : Expr}
    (hx : DenE s.store x x') (hm : DenE s.store m m')
    (hv : (Cached.ctorViewC (mkFEnv env) m').isCtor = false) :
    Sim env fe (DenMaj env) s cs (if (x == m) = true then pure (.stuck x) else Arena.ctorView fe x)
      (pure (Cached.ctorViewC (mkFEnv env) x')) := by
  split
  · rename_i h
    obtain rfl := eq_of_beq h
    obtain rfl := DenE.fun _ _ _ hx hm
    refine Sim.pure hs ?_
    have : ∀ v : Cached.MajorView, v.isCtor = false → v = .stuck v.expr := by
      intro v; cases v <;> simp [Cached.MajorView.isCtor, Cached.MajorView.expr]
    have he : (Cached.ctorViewC (mkFEnv env) x').expr = x' := by
      unfold Cached.ctorViewC; split <;> try split
      all_goals rfl
    rw [this _ hv, he]
    exact .stuck hx
  · exact ctorView_sim hs hx

@[sim] theorem majorToCtor_sim (K : KnotRel env fe r rc) (hs : CRel env fe s cs) (d : Nat)
    {c : NIdx} {c' : ConLeche.Name} (isK : Bool) {rs : List IRecRule} {rs' : List RecRule}
    (hr : ListRel DenRule s.store rs rs') {m : EIdx} {m' : Expr} (hm : DenE s.store m m') :
    Sim env fe (DenMaj env) s cs (Arena.majorToCtor mode r fe d c isK rs m)
      (Cached.majorToCtorI mode (mkFEnv env) rc d c' isK rs' m') := by
  unfold Arena.majorToCtor Arena.majorToCtorRescue Cached.majorToCtorI; sim

theorem prepareMajor_sim (K : KnotRel env fe r rc) : PrepRel mode env fe r rc := by
  intro s cs c c' rs rs' i e d isK hs hc hr hd
  unfold Arena.prepareMajor Arena.prepareMajorProof Arena.prepareMajorWhnf Cached.prepareMajorI
  sim

end ConRon.Bridge.Core
