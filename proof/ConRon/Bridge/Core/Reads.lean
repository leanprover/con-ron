/-
# `ConRon.Bridge.Core.Reads` — reading and building terms

The steps every arm takes outside the knot: comparisons of handles, reserved names, literal flags,
the walks of `Bridge/ExprOps`, interning.
-/
module

public import ConRon.Bridge.Core.Records
import ConRon.Bridge.Core.Walks.AppSpine
import ConRon.Bridge.Core.Walks.FvarB
import ConRon.Bridge.ExprOps.Owed
import ConRon.Bridge.ExprOps.Ranges
import ConRon.Bridge.Specs
import ConRon.Bridge.SpecsL
import ConLeche.Verify.EnvBound

public section

namespace ConRon.Bridge.Core

set_option autoImplicit false

open ConLeche ConRon.Arena ConRon.Bridge Std.WP
open scoped Lean.Order

variable {env : Env} {fe : IFEnv} {s : AState} {cs : Cached.CState} {r : CoreFnsA}
  {rc : Cached.CoreFnsC} {mode : CheckMode}

/-! ## Handles, flags, names -/

theorem _root_.ConRon.Bridge.DenE.beq_eq (hs : CRel env fe s cs) {a b : EIdx} {x y : Expr} (ha : DenE s.store a x)
    (hb : DenE s.store b y) : (a == b) = (x == y) := by
  rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]; exact DenE.eq_iff hs ha hb

@[simrel] theorem beqE_rel (hs : CRel env fe s cs) {a b : EIdx} {x y : Expr} (ha : DenE s.store a x)
    (hb : DenE s.store b y) : EqV s.store (a == b) (x == y) := DenE.beq_eq hs ha hb

@[simrel] theorem beqN_rel (hs : CRel env fe s cs) {a b : NIdx} {x y : ConLeche.Name}
    (ha : DenN s.store a x) (hb : DenN s.store b y) : EqV s.store (a == b) (x == y) :=
  DenN.beq_eq hs ha hb

@[simrel] theorem and_rel {st : EStore} {a b c d : Bool} (h : EqV st a b) (h' : EqV st c d) :
    EqV st (a && c) (b && d) := by cases h; cases h'; rfl

theorem tagNe (hs : CRel env fe s cs) {a b : EIdx} {x y : Expr} (ha : DenE s.store a x)
    (hb : DenE s.store b y) : (a.tag != b.tag) = !(exprTag x == exprTag y) := by
  rw [ha.tag hs, hb.tag hs]; rfl

/-- con-leche: none — the `unless … do return false` of a last test. -/
@[sim_simp] theorem ite_pure_bool {m : Type → Type} [Monad m] (b : Bool) :
    (if b = true then (pure true : m Bool) else pure false) = pure b := by cases b <;> rfl

@[simrel] theorem isSome_rel {st : EStore} {o : Option EIdx} {o' : Option Expr}
    (h : OptRel DenE st o o') : EqV st o.isSome o'.isSome := by cases h <;> rfl

@[simrel] theorem getD_rel {st : EStore} {as : List EIdx} {bs : List Expr}
    (h : ListRel DenE st as bs) {a : EIdx} {b : Expr} (hab : DenE st a b) (i : Nat) :
    DenE st (as.getD i a) (bs.getD i b) := by
  induction h generalizing i with
  | nil => simpa using hab
  | cons h1 _ ih =>
    cases i with
    | zero => simpa using h1
    | succ i => simpa using ih i

attribute [sim_simp] Expr.mkBvar_eq

@[simrel] theorem strLit_rel (hs : CRel env fe s cs) :
    EqV s.store fe.strLit (mkFEnv env).strLit := by
  rw [hs.ienv.strLit_eq hs.state, mkFEnv_strLit]; rfl

@[simrel] theorem byteLit_rel (hs : CRel env fe s cs) :
    EqV s.store fe.byteLitStoredBy (byteLitStoredBy (mkFEnv env).find?) := by
  rw [hs.ienv.byteLit_eq hs.state, mkFEnv_find?_fun]; rfl

@[sim] theorem eagerReduceName_rd (hs : CRel env fe s cs) :
    Rd s Arena.eagerReduceName (fun r => DenN s.store r ConLeche.eagerReduceName) :=
  .of_triple (pinAt_spec s _ hs.pins) fun _ h => h _ rfl

@[sim] theorem pinNat_rd (hs : CRel env fe s cs) :
    Rd s pinNat (fun r => DenN s.store r natName) :=
  .of_triple (pinAt_spec s _ hs.pins) fun _ h => h _ rfl

@[sim] theorem pinString_rd (hs : CRel env fe s cs) :
    Rd s pinString (fun r => DenN s.store r stringName) :=
  .of_triple (pinAt_spec s _ hs.pins) fun _ h => h _ rfl

@[sim] theorem pinByteArray_rd (hs : CRel env fe s cs) :
    Rd s pinByteArray (fun r => DenN s.store r byteArrayName) :=
  .of_triple (pinAt_spec s _ hs.pins) fun _ h => h _ rfl

/-- con-leche: none — a twin that computes its error first. -/
@[sim] theorem unknownConstError_rd (hs : CRel env fe s cs) {n : NIdx} :
    Rd s (Arena.unknownConstError n) (fun _ => True) := by
  intro r s' h
  unfold Arena.unknownConstError at h
  simp only [bind, StateT.bind] at h
  cases hp : pinSorryAx s with
  | error => simp only [hp, Except.bind, reduceCtorEq] at h
  | ok v =>
    have hv := (run_of_triple (pinAt_spec s _ hs.pins) hp).1
    simp only [hp, Except.bind] at h
    split at h <;> cases h <;> exact ⟨hv, trivial⟩

@[sim] theorem amaxNatSizeM_rd {s : AState} : Rd s Arena.maxNatSizeM (fun n => n = s.pins.maxNatSize) := by
  intro r s' h; cases h; exact ⟨rfl, rfl⟩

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

@[sim] theorem boolTrueName_rd (hs : CRel env fe s cs) :
    Rd s Arena.boolTrueName (fun r => DenN s.store r ConLeche.boolTrueName) :=
  .of_triple (pinAt_spec s _ hs.pins) fun _ h => h _ rfl

@[sim] theorem boolFalseName_rd (hs : CRel env fe s cs) :
    Rd s Arena.boolFalseName (fun r => DenN s.store r ConLeche.boolFalseName) :=
  .of_triple (pinAt_spec s _ hs.pins) fun _ h => h _ rfl

@[sim] theorem byteArraySizeName_rd (hs : CRel env fe s cs) :
    Rd s Arena.byteArraySizeName (fun r => DenN s.store r ConLeche.byteArraySizeName) :=
  .of_triple (pinAt_spec s _ hs.pins) fun _ h => h _ rfl

@[sim] theorem byteArrayGetAsNatName_rd (hs : CRel env fe s cs) :
    Rd s Arena.byteArrayGetAsNatName (fun r => DenN s.store r ConLeche.byteArrayGetAsNatName) :=
  .of_triple (pinAt_spec s _ hs.pins) fun _ h => h _ rfl

@[sim] theorem natSizeRefused_rd {n : Nat} :
    Rd s (natSizeRefused n) (fun r => r = decide (natSizeBytes n > s.pins.maxNatSize)) := by
  intro r s' h; cases h; exact ⟨rfl, rfl⟩

/-! ## Calls whose theorem is over the whole state invariant -/

/-- con-leche: none — a call of the twin whose theorem is over the whole state invariant. -/
theorem Sim.of_check {α β : Type} {dv : EStore → α → β → Prop} {m : AM α} {v : β}
    {Q : α → AState → Prop}
    (ht : ⦃fun t => t = s⦄ m ⦃fun r s' => CheckOK (.inStep cs) env fe s' ∧ Ext s.store s'.store ∧
      s'.pins = s.pins ∧ Q r s'; ⊤⦄) (hs : CRel env fe s cs)
    (h : ∀ r s', Q r s' → dv s'.store r v) : Sim env fe dv s cs m (Pure.pure v) :=
  fun _ _ hr => let ⟨h1, h2, h3, h4⟩ := run_of_triple ht hr
    ⟨v, cs, rfl, h _ _ h4, hs.ofCheck h1 h3, ⟨h2, h3⟩⟩

theorem optDenE {st : EStore} {o : Option EIdx} {o' : Option Expr} (h : denoteEO st o = some o') :
    OptRel DenE st o o' := by
  cases o with
  | none => cases h; exact .none
  | some i =>
    obtain ⟨e, rfl, he⟩ := denoteEO_some_inv h
    exact .some he

/-! ## The walks -/

@[sim] theorem hasFvarFast_sim (hs : CRel env fe s cs) {e : EIdx} {e' : Expr}
    (he : DenE s.store e e') :
    Sim env fe EqV s cs (hasFvarFast coreWalkFuel e) (pure e'.hasFvar) :=
  .of_triple (ExprOps.hasFvarFast_spec coreWalkFuel s e hs.state (by rw [he]; rfl)) hs
    fun _ _ ⟨h1, h2, h3, h4⟩ =>
      ⟨⟨by rw [h1]; exact hs.state.wf⟩, by rw [h1]; exact .refl _, h2, h3, h4 _ he⟩

@[simrel] theorem pushArr_rel {st : EStore} {as : Array EIdx} {A : Array Expr} {a : EIdx} {b : Expr}
    (h : ArrRel DenE st as A) (hab : DenE st a b) : ArrRel DenE st (as.push a) (A.push b) := by
  unfold ArrRel; rw [Array.toList_push, Array.toList_push]
  exact ListRel.append h (.cons hab .nil)

@[simrel] theorem emptyArr_rel {st : EStore} : ArrRel DenE st #[] #[] := .nil

@[simrel] theorem singleArr_rel {st : EStore} {a : EIdx} {b : Expr} (h : DenE st a b) :
    ArrRel DenE st #[a] #[b] := .cons h .nil

@[sim] theorem abstract1Fast_sim (hs : CRel env fe s cs) {e : EIdx} {e' : Expr}
    (he : DenE s.store e e') (d : Nat) :
    Sim env fe DenE s cs (abstract1Fast coreWalkFuel e d 0) (pure (e'.abstract1 d)) :=
  .of_triple (ExprOps.abstract1Fast_spec Core.fvarBSpec coreWalkFuel s e d 0 hs.state
      (by rw [he]; rfl)) hs
    fun _ _ ⟨h1, h2, h3, h4, _, h5⟩ => ⟨h1, h2, h3, h4, h5 _ he⟩

@[sim] theorem abstractRangeFast_sim (hs : CRel env fe s cs) {e : EIdx} {e' : Expr}
    (he : DenE s.store e e') (d k : Nat) :
    Sim env fe DenE s cs (abstractRangeFast coreWalkFuel e d k 0) (pure (e'.abstractRange d k)) :=
  .of_triple (ExprOps.abstractRangeFast_spec Core.fvarBSpec coreWalkFuel s e d k 0 hs.state
      (by rw [he]; rfl)) hs
    fun _ _ ⟨h1, h2, h3, h4, _, h5⟩ => ⟨h1, h2, h3, h4, h5 _ he⟩

theorem headAndArgs_rd (hs : CRel env fe s cs) {h : EIdx} {e : Expr} (hd : DenE s.store h e) :
    Rd s (headAndArgs h) (fun r => DenE s.store r.1 e.getAppFn ∧
      ListRel DenE s.store r.2.toList e.getAppArgs) :=
  .of_triple (headAndArgs_spec s h e hs.state hd) fun _ h => ⟨h.1, denEs_iff.mpr h.2⟩

@[sim] theorem constTyAt_ci_sim (hs : CRel env fe s cs) {ci : IConstantInfo} {ci' : ConstantInfo}
    {us : LsIdx} {ls : List Level} {nm : ConLeche.Name} (hc : DenCI s.store ci ci')
    (hf : env.find? nm = some ci') (hus : DenLs s.store us ls) :
    Sim env fe DenE s cs (constTyAt ci.toConstantVal us)
      (pure (ci'.toConstantVal.type.instantiateLevelParams ci'.toConstantVal.levelParams ls)) :=
  constTyAt_sim hs hc.toCV hf rfl hus

/-! ## Interning -/

@[sim] theorem internFVar_sim (hs : CRel env fe s cs) {t : EIdx} {t' : Expr} (ht : DenE s.store t t')
    (k : Nat) : Sim env fe DenE s cs (internE (.fvar k t)) (pure (.fvar k t')) :=
  internE_sim hs (viewOK_fvar (by rw [ht]; rfl)) fun _ hx => by
    simp only [denoteEView, show denoteE _ _ = _ from hx.expr _ _ ht, Option.map_some]

@[sim] theorem internFVarE_sim (hs : CRel env fe s cs) {t : EIdx} {t' : Expr}
    (ht : DenE s.store t t') (k : Nat) :
    Sim env fe DenE s cs (internFVarE k t) (pure (.fvar k t')) := internFVar_sim hs ht k

@[sim] theorem internSort_sim (hs : CRel env fe s cs) {u : LIdx} {u' : Level}
    (hu : DenL s.store u u') : Sim env fe DenE s cs (internE (.sort u)) (pure (.sort u')) :=
  internE_sim hs (viewOK_sort (lview_isSome (by rw [hu]; rfl))) fun _ hx => by
    simp only [denoteEView, show denoteL _ _ = _ from denoteL_ext hu hx, Option.map_some]

@[sim] theorem internSortE_sim (hs : CRel env fe s cs) {u : LIdx} {u' : Level}
    (hu : DenL s.store u u') : Sim env fe DenE s cs (internSortE u) (pure (.sort u')) :=
  internSort_sim hs hu

@[sim] theorem internForallEE_sim (hs : CRel env fe s cs) {t b : EIdx} {t' b' : Expr}
    (ht : DenE s.store t t') (hb : DenE s.store b b') :
    Sim env fe DenE s cs (internForallEE t b) (pure (.forallE t' b')) :=
  .of_triple (internForallEE_spec s t b hs.state.wf (by rw [ht]; rfl) (by rw [hb]; rfl)) hs
    fun _ _ ⟨h1, h2, _, _, _, h6, h7, _, h9⟩ => ⟨⟨h1⟩, h2, h6, h7, by
      rw [DenE, h9]; simp only [denoteEView, show denoteE _ _ = _ from h2.expr _ _ ht,
        show denoteE _ _ = _ from h2.expr _ _ hb, opt2]⟩

theorem internLNode_sim (hs : CRel env fe s cs) {v : LNodeView} {u : Level}
    (hv : s.store.ls.ViewOK v) (h : ∀ st, Ext s.store st → denoteLView st.ls v = some u) :
    Sim env fe DenL s cs (internLNode v) (pure u) :=
  .of_triple (internLNode_spec s v hs.state.wf hv) hs
    fun _ _ ⟨h1, h2, _, _, _, _, h7, h8, _, h10⟩ => ⟨⟨h1⟩, h2, h7, h8, h10.trans (h _ h2)⟩

@[sim] theorem internImax_sim (hs : CRel env fe s cs) {u v : LIdx} {u' v' : Level}
    (hu : DenL s.store u u') (hv : DenL s.store v v') :
    Sim env fe DenL s cs (internLNode (.imax u v)) (pure (.imax u' v')) :=
  internLNode_sim hs (lviewOK_imax (by rw [hu]; rfl) (by rw [hv]; rfl)) fun _ hx => by
    simp only [denoteLView, show denoteL _ _ = _ from denoteL_ext hu hx,
      show denoteL _ _ = _ from denoteL_ext hv hx, opt2]

@[sim] theorem internSucc_sim (hs : CRel env fe s cs) {u : LIdx} {u' : Level}
    (hu : DenL s.store u u') :
    Sim env fe DenL s cs (internLNode (.succ u)) (pure (.succ u')) :=
  internLNode_sim hs ⟨by
      intro c hc; simp only [LNodeView.lchildren, List.mem_cons, List.not_mem_nil, or_false] at hc
      subst hc; exact lview_isSome (by rw [hu]; rfl),
    by intro c hc; simp [LNodeView.nchildren] at hc⟩ fun _ hx => by
    simp only [denoteLView, show denoteL _ _ = _ from denoteL_ext hu hx, Option.map_some]

@[sim] theorem internLamE_sim (hs : CRel env fe s cs) {t b : EIdx} {t' b' : Expr}
    (ht : DenE s.store t t') (hb : DenE s.store b b') :
    Sim env fe DenE s cs (internLamE t b) (pure (.lam t' b')) :=
  .of_triple (internLamE_spec s t b hs.state.wf (by rw [ht]; rfl) (by rw [hb]; rfl)) hs
    fun _ _ ⟨h1, h2, _, _, _, h6, h7, _, h9⟩ => ⟨⟨h1⟩, h2, h6, h7, by
      rw [DenE, h9]; simp only [denoteEView, show denoteE _ _ = _ from h2.expr _ _ ht,
        show denoteE _ _ = _ from h2.expr _ _ hb, opt2]⟩

end ConRon.Bridge.Core
