/-
# `ConRon.Bridge.Core.Sim.Steps` — the steps `sim` knows

The readers, the operations of the `StateOK` tier (each one line from its triple
in `Bridge/ExprOps/**`), and the twin's caches of pure functions, against
con-leche's terms.
-/
module

public import ConRon.Bridge.Core.Sim.Tactic
import ConRon.Bridge.Core.Walks.Cached
import ConRon.Bridge.Core.Walks.Spine
import ConRon.Bridge.ExprOps.Spine
import ConRon.Bridge.ExprOps.Owed
import ConRon.Bridge.ExprOps.Prefix
import ConRon.Bridge.ExprOps.Ranges
import ConRon.Bridge.Core.Walks.Proj
import ConRon.Bridge.Pers
import ConRon.Bridge.Specs
import ConRon.Bridge.SpecsL
import ConLeche.Verify.Cached.DiscC3
import ConLeche.Verify.Cached.OpsC
public import ConLeche.Verify.EnvBound

public section

namespace ConRon.Bridge.Core

set_option autoImplicit false

open ConLeche ConRon.Arena ConRon.Bridge Std.WP
open scoped Lean.Order

variable {env : Env} {fe : IFEnv} {s : AState} {cs : Cached.CState}

/-! ## Normalisation -/

attribute [sim_simp] pure_bind bind_assoc ite_true ite_false Bool.false_eq_true decide_true decide_false
  decide_eq_true_eq
  beq_self_eq_true ConLeche.mkFEnv_find? ConLeche.mkFEnv_findTable? Bool.not_true Bool.not_false
  Expr.getAppArgsC_spec Expr.instantiateListC_spec Expr.instSpineC_spec Expr.instantiate1C_spec
  List.map_nil List.map_cons Function.comp_def Array.size_push Array.size_empty
  Expr.instLevelParams_spec

@[sim_simp] theorem pure_ite {α : Type} {p : Prop} [Decidable p] (a b : α) :
    (pure (if p then a else b) : Cached.CheckCM α) = if p then pure a else pure b := by
  split <;> rfl
@[sim_simp] theorem findProj?_eq (fe : IFEnv) (T : NIdx) (i : Nat) : fe.findProj? T i =
    match fe.findTable? T with
    | some tbl => if i < tbl.numFields then some (tbl.entry i) else none
    | none => none := rfl
@[sim_simp] theorem tag_bne {k : IdxKind} (h : Idx k) (t : UInt32) :
    (h.tag != t) = !(h.tag == t) := rfl
@[sim_simp] theorem mkAppNM_eq (f : Expr) (as : List Expr) :
    Cached.mkAppNM f as = pure (Expr.mkAppN f as) := rfl
@[sim_simp] theorem mkFEnv_find?_fun : (mkFEnv env).find? = env.find? :=
  funext fun _ => mkFEnv_find? ..
@[sim_simp] theorem mkFEnv_findTable?_fun : (mkFEnv env).findTable? = env.findTable? :=
  funext fun _ => mkFEnv_findTable? ..
@[sim_simp] theorem instListRevM_eq (e : Expr) (vs : Array Expr) (d : Nat) :
    Cached.instListRevM e vs d = pure (e.instantiateRev vs d) := rfl
@[sim_simp] theorem inst1M_eq (e v : Expr) (d : Nat) :
    Cached.inst1M e v d = pure (e.instantiate1 v d) := by rw [← Expr.instantiate1C_spec]; rfl
@[sim_simp] theorem instSpineM_eq (as : List Expr) (t : Nat) (e : Expr) :
    Cached.instSpineM as t e = pure (e.instSpine as t) := by rw [← Expr.instSpineC_spec]; rfl
@[sim_simp] theorem substLevelTreesM_eq (ks : List ConLeche.Name) (us ls : List Level) :
    Cached.substLevelTreesM ks us ls = pure (ls.map (Level.subst ks us)) := rfl
@[sim_simp] theorem piResidualM_eq (e : Expr) (as : List Expr) :
    Cached.piResidualM e as = pure (ConLeche.piResidual e as) := by
  have h := Expr.piResidual_spec (e := e) (args := as)
  revert h
  show Expr.OptEr _ _ → (pure _ : Cached.CheckCM _) = _
  cases Expr.piResidual e as <;> cases ConLeche.piResidual e as <;> simp +contextual [Expr.OptEr]
@[sim_simp] theorem certAtI_eq (mode : CheckMode) (c : Cached.CheckCM Bool) :
    Cached.certAtI mode c = if mode.verifiedChecks then c else pure true := rfl
@[sim_simp] theorem toConstantVal_ctor (cv : ConstantVal) (nP nF : Nat) (T : ConLeche.Name) :
    (ConstantInfo.ctorInfo cv nP nF T).toConstantVal = cv := rfl
@[sim_simp] theorem instLevelParamsM_eq (ks : List ConLeche.Name) (us : List Level) (e : Expr) :
    Cached.instLevelParamsM ks us e = pure (e.instantiateLevelParams ks us) := by
  rw [← Expr.instLevelParams_spec]; rfl

theorem DenCV.len {st : EStore} {c : IConstantVal} {c' : ConstantVal} (h : DenCV st c c') :
    c.levelParams.length = c'.levelParams.length := h.lps.length

theorem DenCI.len {st : EStore} {c : IConstantInfo} {c' : ConstantInfo} (h : DenCI st c c') :
    c.toConstantVal.levelParams.length = c'.toConstantVal.levelParams.length := h.toCV.lps.length

/-- con-leche: none — handles of level lists are equal exactly where the lists are. -/
theorem DenLs.beq_eq (hs : CRel env fe s cs) {a b : LsIdx} {x y : List Level}
    (ha : DenLs s.store a x) (hb : DenLs s.store b y) : (a == b) = (x == y) :=
  ExprOps.lsidx_beq_denote hs.state.wf ha hb

theorem DenLs.eq_iff (hs : CRel env fe s cs) {a b : LsIdx} {x y : List Level}
    (ha : DenLs s.store a x) (hb : DenLs s.store b y) : a = b ↔ x = y := by
  have := DenLs.beq_eq hs ha hb
  rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq] at this; exact this

attribute [sim_grind →] DenN.eq_iff DenNs.eq_iff DenLs.eq_iff

attribute [sim_grind →] DenCI.len ListRel.length ArrRel.size DenCV.len DenRule.nfields DenTbl.numParams
  DenTbl.numFields DenTbl.ctor DenCV.lps DenCaps.eta DenCaps.nparams DenCaps.nIdx DenCaps.neverZero
attribute [simrel] DenCV.name DenCV.lps DenCV.type DenRule.ctor DenRule.rhs DenRule.fire DenTbl.ctor

/-! ## Reading the store -/

theorem view_rd (hs : CRel env fe s cs) {h : EIdx} {e : Expr} (hd : DenE s.store h e) :
    Rd s (view h) (fun v => ViewRel s.store v e) :=
  .of_triple (view_spec s h) fun _ hv => .of_view hs hd hv

/-! The projections of `view` that the twin reads after a tag test. -/

theorem viewConst_of_view {st : EStore} {i : EIdx} {n : NIdx} {us : LsIdx}
    (h : st.view i = some (.const n us)) : st.viewConst i = some (n, us) := by
  have key : ∀ t : ETables, t.get i = some (.const n us) → t.getConst i = some (n, us) := by
    intro t h
    simp only [ETables.get] at h
    repeat' split at h
    all_goals simp_all [ETables.getConst, Option.map_eq_some_iff]
  simp only [EStore.view, EStore.viewConst, EStore.persGetConst] at h ⊢
  repeat' split at h
  all_goals simp_all

theorem viewSort_of_view {st : EStore} {i : EIdx} {u : LIdx}
    (h : st.view i = some (.sort u)) : st.viewSort i = some u := by
  have key : ∀ t : ETables, t.get i = some (.sort u) → t.getSort i = some u := by
    intro t h
    simp only [ETables.get] at h
    repeat' split at h
    all_goals simp_all [ETables.getSort, Option.map_eq_some_iff]
  simp only [EStore.view, EStore.viewSort, EStore.persGetSort] at h ⊢
  repeat' split at h
  all_goals simp_all

theorem viewConst_rd (hs : CRel env fe s cs) {h : EIdx} {n : ConLeche.Name} {us : List Level}
    (hd : DenE s.store h (.const n us)) : Rd s (viewConst h)
      (fun r => ∃ n' us', r = some (n', us') ∧ DenN s.store n' n ∧ DenLs s.store us' us) := by
  intro r s' hr; cases hr
  refine ⟨rfl, ?_⟩
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (view_isSome_of_denote hd)
  have h1 := ViewRel.of_view hs hd hv
  cases h1 with
  | const h1 h2 => exact ⟨_, _, viewConst_of_view hv, h1, h2⟩

theorem viewSort_rd (hs : CRel env fe s cs) {h : EIdx} {u : Level}
    (hd : DenE s.store h (.sort u)) : Rd s (viewSort h)
      (fun r => ∃ u', r = some u' ∧ DenL s.store u' u) := by
  intro r s' hr; cases hr
  refine ⟨rfl, ?_⟩
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (view_isSome_of_denote hd)
  have h1 := ViewRel.of_view hs hd hv
  cases h1 with
  | sort h1 => exact ⟨_, viewSort_of_view hv, h1⟩

theorem viewForallE_rd (hs : CRel env fe s cs) {h : EIdx} {t b : Expr}
    (hd : DenE s.store h (.forallE t b)) : Rd s (viewBind h)
      (fun r => ∃ t' b', r = some (t', b') ∧ DenE s.store t' t ∧ DenE s.store b' b) := by
  intro r s' hr; cases hr
  refine ⟨rfl, ?_⟩
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (view_isSome_of_denote hd)
  have h1 := ViewRel.of_view hs hd hv
  cases h1 with
  | forallE h1 h2 => exact ⟨_, _, viewBind_of_view hv (.inr rfl), h1, h2⟩

theorem viewLs_rd {h : LsIdx} {us : List Level} (hd : DenLs s.store h us) :
    Rd s (viewLs h) (fun v => ListRel DenL s.store v us) :=
  .of_triple (viewLs_spec s h) fun v hv => by
    simp only [DenLs, denoteLs, hv] at hd
    exact denLL_iff.mpr hd

theorem viewLsLen_rd {h : LsIdx} {us : List Level} (hd : DenLs s.store h us) :
    Rd s (viewLsLen h) (fun v => v = some us.length) := by
  intro r s' hr; cases hr; exact ⟨rfl, Core.viewLen_of_denoteLs hd⟩

theorem getAppFn_rd (fuel : Nat) (hs : CRel env fe s cs) {h : EIdx} {e : Expr} (hd : DenE s.store h e) :
    Rd s (getAppFn fuel h) (fun r => DenE s.store r e.getAppFn) :=
  .of_triple (ExprOps.getAppFn_spec fuel s h hs.state (by rw [hd]; rfl)) fun _ h => h _ hd

theorem getAppArgs_rd (fuel : Nat) (hs : CRel env fe s cs) {h : EIdx} {e : Expr} (hd : DenE s.store h e) :
    Rd s (getAppArgs fuel h) (fun r => ListRel DenE s.store r e.getAppArgs) :=
  .of_triple (ExprOps.getAppArgs_spec fuel s h hs.state (by rw [hd]; rfl))
    fun _ h => denEs_iff.mpr (h _ hd)

/-- con-leche: ConLeche/Kernel/FEnv.lean FEnv.natLit -/
@[simrel] theorem natLit_rel (hs : CRel env fe s cs) :
    EqV s.store fe.natLit (mkFEnv env).natLit := by
  rw [hs.ienv.natLit_eq hs.state, mkFEnv_natLit]; rfl

attribute [sim] viewConst_rd viewSort_rd viewForallE_rd view_rd viewLs_rd viewLsLen_rd getAppFn_rd getAppArgs_rd

/-! ## Building terms -/

section Build

variable {e' f' v' : Expr} {ks : List NIdx} {ks' : List ConLeche.Name} {us : LsIdx}
  {us' : List Level}

@[sim] theorem mkAppN_sim (hs : CRel env fe s cs) {f : EIdx} {as : List EIdx} {as' : List Expr}
    (hf : DenE s.store f f') (ha : ListRel DenE s.store as as') :
    Sim env fe DenE s cs (mkAppN f as) (pure (Expr.mkAppN f' as')) :=
  .of_triple (ExprOps.mkAppN_spec as s f hs.state (by rw [hf]; rfl)
      (by rw [denEs_iff.mp ha]; rfl)) hs
    fun _ _ ⟨h1, h2, _, h4, h5, h6⟩ => ⟨h1, h2, h4, h5, h6 _ _ hf (denEs_iff.mp ha)⟩

/-- con-leche: none — the relation past a step that moves the readback tables. -/
theorem CRel.ofRead {s' : AState} (h : CRel env fe s cs)
    (hst : StateOK s') (hx : Ext s.store s'.store)
    (hL : ReadLCacheOK s'.caches.readLC s'.store) (hLs : ReadLsCacheOK s'.caches.readLsC s'.store)
    (hN : ReadNCacheOK s'.caches.readNC s'.store)
    (hc : s'.caches = { s.caches with
      readLC := s'.caches.readLC, readNC := s'.caches.readNC, readLsC := s'.caches.readLsC })
    (hp : s'.pins = s.pins) : CRel env fe s' cs where
  checkOK := ⟨hst, ⟨by rw [hc]; exact h.twin.lvlEq.mono hx, by rw [hc]; exact h.twin.lvlsEq.mono hx,
      by rw [hc]; exact h.twin.constTy.mono hx, by rw [hc]; exact h.twin.constVal.mono hx,
      by rw [hc]; exact h.twin.ruleBody.mono hx, hL, hN, hLs,
      by rw [hc]; exact h.twin.knot.mono hx⟩, h.pins.mono hx hp, h.ienv.mono hx⟩
  con := h.con
  maxNat := by rw [hp]; exact h.maxNat

@[sim] theorem instLPFast_sim (hs : CRel env fe s cs) {e : EIdx} (hks : ListRel DenN s.store ks ks')
    (hus : DenLs s.store us us') (he : DenE s.store e e') :
    Sim env fe DenE s cs (instLPFast coreWalkFuel ks us e)
      (pure (e'.instantiateLevelParams ks' us')) := fun _ _ hr =>
  let ⟨h1, h2, h3, h4, h5, h6, h7, _, h9⟩ := run_of_triple
    (ExprOps.instLPFast_spec coreWalkFuel s ks us e _ _ hs.state hs.twin.readN hs.twin.readL
      hs.twin.readLs (denNs_iff.mp hks) hus (by rw [he]; rfl)) hr
  ⟨_, _, rfl, h9 _ he, hs.ofRead h1 h2 h3 h4 h5 h6 h7, h2⟩

@[sim] theorem lamBody_rd (hs : CRel env fe s cs) {e : EIdx} (he : DenE s.store e e') (k : Nat) :
    Rd s (lamBody k e) (fun r => DenE s.store r (e'.lamBody k)) :=
  .of_triple (ExprOps.lamBody_spec k s e hs.state (by rw [he]; rfl)) fun _ h => h _ he

@[sim] theorem dropArgs_rd (hs : CRel env fe s cs) {e : EIdx} (he : DenE s.store e e') (k : Nat) :
    Rd s (dropArgs k e) (fun r => DenE s.store r (e'.dropArgs k)) :=
  .of_triple (ExprOps.dropArgs_spec k s e hs.state (by rw [he]; rfl)) fun _ h => h _ he

@[sim] theorem peelPis_rd (hs : CRel env fe s cs) {e : EIdx} (he : DenE s.store e e') (k : Nat) :
    Rd s (peelPis k e) (fun r => OptRel DenE s.store r (e'.peelPis k)) :=
  .of_triple (Core.peelPis_spec s hs.state.wf k e e' he) fun r h => by
    cases r with
    | none => simp only [denoteEO, Option.some.injEq] at h; rw [← h]; exact .none
    | some r =>
      simp only [denoteEO, Option.map_eq_some_iff] at h
      obtain ⟨x, h1, h2⟩ := h; rw [← h2]; exact .some h1

@[sim] theorem foldPrefixFast_sim (hs : CRel env fe s cs) {r : NIdx} {rn : ConLeche.Name} {e : EIdx}
    (hr : DenN s.store r rn) (hus : DenLs s.store us us') (he : DenE s.store e e') (rP k : Nat) :
    Sim env fe DenE s cs (foldPrefixFast coreWalkFuel r us rP e k)
      (pure (Expr.foldPrefixP rn us' rP e' k)) :=
  .of_triple (ExprOps.foldPrefixFast_spec coreWalkFuel r us rP e k s rn us' hs.state hr hus
      (by rw [he]; rfl)) hs
    fun _ _ ⟨h1, h2, _, h4, h5, _, h7⟩ => ⟨h1, h2, h4, h5, h7 _ he⟩

@[sim] theorem instantiateListFast_sim (hs : CRel env fe s cs) {e : EIdx} {vs : Array EIdx}
    {ws : Array Expr} (he : DenE s.store e e') (hv : ArrRel DenE s.store vs ws) (d : Nat) :
    Sim env fe DenE s cs (instantiateListFast coreWalkFuel e vs d)
      (pure (e'.instantiateRev ws d)) :=
  .of_triple (ExprOps.instantiateListFast_spec coreWalkFuel s e vs d ws.toList.reverse hs.state
      (by rw [ExprOps.InstLVec, List.reverse_reverse]; exact denEs_iff.mp hv) (by rw [he]; rfl)) hs
    fun _ _ ⟨h1, h2, h3, h4, _, h6⟩ => ⟨h1, h2, h3, h4, by
      rw [Expr.instantiateRev_spec]; exact h6 _ he⟩

@[sim] theorem looseBVarsBoundedFast_sim (hs : CRel env fe s cs) {e : EIdx} (he : DenE s.store e e')
    (k : Nat) : Sim env fe EqV s cs (looseBVarsBoundedFast coreWalkFuel k e)
      (pure (e'.looseBVarsBounded k)) :=
  .of_triple (ExprOps.looseBVarsBoundedFast_spec coreWalkFuel k s e hs.state (by rw [he]; rfl)) hs
    fun _ _ ⟨h1, h2, h3, h4⟩ =>
      ⟨⟨by rw [h1]; exact hs.state.wf⟩, by rw [h1]; exact .refl _, h2, h3, h4 _ he⟩

/-- con-leche: none — an interned node. -/
theorem internE_sim (hs : CRel env fe s cs) {v : ENodeView} (hv : s.store.ViewOK v)
    (h : ∀ st', Ext s.store st' → denoteEView st' v = some e') :
    Sim env fe DenE s cs (internE v) (pure e') :=
  .of_triple (internE_spec s v hs.state.wf hv) hs
    fun _ _ ⟨h1, h2, _, _, _, h6, h7, _, h9⟩ => ⟨⟨h1⟩, h2, h6, h7, h9.trans (h _ h2)⟩

@[sim] theorem internLit_sim (hs : CRel env fe s cs) (l : Literal) :
    Sim env fe DenE s cs (internE (.lit l)) (pure (.lit l)) :=
  internE_sim hs viewOK_lit fun _ _ => rfl

@[sim] theorem internApp_sim (hs : CRel env fe s cs) {f a : EIdx} {f' a' : Expr}
    (hf : DenE s.store f f') (ha : DenE s.store a a') :
    Sim env fe DenE s cs (internE (.app f a)) (pure (.app f' a')) :=
  internE_sim hs (viewOK_app (by rw [hf]; rfl) (by rw [ha]; rfl)) fun _ hx => by
    simp only [denoteEView, show denoteE _ _ = _ from hx.expr _ _ hf,
      show denoteE _ _ = _ from hx.expr _ _ ha, opt2]

@[sim] theorem internConst_sim (hs : CRel env fe s cs) {n : NIdx} {n' : ConLeche.Name} {us : LsIdx}
    {us' : List Level} (hn : DenN s.store n n') (hu : DenLs s.store us us') :
    Sim env fe DenE s cs (internE (.const n us)) (pure (.const n' us')) :=
  internE_sim hs (viewOK_const (nview_isSome (by rw [hn]; rfl)) (lsview_isSome (by rw [hu]; rfl)))
    fun _ hx => by
      simp only [denoteEView, show denoteN _ _ = _ from denoteN_ext hn hx,
        show denoteLs _ _ = _ from denoteLs_ext hu hx, opt2]

@[sim] theorem internProj_sim (hs : CRel env fe s cs) {n : NIdx} {n' : ConLeche.Name} {b : EIdx}
    {b' : Expr} (i : Nat) (hn : DenN s.store n n') (hb : DenE s.store b b') :
    Sim env fe DenE s cs (internE (.proj n i b)) (pure (.proj n' i b')) :=
  internE_sim hs (viewOK_proj (nview_isSome (by rw [hn]; rfl)) (by rw [hb]; rfl)) fun _ hx => by
    simp only [denoteEView, show denoteN _ _ = _ from denoteN_ext hn hx,
      show denoteE _ _ = _ from hx.expr _ _ hb, opt2]

theorem internBVar_sim (hs : CRel env fe s cs) (i : Nat) :
    Sim env fe DenE s cs (internE (.bvar i)) (pure (.bvar i)) :=
  internE_sim hs viewOK_bvar fun _ _ => rfl

end Build

/-! ## Levels and names, read back and interned -/

section Levels

/-- con-leche: none — the relation past a readback: the store stands still, one
readback table moves. -/
theorem CRel.ofReadback {s' : AState} (h : CRel env fe s cs) (hst : s'.store = s.store)
    (hp : s'.pins = s.pins)
    (hc : s'.caches = { s.caches with
      readLC := s'.caches.readLC, readNC := s'.caches.readNC, readLsC := s'.caches.readLsC })
    (hL : ReadLCacheOK s'.caches.readLC s'.store) (hLs : ReadLsCacheOK s'.caches.readLsC s'.store)
    (hN : ReadNCacheOK s'.caches.readNC s'.store) : CRel env fe s' cs :=
  h.ofRead ⟨by rw [hst]; exact h.state.wf⟩ (by rw [hst]; exact .refl _) hL hLs hN hc hp

theorem readNamesM_sim (hs : CRel env fe s cs) {ns : List NIdx} {nms : List ConLeche.Name}
    (hn : ListRel DenN s.store ns nms) : Sim env fe EqV s cs (readNamesM ns) (pure nms) :=
    fun _ _ hr =>
  let ⟨h1, _, h3, h4, h5, h6⟩ := run_of_triple (readNamesM_spec s ns hs.twin.readN) hr
  ⟨_, _, rfl, Option.some.inj (h5.symm.trans (denNs_iff.mp hn)),
    hs.ofReadback h1 h3 (by rw [h4]) (by rw [h4, h1]; exact hs.twin.readL)
      (by rw [h4, h1]; exact hs.twin.readLs) h6, by rw [h1]; exact .refl _⟩

theorem readNameM_sim (hs : CRel env fe s cs) {n : NIdx} {nm : ConLeche.Name}
    (hn : DenN s.store n nm) : Sim env fe EqV s cs (readNameM n) (pure nm) := fun _ _ hr =>
  let ⟨h1, _, h3, h4, h5, h6⟩ := run_of_triple (readNameM_spec s n hs.twin.readN) hr
  ⟨_, _, rfl, Option.some.inj (h5.symm.trans hn),
    hs.ofReadback h1 h3 (by rw [h4]) (by rw [h4, h1]; exact hs.twin.readL)
      (by rw [h4, h1]; exact hs.twin.readLs) h6, by rw [h1]; exact .refl _⟩

theorem readLevelM_sim (hs : CRel env fe s cs) {u : LIdx} {u' : Level}
    (hu : DenL s.store u u') : Sim env fe EqV s cs (readLevelM u) (pure u') := fun _ _ hr =>
  let ⟨h1, _, h3, h4, h5, h6⟩ := run_of_triple (readLevelM_spec s u hs.twin.readL) hr
  ⟨_, _, rfl, Option.some.inj (h5.symm.trans hu),
    hs.ofReadback h1 h3 (by rw [h4]) h6 (by rw [h4, h1]; exact hs.twin.readLs)
      (by rw [h4, h1]; exact hs.twin.readN), by rw [h1]; exact .refl _⟩

theorem readLevelsM_sim (hs : CRel env fe s cs) {us : LsIdx} {us' : List Level}
    (hu : DenLs s.store us us') : Sim env fe EqV s cs (readLevelsM us) (pure us') := fun _ _ hr =>
  let ⟨h1, _, h3, h4, h5, h6⟩ := run_of_triple (readLevelsM_spec s us hs.twin.readLs) hr
  ⟨_, _, rfl, Option.some.inj (h5.symm.trans hu),
    hs.ofReadback h1 h3 (by rw [h4]) (by rw [h4, h1]; exact hs.twin.readL) h6
      (by rw [h4, h1]; exact hs.twin.readN), by rw [h1]; exact .refl _⟩

theorem internLevel_sim (hs : CRel env fe s cs) (u : Level) :
    Sim env fe DenL s cs (internLevel u) (pure u) :=
  .of_triple (internLevel_spec s u hs.state.wf) hs
    fun _ _ ⟨h1, h2, _, _, _, _, h7, h8, h9⟩ => ⟨⟨h1⟩, h2, h7, h8, h9⟩

theorem internLsNode_sim (hs : CRel env fe s cs) {us : List LIdx} {us' : List Level}
    (hu : ListRel DenL s.store us us') : Sim env fe DenLs s cs (internLsNode us) (pure us') :=
  .of_triple (internLsNode_spec s us hs.state.wf (lsViewOK_of_denoteLList _ _ (denLL_iff.mp hu))) hs
    fun _ _ ⟨h1, h2, _, _, _, _, h7, h8, _, h10⟩ => ⟨⟨h1⟩, h2, h7, h8, by
      rw [DenLs, h10]; exact denLL_iff.mp (RelMono.mono h2 hu)⟩

attribute [sim] readNamesM_sim readNameM_sim readLevelM_sim readLevelsM_sim internLevel_sim
  internLsNode_sim

end Levels

/-! ## The memos of pure functions

Neither side's table is related to the other's: each is correct for itself
(`TwinPure`, `ConPure`), so a hit and a miss give the same answer. -/

section PureMemo

variable {α β : Type} {dv : EStore → α → β → Prop}

/-- con-leche: none — a memo of the twin's over a pure function of con-leche's. -/
theorem pureMemo_sim {tm m : AM α} {v : β} {look : Option α} {upd : AState → α → AState}
    (thit : ∀ x, look = some x → tm s = .ok (x, s))
    (tmiss : look = none → tm s = (m >>= fun x => (modify (upd · x) : AM Unit) >>= fun _ => pure x) s)
    (hs : CRel env fe s cs) (hhit : ∀ x, look = some x → dv s.store x v)
    (hbody : Sim env fe dv s cs m (pure v))
    (hupd : ∀ x s', dv s'.store x v → CRel env fe s' cs → Ext s.store s'.store →
      (upd s' x).store = s'.store ∧ CRel env fe (upd s' x) cs) :
    Sim env fe dv s cs tm (pure v) := by
  cases h : look with
  | some x => intro r s' hr; rw [thit x h] at hr; cases hr; exact ⟨v, cs, rfl, hhit _ h, hs, .refl _⟩
  | none =>
    intro r s' hr
    rw [tmiss h] at hr
    refine Sim.twin (dw := dv) hbody (fun a s₁ ha hs₁ hx => ?_) r s' hr
    obtain ⟨h1, h2⟩ := hupd a s₁ ha hs₁ hx
    intro r s' hr; cases hr
    exact ⟨v, cs, rfl, by rw [h1]; exact ha, h2, by rw [h1]; exact .refl _⟩

/-- con-leche: none — the probes of a twin memo compute. -/
macro "twin_probe" : tactic => `(tactic| (intros; simp_all only [bind, StateT.bind, Except.bind, get,
  getThe, MonadStateOf.get, StateT.get, Pure.pure, Except.pure, modify, modifyGet,
  MonadStateOf.modifyGet, StateT.modifyGet, set, StateT.set, StateT.pure] <;> rfl))

theorem constTyAt_sim (hs : CRel env fe s cs) {cv : IConstantVal} {us : LsIdx}
    {ls : List Level} {nm : ConLeche.Name} {ci : ConstantInfo} {cv' : ConstantVal}
    (hcv : DenCV s.store cv cv') (hf : env.find? nm = some ci) (hci : ci.toConstantVal = cv')
    (hus : DenLs s.store us ls) :
    Sim env fe DenE s cs (constTyAt cv us)
      (pure (cv'.type.instantiateLevelParams cv'.levelParams ls)) := by
  subst hci
  have hn : DenN s.store cv.name nm := Core.env_find_name hf ▸ hcv.name
  refine pureMemo_sim (look := s.caches.constTyC[(cv.name, us)]?)
    (m := instLPFast coreWalkFuel cv.levelParams us cv.type)
    (upd := fun s r => { s with caches := { s.caches with
      constTyC := s.caches.constTyC.insert (cv.name, us) r } })
    ?_ ?_ hs (fun x hx => ?_) (instLPFast_sim hs hcv.lps hus hcv.type) fun x s' hx hs' h => ⟨rfl, ?_⟩
  · unfold constTyAt; twin_probe
  · unfold constTyAt; twin_probe
  · obtain ⟨nm', ls', ci', h1, h2, h3, h4⟩ := hs.twin.constTy _ _ hx
    obtain rfl := Option.some.inj (h1.symm.trans hn)
    obtain rfl := Option.some.inj (h2.symm.trans hus)
    obtain rfl := Option.some.inj (h3.symm.trans hf)
    exact h4
  · exact hs'.setTwin { hs'.twin with
      constTy := Core.ConstTyCacheOK.insert hs'.twin.constTy (RelMono.mono h hn : DenN _ _ _)
        (RelMono.mono h hus : DenLs _ _ _) hf hx }

@[sim] theorem constTyAt_ctor_sim (hs : CRel env fe s cs) {cv : IConstantVal} {us : LsIdx}
    {ls : List Level} {nm T : ConLeche.Name} {cv' : ConstantVal} {nP nF : Nat}
    (hcv : DenCV s.store cv cv') (hf : env.find? nm = some (.ctorInfo cv' nP nF T))
    (hus : DenLs s.store us ls) : Sim env fe DenE s cs (constTyAt cv us)
      (pure (cv'.type.instantiateLevelParams cv'.levelParams ls)) :=
  constTyAt_sim hs hcv hf rfl hus

@[sim] theorem constValAt_sim (hs : CRel env fe s cs) {n : NIdx} {lps : List NIdx} {value : EIdx}
    {us : LsIdx} {ls : List Level} {nm : ConLeche.Name} {cv : ConstantVal} {val : Expr}
    {hint : ReducibilityHint} (hf : env.find? nm = some (.defnInfo cv val hint))
    (hn : DenN s.store n nm) (hlps : ListRel DenN s.store lps cv.levelParams)
    (hv : DenE s.store value val) (hus : DenLs s.store us ls) :
    Sim env fe DenE s cs (constValAt n lps value us)
      (pure (val.instantiateLevelParams cv.levelParams ls)) := by
  refine pureMemo_sim (look := s.caches.constValC[(n, us)]?)
    (m := instLPFast coreWalkFuel lps us value)
    (upd := fun s r => { s with caches := { s.caches with
      constValC := s.caches.constValC.insert (n, us) r } })
    ?_ ?_ hs (fun x hx => ?_) (instLPFast_sim hs hlps hus hv) fun x s' hx hs' h => ⟨rfl, ?_⟩
  · unfold constValAt; twin_probe
  · unfold constValAt; twin_probe
  · obtain ⟨nm', ls', cv', val', hint', h1, h2, h3, h4⟩ := hs.twin.constVal _ _ hx
    obtain rfl := Option.some.inj (h1.symm.trans hn)
    obtain rfl := Option.some.inj (h2.symm.trans hus)
    cases h3.symm.trans hf
    exact h4
  · exact hs'.setTwin { hs'.twin with
      constVal := Core.ConstValCacheOK.insert hs'.twin.constVal (RelMono.mono h hn : DenN _ _ _)
        (RelMono.mono h hus : DenLs _ _ _) hf hx }

@[sim] theorem ruleBodyAt_sim (hs : CRel env fe s cs) {c j : NIdx} {lps : List NIdx} {rhs : EIdx}
    {rP nf : Nat} {us : LsIdx} {ls : List Level} {cn jn : ConLeche.Name} {cv : ConstantVal}
    {mI : Nat} {isK : Bool} {rules : List RecRule} {rl : RecRule}
    (hf : env.find? cn = some (.recInfo cv mI rP isK rules))
    (hrl : rules.find? (fun r => r.ctor == jn) = some rl) (hnf : nf = rl.nfields)
    (hc : DenN s.store c cn) (hj : DenN s.store j jn) (hlps : ListRel DenN s.store lps cv.levelParams)
    (hr : DenE s.store rhs rl.rhs) (hus : DenLs s.store us ls) :
    Sim env fe DenE s cs (ruleBodyAt c j lps rhs rP nf us)
      (pure (rl.foldedBody cn cv.levelParams ls rP)) := by
  subst hnf
  refine pureMemo_sim (look := s.caches.ruleBodyC[(c, j, us)]?)
    (m := do let body ← lamBody (rP + rl.nfields) rhs
             let b ← instLPFast coreWalkFuel lps us body
             foldPrefixFast coreWalkFuel c us rP b rl.nfields)
    (upd := fun s r => { s with caches := { s.caches with
      ruleBodyC := s.caches.ruleBodyC.insert (c, j, us) r } })
    ?_ ?_ hs (fun x hx => ?_) (by unfold RecRule.foldedBody; sim) fun x s' hx hs' h => ⟨rfl, ?_⟩
  · unfold ruleBodyAt; twin_probe
  · intro h; unfold ruleBodyAt; simp only [bind_assoc]; twin_probe
  · obtain ⟨cn', jn', ls', cv', mi, rp, k, rs, rl', h1, h2, h3, h4, h5, h6⟩ := hs.twin.ruleBody _ _ hx
    obtain rfl := Option.some.inj (h1.symm.trans hc)
    obtain rfl := Option.some.inj (h2.symm.trans hj)
    obtain rfl := Option.some.inj (h3.symm.trans hus)
    cases h4.symm.trans hf
    cases h5.symm.trans hrl
    exact h6
  · exact hs'.setTwin { hs'.twin with
      ruleBody := Core.RuleBodyCacheOK.insert hs'.twin.ruleBody (RelMono.mono h hc : DenN _ _ _)
        (RelMono.mono h hj : DenN _ _ _) (RelMono.mono h hus : DenLs _ _ _) hf hrl hx }

/-- con-leche: none — the relation past a change of con-leche's pure tables. -/
theorem CRel.setCon {cs' : Cached.CState} (h : CRel env fe s cs) (hc : ConPure env cs')
    (hm : cs'.modeMemos = cs.modeMemos) (he : cs'.eagerMemos = cs.eagerMemos)
    (hx : cs'.maxNatSize = cs.maxNatSize) : CRel env fe s cs' :=
  have t := h.twin
  ⟨⟨h.state, ⟨t.lvlEq, t.lvlsEq, t.constTy, t.constVal, t.ruleBody, t.readL, t.readN, t.readLs,
      ⟨by rw [hm]; exact h.plain, by rw [he]; exact h.eager,
        (congrArg Cached.ModeMemos.loops hm).trans h.loops, by rw [he]; exact h.eagerLoops⟩⟩,
    h.pins, h.ienv⟩, hc, by rw [hx]; exact h.maxNat⟩

/-- con-leche: none — a memo of con-leche's over a pure function. -/
theorem Cn.memo {β : Type} {c : Cached.CheckCM β} {look : Option β} {b : β} {cs₁ : Cached.CState}
    (hhit : ∀ x, look = some x → x = b ∧ c cs = .ok (x, cs))
    (hmiss : look = none → c cs = .ok (b, cs₁) ∧ CRel env fe s cs₁)
    (hs : CRel env fe s cs) : Cn env fe s cs c b := by
  cases h : look with
  | some x => obtain ⟨rfl, h1⟩ := hhit x h; exact ⟨cs, h1, hs⟩
  | none => exact ⟨cs₁, hmiss h⟩

end PureMemo

/-! ### con-leche's -/

section ConMemo

/-- con-leche: none — the probes of a memo of con-leche's compute. -/
macro "con_probe" : tactic => `(tactic| (intros; simp_all [bind, StateT.bind, Except.bind, modifyGet,
  MonadStateOf.modifyGet, StateT.modifyGet, modify, Pure.pure, Except.pure, StateT.pure] <;> rfl))

/-- con-leche: none — the entry an insert adds. -/
theorem getElem?_insert_inv {K V : Type} [BEq K] [LawfulBEq K] [Hashable K] [LawfulHashable K]
    {t : Std.HashMap K V} {k k' : K} {v v' : V} (h : (t.insert k v)[k']? = some v') :
    (k' = k ∧ v' = v) ∨ t[k']? = some v' := by
  rw [Std.HashMap.getElem?_insert] at h
  split at h
  · rename_i hb; cases h; exact .inl ⟨(eq_of_beq hb).symm, rfl⟩
  · exact .inr h

@[sim] theorem constTyAtM_cn (hs : CRel env fe s cs) {n₀ nm : ConLeche.Name} {ls : List Level}
    {ci : ConstantInfo} (hf : env.find? nm = some ci) :
    Cn env fe s cs (Cached.constTyAtM (mkFEnv env) n₀ nm ls)
      (ci.toConstantVal.type.instantiateLevelParams ci.toConstantVal.levelParams ls) := by
  refine Cn.memo (look := cs.constTyAt[(nm, ls)]?) (cs₁ := { cs with
    constTyAt := cs.constTyAt.insert (nm, ls)
      (ci.toConstantVal.type.instantiateLevelParams ci.toConstantVal.levelParams ls) })
    (fun x h => ?_) (fun h => ⟨?_, hs.setCon { hs.con with constTy := fun n us i hi => ?_ } rfl rfl rfl⟩) hs
  · obtain ⟨ci', h1, rfl⟩ := hs.con.constTy _ _ _ h
    cases h1.symm.trans hf
    refine ⟨rfl, ?_⟩; unfold Cached.constTyAtM; con_probe
  · unfold Cached.constTyAtM; simp only [instLevelParamsM_eq, mkFEnv_find?]; con_probe
  · rcases getElem?_insert_inv hi with ⟨h, rfl⟩ | h
    · cases h; exact ⟨ci, hf, rfl⟩
    · exact hs.con.constTy n us i h

@[sim] theorem constValAtM_cn (hs : CRel env fe s cs) {n₀ nm : ConLeche.Name} {ls : List Level}
    {cv : ConstantVal} {val : Expr} {hint : ReducibilityHint}
    (hf : env.find? nm = some (.defnInfo cv val hint)) :
    Cn env fe s cs (Cached.constValAtM (mkFEnv env) n₀ nm ls)
      (val.instantiateLevelParams cv.levelParams ls) := by
  refine Cn.memo (look := cs.constValAt[(nm, ls)]?) (cs₁ := { cs with
    constValAt := cs.constValAt.insert (nm, ls) (val.instantiateLevelParams cv.levelParams ls) })
    (fun x h => ?_) (fun h => ⟨?_, hs.setCon { hs.con with constVal := fun n us i hi => ?_ } rfl rfl rfl⟩) hs
  · obtain ⟨_, _, _, h1, rfl⟩ := hs.con.constVal _ _ _ h
    cases h1.symm.trans hf
    refine ⟨rfl, ?_⟩; unfold Cached.constValAtM; con_probe
  · unfold Cached.constValAtM; simp only [instLevelParamsM_eq, mkFEnv_find?]; con_probe
  · rcases getElem?_insert_inv hi with ⟨h, rfl⟩ | h
    · cases h; exact ⟨cv, val, hint, hf, rfl⟩
    · exact hs.con.constVal n us i h

@[sim] theorem ruleBodyAtM_cn (hs : CRel env fe s cs) {c₀ j₀ c j : ConLeche.Name} {ls : List Level}
    {cv : ConstantVal} {mI rP : Nat} {isK : Bool} {rules : List RecRule} {rl : RecRule}
    (hf : env.find? c = some (.recInfo cv mI rP isK rules))
    (hrl : rules.find? (fun r => r.ctor == j) = some rl) :
    Cn env fe s cs (Cached.ruleBodyAtM (mkFEnv env) c₀ j₀ c j ls)
      (rl.foldedBody c cv.levelParams ls rP) := by
  refine Cn.memo (look := cs.ruleBodyAt[(c, j, ls)]?) (cs₁ := { cs with
    ruleBodyAt := cs.ruleBodyAt.insert (c, j, ls) (rl.foldedBody c cv.levelParams ls rP) })
    (fun x h => ?_) (fun h => ⟨?_, hs.setCon { hs.con with ruleBody := fun c' j' us i hi => ?_ } rfl rfl rfl⟩) hs
  · obtain ⟨_, _, _, _, _, _, h1, h2, rfl⟩ := hs.con.ruleBody _ _ _ _ h
    cases h1.symm.trans hf
    cases h2.symm.trans hrl
    refine ⟨rfl, ?_⟩; unfold Cached.ruleBodyAtM; con_probe
  · unfold Cached.ruleBodyAtM
    simp only [instLevelParamsM_eq, mkFEnv_find?, Expr.foldPrefixC_eqP]
    unfold RecRule.foldedBody
    con_probe
  · rcases getElem?_insert_inv hi with ⟨h, rfl⟩ | h
    · cases h; exact ⟨cv, mI, rP, isK, rules, rl, hf, hrl, rfl⟩
    · exact hs.con.ruleBody c' j' us i h

/-! ### The loops' state, which is empty -/

variable (hs : CRel env fe s cs)
include hs

theorem hasSpecsM_cn : Cn env fe s cs Cached.hasSpecsM false :=
  ⟨cs, by show Except.ok (_, _) = _; rw [hs.loops]; rfl, hs⟩

@[sim] theorem isHotM_cn (at' : Cached.CoreAt) : Cn env fe s cs (Cached.isHotM at') false := by
  unfold Cached.isHotM; split
  · exact hasSpecsM_cn hs
  · exact ⟨cs, rfl, hs⟩

theorem ifHypsM_cn {α : Type} (x : Unit → Cached.CheckCM (Option α)) :
    Cn env fe s cs (Cached.ifHypsM x) none :=
  ⟨cs, by
    show (if cs.loops.hyps.isEmpty then Pure.pure none else x ()) cs = _
    rw [hs.loops, show ({ enabled := false } : Cached.LoopState).hyps.isEmpty = true from
      Std.HashMap.isEmpty_emptyWithCapacity]; rfl, hs⟩

@[sim] theorem markHypsM_cn (c : ConLeche.Name) (e : Expr) :
    Cn env fe s cs (Cached.markHypsM c e) () :=
  ⟨cs, by
    show (if cs.loops.enabled then Cached.markHypsGo c e else Pure.pure ()) cs = _
    rw [hs.loops]; rfl, hs⟩

@[sim] theorem maxNatSizeM_cn : Cn env fe s cs Cached.maxNatSizeM s.pins.maxNatSize :=
  ⟨cs, by rw [hs.maxNat]; rfl, hs⟩

end ConMemo

end ConRon.Bridge.Core
