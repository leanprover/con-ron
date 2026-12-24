/-
# `ConRon.Bridge.Core.Certs` — the walks under the ι step

The level and parameter comparands, the comparisons of lists, the certificates of
case 3 and the classification of a major premise, against con-leche's cached
walks, over any two related records of entry points.
-/
module

public import ConRon.Bridge.Core.Whnf
import ConRon.Bridge.ExprOps.Subst
import ConRon.Bridge.ExprOps.Spine
import ConRon.Bridge.ExprOps.Owed
import ConRon.Bridge.ExprOps.Inst1
import ConRon.Bridge.Core.Walks.Cached
import ConLeche.Verify.Cached.DiscC3
import ConLeche.Verify.Level

public section

namespace ConRon.Bridge.Core

set_option autoImplicit false

open ConLeche ConRon.Arena ConRon.Bridge

variable {env : Env} {fe : IFEnv} {s : AState} {cs : Cached.CState} {r : CoreFnsA}
  {rc : Cached.CoreFnsC}

/-! ## Tables and rules -/

@[simrel] theorem findRule_rel (hs : CRel env fe s cs) {cj : NIdx} {cj' : ConLeche.Name}
    (hc : DenN s.store cj cj') {rs : List IRecRule} {rs' : List RecRule}
    (h : ListRel DenRule s.store rs rs') :
    OptRel (fun st r r' => DenRule st r r' ∧ DenN st r.ctor cj') s.store (Arena.findRule rs cj)
      (rs'.find? (fun r' => r'.ctor == cj')) := by
  induction h with
  | nil => exact .none
  | @cons a b as bs h1 _ ih =>
    rw [Arena.findRule, List.find?, DenN.beq_eq hs h1.ctor hc]
    cases hb : b.ctor == cj' with
    | true => exact .some ⟨h1, eq_of_beq hb ▸ h1.ctor⟩
    | false => exact ih

@[simrel] theorem ctorFamily_rel (hs : CRel env fe s cs) {n : NIdx} {nm : ConLeche.Name}
    (hn : DenN s.store n nm) :
    OptRel (fun st p p' => DenCV st p.1 p'.1 ∧ DenCaps st p.2 p'.2) s.store
      (Arena.ctorFamily fe n) (ConLeche.ctorFamily env.find? nm) := by
  unfold Arena.ctorFamily ConLeche.ctorFamily
  have h := find?_rel hs hn
  generalize fe.find? n = a at h ⊢
  generalize env.find? nm = b at h ⊢
  cases h with
  | none => exact .none
  | some h => cases h <;> first | exact .none | exact .some ⟨‹_›, ‹_›⟩

@[simrel] theorem recFireLevelCount_rel {st : EStore} {rl : IRecRule} {rl' : RecRule}
    {lps : List NIdx} {lps' : List ConLeche.Name} (h : DenRule st rl rl')
    (hl : ListRel DenN st lps lps') :
    EqV st (Arena.recFireLevelCount rl lps) (ConLeche.recFireLevelCount rl' lps') := by
  have hf := h.fire
  unfold Arena.recFireLevelCount ConLeche.recFireLevelCount
  generalize rl.fire = f at hf ⊢
  generalize rl'.fire = f' at hf ⊢
  cases hf with
  | plain => exact hl.length
  | nested h _ => exact h.length
  | levels h => exact h.length

@[simrel] theorem iotaNoCert_rel (hs : CRel env fe s cs) {n : NIdx} {nm : ConLeche.Name} (isK : Bool)
    {a b : Nat} (hn : DenN s.store n nm) (hab : EqV s.store a b) :
    EqV s.store (Arena.iotaNoCert fe isK n a) (ConLeche.iotaNoCert env.find? isK nm b) := by
  cases hab
  unfold Arena.iotaNoCert ConLeche.iotaNoCert ConLeche.ctorFamily
  cases isK with
  | true => rfl
  | false =>
    have h := find?_rel hs hn
    generalize fe.find? n = a at h ⊢
    generalize env.find? nm = b at h ⊢
    cases h with
    | none => rfl
    | some h => cases h <;> first | rfl | (rename_i h1 h2; simp [h2.neverZero, h1.len, EqV])

/-! ## Comparands -/

@[sim] theorem substLevelsAt_sim (ks : List ConLeche.Name) (vs : List Level) :
    ∀ {us : List LIdx} {us' : List Level} {s cs}, CRel env fe s cs → ListRel DenL s.store us us' →
      Sim env fe (ListRel DenL) s cs (substLevelsAt ks vs us) (pure (us'.map (Level.subst ks vs)))
  | [], us', s, cs, hs, h => by cases h; rw [substLevelsAt]; sim
  | u :: us, us', s, cs, hs, h => by
    have ih := @substLevelsAt_sim ks vs us
    cases h; rw [substLevelsAt, List.map_cons]; sim

@[sim] theorem substParamLevels_sim (ks : List ConLeche.Name) (vs : List Level) :
    ∀ {ps : List NIdx} {ps' : List ConLeche.Name} {s cs}, CRel env fe s cs →
      ListRel DenN s.store ps ps' →
      Sim env fe (ListRel DenL) s cs (substParamLevels ks vs ps)
        (pure ((ps'.map Level.param).map (Level.subst ks vs)))
  | [], us', s, cs, hs, h => by cases h; rw [substParamLevels]; sim
  | u :: us, us', s, cs, hs, h => by
    have ih := @substParamLevels_sim ks vs us
    cases h; rw [substParamLevels, List.map_cons, List.map_cons]; sim

@[sim] theorem instSpine_sim (hs : CRel env fe s cs) {as : List EIdx} {as' : List Expr} {e : EIdx}
    {e' : Expr} (ha : ListRel DenE s.store as as') (he : DenE s.store e e') (t : Nat) :
    Sim env fe DenE s cs (instSpine coreWalkFuel as t e) (pure (e'.instSpine as' t)) :=
  .of_triple (ExprOps.instSpine_spec coreWalkFuel as s t e hs.state (by rw [he]; rfl)
      (by rw [denEs_iff.mp ha]; rfl)) hs
    fun _ _ ⟨h1, h2, h3, h4, h5⟩ => ⟨h1, h2, h3, h4, h5 _ _ he (denEs_iff.mp ha)⟩

@[sim] theorem instSpinePins_sim {lps : List NIdx} {lps' : List ConLeche.Name} {us : LsIdx}
    {us' : List Level} {as : List EIdx} {as' : List Expr} (rP : Nat) :
    ∀ {ps : List EIdx} {ps' : List Expr} {s cs}, CRel env fe s cs → ListRel DenN s.store lps lps' →
      DenLs s.store us us' → ListRel DenE s.store as as' → ListRel DenE s.store ps ps' →
      Sim env fe (ListRel DenE) s cs (instSpinePins lps us as rP ps)
        (Cached.pinArgsI lps' us' (as'.take rP) (rP - 1) ps')
  | [], _, s, cs, hs, _, _, _, h => by cases h; rw [instSpinePins, Cached.pinArgsI]; sim
  | p :: ps, _, s, cs, hs, h1, h2, h3, h => by
    have ih := @instSpinePins_sim lps lps' us us' as as' rP ps
    cases h; rw [instSpinePins, Cached.pinArgsI]; sim

/-! ## Comparisons -/

@[sim] theorem defEqList_sim (K : KnotRel env fe r rc) (d : Nat) {as : List EIdx} :
    ∀ {bs : List EIdx} {as' bs' : List Expr} {s cs}, CRel env fe s cs →
      ListRel DenE s.store as as' → ListRel DenE s.store bs bs' →
      Sim env fe EqV s cs (Arena.defEqList r fe d as bs) (Cached.defEqListI rc d as' bs') := by
  induction as with
  | nil =>
    intro bs as' bs' s cs hs ha hb
    cases ha; cases hb <;> unfold Arena.defEqList Cached.defEqListI <;> sim
  | cons a as ih =>
    intro bs as' bs' s cs hs ha hb
    cases ha; cases hb <;> unfold Arena.defEqList Cached.defEqListI <;> sim

/-! ## The telescope residual and the index comparison -/

@[sim] theorem instantiate1Fast_sim (hs : CRel env fe s cs) {b v : EIdx} {b' v' : Expr}
    (hb : DenE s.store b b') (hv : DenE s.store v v') (d : Nat) :
    Sim env fe DenE s cs (instantiate1Fast coreWalkFuel b v d) (pure (b'.instantiate1 v' d)) :=
  .of_triple (ExprOps.instantiate1Fast_spec coreWalkFuel s b v d v' hs.state hv (by rw [hb]; rfl)) hs
    fun _ _ ⟨h1, h2, h3, h4, _, h5⟩ => ⟨h1, h2, h3, h4, h5 _ hb⟩

@[sim] theorem piResidual_sim {as : List EIdx} :
    ∀ {as' : List Expr} {h : EIdx} {e : Expr} {s cs}, CRel env fe s cs →
      DenE s.store h e → ListRel DenE s.store as as' →
      Sim env fe (OptRel DenE) s cs (Arena.piResidual h as) (pure (ConLeche.piResidual e as')) := by
  induction as with
  | nil => intro as' h e s cs hs hd ha; cases ha; rw [Arena.piResidual, ConLeche.piResidual]; sim
  | cons a as ih =>
    intro as' h e s cs hs hd ha
    cases ha; unfold Arena.piResidual; cases e <;> unfold ConLeche.piResidual <;> sim

@[sim] theorem iotaIndexOk_sim (K : KnotRel env fe r rc) (hs : CRel env fe s cs) (d mI rP cnP : Nat)
    {ty : EIdx} {ty' : Expr} {ms is : List EIdx} {ms' is' : List Expr} (ht : DenE s.store ty ty')
    (hm : ListRel DenE s.store ms ms') (hi : ListRel DenE s.store is is') :
    Sim env fe EqV s cs (Arena.iotaIndexOk r fe d mI rP cnP ty ms is)
      (Cached.iotaIndexOkI rc d mI rP cnP ty' ms' is') := by
  rw [Arena.iotaIndexOk, Cached.iotaIndexOkI]; sim

/-! ## Level verdicts -/

/-- con-leche: ConLeche/Cached/StateC.lean:526-535 isEquivLM -/
@[sim] theorem isEquivLM_cn (hs : CRel env fe s cs) (l r : Level) :
    Cn env fe s cs (Cached.isEquivLM l r) (Level.isEquiv l r) := by
  unfold Cached.isEquivLM
  by_cases h : (l == r) = true
  · rw [ite_eq_left h, Level.isEquiv_of_beq h]; exact ⟨cs, rfl, hs⟩
  rw [ite_eq_right h]
  refine Cn.memo (look := cs.eqvC[(l, r)]?)
    (cs₁ := { cs with eqvC := cs.eqvC.insert (l, r) (Level.isEquiv l r) })
    (fun x hx => ⟨(hs.con.eqv _ _ _ hx).symm, by con_probe⟩)
    (fun hx => ⟨by con_probe, hs.setCon { hs.con with eqv := fun l' r' b hb => ?_ } rfl rfl rfl⟩) hs
  rcases getElem?_insert_inv hb with ⟨h, rfl⟩ | h
  · cases h; rfl
  · exact hs.con.eqv _ _ _ h

@[sim] theorem isEquivListLM_cn : ∀ (ls rs : List Level) {cs}, CRel env fe s cs →
    Cn env fe s cs (Cached.isEquivListLM ls rs) (Level.isEquivList ls rs)
  | [], [], cs, hs => ⟨cs, rfl, hs⟩
  | [], _ :: _, cs, hs => ⟨cs, rfl, hs⟩
  | _ :: _, [], cs, hs => ⟨cs, rfl, hs⟩
  | l :: ls, r :: rs, cs, hs => by
    obtain ⟨cs₁, h1, hs₁⟩ := isEquivLM_cn hs l r
    obtain ⟨cs₂, h2, hs₂⟩ := isEquivListLM_cn ls rs hs₁
    unfold Cached.isEquivListLM Level.isEquivList
    simp only [Cn, bind, StateT.bind, Except.bind, h1]
    cases Level.isEquiv l r with
    | true => exact ⟨cs₂, h2, hs₂⟩
    | false => exact ⟨cs₁, rfl, hs₁⟩

@[sim] theorem lvlEq?_sim (hs : CRel env fe s cs) {u v : LIdx} {u' v' : Level}
    (hu : DenL s.store u u') (hv : DenL s.store v v') :
    Sim env fe EqV s cs (lvlEq? u v) (pure (Level.isEquiv u' v')) := by
  refine pureMemo_sim (look := s.caches.lvlEqC[(u, v)]?)
    (m := do let lu ← readLevelM u; let lv ← readLevelM v; pure (Level.isEquiv lu lv))
    (upd := fun s r => { s with caches := { s.caches with
      lvlEqC := s.caches.lvlEqC.insert (u, v) r } })
    ?_ ?_ hs (fun x hx => ?_) (by sim) fun x s' hx hs' h => ⟨rfl, ?_⟩
  · unfold lvlEq?; twin_probe
  · intro h; unfold lvlEq?; simp only [bind_assoc, pure_bind]; twin_probe
  · obtain ⟨u₀, v₀, h1, h2, h3⟩ := hs.twin.lvlEq _ _ hx
    obtain rfl := Option.some.inj (h1.symm.trans hu)
    obtain rfl := Option.some.inj (h2.symm.trans hv)
    exact h3.symm
  · exact hs'.setTwin { hs'.twin with
      lvlEq := LvlEqCacheOK.insert hs'.twin.lvlEq (RelMono.mono h hu : DenL _ _ _)
        (RelMono.mono h hv : DenL _ _ _) hx.symm }

@[sim] theorem lvlsEq?_sim (hs : CRel env fe s cs) {u v : LsIdx} {u' v' : List Level}
    (hu : DenLs s.store u u') (hv : DenLs s.store v v') :
    Sim env fe EqV s cs (lvlsEq? u v) (pure (Level.isEquivList u' v')) := by
  refine pureMemo_sim (look := s.caches.lvlsEqC[(u, v)]?)
    (m := do let lu ← readLevelsM u; let lv ← readLevelsM v; pure (Level.isEquivList lu lv))
    (upd := fun s r => { s with caches := { s.caches with
      lvlsEqC := s.caches.lvlsEqC.insert (u, v) r } })
    ?_ ?_ hs (fun x hx => ?_) (by sim) fun x s' hx hs' h => ⟨rfl, ?_⟩
  · unfold lvlsEq?; twin_probe
  · intro h; unfold lvlsEq?; simp only [bind_assoc, pure_bind]; twin_probe
  · obtain ⟨u₀, v₀, h1, h2, h3⟩ := hs.twin.lvlsEq _ _ hx
    obtain rfl := Option.some.inj (h1.symm.trans hu)
    obtain rfl := Option.some.inj (h2.symm.trans hv)
    exact h3.symm
  · exact hs'.setTwin { hs'.twin with
      lvlsEq := LvlsEqCacheOK.insert hs'.twin.lvlsEq (RelMono.mono h hu : DenLs _ _ _)
        (RelMono.mono h hv : DenLs _ _ _) hx.symm }

/-! ## The constructor telescope's certificate -/

@[sim] theorem instListM_cn (hs : CRel env fe s cs) (e : Expr) (vs : List Expr) (d : Nat) :
    Cn env fe s cs (Cached.instListM e vs d) (e.instantiateList vs d) := by
  unfold Cached.instListM
  by_cases h : e.bvarB ≤ d
  · refine ⟨cs, ?_, hs⟩
    rw [Cached.instantiateList_of_bvarB h]
    show Except.ok (if _ then _ else _) = _
    rw [ite_eq_left h]
  let t := if cs.instC.size < Cached.instCCapC then cs.instC else {}
  refine Cn.memo (look := cs.instC[(e, vs, d)]?)
    (cs₁ := { cs with instC := t.insert (e, vs, d) (e.instantiateList vs d) })
    (fun x hx => ⟨hs.con.instC _ _ _ _ hx, ?_⟩)
    (fun hx => ⟨?_, hs.setCon { hs.con with instC := fun k vs' d' r hr => ?_ } rfl rfl rfl⟩) hs
  · show Except.ok (if _ then _ else _) = _
    rw [ite_eq_right h, hx]
  · show Except.ok (if _ then _ else _) = _
    rw [ite_eq_right h, hx, ← Expr.instantiateListC_spec]
  · rcases getElem?_insert_inv hr with ⟨h, rfl⟩ | h
    · cases h; rfl
    · simp only [t] at h
      split at h
      · exact hs.con.instC _ _ _ _ h
      · simp at h

@[sim] theorem instantiateListFast_simL (hs : CRel env fe s cs) {e : EIdx} {e' : Expr}
    {vs : Array EIdx} {ws : List Expr} (he : DenE s.store e e')
    (hv : ListRel DenE s.store vs.toList ws.reverse) (d : Nat) :
    Sim env fe DenE s cs (instantiateListFast coreWalkFuel e vs d)
      (pure (e'.instantiateList ws d)) := by
  have := instantiateListFast_sim hs he (ws := ws.reverse.toArray) (by simpa [ArrRel] using hv) d
  rwa [Expr.instantiateRev_spec, List.toList_toArray, List.reverse_reverse] at this

@[simrel] theorem pushRev_rel {st : EStore} {acc : Array EIdx} {acc' : List Expr} {a : EIdx}
    {b : Expr} (h : ListRel DenE st acc.toList acc'.reverse) (hab : DenE st a b) :
    ListRel DenE st (acc.push a).toList (b :: acc').reverse := by
  rw [Array.toList_push, List.reverse_cons]; exact h.append (.cons hab .nil)

@[simrel] theorem emptyRev_rel {st : EStore} :
    ListRel DenE st (#[] : Array EIdx).toList ([] : List Expr).reverse := .nil

theorem iotaCertsFullAux_sim (K : KnotRel env fe r rc) (d : Nat) (args : Array EIdx) : ∀ (n : Nat)
    {s cs} {h : EIdx} {e : Expr} {acc : Array EIdx} {acc' rest : List Expr} {i : Nat},
    2 * (args.size - i) + acc.size ≤ n → CRel env fe s cs → DenE s.store h e →
    ListRel DenE s.store acc.toList acc'.reverse → ListRel DenE s.store (args.toList.drop i) rest →
    Sim env fe EqV s cs (iotaCertsFullAux r fe d h acc args i)
      (Cached.iotaCertsFullIAux rc d e acc' rest) := by
  intro n
  induction n with
  | zero =>
    intro s cs h e acc acc' rest i hn hs hd ha hr
    rw [List.drop_eq_nil_of_le (by simp; omega)] at hr
    cases hr
    unfold iotaCertsFullAux Cached.iotaCertsFullIAux
    rw [dite_eq_right (by omega)]; sim
  | succ n ih =>
    intro s cs h e acc acc' rest i hn hs hd ha hr
    unfold iotaCertsFullAux
    by_cases hi : i < args.size
    · rw [dite_eq_left hi]
      have hlen : acc.size = acc'.length := by simpa using ha.length
      have hr' := hr
      rw [List.drop_eq_getElem_cons (by simpa using hi), Array.getElem_toList] at hr
      cases hr
      cases acc' <;> unfold Cached.iotaCertsFullIAux <;> simp only [List.length] at hlen <;> sim
    · rw [List.drop_eq_nil_of_le (by simp; omega)] at hr
      cases hr
      unfold Cached.iotaCertsFullIAux
      rw [dite_eq_right hi]; sim

@[sim] theorem iotaCertsFull_sim (K : KnotRel env fe r rc) (hs : CRel env fe s cs) (d : Nat)
    {h : EIdx} {e : Expr} {as : List EIdx} {as' : List Expr} (hd : DenE s.store h e)
    (ha : ListRel DenE s.store as as') :
    Sim env fe EqV s cs (Arena.iotaCertsFull r fe d h as) (Cached.iotaCertsFullI rc d e as') :=
  iotaCertsFullAux_sim K d _ _ (Nat.le_refl _) hs hd .nil (by simpa using ha)

/-! ## A family's sort, and case 3 -/

@[sim] theorem piResult_rd (hs : CRel env fe s cs) {h : EIdx} {e : Expr} (hd : DenE s.store h e) :
    Rd s (piResult coreWalkFuel h) (fun r => DenE s.store r e.piResult) :=
  .of_triple (ExprOps.piResult_spec coreWalkFuel s h hs.state (by rw [hd]; rfl)) fun _ h => h _ hd

@[sim] theorem formerResSort_sim (hs : CRel env fe s cs) {h : EIdx} {e : Expr}
    (hd : DenE s.store h e) :
    Sim env fe (OptRel DenL) s cs (Arena.formerResSort h) (pure (ConLeche.formerResSort e)) := by
  unfold Arena.formerResSort ConLeche.formerResSort; sim

@[sim] theorem formerNeverZero_sim (hs : CRel env fe s cs) {cv : IConstantVal} {cv' : ConstantVal}
    {us : LsIdx} {us' : List Level} (hc : DenCV s.store cv cv') (hu : DenLs s.store us us') :
    Sim env fe EqV s cs (Arena.formerNeverZero cv us) (pure (ConLeche.formerNeverZero cv' us')) := by
  have h : Sim env fe EqV s cs (Arena.formerZ cv) (pure (ConLeche.formerZ cv')) := by
    unfold Arena.formerZ ConLeche.formerZ; sim
  unfold Arena.formerNeverZero ConLeche.formerNeverZero
  sim

@[sim] theorem internFVar_sim (hs : CRel env fe s cs) {t : EIdx} {t' : Expr} (ht : DenE s.store t t')
    (k : Nat) : Sim env fe DenE s cs (internE (.fvar k t)) (pure (.fvar k t')) :=
  internE_sim hs (viewOK_fvar (by rw [ht]; rfl)) fun _ hx => by
    simp only [denoteEView, show denoteE _ _ = _ from hx.expr _ _ ht, Option.map_some]

@[sim] theorem formerSortLoop_sim (K : KnotRel env fe r rc) (n : Nat) :
    ∀ {d : Nat} {h : EIdx} {e : Expr} {s cs}, CRel env fe s cs → DenE s.store h e →
      Sim env fe (OptRel DenL) s cs (Arena.formerSortLoop r d n h)
        (Cached.formerSortLoopI rc d n e) := by
  induction n with
  | zero => intro d h e s cs hs hd; unfold Arena.formerSortLoop Cached.formerSortLoopI; sim
  | succ n ih => intro d h e s cs hs hd; unfold Arena.formerSortLoop Cached.formerSortLoopI; sim

@[sim] theorem formerNeverZeroAt_sim (K : KnotRel env fe r rc) (hs : CRel env fe s cs)
    {cv : IConstantVal} {cv' : ConstantVal} {cp : IIndCaps} {cp' : IndCaps} {us : LsIdx}
    {us' : List Level} (hc : DenCV s.store cv cv') (hp : DenCaps s.store cp cp')
    (hu : DenLs s.store us us') :
    Sim env fe EqV s cs (Arena.formerNeverZeroAt r cv cp us)
      (Cached.formerNeverZeroI rc cv' cp' us') := by
  unfold Arena.formerNeverZeroAt Cached.formerNeverZeroI
  rw [hp.nparams, hp.nIdx]; sim

@[sim] theorem iotaCase3At_sim (K : KnotRel env fe r rc) (hs : CRel env fe s cs) (isK : Bool)
    {n : NIdx} {nm : ConLeche.Name} {us : LsIdx} {us' : List Level} (hn : DenN s.store n nm)
    (hu : DenLs s.store us us') :
    Sim env fe EqV s cs (Arena.iotaCase3At r fe isK n us)
      (Cached.iotaCase3I rc env.find? isK nm us') := by
  unfold Arena.iotaCase3At Cached.iotaCase3I; sim

end ConRon.Bridge.Core
