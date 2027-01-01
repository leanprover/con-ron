/-
# `ConRon.Bridge.Core.LoopWhnf` — `whnf`'s loop, and `whnf` through it

The head normalisation of the loop on the loops' memos (`whnfCoreLoopIn`), the reduction loop
(`whnfLoopIn`), and `whnf` of a term outside of it (`whnfTop`).
-/
module

public import ConRon.Bridge.Core.LoopWhnfCore
public import ConRon.Bridge.Core.WhnfCoreLoop
public import ConRon.Bridge.Core.Whnf
import ConRon.Bridge.ExprOps.Ranges
import ConRon.Bridge.Pers

public section

namespace ConRon.Bridge.Core

set_option autoImplicit false

open ConLeche ConRon.Arena ConRon.Bridge

variable {env : Env} {fe : IFEnv} {s : AState} {cs : Cached.CState} {r : CoreFnsA}
  {rc : Cached.CoreFnsC} {mode : CheckMode}

/-! ## A finished chain, stored -/

/-- con-leche: ConLeche/Cached/CoreC.lean:426-435 LoopState.storeCore — over a chain's keys: each goes to
the table of its kind. -/
theorem foldl_storeCore (v : Expr) : ∀ (es : List Expr) (l : Cached.LoopState),
    es.foldl (fun l k => l.storeCore k v) l = { l with
      coreC := (es.filter fun e => !Cached.isOpen e).foldl (fun m k => m.insert k v) l.coreC
      openCoreC := (es.filter Cached.isOpen).foldl (fun m k => m.insert k v) l.openCoreC } := by
  intro es
  induction es with
  | nil => intro l; rfl
  | cons e es ih =>
    intro l
    rw [List.foldl_cons, ih]
    unfold Cached.LoopState.storeCore
    cases h : Cached.isOpen e <;> simp [h]

/-- con-leche: ConLeche/Cached/CoreC.lean:448-458 storeChainI — the twin's keys, each in the table of its
kind. -/
theorem storeKeysIn_run {ks : Array EIdx} {v : EIdx} (n : Nat) : ∀ {i : Nat} {s s' : AState},
    ks.size - i = n → StateOK s → (∀ j ∈ ks.toList.drop i, ∃ e, DenE s.store j e) →
    storeKeysIn ks i v s = .ok ((), s') → ∃ lc lo : List EIdx,
      (∀ j, j ∈ lc ↔ j ∈ ks.toList.drop i ∧ ∃ e, DenE s.store j e ∧ Cached.isOpen e = false) ∧
      (∀ j, j ∈ lo ↔ j ∈ ks.toList.drop i ∧ ∃ e, DenE s.store j e ∧ Cached.isOpen e = true) ∧
      s'.store = s.store ∧ s'.pins = s.pins ∧
      s'.caches = { s.caches with loops := { s.caches.loops with
        coreC := lc.foldl (fun m k => m.insert k v) s.caches.loops.coreC
        openCoreC := lo.foldl (fun m k => m.insert k v) s.caches.loops.openCoreC } } := by
  induction n with
  | zero =>
    intro i s s' hn hs hd hr
    unfold storeKeysIn at hr
    rw [dite_eq_right (by omega)] at hr
    cases hr
    have h0 : ks.toList.drop i = [] := List.drop_eq_nil_of_le (by simp; omega)
    exact ⟨[], [], by simp [h0], by simp [h0], rfl, rfl, rfl⟩
  | succ n ih =>
    intro i s s' hn hs hd hr
    have hi : i < ks.size := by omega
    unfold storeKeysIn storeCoreIn at hr
    rw [dite_eq_left hi] at hr
    rw [List.drop_eq_getElem_cons (by simpa using hi)] at hd ⊢
    simp only [Array.getElem_toList] at hd ⊢
    obtain ⟨e, he⟩ := hd ks[i] (.head _)
    obtain ⟨_, s₂, h1, hr⟩ := AM.bind_ok hr
    obtain ⟨b, s₁, hb, h1⟩ := AM.bind_ok h1
    -- the test moves neither the store nor the caches
    have hop : b = Cached.isOpen e ∧ s₁.store = s.store ∧ s₁.caches = s.caches ∧ s₁.pins = s.pins := by
      obtain ⟨b, s₁, h1, h2⟩ := AM.bind_ok hb
      cases h2
      obtain ⟨h3, h4, h5, _, h6⟩ := ExprOps.bvarB_run hs (by rw [he]; rfl) h1
      exact ⟨by rw [h6 _ he]; rfl, h3, h4, h5⟩
    obtain ⟨rfl, hst, hca, hpi⟩ := hop
    cases ho : Cached.isOpen e with
    | true =>
      rw [ho] at h1
      cases h1
      obtain ⟨lc, lo, h2, h3, h4, h5, h6⟩ := ih (by omega) ⟨by dsimp only; rw [hst]; exact hs.wf⟩
        (fun j hj => by dsimp only; rw [hst]; exact hd j (.tail _ hj)) hr
      dsimp only at h2 h3 h4 h5 h6
      rw [hst] at h2 h3 h4
      rw [hca] at h6
      refine ⟨lc, ks[i] :: lo, fun j => ?_, fun j => ?_, h4, h5.trans hpi, h6⟩
      · rw [h2, List.mem_cons]
        refine ⟨fun h => ⟨.inr h.1, h.2⟩, fun h => ⟨h.1.resolve_left ?_, h.2⟩⟩
        rintro rfl
        obtain ⟨_, e', he', h'⟩ := h
        obtain rfl := DenE.fun _ _ _ he he'
        rw [ho] at h'; cases h'
      · rw [List.mem_cons, h3, List.mem_cons]
        refine ⟨?_, fun h => ?_⟩
        · rintro (rfl | h)
          · exact ⟨.inl rfl, e, he, ho⟩
          · exact ⟨.inr h.1, h.2⟩
        · rcases h.1 with h1 | h1
          · exact .inl h1
          · exact .inr ⟨h1, h.2⟩
    | false =>
      rw [ho] at h1
      cases h1
      obtain ⟨lc, lo, h2, h3, h4, h5, h6⟩ := ih (by omega) ⟨by dsimp only; rw [hst]; exact hs.wf⟩
        (fun j hj => by dsimp only; rw [hst]; exact hd j (.tail _ hj)) hr
      dsimp only at h2 h3 h4 h5 h6
      rw [hst] at h2 h3 h4
      rw [hca] at h6
      refine ⟨ks[i] :: lc, lo, fun j => ?_, fun j => ?_, h4, h5.trans hpi, h6⟩
      · rw [List.mem_cons, h2, List.mem_cons]
        refine ⟨?_, fun h => ?_⟩
        · rintro (rfl | h)
          · exact ⟨.inl rfl, e, he, ho⟩
          · exact ⟨.inr h.1, h.2⟩
        · rcases h.1 with h1 | h1
          · exact .inl h1
          · exact .inr ⟨h1, h.2⟩
      · rw [h3, List.mem_cons]
        refine ⟨fun h => ⟨.inr h.1, h.2⟩, fun h => ⟨h.1.resolve_left ?_, h.2⟩⟩
        rintro rfl
        obtain ⟨_, e', he', h'⟩ := h
        obtain rfl := DenE.fun _ _ _ he he'
        rw [ho] at h'; cases h'

theorem storeKeysIn_sim (hs : CRel env fe s cs) {ks : Array EIdx} {es : List Expr}
    (hk : KeysRel s.store ks es) {r : EIdx} {v : Expr} (hr : DenE s.store r v) :
    Sim env fe EqV s cs (storeKeysIn ks 0 r)
      (Cached.modifyLoops fun l => es.foldl (fun l k => l.storeCore k v) l) := by
  intro x s' hx
  obtain ⟨lc, lo, h1, h2, h3, h4, h5⟩ := storeKeysIn_run _ rfl hs.state (fun j hj => by
    obtain ⟨e, _, h⟩ := hk.fwd j (by simpa using hj); exact ⟨e, h⟩) hx
  rw [List.drop_zero] at h1 h2
  have hs' : CRel env fe { s' with caches := s.caches } cs :=
    hs.mono ⟨by dsimp only; rw [h3]; exact hs.state.wf⟩ (by dsimp only; rw [h3]; exact .refl _) rfl h4
  have kc : KeysRel s.store lc.toArray (es.filter fun e => !Cached.isOpen e) := by
    constructor
    · intro j hj
      obtain ⟨hj, e', he', ho⟩ := (h1 j).mp (by simpa using hj)
      obtain ⟨e, he, hd⟩ := hk.fwd j (by simpa using hj)
      obtain rfl := DenE.fun _ _ _ hd he'
      exact ⟨e, by simp [he, ho], hd⟩
    · intro e he
      simp only [List.mem_filter, Bool.not_eq_true'] at he
      obtain ⟨j, hj, hd⟩ := hk.bwd e he.1
      exact ⟨j, by simpa using (h1 j).mpr ⟨by simpa using hj, e, hd, he.2⟩, hd⟩
  have ko : KeysRel s.store lo.toArray (es.filter Cached.isOpen) := by
    constructor
    · intro j hj
      obtain ⟨hj, e', he', ho⟩ := (h2 j).mp (by simpa using hj)
      obtain ⟨e, he, hd⟩ := hk.fwd j (by simpa using hj)
      obtain rfl := DenE.fun _ _ _ hd he'
      exact ⟨e, by simp [he, ho], hd⟩
    · intro e he
      simp only [List.mem_filter] at he
      obtain ⟨j, hj, hd⟩ := hk.bwd e he.1
      exact ⟨j, by simpa using (h2 j).mpr ⟨by simpa using hj, e, hd, he.2⟩, hd⟩
  refine ⟨(), _, rfl, rfl, ?_, .of_store h3 h4⟩
  have hl := hs.loops
  have := hs'.setLoops (l' := { s.caches.loops with
      coreC := lc.foldl (fun m k => m.insert k r) s.caches.loops.coreC
      openCoreC := lo.foldl (fun m k => m.insert k r) s.caches.loops.openCoreC })
    (c := { cs.loops with
      coreC := (es.filter fun e => !Cached.isOpen e).foldl (fun m k => m.insert k v) cs.loops.coreC
      openCoreC := (es.filter Cached.isOpen).foldl (fun m k => m.insert k v) cs.loops.openCoreC })
    (by
      show LoopRel s'.store _ _
      rw [h3]
      exact { hl with
        coreC := insertMany hs.state.wf hl.coreC kc hr
          (fun i => foldl_insert_getElem? _ _ _ _) (fun e => foldl_insert_getElem? _ _ _ _)
        openCoreC := insertMany hs.state.wf hl.openCoreC ko hr
          (fun i => foldl_insert_getElem? _ _ _ _) (fun e => foldl_insert_getElem? _ _ _ _) }) rfl
  show CRel env fe s' { cs with loops := es.foldl (fun l k => l.storeCore k v) cs.loops }
  rw [foldl_storeCore]
  dsimp only at this
  rw [← h5] at this
  exact this

/-- con-leche: ConLeche/Cached/CoreC.lean:448-458 storeChainI — in the loop. -/
@[sim] theorem storeChainIn_sim (hs : CRel env fe s cs) {ks kc : Array EIdx} {es ec : List Expr}
    (hk : KeysRel s.store ks es) (hkc : KeysRel s.store kc ec) {r : EIdx} {v : Expr}
    (hr : DenE s.store r v) :
    Sim env fe EqV s cs (storeChainIn ks kc r) (Cached.storeChainI .loops es ec v) := by
  rw [storeChainIn, Cached.storeChainI, hk.isEmpty]
  by_cases h0 : ks.size = 0
  · simp only [h0]; exact Sim.pure hs rfl
  · simp only [h0, Cached.CoreAt.isCheap, Bool.false_eq_true, ite_false, decide_false, Bool.or_self]
    refine Sim.bind (hasSpecsAt_loops_sim hs) fun b b' s₁ cs₁ hb hs₁ hx _ => ?_
    cases hb
    have hr := (RelMono.mono hx hr : DenE _ _ _)
    cases b with
    | true => exact storeKeysIn_sim hs₁ (hk.mono hx) hr
    | false =>
      unfold whnfCoreStoreChain
      simp only [h0, Bool.false_eq_true, ite_false]
      exact storePlain_sim hs₁ (hk.mono hx) (hkc.mono hx) hr

/-! ## The head normalisation -/

/-- con-leche: ConLeche/Cached/CoreC.lean:460-472 whnfCoreLookupI — in the loop. -/
@[sim] theorem lookupInAt_sim (hs : CRel env fe s cs) (key : Bool) {i : EIdx} {e : Expr}
    (hi : DenE s.store i e) :
    Sim env fe (OptRel DenE) s cs (whnfCoreLookupInAt key i)
      (if key = true then Cached.whnfCoreLookupI .loops e else pure none) := by
  have hp : ∀ {s cs}, CRel env fe s cs → DenE s.store i e →
      Sim env fe (OptRel DenE) s cs (whnfCoreLookup false i) (pure cs.whnfCoreC[e]?) :=
    fun {s cs} hs hi => Sim.pure (dv := OptRel DenE) hs
      (hs.plain.whnfCore.look DenE.fun (DenE.inj hs.state.wf) hi)
  cases key with
  | false => exact Sim.pure hs .none
  | true =>
    unfold whnfCoreLookupInAt whnfCoreLookupIn Cached.whnfCoreLookupI
    simp only [ite_true, Cached.CoreAt.isCheap, Cached.CoreAt.inLoops, Bool.false_eq_true, ite_false,
      Bool.true_and]
    refine Sim.conGet ?_
    refine Sim.read (P := fun b => b = !cs.loops.specs.isEmpty)
      (fun _ _ h => by cases h; exact ⟨rfl, hasSpecs_eq hs⟩) fun b hb => ?_
    subst hb
    refine Sim.ite Iff.rfl (fun _ _ => ?_) fun _ _ => hp hs hi
    refine Sim.twin (isOpen_sim hs hi) fun o s₁ ho hs₁ hx _ => ?_
    cases ho
    have hi := (RelMono.mono hx hi : DenE _ _ _)
    refine Sim.ite Iff.rfl (fun _ _ => ?_) fun _ _ => ?_
    · refine Sim.readTail (openCoreCProbe_rd _) fun o ho => ?_
      subst ho
      exact Sim.pure hs₁ (openCoreC_rel hs₁ hi)
    · refine Sim.read (coreCProbe_rd _) fun o ho => ?_
      subst ho
      have h := coreC_rel hs₁ hi
      generalize s₁.caches.loops.coreC[i]? = a at h ⊢
      generalize cs.loops.coreC[e]? = b at h ⊢
      cases h with
      | some h => exact Sim.pure hs₁ (.some h)
      | none =>
        dsimp only
        refine Sim.read (mentionsSpec_rd hs₁ hi) fun b hb => ?_
        subst hb
        cases Cached.mentionsSpec e with
        | true => exact Sim.pure hs₁ .none
        | false => exact hp hs₁ hi

theorem storeAnswerIn_sim (hs : CRel env fe s cs) {ks kc : Array EIdx} {es ec : List Expr}
    (hk : KeysRel s.store ks es) (hkc : KeysRel s.store kc ec) {r : EIdx} {v : Expr}
    (hr : DenE s.store r v) :
    Sim env fe DenE s cs (storeAnswerIn ks kc r) (do Cached.storeChainI .loops es ec v; pure v) := by
  unfold storeAnswerIn
  exact Sim.bind (storeChainIn_sim hs hk hkc hr) fun _ _ s₁ cs₁ _ hs₁ hx _ =>
    Sim.pure hs₁ (RelMono.mono hx hr)

/-- con-leche: ConLeche/Cached/CoreC.lean:1672-1720 whnfCoreLoopI — in the loop. -/
theorem whnfCoreLoopIn_sim (hR : RulesOK env) (K : KnotRel env fe r rc) (d : Nat) :
    ∀ n {s cs i e ks kc es ec}, CRel env fe s cs → DenE s.store i e → KeysRel s.store ks es →
      KeysRel s.store kc ec →
      Sim env fe DenE s cs (Arena.whnfCoreLoopIn mode r fe d n i ks kc)
        (Cached.whnfCoreLoopI mode (mkFEnv env) rc .loops d es ec e) := by
  intro n
  induction n with
  | zero => intros; exact Sim.fail
  | succ n ih =>
    intro s cs i e ks kc es ec hs hi hk hkc
    rw [Cached.whnfCoreLoopI.eq_def, Arena.whnfCoreLoopIn]
    refine Sim.ite (by rw [show whnfCoreStuckTag i = _ from stuckTag_rel hs hi]) (fun _ _ =>
      storeAnswerIn_sim hs hk hkc hi) fun _ _ => ?_
    refine Sim.read (getAppFn_rd _ hs hi) fun h hh => ?_
    obtain ⟨hkey, hsafe⟩ := key_eq hs hh hi
    simp only [hkey, hsafe, Cached.CoreAt.isCheap, Bool.not_false, Bool.true_and]
    refine Sim.bind (lookupInAt_sim hs _ hi) fun o o' s₁ cs₁ ho hs₁ hx _ => ?_
    have hi := (RelMono.mono hx hi : DenE _ _ _)
    have hh := (RelMono.mono hx hh : DenE _ _ _)
    have hk := hk.mono hx
    have hkc := hkc.mono hx
    cases ho with
    | some h => exact storeAnswerIn_sim hs₁ hk .empty h
    | none =>
      dsimp only
      refine Sim.bind (whnfCoreStepIn_sim hR K hs₁ d hh hi) fun o o' s₂ cs₂ ho hs₂ hx _ => ?_
      have hi := (RelMono.mono hx hi : DenE _ _ _)
      have hk := hk.mono hx
      have hkc := hkc.mono hx
      cases ho with
      | done hv =>
        simp only [pure_bind]
        exact storeAnswerIn_sim hs₂ (pushKey_rel hk hi (storesDone_rel hs₂ _ hi hv))
          (pushCheapKey_rel hkc hi _ (storesDone_rel hs₂ _ hi hv)) hv
      | cont he =>
        simp only [pure_bind]
        exact ih hs₂ he (pushKey_rel hk hi rfl) (pushCheapKey_rel hkc hi _ rfl)

/-! ## The reduction loop -/

/-- con-leche: ConLeche/Cached/CoreC.lean:1766-1788 whnfLoopI — in the loop. -/
theorem whnfLoopIn_sim (K : KnotRel env fe r rc) (d : Nat) :
    ∀ n {s cs i e}, CRel env fe s cs → DenE s.store i e →
      Sim env fe DenE s cs (Arena.whnfLoopIn r fe d n i)
        (Cached.whnfLoopI (mkFEnv env) rc .loops d e) := by
  intro n
  induction n with
  | zero => intro s cs i e _ _; exact Sim.fail
  | succ n ih =>
    intro s cs i e hs hi
    rw [Cached.whnfLoopI.eq_def, Arena.whnfLoopIn, Arena.whnfStepIn]
    simp only [bind_assoc]
    refine Sim.bind (K.whnfCoreIn d hs hi) fun e₁ e₁' s₁ cs₁ he hs₁ hx _ => ?_
    refine Sim.bind (hasSpecsAt_loops_sim hs₁) fun b b' s₂ cs₂ hb hs₂ hx _ => ?_
    cases hb
    have he := (RelMono.mono hx he : DenE _ _ _)
    refine Sim.bind (reduceNat_sim K d hs₂ (spd := b) (by cases b <;> rfl) he)
      fun o o' s₃ cs₃ ho hs₃ hx _ => ?_
    have he := (RelMono.mono hx he : DenE _ _ _)
    cases ho with
    | some h =>
      dsimp only
      rename_i a a'
      rw [show (a.tag == ETag.lit) = a'.isLit by rw [h.tag hs₃]; cases a' <;> rfl]
      cases a'.isLit with
      | true => simp only [ite_true, pure_bind]; exact Sim.pure hs₃ h
      | false => simp only [Bool.false_eq_true, ite_false, pure_bind]; exact ih hs₃ h
    | none =>
      dsimp only
      have hd : Sim env fe (OptRel DenE) s₃ cs₃ (Arena.deltaIn r fe d e₁) (do
          if ← Cached.hasSpecsAtM .loops then Cached.unfoldLoopI (mkFEnv env) rc d false e₁'
          else Cached.unfoldDefinitionI (mkFEnv env) false e₁') := by
        unfold Arena.deltaIn
        refine Sim.bind (hasSpecsAt_loops_sim hs₃) fun b b' s₄ cs₄ hb hs₄ hx _ => ?_
        cases hb
        have he := (RelMono.mono hx he : DenE _ _ _)
        cases b with
        | true => exact unfoldLoop_sim K hs₄ d false he
        | false => exact unfoldDefinition_sim hs₄ false he
      have := Sim.bind (dw := DenE) (f := fun o => match o with
          | some e₂ => Arena.whnfLoopIn r fe d n e₂
          | none => pure e₁) (g := fun o => match o with
          | some e₂ => Cached.whnfLoopI (mkFEnv env) rc .loops d e₂
          | none => pure e₁') hd fun o o' s₄ cs₄ ho hs₄ hx _ => by
        cases ho with
        | some h => exact ih hs₄ h
        | none => exact Sim.pure hs₄ (RelMono.mono hx he)
      refine cast ?_ this
      congr 1
      simp only [bind_assoc]
      refine bind_congr fun o => ?_
      cases o <;> simp only [pure_bind]

/-- con-leche: ConLeche/Cached/CoreC.lean:1801-1812 whnfRuleLoopI — on a body that is stored. -/
theorem whnfRuleLoop_sim (K : KnotRel env fe r rc) (d : Nat) :
    ∀ n {s cs i e}, CRel env fe s cs → DenE s.store i e →
      Sim env fe DenE s cs (Arena.whnfRuleLoop r fe d n i)
        (Cached.whnfRuleLoopI (mkFEnv env) rc d e) := by
  intro n
  induction n with
  | zero => intro s cs i e _ _; exact Sim.fail
  | succ n ih =>
    intro s cs i e hs hi
    rw [Cached.whnfRuleLoopI.eq_def, Arena.whnfRuleLoop]
    refine Sim.bind (K.whnfCoreIn d hs hi) fun e₁ e₁' s₁ cs₁ he hs₁ hx _ => ?_
    refine Sim.bind (unfoldLoop_sim K hs₁ d true he) fun o o' s₂ cs₂ ho hs₂ hx _ => ?_
    cases ho with
    | some h => exact ih hs₂ h
    | none => exact Sim.pure hs₂ (RelMono.mono hx he)

/-- con-leche: ConLeche/Cached/CoreC.lean:1794-1803 whnfEnterI -/
theorem whnfEnter_sim (K : KnotRel env fe r rc) (hs : CRel env fe s cs) (d : Nat) {i : EIdx} {e : Expr}
    (hi : DenE s.store i e) :
    Sim env fe DenE s cs (Arena.whnfEnter r fe d i) (Cached.whnfEnterI (mkFEnv env) rc d e) := by
  unfold Arena.whnfEnter Cached.whnfEnterI Arena.whnfBodyIn Cached.whnfBodyI
  refine Sim.bind (hasSpecs_sim hs) fun b b' s₁ cs₁ hb hs₁ hx _ => ?_
  cases hb
  have hi := (RelMono.mono hx hi : DenE _ _ _)
  cases b with
  | false => exact whnfLoopIn_sim K d _ hs₁ hi
  | true =>
    simp only [Bool.not_true, Bool.false_eq_true, ite_false, ite_true]
    unfold Cached.enterLoopM
    simp only [bind_assoc]
    refine Sim.conGet ?_
    simp only [pure_bind]
    refine Sim.read (enterLoop_sim hs₁ hi) fun x hx => ?_
    refine Sim.read (loopWhnfCProbe_rd _) fun o ho => ?_
    subst ho
    have h := loopWhnfC_rel hs₁ hx
    generalize s₁.caches.loops.whnfC[x]? = a at h ⊢
    generalize cs₁.loops.whnfC[cs₁.loops.inC[e]?.getD e]? = b at h ⊢
    cases h with
    | some h => exact Sim.pure hs₁ h
    | none => exact whnfLoopIn_sim K d _ hs₁ hx

/-- con-leche: ConLeche/Cached/CoreC.lean:1805-1814 whnfTopI — **`whnf` of a term outside the
loop**. -/
@[sim] theorem whnfTop_sim (K : KnotRel env fe r rc) (hs : CRel env fe s cs) (d : Nat) {i : EIdx}
    {e : Expr} (hi : DenE s.store i e) :
    Sim env fe DenE s cs (Arena.whnfTop r fe d i) (Cached.whnfTopI (mkFEnv env) rc d e) := by
  have hthrough : ∀ {s cs}, CRel env fe s cs → DenE s.store i e →
      Sim env fe DenE s cs (Arena.whnfThrough r fe d i) (do
        let w ← Cached.whnfEnterI (mkFEnv env) rc d e
        if !(← Cached.hasSpecsM) then pure w
        else if Cached.isWhnfAnswer (mkFEnv env) w then Cached.unspecM w
        else Cached.whnfBodyI (mkFEnv env) rc .full d e) := by
    intro s cs hs hi
    unfold Arena.whnfThrough
    refine Sim.bind (whnfEnter_sim K hs d hi) fun w w' s₁ cs₁ hw hs₁ hx _ => ?_
    have hi := (RelMono.mono hx hi : DenE _ _ _)
    refine Sim.bind (hasSpecs_sim hs₁) fun b b' s₂ cs₂ hb hs₂ hx _ => ?_
    cases hb
    have hi := (RelMono.mono hx hi : DenE _ _ _)
    have hw := (RelMono.mono hx hw : DenE _ _ _)
    cases b with
    | false => exact Sim.pure hs₂ hw
    | true =>
      simp only [Bool.not_true, Bool.false_eq_true, ite_false, ite_true]
      refine Sim.twin (isWhnfAnswer_sim hs₂ hw) fun b s₃ hb hs₃ hx _ => ?_
      cases hb
      have hi := (RelMono.mono hx hi : DenE _ _ _)
      have hw := (RelMono.mono hx hw : DenE _ _ _)
      refine Sim.ite Iff.rfl (fun _ _ => unspec_sim hs₃ hw) fun _ _ => ?_
      exact whnfLoop_sim K d _ hs₃ hi
  unfold Arena.whnfTop Cached.whnfTopI
  refine Sim.twinGet (Sim.conGet ?_)
  rw [hs.flag]
  cases s.pins.loopPartialEval with
  | false =>
    simp only [Bool.not_false, Bool.or_true, Bool.false_eq_true, ite_false, ite_true]
    exact whnfLoop_sim K d _ hs hi
  | true =>
    simp only [Bool.not_true, Bool.or_false, ite_true]
    refine Sim.twin (isOpen_sim hs hi) fun o s₁ ho hs₁ hx _ => ?_
    cases ho
    have hi := (RelMono.mono hx hi : DenE _ _ _)
    exact Sim.ite Iff.rfl (fun _ _ => whnfLoop_sim K d _ hs₁ hi) fun _ _ => hthrough hs₁ hi

/-! ## The memo of the loop -/

/-- con-leche: ConLeche/Cached/CoreC.lean:480-487 lookupInM -/
@[sim] theorem whnfLookupIn_sim (hs : CRel env fe s cs) {i : EIdx} {e : Expr} (hi : DenE s.store i e) :
    Sim env fe (OptRel DenE) s cs (Arena.whnfLookupIn i) (Cached.lookupInM e) := by
  unfold Arena.whnfLookupIn Cached.lookupInM
  refine Sim.conGet ?_
  refine Sim.twin (isOpen_sim hs hi) fun o s₁ ho hs₁ hx _ => ?_
  cases ho
  have hi := (RelMono.mono hx hi : DenE _ _ _)
  refine Sim.ite Iff.rfl (fun _ _ => ?_) fun _ _ => ?_
  · refine Sim.readTail (openWhnfCProbe_rd _) fun o ho => ?_
    subst ho
    exact Sim.pure hs₁ (openWhnfC_rel hs₁ hi)
  · refine Sim.read (loopWhnfCProbe_rd _) fun o ho => ?_
    subst ho
    have h := loopWhnfC_rel hs₁ hi
    generalize s₁.caches.loops.whnfC[i]? = a at h ⊢
    generalize cs.loops.whnfC[e]? = b at h ⊢
    cases h with
    | some h => exact Sim.pure hs₁ (.some h)
    | none =>
      dsimp only
      refine Sim.read (mentionsSpec_rd hs₁ hi) fun b hb => ?_
      subst hb
      cases Cached.mentionsSpec e with
      | true => exact Sim.pure hs₁ .none
      | false =>
        have h := hs₁.plain.whnf.look DenE.fun (DenE.inj hs₁.state.wf) hi
        exact Sim.pure (dv := OptRel DenE) hs₁ h

/-- con-leche: ConLeche/Cached/CoreC.lean:489-492 storeInM -/
@[sim] theorem whnfStoreIn_sim (hs : CRel env fe s cs) {i r : EIdx} {e v : Expr}
    (hi : DenE s.store i e) (hr : DenE s.store r v) :
    Sim env fe EqV s cs (Arena.whnfStoreIn i r) (Cached.storeInM e v) := by
  unfold Arena.whnfStoreIn
  have hc : Cached.storeInM e v = Cached.modifyLoops fun l => l.storeWhnf e v := rfl
  rw [hc]
  refine Sim.twin (isOpen_sim hs hi) fun o s₁ ho hs₁ hx _ => ?_
  cases ho
  have hi := (RelMono.mono hx hi : DenE _ _ _)
  have hr := (RelMono.mono hx hr : DenE _ _ _)
  have hl := hs₁.loops
  unfold Cached.LoopState.storeWhnf
  cases Cached.isOpen e with
  | true =>
    exact setLoops_sim hs₁ rfl { hl with
      openWhnfC := hl.openWhnfC.insert DenE.fun (DenE.inj hs₁.state.wf) hi hr } rfl
  | false =>
    exact setLoops_sim hs₁ rfl { hl with
      whnfC := hl.whnfC.insert DenE.fun (DenE.inj hs₁.state.wf) hi hr } rfl

end ConRon.Bridge.Core
