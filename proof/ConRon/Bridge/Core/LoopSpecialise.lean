/-
# `ConRon.Bridge.Core.LoopSpecialise` — specialising a normalised body

What `Arena/LoopSpec.lean` does with a specialised recursor once it is there: a projection folded into
it, its rule before normalisation, and the walk that specialises what a normalised body is stuck on.
-/
module

public import ConRon.Bridge.Core.LoopMake
import ConRon.Bridge.Pers
import ConRon.Bridge.ExprOps.Subst
import ConRon.Bridge.Specs

public section

namespace ConRon.Bridge.Core

set_option autoImplicit false

open ConLeche ConRon.Arena ConRon.Bridge

variable {env : Env} {fe : IFEnv} {s : AState} {cs : Cached.CState}

/-! ## The specialised recursor at a spine's head -/

/-- con-leche: ConLeche/Cached/LoopSpec.lean:91-95 specHeadM — a number and its record. -/
@[expose] def DenHead (st : EStore) (p : Nat × ISpecRec) (p' : Nat × Cached.SpecRec) :
    Prop :=
  p.1 = p'.1 ∧ DenSpec st p.2 p'.2

instance : RelMono DenHead := ⟨fun hx h => ⟨h.1, RelMono.mono hx h.2⟩⟩

@[sim] theorem specHead_sim (hs : CRel env fe s cs) {i : EIdx} {e : Expr} (h : DenE s.store i e) :
    Sim env fe (OptRel DenHead) s cs (Arena.specHead i) (Cached.specHeadM e) := by
  unfold Arena.specHead Cached.specHeadM
  refine Sim.read (getAppFn_rd _ hs h) fun hd hhd => ?_
  refine Sim.twin (specNum?_sim hs hhd) fun o s₁ ho hs₁ hx _ => ?_
  cases ho
  cases Cached.specNum? e.getAppFn with
  | none => exact Sim.pure hs₁ .none
  | some k =>
    refine Sim.read (specAt_rd k) fun o ho => ?_
    subst ho
    show Sim _ _ _ _ _ _ (pure (cs.loops.specs[k]?.map (k, ·)))
    have h1 := specs_rel hs₁ k
    revert h1
    generalize s₁.caches.loops.specs[k]? = a; generalize cs.loops.specs[k]? = b
    intro h1
    cases h1 with
    | none => exact Sim.pure hs₁ .none
    | some h1 => exact Sim.pure hs₁ (.some ⟨rfl, h1⟩)

/-- con-leche: ConLeche/Cached/LoopSpec.lean:337-350 foldProjM -/
@[sim] theorem foldProj_sim (hs : CRel env fe s cs) {sn : NIdx} {sn' : ConLeche.Name} (j : Nat)
    {i : EIdx} {e : Expr} (hn : DenN s.store sn sn') (h : DenE s.store i e) :
    Sim env fe (OptRel DenE) s cs (Arena.foldProj sn j i) (Cached.foldProjM sn' j e) := by
  unfold Arena.foldProj Cached.foldProjM
  refine Sim.bind (specHead_sim hs h) fun o o' s₁ cs₁ ho hs₁ hx _ => ?_
  have hn := (RelMono.mono hx hn : DenN _ _ _)
  have h := (RelMono.mono hx h : DenE _ _ _)
  clear hs hx
  cases ho with
  | none => sim
  | @some p p' hp =>
    obtain ⟨k, sr⟩ := p; obtain ⟨k', sr'⟩ := p'
    obtain ⟨h1, h2⟩ := hp
    cases h1
    dsimp only at h2 ⊢
    rw [h2.majorPos]
    simp only [beq_iff_eq]
    sim

@[sim] theorem viewProj_rd (hs : CRel env fe s cs) {h : EIdx} {n : ConLeche.Name} {i : Nat} {b : Expr}
    (hd : DenE s.store h (.proj n i b)) : Rd s (viewProj h)
      (fun r => ∃ n' b', r = some (n', i, b') ∧ DenN s.store n' n ∧ DenE s.store b' b) := by
  intro r s' hr; cases hr
  refine ⟨rfl, ?_⟩
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (view_isSome_of_denote hd)
  have h1 := ViewRel.of_view hs hd hv
  cases h1 with
  | @proj n' _ _ b' _ h1 h2 =>
    refine ⟨n', b', ?_, h1, h2⟩
    have key : ∀ t : ETables, t.get h = some (.proj n' i b') → t.getProj h = some (n', i, b') := by
      intro t h
      simp only [ETables.get] at h
      repeat' split at h
      all_goals grind [ETables.getProj, Option.map_eq_some_iff]
    simp only [EStore.view, EStore.viewProj, EStore.persGetProj] at hv ⊢
    repeat' split at hv
    all_goals simp_all

/-- con-leche: ConLeche/Cached/LoopSpec.lean:352-356 foldHeadM -/
@[sim] theorem foldHead_sim (hs : CRel env fe s cs) {i : EIdx} {e : Expr} (h : DenE s.store i e) :
    Sim env fe (OptRel DenE) s cs (Arena.foldHead i) (Cached.foldHeadM e) := by
  unfold Arena.foldHead Cached.foldHeadM
  cases e <;> sim

/-! ## λs -/

theorem closeLamsNAt_sim (n : Nat) : ∀ {z b : EIdx} {b' : Expr} {s cs}, CRel env fe s cs →
    DenE s.store z (.sort .zero) → DenE s.store b b' →
    Sim env fe DenE s cs (closeLamsNAt z n b) (pure (Cached.closeLams n b')) := by
  induction n with
  | zero => intro z b b' s cs hs hz hb; exact Sim.pure hs hb
  | succ n ih => intro z b b' s cs hs hz hb; unfold closeLamsNAt Cached.closeLams; sim

/-- con-leche: ConLeche/Cached/LoopSpec.lean:360-364 closeLams -/
@[sim] theorem closeLamsN_sim (hs : CRel env fe s cs) (n : Nat) {b : EIdx} {b' : Expr}
    (hb : DenE s.store b b') :
    Sim env fe DenE s cs (closeLamsN n b) (pure (Cached.closeLams n b')) := by
  have h := @closeLamsNAt_sim env fe n
  unfold closeLamsN; sim

theorem lamCountFrom_sim (f : Nat) : ∀ {n : Nat} {i : EIdx} {e : Expr} {s cs}, CRel env fe s cs →
    DenE s.store i e → Sim env fe EqV s cs (lamCountFrom f i n) (pure (n + Cached.lamCount e)) := by
  induction f with
  | zero => intros; exact Sim.fail
  | succ f ih =>
    intro n i e s cs hs h
    unfold lamCountFrom
    cases e with
    | lam t b =>
      have hc : n + Cached.lamCount (.lam t b) = n + 1 + Cached.lamCount b := by
        simp only [Cached.lamCount]; omega
      rw [hc]; sim
    | _ => simp only [Cached.lamCount, Nat.add_zero]; sim

/-- con-leche: ConLeche/Cached/LoopSpec.lean:366-369 lamCount -/
@[sim] theorem lamCount_sim (hs : CRel env fe s cs) {i : EIdx} {e : Expr} (h : DenE s.store i e) :
    Sim env fe EqV s cs (Arena.lamCount i) (pure (Cached.lamCount e)) := by
  have := lamCountFrom_sim coreWalkFuel (n := 0) hs h
  rwa [Nat.zero_add] at this

/-- con-leche: ConLeche/Cached/LoopSpec.lean:371-374 withLamBody -/
@[sim] theorem withLamBody_sim (n : Nat) : ∀ {i w : EIdx} {e w' : Expr} {s cs}, CRel env fe s cs →
    DenE s.store i e → DenE s.store w w' →
    Sim env fe DenE s cs (Arena.withLamBody n i w) (pure (Cached.withLamBody n e w')) := by
  induction n with
  | zero => intro i w e w' s cs hs h hw; unfold Arena.withLamBody Cached.withLamBody; sim
  | succ n ih =>
    intro i w e w' s cs hs h hw
    unfold Arena.withLamBody
    cases e <;> (unfold Cached.withLamBody; sim)

/-! ## A specialised recursor at variables -/

theorem appBVars_sim (n : Nat) : ∀ {f : EIdx} {f' : Expr} {s cs}, CRel env fe s cs → DenE s.store f f' →
    Sim env fe DenE s cs (appBVars f n)
      (pure ((List.range n).reverse.foldl (fun f j => Expr.app f (.bvar j)) f')) := by
  induction n with
  | zero => intro f f' s cs hs h; exact Sim.pure hs h
  | succ n ih =>
    intro f f' s cs hs h
    unfold appBVars
    rw [List.range_succ, List.reverse_append, List.reverse_singleton, List.singleton_append,
      List.foldl_cons]
    sim

theorem range_foldl (n : Nat) (f : Expr) :
    (List.range n).foldl (fun f q => Expr.app f (.mkBvar (n - 1 - q))) f =
      (List.range n).reverse.foldl (fun f j => Expr.app f (.bvar j)) f := by
  have : (List.range n).reverse = (List.range n).map (fun q => n - 1 - q) := by
    apply List.ext_getElem (by simp)
    intro i h1 h2
    simp
  rw [this, List.foldl_map]
  simp only [Expr.mkBvar_eq]

@[sim] theorem appVars_sim : ∀ {ps : List Nat} {f : EIdx} {f' : Expr} {s cs}, CRel env fe s cs →
    DenE s.store f f' → Sim env fe DenE s cs (appVars f ps)
      (pure (ps.foldl (fun f j => Expr.app f (.bvar j)) f')) := by
  intro ps
  induction ps with
  | nil => intro f f' s cs hs h; exact Sim.pure hs h
  | cons p ps ih =>
    intro f f' s cs hs h; unfold appVars; rw [List.foldl_cons]; sim

/-- con-leche: ConLeche/Cached/LoopSpec.lean:376-386 specRuleBodyM — the body at the prefix. -/
theorem specRuleBodyAt_sim (hs : CRel env fe s cs) (i : Nat) {sr : ISpecRec} {sr' : Cached.SpecRec}
    (hr : DenSpec s.store sr sr') (n : Nat) {body : EIdx} {body' : Expr} (hb : DenE s.store body body') :
    Sim env fe DenE s cs (specRuleBodyAt i sr n body)
      (pure (Expr.instantiateLiftC body' (sr'.pre.toList.reverse ++ [(List.range sr'.k).foldl
        (fun f q => .app f (.mkBvar (sr'.k - 1 - q))) (Cached.specConst i)]) n)) := by
  unfold specRuleBodyAt
  have hpre := hr.pre
  refine Sim.twin (specConst_sim hs i) fun c s₃ hc hs₃ hx₃ _ => ?_
  refine Sim.twin (appBVars_sim sr.k hs₃ hc) fun R s₄ hR hs₄ hx₄ _ => ?_
  have hx := hx₃.trans hx₄
  have hpre := (RelMono.mono hx hpre : ArrRel DenE _ _ _)
  rw [← range_foldl, hr.k] at hR
  rw [Expr.instantiateLiftC_spec]
  refine instantiateLiftFast_sim hs₄ (hx.expr _ _ hb) ?_ _
  have := eidxCopyUpto_rel (k := sr.pre.size) (i := 0) hpre (out := #[R]) (.cons hR .nil)
  rw [List.reverse_append, List.reverse_reverse, List.reverse_singleton]
  rw [List.drop_zero, Nat.sub_zero, List.take_of_length_le (by
    rw [Array.length_toList]; exact Nat.le_of_eq hpre.size.symm)] at this
  exact this

/-- con-leche: ConLeche/Cached/LoopSpec.lean:376-386 specRuleBodyM -/
@[sim] theorem specRuleBody_sim (hs : CRel env fe s cs) (i : Nat) {sr : ISpecRec} {sr' : Cached.SpecRec}
    {rl : IRecRule} {rl' : RecRule} (hr : DenSpec s.store sr sr') (hl : DenRule s.store rl rl') :
    Sim env fe DenE s cs (specRuleBody fe i sr rl)
      (Cached.specRuleBodyM (mkFEnv env) i sr' rl') := by
  unfold specRuleBody Cached.specRuleBodyM
  have hfr := find?_rel hs hr.recN
  revert hfr
  generalize fe.find? sr.recN = a
  cases hst : env.find? sr'.recN with
  | none => intro hfr; cases hfr; exact Sim.fail
  | some ci =>
    intro hfr
    cases hfr with | some hfr =>
    cases hfr with
    | recInfo hcv hrs =>
      rename_i rs rs'
      dsimp only
      have hfd := findRule_rel hs hl.ctor hrs
      revert hfd
      generalize Arena.findRule rs rl.ctor = o
      cases hf : List.find? (fun r => r.ctor == rl'.ctor) rs' with
      | none => intro hfd; cases hfd; exact Sim.fail
      | some rs₀ =>
        intro hfd
        cases hfd with
        | some hfd =>
          obtain ⟨hl₀, _⟩ := hfd
          dsimp only
          refine Sim.con (ruleBodyAtM_cn hs hst hf) fun cs₁ hs₁ => ?_
          refine Sim.twin (ruleBodyAt_sim hs₁ hst hf hl₀.nfields hr.recN hl.ctor hcv.lps hl₀.rhs hr.us)
            fun body s₂ hb hs₂ hx _ => ?_
          rw [hl.nfields]
          exact specRuleBodyAt_sim hs₂ i (RelMono.mono hx hr) _ hb
    | _ => exact Sim.fail

/-- con-leche: ConLeche/Cached/LoopSpec.lean:388-394 getProjSpecsM -/
@[sim] theorem getProjSpecs_sim : ∀ {ps : List (NIdx × Nat)} {ps' : List (ConLeche.Name × Nat)} {i : Nat}
    {s cs}, CRel env fe s cs → ListRel DenProj s.store ps ps' →
    Sim env fe EqV s cs (getProjSpecs i ps) (Cached.getProjSpecsM i ps') := by
  intro ps
  induction ps with
  | nil => intro ps' i s cs hs h; cases h; exact Sim.pure hs rfl
  | cons p ps ih =>
    intro ps' i s cs hs h
    cases h with | @cons _ p' _ ps' h1 h2 =>
    obtain ⟨sn, j⟩ := p; obtain ⟨sn', j'⟩ := p'
    obtain ⟨h1, h3⟩ := h1
    cases h3
    unfold getProjSpecs Cached.getProjSpecsM
    refine Sim.conGet (Sim.read (specAt_rd i) fun o ho => ?_)
    subst ho
    have h3 := specs_rel hs i
    generalize s.caches.loops.specs[i]? = a at h3 ⊢; generalize cs.loops.specs[i]? = b at h3 ⊢
    cases h3 with
    | none => exact Sim.fail
    | some h3 => sim

/-- con-leche: ConLeche/Cached/LoopSpec.lean:396-405 specAppM -/
@[sim] theorem specApp_sim (hs : CRel env fe s cs) {c : NIdx} {c' : ConLeche.Name} {us : LsIdx}
    {us' : List Level} {mI rP nP nP' : Nat} {isK : Bool} {rs : List IRecRule}
    {rs' : List RecRule} {pre as : Array EIdx} {pre' A : Array Expr} {ps : List (NIdx × Nat)}
    {ps' : List (ConLeche.Name × Nat)} (hc : DenN s.store c c')
    (hus : DenLs s.store us us') (hr : ListRel DenRule s.store rs rs') (hnp : EqV s.store nP nP')
    (hp : ArrRel DenE s.store pre pre') (hps : ListRel DenProj s.store ps ps')
    (ha : ArrRel DenE s.store as A) (n : Nat) :
    Sim env fe DenE s cs (specApp c us mI rP isK rs nP pre ps as n)
      (Cached.specAppM c' us' mI rP isK rs' nP' pre' ps' A n) := by
  cases hnp
  unfold specApp Cached.specAppM
  sim

/-! ## What may be specialised -/

theorem specialisableRules_rel (hs : CRel env fe s cs) (isK : Bool) (nP : Nat) {rs : List IRecRule}
    {rs' : List RecRule} (h : ListRel DenRule s.store rs rs') :
    specialisableRules fe isK nP rs = rs'.all fun rl =>
      match env.find? rl.ctor with
      | some (.ctorInfo cvj nP' _ induct) =>
        nP' == nP && iotaNoCert env.find? isK induct (recFireLevelCount rl cvj.levelParams)
      | _ => false := by
  induction h with
  | nil => rfl
  | cons h1 _ ih =>
    rw [List.all_cons, specialisableRules, ← ih]
    have := find?_rel hs h1.ctor
    revert this
    generalize fe.find? _ = a; generalize env.find? _ = b
    intro h
    cases h with
    | none => rfl
    | some h =>
      cases h with
      | ctorInfo hcv hT =>
        dsimp only
        rw [show Arena.iotaNoCert fe isK _ _ = _ from iotaNoCert_rel hs isK hT
          (recFireLevelCount_rel h1 hcv.lps)]
        split <;> rename_i h <;> simp [h]
      | _ => rfl

@[sim] theorem specialisable_sim (hs : CRel env fe s cs) {cv : IConstantVal} {cv' : ConstantVal}
    {us : LsIdx} {us' : List Level} (mI rP : Nat) (isK : Bool) {rs : List IRecRule} {rs' : List RecRule}
    (hc : DenCV s.store cv cv') (hu : DenLs s.store us us') (hr : ListRel DenRule s.store rs rs') :
    Sim env fe EqV s cs (Arena.specialisable fe cv us mI rP isK rs)
      (pure (Cached.specialisable env.find? cv' us' mI rP isK rs')) := by
  have h1 := hc.lps.length
  have h2 := specialisableRules_rel hs isK (Cached.ctorParams env.find? rs') hr
  have h3 : Arena.ctorParams fe rs = _ := ctorParams_rel hs hr
  unfold Arena.specialisable
  refine Sim.read (viewLsLen_rd hu) fun o ho => ?_
  subst ho
  dsimp only
  have key : Cached.specialisable env.find? cv' us' mI rP isK rs' =
      if us'.length ≠ cv.levelParams.length then false else if mI < rP then false else
        if (Expr.peelPis (mI + 1) cv'.type).isSome then specialisableRules fe isK (Arena.ctorParams fe rs) rs
        else false := by
    rw [h3, h2, h1]
    unfold Cached.specialisable
    rw [show (us'.length == cv'.levelParams.length) = decide (us'.length = cv'.levelParams.length)
      from rfl, show decide (rP ≤ mI) = !decide (mI < rP) by
        rw [← decide_not]; exact decide_eq_decide.mpr (by omega)]
    by_cases a1 : us'.length = cv'.levelParams.length <;> by_cases a2 : mI < rP <;>
      cases (Expr.peelPis (mI + 1) cv'.type).isSome <;> simp [a1, a2] <;> rfl
  rw [key]
  clear key h1 h2 h3
  split
  · exact Sim.pure hs rfl
  · split
    · exact Sim.pure hs rfl
    · refine Sim.read (peelPis_rd hs hc.type _) fun o ho => ?_
      revert ho
      generalize Expr.peelPis (mI + 1) cv'.type = b
      intro ho
      cases ho with
      | none => exact Sim.pure hs rfl
      | some _ => exact Sim.pure hs rfl

attribute [sim_simp] Option.getD_none Option.getD_some

/-! ## The walk -/

@[simrel] theorem setEidx_rel {st : EStore} {as : Array EIdx} {A : Array Expr} {x : EIdx} {x' : Expr}
    (h : ArrRel DenE st as A) (hx : DenE st x x') {i : Nat} (hi : i < as.size) :
    ArrRel DenE st (setEidx as i x) (A.set! i x') := by
  have hsz := h.size
  unfold ArrRel setEidx
  rw [ExprOps.eidxCopyUpto_toList, Array.toList_push, ExprOps.eidxCopyUpto_toList]
  rw [Array.set!_eq_setIfInBounds, Array.toList_setIfInBounds, List.set_eq_take_append_cons_drop,
    ite_eq_left (by simpa using by omega)]
  have h1 := (h : ListRel DenE st _ _).take i
  have h2 := (h : ListRel DenE st _ _).drop (i + 1)
  rw [List.take_of_length_le (l := List.drop (i + 1) as.toList) (by simp)]
  simpa using h1.append (.cons hx h2)

theorem anyNonBVar_eq (hs : CRel env fe s cs) {as : Array EIdx} {A : Array Expr}
    (h : ArrRel DenE s.store as A) (k n : Nat) : ∀ {i : Nat}, k - i ≤ n →
    anyNonBVar as i k = (((A.toList.take k).drop i).any fun a => !(a matches .bvar _)) := by
  have hsz := h.size
  induction n with
  | zero =>
    intro i hn
    unfold anyNonBVar
    rw [dite_eq_right (by omega), List.drop_eq_nil_of_le (by simp; omega)]; rfl
  | succ n ih =>
    intro i hn
    unfold anyNonBVar
    by_cases hi : i < k ∧ i < as.size
    · have hiA : i < A.size := by omega
      have h1 : DenE s.store as[i] A[i] := by
        have := h.get (i := i) (by simpa using hi.2) default (.bvar 0)
        simpa [List.getD_eq_getElem?_getD, hi.2, hiA] using this
      rw [dite_eq_left hi, List.drop_eq_getElem_cons (by simp; omega), List.any_cons, ← ih (by omega),
        h1.tag hs]
      simp only [List.getElem_take, Array.getElem_toList]
      cases A[i] <;> rfl
    · rw [dite_eq_right hi, List.drop_eq_nil_of_le (by simp; omega)]; rfl

theorem instPre_sim {opn : Bool} {as : Array EIdx} {A : Array Expr} {pre : Array EIdx} (k n : Nat) :
    ∀ {i : Nat} {out : Array EIdx} {l O : List Expr} {s cs}, pre.size - i ≤ n → CRel env fe s cs →
      ArrRel DenE s.store as A → ListRel DenE s.store (pre.toList.drop i) l → ArrL s.store out O →
      Sim env fe ArrL s cs (instPre opn pre as k i out)
        (pure (O ++ l.map (Cached.instRevRangeAt opn · A 0 k))) := by
  induction n with
  | zero =>
    intro i out l O s cs hn hs ha h ho
    unfold instPre
    rw [dite_eq_right (by omega), ListRel.drop_nil (by omega) h]
    exact Sim.pure hs (by simpa using ho)
  | succ n ih =>
    intro i out l O s cs hn hs ha h ho
    unfold instPre
    by_cases hi : i < pre.size
    · obtain ⟨x, l, rfl, h1, h2⟩ := ListRel.drop_getElem hi h
      rw [dite_eq_left hi]
      refine Sim.twin (instRevRangeAt_sim hs opn h1 ha 0 k) fun y s₁ hy hs₁ hx _ => ?_
      have := ih (i := i + 1) (out := out.push y) (O := O ++ [Cached.instRevRangeAt opn x A 0 k]) (by omega)
        hs₁ (RelMono.mono hx ha) (RelMono.mono hx h2) (by
          unfold ArrL; rw [Array.toList_push]
          exact (RelMono.mono hx ho : ListRel DenE _ _ _).append (.cons hy .nil))
      simpa using this
    · rw [dite_eq_right hi, ListRel.drop_nil hi h]
      exact Sim.pure hs (by simpa using ho)

@[sim] theorem instPre_sim' (hs : CRel env fe s cs) (opn : Bool) {as pre : Array EIdx}
    {A pre' : Array Expr} (ha : ArrRel DenE s.store as A) (hp : ArrRel DenE s.store pre pre') (k : Nat) :
    Sim env fe (ArrRel DenE) s cs (instPre opn pre as k 0 #[])
      (pure (pre'.map (Cached.instRevRangeAt opn · A 0 k))) := by
  have := instPre_sim (opn := opn) k _ (Nat.le_refl _) hs ha (i := 0) (out := #[]) (O := []) hp .nil
  intro r s' hr
  obtain ⟨_, _, h1, h2, h3, h4⟩ := this r s' hr
  cases h1
  refine ⟨_, _, rfl, ?_, h3, h4⟩
  have h2 : ListRel DenE _ _ _ := h2
  unfold ArrRel
  rw [Array.toList_map]
  exact h2

/-- con-leche: ConLeche/Cached/LoopSpec.lean:407-463 specialiseArgM — the argument at position `n`
from the end, specialised. -/
theorem specialiseArgM_eq {find? : ConLeche.Name → Option ConstantInfo} : ∀ {n : Nat} {e x : Expr},
    e.getAppArgs.reverse[n]? = some x → Cached.specialiseArgM find? e n = Cached.specialiseM find? x := by
  intro n
  induction n with
  | zero =>
    intro e x h
    cases e with
    | app f a =>
      simp only [Expr.getAppArgs, List.reverse_append, List.reverse_singleton, List.singleton_append,
        List.getElem?_cons_zero, Option.some.injEq] at h
      subst h; rw [Cached.specialiseArgM.eq_def]
    | _ => simp [Expr.getAppArgs] at h
  | succ n ih =>
    intro e x h
    cases e with
    | app f a =>
      simp only [Expr.getAppArgs, List.reverse_append, List.reverse_singleton, List.singleton_append,
        List.getElem?_cons_succ] at h
      rw [Cached.specialiseArgM.eq_def]; exact ih h
    | _ => simp [Expr.getAppArgs] at h

/-- con-leche: none — an argument by its position from either end. -/
theorem specialiseArg_at {find? : ConLeche.Name → Option ConstantInfo} {e x : Expr} {i : Nat}
    (hx : (Cached.getAppArgsArr e)[i]? = some x) :
    Cached.specialiseArgM find? e ((Cached.getAppArgsArr e).size - 1 - i) = Cached.specialiseM find? x := by
  have hi : i < (Cached.getAppArgsArr e).size := by
    rcases Nat.lt_or_ge i (Cached.getAppArgsArr e).size with h | h
    · exact h
    · rw [Array.getElem?_eq_none h] at hx; exact nomatch hx
  rw [← Array.getElem?_toList, Cached.getAppArgsArr_toList] at hx
  rw [Cached.getAppArgsArr_size] at hi ⊢
  apply specialiseArgM_eq
  rw [List.getElem?_reverse (by omega), show e.getAppArgs.length - 1 - (e.getAppArgs.length - 1 - i) = i by omega]
  exact hx

/-- con-leche: none — an entry of the twin's vector, against con-leche's. -/
theorem ArrRel.getElem {st : EStore} {as : Array EIdx} {A : Array Expr} (h : ArrRel DenE st as A) {i : Nat}
    (hi : i < as.size) : ∃ x, A[i]? = some x ∧ DenE st as[i] x := by
  have hiA : i < A.size := by have := h.size; omega
  refine ⟨A[i], Array.getElem?_eq_getElem hiA, ?_⟩
  have := ListRel.get h (i := i) (by simpa using hi) default (.bvar 0)
  simpa [List.getD_eq_getElem?_getD, hi, hiA] using this

theorem clampTo_of_lt {n m : Nat} (h : n < m) : clampTo n m = n := by unfold clampTo; exact ite_eq_left h

section Walk

variable (env fe)

/-- con-leche: ConLeche/Cached/LoopSpec.lean:407-463 specialiseM — the statement at a fuel. -/
@[expose] def SpecialiseOK (n : Nat) : Prop := ∀ {i : EIdx} {e : Expr} {s cs}, CRel env fe s cs →
  DenE s.store i e → Sim env fe DenE s cs (Arena.specialise fe n i) (Cached.specialiseM env.find? e)

variable {env fe}

theorem specialiseConst_sim {n : Nat} (ih : SpecialiseOK env fe n) (hs : CRel env fe s cs) {i h : EIdx}
    {e : Expr} {c : ConLeche.Name} {us : List Level} (hi : DenE s.store i e)
    (hh : DenE s.store h (.const c us)) :
    Sim env fe DenE s cs (Arena.specialiseConst fe (n + 1) i h) (
      match env.find? c with
      | some (.recInfo cv mI rP isK rules) =>
        if mI < (Cached.getAppArgsArr e).size && Cached.specialisable env.find? cv us mI rP isK rules then do
          let major ← Cached.specialiseArgM env.find? e ((Cached.getAppArgsArr e).size - 1 - mI)
          Cached.specAppM c us mI rP isK rules (Cached.ctorParams env.find? rules)
            ((Cached.getAppArgsArr e).extract 0 rP) [] ((Cached.getAppArgsArr e).set! mI major) rP
        else pure e
      | _ => pure e) := by
  unfold Arena.specialiseConst
  refine Sim.read (viewConst_rd hs hh) fun o ho => ?_
  obtain ⟨c₁, us₁, rfl, hc, hus⟩ := ho
  dsimp only
  have hf := find?_rel hs hc
  cases hfc : env.find? c with
  | none =>
    rw [hfc] at hf
    generalize fe.find? c₁ = a at hf ⊢
    cases hf; exact Sim.pure hs hi
  | some ci =>
    rw [hfc] at hf
    generalize fe.find? c₁ = a at hf ⊢
    cases hf with | some hf =>
    cases hf with
    | @recInfo cv cv' mI rP isK rs rs' hcv hrs =>
      dsimp only
      refine Sim.read (getAppArgs_rd _ hs hi) fun as has => ?_
      have ha := argsArr_rel has
      have hsz := ha.size
      rw [clampTo_eq_min] 
      by_cases hm : mI < as.toArray.size
      · have hm' : mI < (Cached.getAppArgsArr e).size := by omega
        have hmin : min mI as.toArray.size = mI := Nat.min_eq_left (Nat.le_of_lt hm)
        simp only [hmin, dite_eq_left hm, decide_eq_true hm', Bool.true_and]
        refine Sim.twin (specialisable_sim hs mI rP isK hcv hus hrs) fun b s₁ hb hs₁ hx _ => ?_
        cases hb
        have hi := (RelMono.mono hx hi : DenE _ _ _)
        cases Cached.specialisable env.find? cv' us mI rP isK rs' with
        | false => exact Sim.pure hs₁ hi
        | true =>
          have ha := (RelMono.mono hx ha : ArrRel DenE _ _ _)
          obtain ⟨x, hx1, hx2⟩ := ha.getElem hm
          simp only [ite_true]
          rw [specialiseArg_at hx1]
          refine Sim.bind (ih hs₁ hx2) fun major major' s₂ cs₂ h1 hs₂ hx' _ => ?_
          have hxx := hx.trans hx'
          have ha := (RelMono.mono hx' ha : ArrRel DenE _ _ _)
          have hset := setEidx_rel ha h1 hm
          have hcp := ctorParams_rel hs hrs
          have hsa := specApp_sim (mI := mI) (rP := rP) (isK := isK) (ps := []) (ps' := []) hs₂ (RelMono.mono hxx hc)
            (RelMono.mono hxx hus) (RelMono.mono hxx hrs) (hcp : EqV s₂.store _ _)
            (extract_rel ha 0 rP) .nil hset rP
          have hss : (setEidx as.toArray mI major).size = as.toArray.size := by
            rw [hset.size, hsz]; simp
          rw [eidxCopyUpto_clamp]
          unfold specApp at hsa ⊢
          have hcl := mkAppNFrom_clamp (as := setEidx as.toArray mI major) (i := rP)
          rw [hss] at hcl
          simpa only [hcl] using hsa
      · have hm' : ¬ mI < (Cached.getAppArgsArr e).size := by omega
        rw [dite_eq_right (by omega), decide_eq_false hm', Bool.false_and]
        exact Sim.pure hs hi
    | _ => exact Sim.pure hs hi

theorem specialiseSpec_sim {n : Nat} (ih : SpecialiseOK env fe n) (hs : CRel env fe s cs) {i : EIdx}
    {e : Expr} (hi : DenE s.store i e) :
    Sim env fe DenE s cs (Arena.specialiseSpec fe (n + 1) i) (do
      match ← Cached.specHeadM e with
      | some (_, sr) =>
        if sr.majorPos < (Cached.getAppArgsArr e).size &&
            ((Cached.getAppArgsArr e).extract 0 sr.k).any (fun a => !(a matches .bvar _)) then do
          let major ← Cached.specialiseArgM env.find? e ((Cached.getAppArgsArr e).size - 1 - sr.majorPos)
          Cached.specAppM sr.recN sr.us sr.mI sr.rP sr.isK sr.rules sr.nP
            (sr.pre.map (Cached.instRevRangeAt ((Cached.getAppArgsArr e).any Cached.isOpen) ·
              (Cached.getAppArgsArr e) 0 sr.k)) sr.projs
            ((Cached.getAppArgsArr e).set! sr.majorPos major) sr.k
        else pure e
      | none => pure e) := by
  unfold Arena.specialiseSpec
  refine Sim.bind (specHead_sim hs hi) fun o o' s₁ cs₁ ho hs₁ hx _ => ?_
  have hi := (RelMono.mono hx hi : DenE _ _ _)
  cases ho with
  | none => exact Sim.pure hs₁ hi
  | @some p p' hp =>
    obtain ⟨k, sr⟩ := p; obtain ⟨k', sr'⟩ := p'
    obtain ⟨_, h2⟩ := hp
    dsimp only at h2 ⊢
    refine Sim.read (getAppArgs_rd _ hs₁ hi) fun as has => ?_
    have ha := argsArr_rel has
    have hsz := ha.size
    rw [h2.majorPos, h2.k]
    have hany := anyNonBVar_eq hs₁ ha sr'.k _ (i := 0) (Nat.le_refl _)
    have hany' : anyNonBVar as.toArray 0 (clampTo sr'.k as.toArray.size) =
        ((Cached.getAppArgsArr e).extract 0 sr'.k).any (fun a => !(a matches .bvar _)) := by
      rw [anyNonBVar_eq hs₁ ha _ _ (Nat.le_refl _), ← Array.any_toList, Array.toList_extract,
        List.extract_eq_take_drop, List.drop_zero, List.drop_zero, Nat.sub_zero, clampTo_eq_min, hsz]
      congr 1
      rcases Nat.le_total sr'.k (Cached.getAppArgsArr e).size with h | h
      · rw [Nat.min_eq_left h]
      · rw [Nat.min_eq_right h, List.take_of_length_le (by simp),
          List.take_of_length_le (by simpa using h)]
    by_cases hm : sr'.majorPos < as.toArray.size
    · have hm' : sr'.majorPos < (Cached.getAppArgsArr e).size := by omega
      rw [clampTo_of_lt hm, dite_eq_left hm, decide_eq_true hm', Bool.true_and]
      refine Sim.ite (by rw [hany']; exact Iff.rfl) (fun _ _ => ?_) fun _ _ => Sim.pure hs₁ hi
      · obtain ⟨x, hx1, hx2⟩ := ha.getElem hm
        rw [specialiseArg_at hx1]
        refine Sim.bind (ih hs₁ hx2) fun major major' s₂ cs₂ h1 hs₂ hx' _ => ?_
        have ha := (RelMono.mono hx' ha : ArrRel DenE _ _ _)
        have h2 := (RelMono.mono hx' h2 : DenSpec _ _ _)
        refine Sim.twin (anyOpen_sim' hs₂ ha) fun o s₃ ho hs₃ hx₃ _ => ?_
        cases ho
        have ha := (RelMono.mono hx₃ ha : ArrRel DenE _ _ _)
        have h2 := (RelMono.mono hx₃ h2 : DenSpec _ _ _)
        have h1 := (RelMono.mono hx₃ h1 : DenE _ _ _)
        have hpre := instPre_sim' hs₃ ((Cached.getAppArgsArr e).any Cached.isOpen) ha h2.pre
          (clampTo sr'.k as.toArray.size)
        have hcl : ∀ x, Cached.instRevRangeAt ((Cached.getAppArgsArr e).any Cached.isOpen) x
            (Cached.getAppArgsArr e) 0 (clampTo sr'.k as.toArray.size) =
            Cached.instRevRangeAt ((Cached.getAppArgsArr e).any Cached.isOpen) x
            (Cached.getAppArgsArr e) 0 sr'.k := by
          intro x
          rw [hsz, clampTo_eq_min]
          rcases Nat.le_total sr'.k (Cached.getAppArgsArr e).size with h | h
          · rw [Nat.min_eq_left h]
          · rw [Nat.min_eq_right h]
            unfold Cached.instRevRangeAt
            split
            · congr 3
              apply Array.toList_inj.mp
              simp only [Array.toList_extract, List.extract_eq_take_drop, List.drop_zero, Nat.sub_zero]
              rw [List.take_of_length_le (by simp), List.take_of_length_le (by simpa using h)]
            · rw [Expr.instantiateRevRange_spec, Expr.instantiateRevRange_spec]
              congr 3
              apply Array.toList_inj.mp
              simp only [Array.toList_extract, List.extract_eq_take_drop, List.drop_zero, Nat.sub_zero]
              rw [List.take_of_length_le (by simp), List.take_of_length_le (by simpa using h)]
        simp only [hcl] at hpre
        refine Sim.twin hpre fun pre s₄ hp hs₄ hx₄ _ => ?_
        have ha := (RelMono.mono hx₄ ha : ArrRel DenE _ _ _)
        have h2 := (RelMono.mono hx₄ h2 : DenSpec _ _ _)
        have h1 := (RelMono.mono hx₄ h1 : DenE _ _ _)
        have hset := setEidx_rel ha h1 hm
        rw [h2.mI, h2.rP, h2.isK]
        have hsa := specApp_sim (mI := sr'.mI) (rP := sr'.rP) (isK := sr'.isK) hs₄ h2.recN h2.us h2.rules (h2.nP : EqV s₄.store _ _) hp h2.projs hset sr'.k
        have hss : (setEidx as.toArray sr'.majorPos major).size = as.toArray.size := by
          rw [hset.size, hsz]; simp
        unfold specApp at hsa ⊢
        have hcl := mkAppNFrom_clamp (as := setEidx as.toArray sr'.majorPos major) (i := sr'.k)
        rw [hss] at hcl
        simpa only [hcl] using hsa
    · have hm' : ¬ sr'.majorPos < (Cached.getAppArgsArr e).size := by omega
      rw [dite_eq_right (by rw [clampTo_eq_min]; omega), decide_eq_false hm', Bool.false_and]
      exact Sim.pure hs₁ hi

theorem specialiseHead_sim : ∀ (n : Nat), (∀ m < n, SpecialiseOK env fe m) → ∀ {i : EIdx} {e : Expr}
    {s cs}, CRel env fe s cs → DenE s.store i e →
    Sim env fe DenE s cs (Arena.specialiseHead fe n i) (Cached.specialiseHeadM env.find? e) := by
  intro n
  induction n with
  | zero => intros; exact Sim.fail
  | succ n ih =>
    intro ihs i e s cs hs hi
    have ih := fun {i e s cs} => ih (fun m hm => ihs m (by omega)) (i := i) (e := e) (s := s) (cs := cs)
    have hsp := fun {i e s cs} => ihs n (by omega) (i := i) (e := e) (s := s) (cs := cs)
    unfold Arena.specialiseHead
    rw [Cached.specialiseHeadM.eq_def]
    cases e <;> sim

/-- con-leche: ConLeche/Cached/LoopSpec.lean:407-463 specialiseM — **the walk that specialises what a
normalised body is stuck on**. -/
theorem specialise_ok : ∀ n, SpecialiseOK env fe n := by
  intro n
  induction n using Nat.strongRecOn with | ind n ih => ?_
  intro i e s cs hs hi
  cases n with
  | zero => exact Sim.fail
  | succ n =>
    unfold Arena.specialise
    rw [Cached.specialiseM.eq_def]
    refine Sim.read (getAppFn_rd _ hs hi) fun h hh => ?_
    have htag := hh.tag hs
    rw [htag]
    cases hf : e.getAppFn with
    | proj sn j b =>
      exact specialiseHead_sim n (fun m hm => ih m (by omega)) hs hi
    | const c us =>
      rw [hf] at hh
      cases n with
      | zero => exact Sim.fail
      | succ n => exact specialiseConst_sim (ih n (by omega)) hs hi hh
    | fvar k t =>
      cases n with
      | zero => exact Sim.fail
      | succ n => exact specialiseSpec_sim (ih n (by omega)) hs hi
    | _ => exact Sim.pure hs hi

end Walk

@[sim] theorem specialise_sim (hs : CRel env fe s cs) (n : Nat) {i : EIdx} {e : Expr}
    (hi : DenE s.store i e) :
    Sim env fe DenE s cs (Arena.specialise fe n i) (Cached.specialiseM env.find? e) :=
  specialise_ok n hs hi

/-! ## The constants the core computes with -/

section Pins

@[sim] theorem natAddName_rd (hs : CRel env fe s cs) :
    Rd s Arena.natAddName (fun r => DenN s.store r ConLeche.natAddName) :=
  .of_triple (pinAt_spec s _ hs.pins) fun _ h => h _ rfl

@[sim] theorem natSubName_rd (hs : CRel env fe s cs) :
    Rd s Arena.natSubName (fun r => DenN s.store r ConLeche.natSubName) :=
  .of_triple (pinAt_spec s _ hs.pins) fun _ h => h _ rfl

@[sim] theorem natMulName_rd (hs : CRel env fe s cs) :
    Rd s Arena.natMulName (fun r => DenN s.store r ConLeche.natMulName) :=
  .of_triple (pinAt_spec s _ hs.pins) fun _ h => h _ rfl

@[sim] theorem natPowName_rd (hs : CRel env fe s cs) :
    Rd s Arena.natPowName (fun r => DenN s.store r ConLeche.natPowName) :=
  .of_triple (pinAt_spec s _ hs.pins) fun _ h => h _ rfl

@[sim] theorem natBeqName_rd (hs : CRel env fe s cs) :
    Rd s Arena.natBeqName (fun r => DenN s.store r ConLeche.natBeqName) :=
  .of_triple (pinAt_spec s _ hs.pins) fun _ h => h _ rfl

@[sim] theorem natBleName_rd (hs : CRel env fe s cs) :
    Rd s Arena.natBleName (fun r => DenN s.store r ConLeche.natBleName) :=
  .of_triple (pinAt_spec s _ hs.pins) fun _ h => h _ rfl

@[sim] theorem natDivName_rd (hs : CRel env fe s cs) :
    Rd s Arena.natDivName (fun r => DenN s.store r ConLeche.natDivName) :=
  .of_triple (pinAt_spec s _ hs.pins) fun _ h => h _ rfl

@[sim] theorem natModName_rd (hs : CRel env fe s cs) :
    Rd s Arena.natModName (fun r => DenN s.store r ConLeche.natModName) :=
  .of_triple (pinAt_spec s _ hs.pins) fun _ h => h _ rfl

@[sim] theorem natGcdName_rd (hs : CRel env fe s cs) :
    Rd s Arena.natGcdName (fun r => DenN s.store r ConLeche.natGcdName) :=
  .of_triple (pinAt_spec s _ hs.pins) fun _ h => h _ rfl

@[sim] theorem natLandName_rd (hs : CRel env fe s cs) :
    Rd s Arena.natLandName (fun r => DenN s.store r ConLeche.natLandName) :=
  .of_triple (pinAt_spec s _ hs.pins) fun _ h => h _ rfl

@[sim] theorem natLorName_rd (hs : CRel env fe s cs) :
    Rd s Arena.natLorName (fun r => DenN s.store r ConLeche.natLorName) :=
  .of_triple (pinAt_spec s _ hs.pins) fun _ h => h _ rfl

@[sim] theorem natXorName_rd (hs : CRel env fe s cs) :
    Rd s Arena.natXorName (fun r => DenN s.store r ConLeche.natXorName) :=
  .of_triple (pinAt_spec s _ hs.pins) fun _ h => h _ rfl

@[sim] theorem natShiftLeftName_rd (hs : CRel env fe s cs) :
    Rd s Arena.natShiftLeftName (fun r => DenN s.store r ConLeche.natShiftLeftName) :=
  .of_triple (pinAt_spec s _ hs.pins) fun _ h => h _ rfl

@[sim] theorem natShiftRightName_rd (hs : CRel env fe s cs) :
    Rd s Arena.natShiftRightName (fun r => DenN s.store r ConLeche.natShiftRightName) :=
  .of_triple (pinAt_spec s _ hs.pins) fun _ h => h _ rfl

end Pins

/-- con-leche: ConLeche/Cached/LoopSpec.lean:236-261 litOpsOk — the operations' names. -/
@[expose] def litOpNames' : List ConLeche.Name :=
  [ConLeche.natAddName, ConLeche.natSubName, ConLeche.natMulName, ConLeche.natPowName,
    ConLeche.natBeqName, ConLeche.natBleName, ConLeche.natDivName, ConLeche.natModName,
    ConLeche.natGcdName, ConLeche.natLandName, ConLeche.natLorName, ConLeche.natXorName,
    ConLeche.natShiftLeftName, ConLeche.natShiftRightName, ConLeche.byteArraySizeName,
    ConLeche.byteArrayGetAsNatName]

theorem litOpNames_rd (hs : CRel env fe s cs) :
    Rd s Arena.litOpNames (fun r => ListRel DenN s.store r litOpNames') := by
  intro r s' hr
  unfold Arena.litOpNames at hr
  replace hr := AM.bind_ok hr; obtain ⟨_, _, h, hr⟩ := hr
  obtain ⟨rfl, d0⟩ := natAddName_rd hs _ _ h; clear h
  replace hr := AM.bind_ok hr; obtain ⟨_, _, h, hr⟩ := hr
  obtain ⟨rfl, d1⟩ := natSubName_rd hs _ _ h; clear h
  replace hr := AM.bind_ok hr; obtain ⟨_, _, h, hr⟩ := hr
  obtain ⟨rfl, d2⟩ := natMulName_rd hs _ _ h; clear h
  replace hr := AM.bind_ok hr; obtain ⟨_, _, h, hr⟩ := hr
  obtain ⟨rfl, d3⟩ := natPowName_rd hs _ _ h; clear h
  replace hr := AM.bind_ok hr; obtain ⟨_, _, h, hr⟩ := hr
  obtain ⟨rfl, d4⟩ := natBeqName_rd hs _ _ h; clear h
  replace hr := AM.bind_ok hr; obtain ⟨_, _, h, hr⟩ := hr
  obtain ⟨rfl, d5⟩ := natBleName_rd hs _ _ h; clear h
  replace hr := AM.bind_ok hr; obtain ⟨_, _, h, hr⟩ := hr
  obtain ⟨rfl, d6⟩ := natDivName_rd hs _ _ h; clear h
  replace hr := AM.bind_ok hr; obtain ⟨_, _, h, hr⟩ := hr
  obtain ⟨rfl, d7⟩ := natModName_rd hs _ _ h; clear h
  replace hr := AM.bind_ok hr; obtain ⟨_, _, h, hr⟩ := hr
  obtain ⟨rfl, d8⟩ := natGcdName_rd hs _ _ h; clear h
  replace hr := AM.bind_ok hr; obtain ⟨_, _, h, hr⟩ := hr
  obtain ⟨rfl, d9⟩ := natLandName_rd hs _ _ h; clear h
  replace hr := AM.bind_ok hr; obtain ⟨_, _, h, hr⟩ := hr
  obtain ⟨rfl, d10⟩ := natLorName_rd hs _ _ h; clear h
  replace hr := AM.bind_ok hr; obtain ⟨_, _, h, hr⟩ := hr
  obtain ⟨rfl, d11⟩ := natXorName_rd hs _ _ h; clear h
  replace hr := AM.bind_ok hr; obtain ⟨_, _, h, hr⟩ := hr
  obtain ⟨rfl, d12⟩ := natShiftLeftName_rd hs _ _ h; clear h
  replace hr := AM.bind_ok hr; obtain ⟨_, _, h, hr⟩ := hr
  obtain ⟨rfl, d13⟩ := natShiftRightName_rd hs _ _ h; clear h
  replace hr := AM.bind_ok hr; obtain ⟨_, _, h, hr⟩ := hr
  obtain ⟨rfl, d14⟩ := byteArraySizeName_rd hs _ _ h; clear h
  replace hr := AM.bind_ok hr; obtain ⟨_, _, h, hr⟩ := hr
  obtain ⟨rfl, d15⟩ := byteArrayGetAsNatName_rd hs _ _ h; clear h
  cases hr
  exact ⟨rfl, .cons d0 <| .cons d1 <| .cons d2 <| .cons d3 <| .cons d4 <| .cons d5 <| .cons d6 <| .cons d7 <| .cons d8 <| .cons d9 <| .cons d10 <| .cons d11 <| .cons d12 <| .cons d13 <| .cons d14 <| .cons d15 .nil⟩

/-- con-leche: ConLeche/Cached/LoopSpec.lean:236-261 litOpsOk — each name is a definition where it is
stored. -/
@[expose] def allDefn (env : Env) (ns : List ConLeche.Name) : Bool := ns.all fun c =>
  match env.find? c with
  | none | some (.defnInfo ..) => true
  | _ => false

theorem allDefnOrAbsent_rel (hs : CRel env fe s cs) {ns : List NIdx} {ns' : List ConLeche.Name}
    (h : ListRel DenN s.store ns ns') : allDefnOrAbsent fe ns = allDefn env ns' := by
  unfold allDefn
  induction h with
  | nil => rfl
  | cons h1 _ ih =>
    rw [List.all_cons, allDefnOrAbsent, ← ih]
    have := find?_rel hs h1
    revert this
    generalize fe.find? _ = a; generalize env.find? _ = b
    intro h
    cases h with
    | none => simp
    | some h => cases h <;> simp

theorem plainCtorOrAbsent_rel (hs : CRel env fe s cs) {n : NIdx} {n' : ConLeche.Name}
    (h : DenN s.store n n') : plainCtorOrAbsent fe n = match env.find? n' with
      | none => true
      | some (.ctorInfo cv ..) => !cv.type.isForallE
      | _ => false := by
  unfold plainCtorOrAbsent
  have := find?_rel hs h
  revert this
  generalize fe.find? _ = a; generalize env.find? _ = b
  intro h
  cases h with
  | none => rfl
  | some h =>
    cases h with
    | ctorInfo hcv _ => dsimp only; rw [hcv.type.tag hs]; generalize ConstantVal.type _ = t; cases t <;> rfl
    | _ => rfl

theorem ctorOrAbsent_rel (hs : CRel env fe s cs) {n : NIdx} {n' : ConLeche.Name}
    (h : DenN s.store n n') : ctorOrAbsent fe n = match env.find? n' with
      | none | some (.ctorInfo ..) => true
      | _ => false := by
  unfold ctorOrAbsent
  have := find?_rel hs h
  revert this
  generalize fe.find? _ = a; generalize env.find? _ = b
  intro h
  cases h with
  | none => rfl
  | some h => cases h <;> rfl

theorem isStoredCtor_rel (hs : CRel env fe s cs) {n : NIdx} {n' : ConLeche.Name}
    (h : DenN s.store n n') : isStoredCtor fe n = match env.find? n' with
      | some (.ctorInfo ..) => true
      | _ => false := by
  unfold isStoredCtor
  have := find?_rel hs h
  revert this
  generalize fe.find? _ = a; generalize env.find? _ = b
  intro h
  cases h with
  | none => rfl
  | some h => cases h <;> rfl

/-- con-leche: ConLeche/Cached/LoopSpec.lean:236-261 litOpsOk -/
@[sim] theorem litOpsOk_sim (hs : CRel env fe s cs) :
    Sim env fe EqV s cs (Arena.litOpsOk fe) (pure (Cached.litOpsOk env.find?)) := by
  unfold Arena.litOpsOk
  refine Sim.read (litOpNames_rd hs) fun ops hops => ?_
  have h0 := allDefnOrAbsent_rel hs hops
  rw [h0]
  have key : Cached.litOpsOk env.find? = (allDefn env litOpNames' && ((match env.find? ConLeche.boolTrueName with
      | none => true
      | some (.ctorInfo cv ..) => !cv.type.isForallE
      | _ => false) && (match env.find? ConLeche.boolFalseName with
      | none => true
      | some (.ctorInfo cv ..) => !cv.type.isForallE
      | _ => false) && (match env.find? natSuccName with
      | none | some (.ctorInfo ..) => true
      | _ => false) && (match env.find? natZeroName with
      | some (.ctorInfo ..) => true
      | _ => false))) := by
    unfold Cached.litOpsOk allDefn litOpNames'
    simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_assoc]
    rfl
  rw [key]
  cases allDefn env litOpNames' with
  | false => exact Sim.pure hs rfl
  | true =>
    simp only [ite_true, Bool.true_and]
    refine Sim.read (boolTrueName_rd hs) fun t ht => ?_
    refine Sim.read (boolFalseName_rd hs) fun f hf => ?_
    refine Sim.read (pinNatSucc_rd hs) fun ns hns => ?_
    refine Sim.read (pinNatZero_rd hs) fun nz hnz => ?_
    refine Sim.pure hs ?_
    rw [plainCtorOrAbsent_rel hs ht, plainCtorOrAbsent_rel hs hf, ctorOrAbsent_rel hs hns,
      isStoredCtor_rel hs hnz]
    rfl

end ConRon.Bridge.Core
