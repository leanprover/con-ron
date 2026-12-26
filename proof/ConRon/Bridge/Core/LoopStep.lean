/-
# `ConRon.Bridge.Core.LoopStep` — the ι and δ steps of `whnf`'s loop

The ι step of a specialised recursor (`specIota`), the second round of a loop (`loopIota`), and δ
through a hot definition's normalised value (`unfoldLoop`).
-/
module

public import ConRon.Bridge.Core.LoopRule
import ConLeche.Verify.PropRead
import ConRon.Bridge.ExprOps.Subst

public section

namespace ConRon.Bridge.Core

set_option autoImplicit false

open ConLeche ConRon.Arena ConRon.Bridge

variable {env : Env} {fe : IFEnv} {s : AState} {cs : Cached.CState} {r : CoreFnsA}
  {rc : Cached.CoreFnsC} {mode : CheckMode}

/-! ## The ι step of a specialised recursor -/

theorem twoRules_eq (rs : List RecRule) : Cached.twoRules rs = decide (1 < rs.length) := by
  match rs with
  | [] => rfl
  | [_] => rfl
  | _ :: _ :: rs => simp [Cached.twoRules]

/-- con-leche: ConLeche/Cached/CoreC.lean:1333-1347 loopRuleI -/
@[sim] theorem loopRule_sim (K : KnotRel env fe r rc) (hs : CRel env fe s cs) (d : Nat)
    {sr : ISpecRec} {sr' : Cached.SpecRec} (hr : DenSpec s.store sr sr') {m : EIdx} {m' : Expr}
    (hm : DenE s.store m m') :
    Sim env fe (OptRel DenFired) s cs (Arena.loopRule mode r fe d sr m)
      (Cached.loopRuleI mode (mkFEnv env) rc d sr' m') := by
  have hwh : ∀ {s cs}, CRel env fe s cs → DenSpec s.store sr sr' → DenE s.store m m' →
      Sim env fe (OptRel DenFired) s cs (Arena.loopRuleWhnf r fe d sr m)
        (do
          let w ← rc.whnfIn d m'
          Cached.refuseBigMajorM (mkFEnv env) w
          pure (Cached.ruleAtAnswer (mkFEnv env) sr' w)) := by
    intro s cs hs hr hm
    unfold Arena.loopRuleWhnf
    refine Sim.bind (K.whnfIn d hs hm) fun w w' s₁ cs₁ hw hs₁ hx _ => ?_
    refine Sim.bind (refuseBigMajor_sim hs₁ hw) fun _ _ s₂ cs₂ _ hs₂ hx₂ _ => ?_
    exact ruleAtAnswer_sim hs₂ (RelMono.mono hx₂ (RelMono.mono hx hr)) (RelMono.mono hx₂ hw)
  unfold Arena.loopRule Cached.loopRuleI
  refine Sim.twin (isOpen_sim hs hm) fun o s₁ ho hs₁ hx _ => ?_
  cases ho
  have hr := (RelMono.mono hx hr : DenSpec _ _ _)
  have hm := (RelMono.mono hx hm : DenE _ _ _)
  rw [hr.isK, hr.rules.length, ← twoRules_eq]
  refine Sim.ite Iff.rfl (fun _ _ => ?_) fun _ _ => ?_
  · unfold Arena.loopRuleTwo
    refine Sim.twin (isNatSuccApp_sim hs₁ hm) fun b s₂ hb hs₂ hx _ => ?_
    cases hb
    have hr := (RelMono.mono hx hr : DenSpec _ _ _)
    have hm := (RelMono.mono hx hm : DenE _ _ _)
    cases m'.isNatSuccApp with
    | true => exact hwh hs₂ hr hm
    | false =>
      simp only [Bool.false_eq_true, ite_false]
      refine Sim.twin (ruleAtMajor_sim hs₂ hr hm) fun o s₃ ho hs₃ hx _ => ?_
      generalize Cached.ruleAtMajor sr' m' = o' at ho ⊢
      cases ho with
      | some h => exact Sim.pure hs₃ (.some h)
      | none => exact hwh hs₃ (RelMono.mono hx hr) (RelMono.mono hx hm)
  · refine Sim.bind (prepareInLoop_sim (c := sr.recN) (c' := sr'.recN) K hs₁ d sr'.isK hr.rules hm)
      fun v v' s₂ cs₂ hv hs₂ hx _ => ?_
    cases hv with
    | ctor hm => exact ruleAtMajor_sim hs₂ (RelMono.mono hx hr) hm
    | stuck _ => exact Sim.pure hs₂ .none

/-- con-leche: ConLeche/Cached/CoreC.lean:1349-1364 specIotaI -/
@[sim] theorem specIota_sim (K : KnotRel env fe r rc) (hs : CRel env fe s cs) (d i : Nat)
    {as : Array EIdx} {A : Array Expr} (ha : ArrRel DenE s.store as A) :
    Sim env fe (OptRel DenE) s cs (Arena.specIota mode r fe d i as)
      (Cached.specIotaI mode (mkFEnv env) rc d i A) := by
  unfold Arena.specIota Cached.specIotaI
  refine Sim.conGet (Sim.read (specAt_rd _) fun o ho => ?_)
  subst ho
  have h := specs_rel hs i
  generalize s.caches.loops.specs[i]? = a at h ⊢
  generalize cs.loops.specs[i]? = b at h ⊢
  cases h with
  | none => exact Sim.pure hs .none
  | some hr =>
    rename_i sr sr'
    dsimp only
    rw [hr.majorPos]
    have hsz := ha.size
    by_cases hp : sr'.majorPos < as.size
    · rw [clampTo_of_lt hp, dite_eq_left hp, ite_eq_left (by omega)]
      obtain ⟨x, hx1, hx2⟩ := ha.getElem hp
      rw [show Cached.spineArg A sr'.majorPos = x by
        simp [Cached.spineArg, Array.getD_eq_getD_getElem?, hx1]]
      refine Sim.bind (loopRule_sim K hs d hr hx2) fun o o' s₁ cs₁ ho hs₁ hx _ => ?_
      have hr := (RelMono.mono hx hr : DenSpec _ _ _)
      have ha := (RelMono.mono hx ha : ArrRel DenE _ _ _)
      cases ho with
      | none => exact Sim.pure hs₁ .none
      | @some p p' hp =>
        obtain ⟨rl, ms⟩ := p; obtain ⟨rl', M⟩ := p'
        obtain ⟨hl, hms⟩ := hp
        dsimp only at hl hms ⊢
        unfold Arena.specIotaFire
        simp only [bind_assoc]
        rw [hsz]
        refine Sim.bind (specRule_sim K hs₁ d i hr hl _) fun b b' s₂ cs₂ hb hs₂ hx _ => ?_
        have hr := (RelMono.mono hx hr : DenSpec _ _ _)
        have ha := (RelMono.mono hx ha : ArrRel DenE _ _ _)
        have hms := (RelMono.mono hx hms : ArrRel DenE _ _ _)
        rw [← hsz, mkAppRange_clamp, hr.k]
        refine Sim.twin (mkAppRange_sim' hs₂ hb ha _ _) fun f s₃ hf hs₃ hx _ => ?_
        have hr := (RelMono.mono hx hr : DenSpec _ _ _)
        have ha := (RelMono.mono hx ha : ArrRel DenE _ _ _)
        have hms := (RelMono.mono hx hms : ArrRel DenE _ _ _)
        rw [mkAppNFrom_clamp, hr.nP]
        refine Sim.twin (mkAppNFrom_sim hs₃ hf hms _) fun f s₄ hf hs₄ hx _ => ?_
        have ha := (RelMono.mono hx ha : ArrRel DenE _ _ _)
        refine Sim.twin (mkAppNFrom_sim hs₄ hf ha _) fun f s₅ hf hs₅ hx _ => ?_
        rw [mkAppRange_size, hsz, mkAppRange_size]
        exact Sim.pure hs₅ (.some hf)
    · rw [dite_eq_right (by rw [clampTo_lt]; exact hp), ite_eq_right (by omega)]
      exact Sim.pure hs .none

/-! ## The second round -/

section Second

variable {c : NIdx} {c' : ConLeche.Name} {us : LsIdx} {us' : List Level} {cv : IConstantVal}
  {cv' : ConstantVal} {rs : List IRecRule} {rs' : List RecRule} {mI rP : Nat} {isK : Bool}

/-- con-leche: ConLeche/Cached/CoreC.lean:1374-1387 loopIotaI — con-leche's `args` are the twin's
`args` and `rest[i:]`. -/
theorem loopIota_sim (K : KnotRel env fe r rc) (hs : CRel env fe s cs) (d : Nat)
    (hc : DenN s.store c c') (hus : DenLs s.store us us') (hcv : DenCV s.store cv cv')
    (hrs : ListRel DenRule s.store rs rs') {e : EIdx} {e' : Expr} (he : DenE s.store e e')
    {as rest : Array EIdx} {A B S : Array Expr} (ha : ArrRel DenE s.store as A)
    (hb : ArrRel DenE s.store rest B) (i : Nat) (hS : S.toList = A.toList ++ B.toList.drop i) :
    Sim env fe (OptRel DenE) s cs (Arena.loopIota mode r fe d c us cv mI rP isK rs e as rest i)
      (Cached.loopIotaI mode (mkFEnv env) rc d c' us' cv' mI rP isK rs'
        (Expr.dropArgs (A.size - (mI + 1)) e') (Expr.dropArgs (A.size - rP) e') S) := by
  have hsz := ha.size
  unfold Arena.loopIota Cached.loopIotaI
  by_cases hP : as.size < rP
  · rw [ite_eq_left hP]; exact Sim.fail
  rw [ite_eq_right hP]
  have htail : ArrRel DenE s.store (eidxCopyUpto rest rest.size i
      (eidxCopyUpto as as.size (clampTo rP as.size) #[])) (S.extract rP S.size) := by
    rw [eidxCopyUpto_clamp']
    unfold ArrRel
    rw [ExprOps.eidxCopyUpto_toList, ExprOps.eidxCopyUpto_toList, Array.toList_extract,
      List.extract_eq_take_drop, hS, List.take_of_length_le (l := rest.toList.drop i) (by simp),
      List.take_of_length_le (l := as.toList.drop rP) (by simp),
      List.take_of_length_le (by rw [← hS]; simp),
      List.drop_append_of_le_length (by rw [Array.length_toList]; omega)]
    simpa using (ListRel.drop ha rP).append (ListRel.drop hb i)
  have hpre : ArrRel DenE s.store (eidxCopyUpto as (clampTo rP as.size) 0 #[]) (S.extract 0 rP) := by
    rw [eidxCopyUpto_clamp]
    unfold ArrRel
    rw [ExprOps.eidxCopyUpto_toList, Array.toList_extract, List.extract_eq_take_drop, hS,
      Nat.sub_zero, List.drop_zero, List.drop_zero,
      List.take_append_of_le_length (by rw [Array.length_toList]; omega)]
    simpa using ListRel.take ha rP
  generalize eidxCopyUpto rest _ _ _ = tl at htail ⊢
  generalize S.extract rP S.size = TL at htail ⊢
  rw [hsz]
  refine Sim.read (dropArgs_rd hs he _) fun pn hpn => ?_
  refine Sim.conGet (Sim.read (specIxProbe_rd _) fun o ho => ?_)
  subst ho
  have h := specIx_rel hs (a := 0) hpn
  dsimp only
  generalize s.caches.loops.specIx[(pn, 0)]? = a at h ⊢
  generalize cs.loops.specIx[(Expr.dropArgs (A.size - rP) e', 0)]? = b at h ⊢
  cases h with
  | some h => cases h; exact specIota_sim K hs d _ htail
  | none =>
    dsimp only
    refine Sim.read (dropArgs_rd hs he _) fun e₁ he₁ => ?_
    unfold Arena.loopIotaNew
    refine Sim.read (hypCtor_rd _) fun o ho => ?_
    subst ho
    have h := hyps_rel hs he₁
    rw [mkFEnv_find]
    generalize s.caches.loops.hyps[e₁]? = a at h ⊢
    generalize cs.loops.hyps[Expr.dropArgs (A.size - (mI + 1)) e']? = b at h ⊢
    cases h with
    | none => exact Sim.pure hs .none
    | some hj =>
      dsimp only
      have hlits : Sim env fe EqV s cs (Arena.loopLitsOk fe)
          (pure (!(cs.loops.specs.isEmpty && !Cached.litOpsOk env.find?))) := by
        unfold Arena.loopLitsOk
        intro r s' hr
        obtain ⟨b, s₁, h1, hr⟩ := AM.bind_ok hr
        cases h1
        rw [hasSpecs_eq hs] at hr
        cases hem : cs.loops.specs.isEmpty with
        | false => rw [hem] at hr; cases hr; exact ⟨_, _, rfl, rfl, hs, .refl _⟩
        | true =>
          rw [hem] at hr
          simp only [Bool.true_and, Bool.not_not]
          exact litOpsOk_sim hs _ _ hr
      refine Sim.twin hlits fun b s₁ hb hs₁ hx _ => ?_
      cases hb
      have hj := (RelMono.mono hx hj : DenN _ _ _)
      have hc := (RelMono.mono hx hc : DenN _ _ _)
      have hus := (RelMono.mono hx hus : DenLs _ _ _)
      have hcv := (RelMono.mono hx hcv : DenCV _ _ _)
      have hrs := (RelMono.mono hx hrs : ListRel DenRule _ _ _)
      have hpre := (RelMono.mono hx hpre : ArrRel DenE _ _ _)
      have htail := (RelMono.mono hx htail : ArrRel DenE _ _ _)
      cases (cs.loops.specs.isEmpty && !Cached.litOpsOk env.find?) with
      | true => exact Sim.pure hs₁ .none
      | false =>
        simp only [Bool.not_false, ite_true, Bool.false_or]
        refine Sim.twin (specialisable_sim hs₁ mI rP isK hcv hus hrs) fun b s₂ hb hs₂ hx _ => ?_
        cases hb
        have hj := (RelMono.mono hx hj : DenN _ _ _)
        have hc := (RelMono.mono hx hc : DenN _ _ _)
        have hus := (RelMono.mono hx hus : DenLs _ _ _)
        have hrs := (RelMono.mono hx hrs : ListRel DenRule _ _ _)
        have hpre := (RelMono.mono hx hpre : ArrRel DenE _ _ _)
        have htail := (RelMono.mono hx htail : ArrRel DenE _ _ _)
        cases Cached.specialisable env.find? cv' us' mI rP isK rs' with
        | false => exact Sim.pure hs₂ .none
        | true =>
          simp only [ite_true, Bool.not_true, Bool.false_eq_true, ite_false]
          rw [show Arena.ctorParams fe rs = _ from ctorParams_rel hs₂ hrs]
          refine Sim.bind (getSpec_sim (mI := mI) (rP := rP) (isK := isK) hs₂ hc hus hrs hpre)
            fun p p' s₃ cs₃ hp hs₃ hx _ => ?_
          cases hp
          have htail := (RelMono.mono hx htail : ArrRel DenE _ _ _)
          refine Sim.bind (markFired_sim hs₃ (RelMono.mono hx hj : DenN _ _ _))
            fun _ _ s₄ cs₄ _ hs₄ hx _ => ?_
          exact specIota_sim K hs₄ d _ (RelMono.mono hx htail)

end Second

/-! ## δ -/

/-- con-leche: ConLeche/Cached/CoreC.lean:1389-1404 hotValueI -/
@[sim] theorem hotValue_sim (K : KnotRel env fe r rc) (hs : CRel env fe s cs) (d : Nat) {n : NIdx}
    {n' : ConLeche.Name} {us : LsIdx} {us' : List Level} (hn : DenN s.store n n')
    (hus : DenLs s.store us us') {v : EIdx} {v' : Expr} (hv : DenE s.store v v') {k na nargs : Nat}
    (hk : k = Cached.lamCount v') (hna : na = nargs) :
    Sim env fe DenE s cs (Arena.hotValue r fe d n us v k na)
      (Cached.hotValueI (mkFEnv env) rc d n' us' v' nargs) := by
  subst hk hna
  unfold Arena.hotValue Cached.hotValueI
  refine Sim.conGet (Sim.read (hotCProbe_rd _) fun o ho => ?_)
  subst ho
  have h := hotC_rel hs (a := na) hn hus
  generalize s.caches.loops.hotC[(n, us, na)]? = a at h ⊢
  generalize cs.loops.hotC[(n', us', na)]? = b at h ⊢
  cases h with
  | some h => exact Sim.pure hs h
  | none => sim

/-- con-leche: ConLeche/Cached/CoreC.lean:1406-1428 unfoldLoopI — a hot definition. -/
theorem unfoldHot_sim (K : KnotRel env fe r rc) (hs : CRel env fe s cs) (d : Nat) {i : EIdx}
    {e : Expr} (hi : DenE s.store i e) {n : NIdx} {n' : ConLeche.Name} {us : LsIdx} {us' : List Level}
    (hn : DenN s.store n n') (hus : DenLs s.store us us') :
    Sim env fe (OptRel DenE) s cs (Arena.unfoldHot r fe d i n us (Cached.isOpen e))
      (match (mkFEnv env).find? n' with
      | some (.defnInfo cv _ _) =>
        if us'.length = cv.levelParams.length then do
          let v ← Cached.constValAtM (mkFEnv env) n' n' us'
          let k := Cached.lamCount v
          let args ← pure (Cached.getAppArgsArr e)
          if k ≤ args.size then do
            let b ← Cached.hotValueI (mkFEnv env) rc d n' us' v args.size
            pure (some (Cached.mkAppRange (Cached.instRevRangeAt (Cached.isOpen e) (b.lamBody k) args 0 k)
              args k args.size))
          else Cached.unfoldDefinitionI (mkFEnv env) e
        else pure none
      | _ => pure none) := by
  unfold Arena.unfoldHot Arena.unfoldHotAt
  sim
  -- the λs' number is a position of the spine
  refine Sim.pure ‹_› (.some ?_)
  have h := ‹DenE _ _ (Expr.mkAppN _ _)›
  have hl := ‹ListRel DenE _ _ e.getAppArgs›.length
  rwa [hl, clampTo_eq_min, Nat.min_eq_left ‹_ ≤ e.getAppArgs.length›, Cached.getAppArgsArr_toList] at h

/-- con-leche: ConLeche/Cached/CoreC.lean:1406-1428 unfoldLoopI -/
@[sim] theorem unfoldLoop_sim (K : KnotRel env fe r rc) (hs : CRel env fe s cs) (d : Nat)
    (body : Bool) {i : EIdx} {e : Expr} (hi : DenE s.store i e) :
    Sim env fe (OptRel DenE) s cs (Arena.unfoldLoop r fe d body i)
      (Cached.unfoldLoopI (mkFEnv env) rc d body e) := by
  unfold Arena.unfoldLoop Cached.unfoldLoopI
  refine Sim.read (getAppFn_rd _ hs hi) fun h hh => ?_
  rw [hh.tag hs]
  cases hf : e.getAppFn with
  | const n us =>
    rw [hf] at hh
    refine Sim.read (viewConst_rd hs hh) fun o ⟨n', us', ho, hn, hus⟩ => ?_
    subst ho
    dsimp only
    refine Sim.twin (isOpen_sim hs hi) fun o s₁ ho hs₁ hx _ => ?_
    cases ho
    have hi := (RelMono.mono hx hi : DenE _ _ _)
    have hn := (RelMono.mono hx hn : DenN _ _ _)
    have hus := (RelMono.mono hx hus : DenLs _ _ _)
    refine Sim.twin (numArgs_sim _ hs₁ hi) fun k s₂ hk hs₂ hx _ => ?_
    have hi := (RelMono.mono hx hi : DenE _ _ _)
    have hn := (RelMono.mono hx hn : DenN _ _ _)
    have hus := (RelMono.mono hx hus : DenLs _ _ _)
    have hk : k = Cached.iotaNumArgs e 0 := by rw [Cached.iotaNumArgs_eq_length, ← Expr.numArgs_eq_length]; exact hk
    subst hk
    refine Sim.twin (isPendingLitOp_sim hs₂ _ _ hn _) fun b s₃ hb hs₃ hx _ => ?_
    cases hb
    have hi := (RelMono.mono hx hi : DenE _ _ _)
    have hn := (RelMono.mono hx hn : DenN _ _ _)
    have hus := (RelMono.mono hx hus : DenLs _ _ _)
    refine Sim.ite Iff.rfl (fun _ _ => Sim.pure hs₃ .none) fun _ _ => ?_
    refine Sim.conGet (Sim.read (isHotName_rd _) fun b hb => ?_)
    subst hb
    rw [show s₃.caches.loops.hot[n']?.isSome = _ from hot_rel hs₃ hn]
    refine Sim.ite Iff.rfl (fun _ _ => unfoldHot_sim K hs₃ d hi hn hus) fun _ _ => ?_
    exact unfoldDefinition_sim hs₃ hi
  | _ => exact Sim.pure hs .none

end ConRon.Bridge.Core
