/-
# `ConRon.Bridge.Core.LoopStep` — the ι and δ steps of `whnf`'s loop

The ι step of a specialised recursor (`specIota`), the second round of a loop (`loopIota`), and δ, at a
definition and at a marker (`unfoldLoop`).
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
    rw [hr.majorPos, hr.isMark]
    have hsz := ha.size
    cases hm : sr'.mark with
    | some b => exact Sim.pure hs .none
    | none =>
    simp only [Option.isSome_none, Option.isNone_none, Bool.true_and, Bool.false_eq_true, ite_false,
      decide_eq_true_eq]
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
  rw [mkFEnv_find]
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
  rw [hsz]
  refine Sim.read (dropArgs_rd hs he _) fun pn hpn => ?_
  refine Sim.conGet (Sim.read (specIxProbe_rd _) fun o ho => ?_)
  subst ho
  have h := specIx_rel hs (a := 0) hpn
  dsimp only
  generalize s.caches.loops.specIx[(pn, 0)]? = a at h ⊢
  generalize cs.loops.specIx[(Expr.dropArgs (A.size - rP) e', 0)]? = b at h ⊢
  cases h with
  | some h =>
    cases h
    refine Sim.bind (markEntry_sim hs rP htail) fun tl' TL' s₁ cs₁ htail hs₁ _ _ => ?_
    exact specIota_sim K hs₁ d _ htail
  | none =>
    dsimp only
    refine Sim.read (dropArgs_rd hs he _) fun e₁ he₁ => ?_
    unfold Arena.loopIotaNew
    refine Sim.read (hypCtor_rd _) fun o ho => ?_
    subst ho
    have h := hyps_rel hs he₁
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
          refine Sim.bind (markEntry_sim hs₄ rP (RelMono.mono hx htail)) fun tl' TL' s₅ cs₅ htail hs₅ _ _ => ?_
          refine Sim.twin (pushBVars_sim p.2 (out := #[]) (O := []) hs₅ .nil) fun vs s₆ hvs hs₆ hx _ => ?_
          have htail := (RelMono.mono hx htail : ArrRel DenE _ _ _)
          refine specIota_sim K hs₆ d _ ?_
          have := eidxCopyUpto_rel htail hvs tl'.size 0
          unfold ArrRel
          rw [Array.toList_append, List.toList_toArray]
          rwa [List.nil_append, List.drop_zero, Nat.sub_zero,
            List.take_of_length_le (by rw [Array.length_toList, htail.size]; exact Nat.le_refl _)] at this

end Second

/-! ## δ -/

/-- con-leche: ConLeche/Cached/CoreC.lean:1480-1486 markRuleI -/
theorem markRule_sim (K : KnotRel env fe r rc) (hs : CRel env fe s cs) (d i k : Nat) {n : NIdx}
    (hn : DenN s.store n .anonymous) {b : EIdx} {b' : Expr} (hb : DenE s.store b b') (ex : Nat) :
    Sim env fe DenE s cs (Arena.markRule r fe d i n k b ex)
      (Cached.markRuleI (mkFEnv env) rc d i k b' ex) := by
  unfold Arena.markRule Cached.markRuleI
  refine Sim.conGet (Sim.read (ruleCProbe_rd _) fun o ho => ?_)
  subst ho
  have h := ruleC_rel hs (a := i) (b := ex) hn
  generalize s.caches.loops.ruleC[(i, n, ex)]? = a at h ⊢
  generalize cs.loops.ruleC[(i, ConLeche.Name.anonymous, ex)]? = b at h ⊢
  cases h with
  | some h => exact Sim.pure hs h
  | none => exact normRule_sim K hs d i hn ex none k hb

/-- con-leche: ConLeche/Cached/CoreC.lean:1488-1501 unfoldMarkI -/
theorem unfoldMark_sim (K : KnotRel env fe r rc) (hs : CRel env fe s cs) (d i : Nat) (opn : Bool)
    {as : Array EIdx} {A : Array Expr} (ha : ArrRel DenE s.store as A) :
    Sim env fe (OptRel DenE) s cs (Arena.unfoldMark r fe d i opn as)
      (Cached.unfoldMarkI (mkFEnv env) rc d i opn A) := by
  unfold Arena.unfoldMark Cached.unfoldMarkI
  refine Sim.conGet (Sim.read (specAt_rd _) fun o ho => ?_)
  subst ho
  have h := specs_rel hs i
  generalize s.caches.loops.specs[i]? = a at h ⊢
  generalize cs.loops.specs[i]? = b at h ⊢
  cases h with
  | none => exact Sim.pure hs .none
  | @some sr sr' hr =>
    dsimp only
    have hm := hr.mark
    have han := hr.anon
    revert hm han
    generalize sr.mark = m
    cases sr'.mark with
    | none => intro hm _; cases hm; exact Sim.pure hs .none
    | some body =>
      intro hm han
      cases hm with | some hm =>
      dsimp only
      have hn : DenN s.store sr.recN .anonymous := by rw [← han rfl]; exact hr.recN
      have hsz := ha.size
      rw [hr.k, hsz]
      by_cases hk : sr'.k ≤ A.size
      case neg => rw [ite_eq_right hk, ite_eq_right hk]; exact Sim.pure hs .none
      rw [ite_eq_left hk, ite_eq_left hk, show clampTo sr'.k A.size = sr'.k by rw [clampTo_eq_min]; omega]
      refine Sim.bind (markRule_sim K hs d i sr'.k hn hm _) fun b b' s₁ cs₁ hb hs₁ hx _ => ?_
      have ha := (RelMono.mono hx ha : ArrRel DenE _ _ _)
      refine Sim.read (lamBody_rd hs₁ hb _) fun b₁ hb₁ => ?_
      refine Sim.twin (instRevRangeAt_sim hs₁ opn hb₁ ha 0 sr'.k) fun x s₂ hx' hs₂ hx _ => ?_
      refine Sim.twin (mkAppNFrom_sim hs₂ hx' (RelMono.mono hx ha) sr'.k) fun y s₃ hy hs₃ _ _ => ?_
      rw [mkAppRange_size]
      exact Sim.pure hs₃ (.some hy)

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
    refine Sim.read (viewConstName_rd hs hh) fun o ⟨n', ho, hn⟩ => ?_
    subst ho
    dsimp only
    refine Sim.twin (isOpen_sim hs hi) fun o s₁ ho hs₁ hx _ => ?_
    cases ho
    have hi := (RelMono.mono hx hi : DenE _ _ _)
    have hn := (RelMono.mono hx hn : DenN _ _ _)
    refine Sim.twin (numArgs_sim _ hs₁ hi) fun k s₂ hk hs₂ hx _ => ?_
    have hi := (RelMono.mono hx hi : DenE _ _ _)
    have hn := (RelMono.mono hx hn : DenN _ _ _)
    rw [EqV, numArgs_iota] at hk
    subst hk
    refine Sim.twin (isPendingLitOp_sim hs₂ _ _ hn _) fun b s₃ hb hs₃ hx _ => ?_
    cases hb
    have hi := (RelMono.mono hx hi : DenE _ _ _)
    exact Sim.ite Iff.rfl (fun _ _ => Sim.pure hs₃ .none) fun _ _ => unfoldDefinition_sim hs₃ _ hi
  | fvar k t =>
    rw [hf] at hh
    refine Sim.twin (specNum?_sim hs hh) fun o s₁ ho hs₁ hx _ => ?_
    cases ho
    have hi := (RelMono.mono hx hi : DenE _ _ _)
    dsimp only
    cases Cached.specNum? (.fvar k t) with
    | none => exact Sim.pure hs₁ .none
    | some j =>
      dsimp only
      refine Sim.twin (isOpen_sim hs₁ hi) fun o s₂ ho hs₂ hx _ => ?_
      cases ho
      refine Sim.read (getAppArgs_rd _ hs₂ (RelMono.mono hx hi)) fun as has => ?_
      exact unfoldMark_sim K hs₂ d j _ (argsArr_rel has)
  | _ => exact Sim.pure hs .none

end ConRon.Bridge.Core
