/-
# `ConRon.Bridge.Core.LoopWhnfCore` — one head-normalisation step of `whnf`'s loop

`whnfCoreStepIn` against con-leche's `whnfCoreStepI` at `.loops`.
-/
module

public import ConRon.Bridge.Core.LoopStep
import ConRon.Bridge.ExprOps.Subst

public section

namespace ConRon.Bridge.Core

set_option autoImplicit false

open ConLeche ConRon.Arena ConRon.Bridge

variable {env : Env} {fe : IFEnv} {s : AState} {cs : Cached.CState} {r : CoreFnsA}
  {rc : Cached.CoreFnsC} {mode : CheckMode}

/-! ## The ι step -/

section Iota

variable {c : NIdx} {c' : ConLeche.Name} {us : LsIdx} {us' : List Level} {cv : IConstantVal}
  {cv' : ConstantVal} {rs : List IRecRule} {rs' : List RecRule} {mI rP : Nat} {isK : Bool}

theorem hasSpecsAt_loops_sim (hs : CRel env fe s cs) :
    Sim env fe EqV s cs Arena.hasSpecs (Cached.hasSpecsAtM .loops) := hasSpecs_sim hs

/-- con-leche: ConLeche/Cached/CoreC.lean:1229-1235 iotaAtI — in the loop. -/
theorem iotaAt_sim (hR : RulesOK env) (K : KnotRel env fe r rc) (hs : CRel env fe s cs) (d : Nat)
    (hc : DenN s.store c c') (hus : DenLs s.store us us') (hcv : DenCV s.store cv cv')
    (hrs : ListRel DenRule s.store rs rs') {e : EIdx} {e' : Expr} (he : DenE s.store e e')
    (hf : env.find? c' = some (.recInfo cv' mI rP isK rs')) {as : Array EIdx} {A : Array Expr}
    (ha : ArrRel DenE s.store as A) (hn : mI + 1 ≤ A.size) :
    Sim env fe (OptRel DenE) s cs (Arena.iotaAt mode r fe d c us cv mI rP isK rs e as)
      (Cached.iotaAtI mode (mkFEnv env) rc .loops d c' us' cv' mI rP isK rs' e' A) := by
  unfold Arena.iotaAt Cached.iotaAtI
  refine Sim.bind (hasSpecsAt_loops_sim hs) fun b b' s₁ cs₁ hb hs₁ hx _ => ?_
  cases hb
  have hc := (RelMono.mono hx hc : DenN _ _ _)
  have hus := (RelMono.mono hx hus : DenLs _ _ _)
  have hcv := (RelMono.mono hx hcv : DenCV _ _ _)
  have hrs := (RelMono.mono hx hrs : ListRel DenRule _ _ _)
  have he := (RelMono.mono hx he : DenE _ _ _)
  have ha := (RelMono.mono hx ha : ArrRel DenE _ _ _)
  cases b with
  | true => exact iotaInLoop_sim hR K hs₁ d hc hus hcv hrs he hf ha
  | false =>
    refine iotaRecAt_sim' hR K hs₁ d hc hus hcv hrs he hf ?_ hn ha.size
    rw [ExprOps.takeEidx_toList]
    have := ListRel.take ha (mI + 1)
    rwa [show clampTo (mI + 1) as.size = mI + 1 by rw [clampTo_eq_min, ha.size]; omega]

/-- con-leche: ConLeche/Cached/CoreC.lean:1466-1538 whnfAppI, whnfStuckI — the ι step of the loop, with
its answer applied to the arguments past the major premise. -/
@[expose] def iotaLoopsC (mode : CheckMode) (env : Env) (rc : Cached.CoreFnsC) (d : Nat)
    (c : ConLeche.Name) (us : List Level) (cv : ConstantVal) (mI rP : Nat) (isK : Bool)
    (rs : List RecRule) (e : Expr) (A B S : Array Expr) (i : Nat) : Cached.CheckCM (Option Expr) := do
  match ← Cached.ifHypsM (fun _ => Cached.loopIotaI mode (mkFEnv env) rc d c us cv mI rP isK rs
      (Expr.dropArgs (A.size - (mI + 1)) e) (Expr.dropArgs (A.size - rP) e) S) with
  | some x => pure (some x)
  | none =>
    match ← Cached.iotaAtI mode (mkFEnv env) rc .loops d c us cv mI rP isK rs e A with
    | some x => pure (some (Cached.mkAppRange (Cached.mkAppRange x A (mI + 1) A.size) B i B.size))
    | none => pure none

theorem iotaLoops_sim (hR : RulesOK env) (K : KnotRel env fe r rc) (hs : CRel env fe s cs) (d : Nat)
    (hc : DenN s.store c c') (hus : DenLs s.store us us') (hcv : DenCV s.store cv cv')
    (hrs : ListRel DenRule s.store rs rs') {e : EIdx} {e' : Expr} (he : DenE s.store e e')
    (hf : env.find? c' = some (.recInfo cv' mI rP isK rs')) {as rest : Array EIdx} {A B S : Array Expr}
    (ha : ArrRel DenE s.store as A) (hn : mI + 1 ≤ A.size) (hb : ArrRel DenE s.store rest B) (i : Nat)
    (hS : S.toList = A.toList ++ B.toList.drop i) :
    Sim env fe (OptRel DenE) s cs (Arena.iotaLoops mode r fe d c us cv mI rP isK rs e as rest i)
      (iotaLoopsC mode env rc d c' us' cv' mI rP isK rs' e' A B S i) := by
  have hplain : ∀ {s cs}, CRel env fe s cs → DenN s.store c c' → DenLs s.store us us' →
      DenCV s.store cv cv' → ListRel DenRule s.store rs rs' → DenE s.store e e' →
      ArrRel DenE s.store as A → ArrRel DenE s.store rest B →
      Sim env fe (OptRel DenE) s cs (Arena.iotaPlainIn mode r fe d c us cv mI rP isK rs e as rest i) (do
        match ← Cached.iotaAtI mode (mkFEnv env) rc .loops d c' us' cv' mI rP isK rs' e' A with
        | some x => pure (some (Cached.mkAppRange (Cached.mkAppRange x A (mI + 1) A.size) B i B.size))
        | none => pure none) := by
    intro s cs hs hc hus hcv hrs he ha hb
    unfold Arena.iotaPlainIn
    refine Sim.bind (iotaAt_sim hR K hs d hc hus hcv hrs he hf ha hn) fun o o' s₁ cs₁ ho hs₁ hx _ => ?_
    have ha := (RelMono.mono hx ha : ArrRel DenE _ _ _)
    have hb := (RelMono.mono hx hb : ArrRel DenE _ _ _)
    cases ho with
    | none => exact Sim.pure hs₁ .none
    | some h =>
      dsimp only
      rw [mkAppNFrom_clamp]
      refine Sim.twin (mkAppNFrom_sim hs₁ h ha _) fun y s₂ hy hs₂ hx _ => ?_
      refine Sim.twin (mkAppNFrom_sim hs₂ hy (RelMono.mono hx hb) _) fun z s₃ hz hs₃ hx _ => ?_
      rw [mkAppRange_size, mkAppRange_size]
      exact Sim.pure hs₃ (.some hz)
  unfold Arena.iotaLoops iotaLoopsC Cached.ifHypsM
  refine Sim.read (hasHyps_rd hs) fun b hb' => ?_
  subst hb'
  simp only [bind_assoc]
  refine Sim.conGet ?_
  cases cs.loops.hyps.isEmpty with
  | true => simpa only [Bool.not_true, ite_true, pure_bind, Bool.false_eq_true, ite_false] using
      hplain hs hc hus hcv hrs he ha hb
  | false =>
    simp only [Bool.not_false, ite_true, Bool.false_eq_true, ite_false]
    refine Sim.bind (loopIota_sim K hs d hc hus hcv hrs he ha hb i hS) fun o o' s₁ cs₁ ho hs₁ hx _ => ?_
    cases ho with
    | some h => exact Sim.pure hs₁ (.some h)
    | none =>
      exact hplain hs₁ (RelMono.mono hx hc) (RelMono.mono hx hus) (RelMono.mono hx hcv)
        (RelMono.mono hx hrs) (RelMono.mono hx he) (RelMono.mono hx ha) (RelMono.mono hx hb)

end Iota

/-! ## The stuck spine -/

/-- con-leche: ConLeche/Cached/CoreC.lean:1639-1653 keepMajorI — the spine stuck on its major premise,
which keeps it as it is reduced. -/
theorem keepMajor_sim (K : KnotRel env fe r rc) (hs : CRel env fe s cs) (d : Nat) (isK : Bool)
    {rs : List IRecRule} {rs' : List RecRule} (hrs : ListRel DenRule s.store rs rs') (pos : Nat)
    {h e : EIdx} {h' e' : Expr} (hh : DenE s.store h h') {as : Array EIdx} {A : Array Expr}
    (ha : ArrRel DenE s.store as A) (he : DenE s.store e e') :
    Sim env fe DenE s cs (Arena.keepMajor r fe d isK rs pos h as e)
      (Cached.keepMajorI (mkFEnv env) rc d isK rs' pos h' A e') := by
  have hsz := ha.size
  unfold Arena.keepMajor Cached.keepMajorI
  by_cases hp : pos < as.size
  case neg =>
    have hp' : ¬ pos < A.size := by omega
    rw [dite_eq_right (by rw [clampTo_eq_min]; omega)]
    simp only [decide_eq_false hp', Bool.false_and, Bool.false_eq_true, ite_false]
    exact Sim.pure hs he
  have hp' : pos < A.size := by omega
  obtain ⟨x, hx1, hx2⟩ := ha.getElem hp
  have hsp : Cached.spineArg A pos = x := by
    unfold Cached.spineArg; simp [hx1, Array.getD_eq_getD_getElem?]
  simp only [clampTo_of_lt hp, dite_eq_left hp, hsp, decide_eq_true hp', Bool.true_and]
  refine Sim.twin (isOpen_sim hs hx2) fun o s₁ ho hs₁ hx _ => ?_
  cases ho
  have he := (RelMono.mono hx he : DenE _ _ _)
  have hh := (RelMono.mono hx hh : DenE _ _ _)
  have ha := (RelMono.mono hx ha : ArrRel DenE _ _ _)
  have hx2 := (RelMono.mono hx hx2 : DenE _ _ _)
  have hrs := (RelMono.mono hx hrs : ListRel DenRule _ _ _)
  cases Cached.isOpen x && !isK with
  | false => simpa only [Bool.false_and, Bool.false_eq_true, ite_false] using Sim.pure hs₁ he
  | true =>
    simp only [ite_true, Bool.true_and]
    refine Sim.twin (ctorView_sim hs₁ hx2) fun v s₂ hv hs₂ hx _ => ?_
    have he := (RelMono.mono hx he : DenE _ _ _)
    have hh := (RelMono.mono hx hh : DenE _ _ _)
    have ha := (RelMono.mono hx ha : ArrRel DenE _ _ _)
    have hx2 := (RelMono.mono hx hx2 : DenE _ _ _)
    have hrs := (RelMono.mono hx hrs : ListRel DenRule _ _ _)
    rw [hv.isCtor, show Arena.headNormalisedFirst fe rs = _ from headNormalisedFirst_rel hs₂ hrs]
    cases (Cached.ctorViewC (mkFEnv env) x).isCtor with
    | true => simpa only [Bool.not_true, Bool.false_and, Bool.false_eq_true, ite_false, ite_true] using Sim.pure hs₂ he
    | false =>
      cases Cached.headNormalisedFirst (mkFEnv env) rs' with
      | false => simpa only [Bool.and_false, Bool.false_eq_true, ite_false] using Sim.pure hs₂ he
      | true =>
        simp only [Bool.not_false, Bool.and_true, Bool.false_eq_true, ite_false, ite_true]
        refine Sim.bind (K.whnfIn d hs₂ hx2) fun w w' s₃ cs₃ hw hs₃ hx _ => ?_
        have he := (RelMono.mono hx he : DenE _ _ _)
        have hh := (RelMono.mono hx hh : DenE _ _ _)
        have ha := (RelMono.mono hx ha : ArrRel DenE _ _ _)
        have hset := setEidx_rel ha hw hp
        rw [hw.tag hs₃]
        cases w' with
        | proj => exact Sim.pure hs₃ he
        | _ =>
          rw [show A.size = (A.set! pos _).size by simp, mkAppRange_size]
          exact mkAppNFrom_sim hs₃ hh hset 0

/-- con-leche: ConLeche/Cached/CoreC.lean:1655-1695 whnfStuckI — a stored recursor's spine that is
stuck. -/
theorem keepMajorRec_sim (K : KnotRel env fe r rc) (hs : CRel env fe s cs) (d : Nat)
    {us : LsIdx} {us' : List Level} {cv : IConstantVal} {cv' : ConstantVal} {rs : List IRecRule}
    {rs' : List RecRule} (hus : DenLs s.store us us') (hcv : DenCV s.store cv cv')
    (hrs : ListRel DenRule s.store rs rs') (mI rP : Nat) (isK : Bool)
    {h e : EIdx} {h' e' : Expr} (hh : DenE s.store h h') {as : Array EIdx} {A : Array Expr}
    (ha : ArrRel DenE s.store as A) (he : DenE s.store e e') :
    Sim env fe StepRel s cs (Arena.keepMajorRec r fe d us cv mI rP isK rs h as e) (
      if Cached.isOpen e' && Cached.specialisable env.find? cv' us' mI rP isK rs' then do
        pure (.done (← Cached.keepMajorI (mkFEnv env) rc d isK rs' mI h' A e'))
      else pure (.done e')) := by
  unfold Arena.keepMajorRec
  refine Sim.twin (isOpen_sim hs he) fun o s₁ ho hs₁ hx _ => ?_
  cases ho
  have he := (RelMono.mono hx he : DenE _ _ _)
  have hh := (RelMono.mono hx hh : DenE _ _ _)
  have ha := (RelMono.mono hx ha : ArrRel DenE _ _ _)
  have hus := (RelMono.mono hx hus : DenLs _ _ _)
  have hcv := (RelMono.mono hx hcv : DenCV _ _ _)
  have hrs := (RelMono.mono hx hrs : ListRel DenRule _ _ _)
  cases Cached.isOpen e' with
  | false => exact Sim.pure hs₁ (.done he)
  | true =>
    simp only [ite_true, Bool.true_and]
    refine Sim.twin (specialisable_sim hs₁ mI rP isK hcv hus hrs) fun b s₂ hb hs₂ hx _ => ?_
    cases hb
    have he := (RelMono.mono hx he : DenE _ _ _)
    cases Cached.specialisable env.find? cv' us' mI rP isK rs' with
    | false => exact Sim.pure hs₂ (.done he)
    | true =>
      simp only [ite_true]
      refine Sim.bind (keepMajor_sim K hs₂ d isK (RelMono.mono hx hrs) mI (RelMono.mono hx hh)
        (RelMono.mono hx ha) he) fun x x' s₃ cs₃ hx' hs₃ _ _ => ?_
      exact Sim.pure hs₃ (.done hx')

theorem whnfStuckIn_sim (hR : RulesOK env) (K : KnotRel env fe r rc) (hs : CRel env fe s cs)
    (d : Nat) {h e : EIdx} {h' e' : Expr} (hh : DenE s.store h h') (he : DenE s.store e e')
    (hhe : h' = e'.getAppFn) :
    Sim env fe StepRel s cs (Arena.whnfStuckIn mode r fe d h e)
      (Cached.whnfStuckI mode (mkFEnv env) rc d .loops h' e') := by
  unfold Arena.whnfStuckIn Cached.whnfStuckI
  rw [hh.tag hs]
  cases h' with
  | const c us =>
    refine Sim.read (viewConst_rd hs hh) fun o ⟨c', us', ho, hc, hus⟩ => ?_
    subst ho
    dsimp only
    rw [mkFEnv_find]
    have hf := find?_rel hs hc
    revert hf
    generalize fe.find? c' = o
    cases hf' : env.find? c with
    | none => intro hf; cases hf; exact Sim.pure hs (.done he)
    | some ci =>
      intro hf
      cases hf with | some hf =>
      cases hf with
      | recInfo hcv hrs =>
        dsimp only
        unfold Arena.whnfStuckRec
        refine Sim.read (viewLsLen_rd hus) fun o ho => ?_
        subst ho
        dsimp only
        rw [hcv.lps.length]
        rename_i cv cv' mI rP isK rs rs'
        by_cases hl : us.length = cv'.levelParams.length
        case neg =>
          rw [ite_eq_left hl, ite_eq_right (fun h => hl h.1)]; exact Sim.pure hs (.done he)
        rw [ite_eq_right (fun h => h hl)]
        refine Sim.read (getAppArgs_rd _ hs he) fun as has => ?_
        have ha := argsArr_rel has
        have hsz := ha.size
        rw [Cached.iotaNumArgs_eq_length, ← Cached.getAppArgsArr_size, hsz]
        by_cases hn : mI + 1 ≤ (Cached.getAppArgsArr e').size
        case neg =>
          rw [ite_eq_right hn, ite_eq_right (fun h => hn h.2)]; exact Sim.pure hs (.done he)
        rw [ite_eq_left hn, ite_eq_left ⟨hl, hn⟩]
        have key : ∀ (E : Cached.CheckCM ConLeche.WhnfStep), E = (iotaLoopsC mode env rc d c us cv' mI
            rP isK rs' e' (Cached.getAppArgsArr e') #[] (Cached.getAppArgsArr e') 0 >>= fun o => match o with
              | some x => pure (.cont x)
              | none =>
                if Cached.isOpen e' && Cached.specialisable env.find? cv' us mI rP isK rs' then do
                  pure (.done (← Cached.keepMajorI (mkFEnv env) rc d isK rs' mI (.const c us)
                    (Cached.getAppArgsArr e') e'))
                else pure (.done e')) → Sim env fe StepRel s cs (do
              match ← Arena.iotaLoops mode r fe d c' us' cv mI rP isK rs e as.toArray #[] 0 with
              | none => Arena.keepMajorRec r fe d us' cv mI rP isK rs h as.toArray e
              | some x => pure (.cont x)) E := by
          rintro _ rfl
          refine Sim.bind (iotaLoops_sim hR K hs d hc hus hcv hrs he hf' ha hn .nil 0 (by simp))
            fun o o' s₁ cs₁ ho hs₁ hx _ => ?_
          cases ho with
          | none =>
            exact keepMajorRec_sim K hs₁ d (RelMono.mono hx hus) (RelMono.mono hx hcv) (RelMono.mono hx hrs)
              mI rP isK (RelMono.mono hx hh) (RelMono.mono hx ha) (RelMono.mono hx he)
          | some h => exact Sim.pure hs₁ (.cont h)
        refine key _ ?_
        unfold iotaLoopsC
        simp only [bind_assoc, pure_bind, Cached.CoreAt.inLoops, ite_true, Bool.true_and]
        refine bind_congr fun o => ?_
        cases o with
        | some x => simp only [pure_bind]
        | none =>
          simp only [bind_assoc]
          refine bind_congr fun o => ?_
          cases o with
          | none => simp only [pure_bind]
          | some x =>
            simp only [pure_bind]
            rw [mkAppRange_size _ #[]]; rfl
      | _ => exact Sim.pure hs (.done he)
  | fvar k t =>
    simp only [Cached.CoreAt.inLoops, Bool.not_true, Bool.false_eq_true, ite_false]
    unfold Cached.specStepI Cached.specHeadM Arena.whnfStuckSpec
    rw [← hhe]
    refine Sim.twin (specNum?_sim hs hh) fun o s₁ ho hs₁ hx _ => ?_
    cases ho
    have he := (RelMono.mono hx he : DenE _ _ _)
    have hh := (RelMono.mono hx hh : DenE _ _ _)
    cases Cached.specNum? (.fvar k t) with
    | none => simpa only [pure_bind] using Sim.pure hs₁ (.done he)
    | some j =>
      dsimp only
      refine Sim.read (getAppArgs_rd _ hs₁ he) fun as has => ?_
      refine Sim.bind (specIota_sim K hs₁ d j (argsArr_rel has)) fun o o' s₂ cs₂ ho hs₂ hx _ => ?_
      cases ho with
      | some h => exact Sim.pure hs₂ (.cont h)
      | none =>
        have he := (RelMono.mono hx he : DenE _ _ _)
        have hh := (RelMono.mono hx hh : DenE _ _ _)
        have ha := (RelMono.mono hx (argsArr_rel has) : ArrRel DenE _ _ _)
        dsimp only
        unfold Arena.keepMajorSpec
        simp only [bind_assoc]
        refine Sim.conGet (Sim.read (specAt_rd j) fun o ho => ?_)
        subst ho
        have h1 := specs_rel hs₂ j
        generalize s₂.caches.loops.specs[j]? = a at h1 ⊢; generalize cs₂.loops.specs[j]? = b at h1 ⊢
        cases h1 with
        | none => exact Sim.pure hs₂ (.done he)
        | some h1 =>
          dsimp only
          rw [h1.isMark, h1.isK, h1.majorPos]
          split
          · exact Sim.pure hs₂ (.done he)
          simp only [pure_bind]
          refine Sim.bind (keepMajor_sim K hs₂ d _ h1.rules _ hh ha he) fun x x' s₃ cs₃ hx' hs₃ _ _ => ?_
          exact Sim.pure hs₃ (.done hx')
  | _ => exact Sim.pure hs (.done he)

/-! ## The argument loop -/

/-- con-leche: ConLeche/Cached/CoreC.lean:1466-1506 whnfAppI — **the argument loop** of `whnf`'s
loop. -/
theorem whnfAppIn_sim (hR : RulesOK env) (K : KnotRel env fe r rc) (d : Nat) (opn : Bool) {h₀ : Expr}
    {A : Array Expr} {as nodes : Array EIdx} (n : Nat) :
    ∀ {i : Nat} {v hd : EIdx} {va : Array EIdx} {same : Bool} {v' : Expr} {s cs}, as.size - i ≤ n →
      CRel env fe s cs → SpineInv h₀ A as nodes i hd va same s.store v v' →
      Sim env fe StepRel s cs (Arena.whnfAppIn mode r fe d opn v hd va same as nodes i)
        (Cached.whnfAppI mode (mkFEnv env) rc d .loops opn v' A i) := by
  induction n with
  | zero =>
    intro i v hd va same v' s cs hn hs H
    have hsz := H.args.size
    unfold Arena.whnfAppIn Cached.whnfAppI
    rw [dite_eq_right (by omega), dite_eq_right (by omega)]; exact Sim.pure hs (.done H.v)
  | succ n ih =>
    intro i v hd va same v' s cs hn hs H
    have hsz := H.args.size
    have hv := H.v
    unfold Arena.whnfAppIn Cached.whnfAppI
    by_cases hi : i < as.size
    case neg => rw [dite_eq_right hi, dite_eq_right (by omega)]; exact Sim.pure hs (.done hv)
    have hiA : i < A.size := by omega
    rw [dite_eq_left hi, dite_eq_left hiA]
    -- past the λ case, the loop at one argument more
    have next : Sim env fe StepRel s cs (do
        let ap ← internAppRebuilt nodes[i]! same v as[i]
        let same2 := ap == nodes[i]!
        let va := va.push as[i]
        match ← whnfAppIotaIn mode r fe d ap hd va as (i + 1) with
        | none => Arena.whnfAppIn mode r fe d opn ap hd va same2 as nodes (i + 1)
        | some e2 => pure (.cont e2)) (do
        let fa ← pure (Expr.app v' A[i])
        match Expr.getAppFn fa with
        | .const c us =>
          match (mkFEnv env).find? c with
          | some (.recInfo cv mI rP isK rules) =>
            if Cached.iotaNumArgs fa 0 = mI + 1 ∧ us.length = cv.levelParams.length then do
              let faArgs ← pure (Cached.getAppArgsArr fa)
              match ← (if Cached.CoreAt.loops.inLoops then Cached.ifHypsM (fun _ => Cached.loopIotaI mode (mkFEnv env)
                    rc d c us cv mI rP isK rules fa (Expr.dropArgs (mI + 1 - rP) fa)
                    (Cached.pushRange faArgs A (i + 1) A.size)) else pure none) with
              | some e'' => pure (.cont e'')
              | none =>
              match ← Cached.iotaAtI mode (mkFEnv env) rc .loops d c us cv mI rP isK rules fa faArgs with
              | some e'' => pure (.cont (Cached.mkAppRange e'' A (i + 1) A.size))
              | none => Cached.whnfAppI mode (mkFEnv env) rc d .loops opn fa A (i + 1)
            else Cached.whnfAppI mode (mkFEnv env) rc d .loops opn fa A (i + 1)
          | _ => Cached.whnfAppI mode (mkFEnv env) rc d .loops opn fa A (i + 1)
        | _ => Cached.whnfAppI mode (mkFEnv env) rc d .loops opn fa A (i + 1)) := by
      refine H.next hs hi hiA fun ap s₁ hs₁ H₁ => ?_
      clear H hv hs
      simp only [pure_bind]
      generalize Expr.app v' A[i] = F at H₁ ⊢
      have ih : ∀ {s cs}, CRel env fe s cs → SpineInv h₀ A as nodes (i + 1) hd (va.push as[i])
          (ap == nodes[i]!) s.store ap F → Sim env fe StepRel s cs
            (Arena.whnfAppIn mode r fe d opn ap hd (va.push as[i]) (ap == nodes[i]!) as nodes (i + 1))
            (Cached.whnfAppI mode (mkFEnv env) rc d .loops opn F A (i + 1)) :=
        fun hs h => ih (by omega) hs h
      generalize (va.push as[i]) = va at *
      generalize (ap == nodes[i]!) = same at *
      have hhd := H₁.hd
      unfold Arena.whnfAppIotaIn
      rw [hhd.tag hs₁]
      cases hF : F.getAppFn with
      | const c us =>
        rw [hF] at hhd
        simp only [bind_assoc, exprTag, BEq.rfl, ite_true]
        refine Sim.read (viewConst_rd hs₁ hhd) fun o ⟨c', us', ho, hc, hus⟩ => ?_
        subst ho
        dsimp only
        rw [mkFEnv_find]
        have hf := find?_rel hs₁ hc
        revert hf
        generalize fe.find? c' = o
        cases hf' : env.find? c with
        | none => intro hf; cases hf; exact ih hs₁ H₁
        | some ci =>
          intro hf
          cases hf with | some hf =>
          cases hf with
          | recInfo hcv hrs =>
            rename_i cv cv' mI rP isK rs rs'
            dsimp only
            have hva : ArrRel DenE s₁.store va (Cached.getAppArgsArr F) := by
              unfold ArrRel; rw [Cached.getAppArgsArr_toList]; exact H₁.va
            have hvz := hva.size
            have hargs := H₁.args
            rw [Cached.iotaNumArgs_eq_length, ← Cached.getAppArgsArr_size, hvz]
            by_cases hn : (Cached.getAppArgsArr F).size = mI + 1
            case neg =>
              rw [ite_eq_left hn, ite_eq_right (fun h => hn h.1)]; exact ih hs₁ H₁
            rw [ite_eq_right (fun h => h hn)]
            simp only [bind_assoc]
            refine Sim.read (viewLsLen_rd hus) fun o ho => ?_
            subst ho
            dsimp only
            rw [hcv.lps.length]
            by_cases hl : us.length = cv'.levelParams.length
            case neg =>
              rw [ite_eq_left hl, ite_eq_right (fun h => hl h.2)]; exact ih hs₁ H₁
            rw [ite_eq_right (fun h => h hl), ite_eq_left ⟨hn, hl⟩]
            have key : ∀ (E : Cached.CheckCM ConLeche.WhnfStep), E = (iotaLoopsC mode env rc d c us cv' mI
                rP isK rs' F (Cached.getAppArgsArr F) A
                (Cached.pushRange (Cached.getAppArgsArr F) A (i + 1) A.size) (i + 1) >>= fun o => match o with
                  | some x => pure (.cont x)
                  | none => Cached.whnfAppI mode (mkFEnv env) rc d .loops opn F A (i + 1)) →
                Sim env fe StepRel s₁ cs (do
                  match ← Arena.iotaLoops mode r fe d c' us' cv mI rP isK rs ap va as (i + 1) with
                  | none => Arena.whnfAppIn mode r fe d opn ap hd va same as nodes (i + 1)
                  | some e2 => pure (.cont e2)) E := by
              rintro _ rfl
              refine Sim.bind (iotaLoops_sim hR K hs₁ d hc hus hcv hrs H₁.v hf' hva (by omega) hargs (i + 1)
                (by rw [Cached.pushRange_toList, ← Array.length_toList (xs := A), List.take_length]))
                fun o o' s₂ cs₂ ho hs₂ hx _ => ?_
              cases ho with
              | none => exact ih hs₂ (RelMono.mono hx H₁)
              | some h => exact Sim.pure hs₂ (.cont h)
            refine key _ ?_
            unfold iotaLoopsC
            simp only [bind_assoc, Cached.CoreAt.inLoops, ite_true, hn, Nat.sub_self]
            rw [show Expr.dropArgs 0 F = F from rfl]
            refine bind_congr fun o => ?_
            cases o with
            | some x => simp only [pure_bind]
            | none =>
              simp only [bind_assoc]
              refine bind_congr fun o => ?_
              cases o with
              | none => simp only [pure_bind]
              | some x =>
                simp only [pure_bind]
                rw [show Cached.mkAppRange x (Cached.getAppArgsArr F) (mI + 1) (mI + 1) = x by
                  unfold Cached.mkAppRange; rw [dite_eq_right (by omega)]]
          | _ => exact ih hs₁ H₁
      | _ => exact ih hs₁ H₁
    cases v' with
    | lam t b =>
      rw [hv.tag hs]
      refine Sim.read (viewLam_rd hs hv) fun o ⟨_, b', ho, _, hb⟩ => ?_
      subst ho
      exact betaPeel_sim' hs opn d i (i + 1) hb H.args
    | _ =>
      have htag : (v.tag == ETag.lam) = false := by rw [hv.tag hs]; rfl
      simp only [htag, Bool.false_eq_true, ite_false]
      exact next

/-! ## The projection -/

/-- con-leche: ConLeche/Cached/CoreC.lean:339-344 ctorField? -/
theorem ctorField_sim (hs : CRel env fe s cs) (i : Nat) {sn : NIdx} {sn' : ConLeche.Name}
    (hn : DenN s.store sn sn') {e : EIdx} {e' : Expr} (he : DenE s.store e e') :
    Sim env fe (OptRel DenE) s cs (Arena.ctorField mode fe sn i e)
      (pure (Cached.ctorField? (mkFEnv env) mode.verifiedChecks sn' i e')) := by
  unfold Arena.ctorField Cached.ctorField?
  rw [he.tag hs]
  cases e' with
  | app f a =>
    simp only [exprTag, BEq.rfl, ite_true]
    refine Sim.twin (isNatSuccApp_sim hs he) fun b s₁ hb hs₁ hx _ => ?_
    cases hb
    cases (Expr.app f a).isNatSuccApp with
    | true => exact Sim.pure hs₁ .none
    | false =>
      simp only [Bool.false_eq_true, ite_false]
      exact reduceProjCore_sim hs₁ i (RelMono.mono hx hn) (RelMono.mono hx he)
  | _ => exact Sim.pure hs .none

/-- con-leche: ConLeche/Cached/CoreC.lean:360-380 resolveProjsM — at a term that is no projection. -/
theorem resolveProjsM_base {fe : FEnv} {v : Bool} {e : Expr} (h : exprTag e ≠ ETag.proj)
    (ps : List (ConLeche.Name × Nat)) : Cached.resolveProjsM fe v e ps =
      (match ps with
      | [] => pure (some e)
      | (sn, j) :: ps => do
        match ← Cached.foldProjsM e sn j ps with
        | some f => pure (some f)
        | none => match Cached.ctorField? fe v sn j e with
          | some m => Cached.resolveProjsM fe v m ps
          | none => pure none) := by
  rw [Cached.resolveProjsM.eq_def]
  cases e with
  | proj => exact absurd rfl h
  | _ =>
    cases ps with
    | nil => rfl
    | cons p ps =>
      dsimp only
      refine bind_congr fun o => ?_
      cases o with
      | some f => rfl
      | none => dsimp only; split <;> rename_i h <;> rw [h]

/-- con-leche: ConLeche/Cached/CoreC.lean:360-380 resolveProjsM -/
theorem resolveProjs_sim (n : Nat) : ∀ {i : EIdx} {e : Expr} {ps : List (NIdx × Nat)}
    {ps' : List (ConLeche.Name × Nat)} {s cs}, CRel env fe s cs → DenE s.store i e →
    ListRel DenProj s.store ps ps' → Sim env fe (OptRel DenE) s cs (Arena.resolveProjs mode fe n i ps)
      (Cached.resolveProjsM (mkFEnv env) mode.verifiedChecks e ps') := by
  induction n with
  | zero => intros; exact Sim.fail
  | succ n ih =>
    intro i e ps ps' s cs hs hi hps
    unfold Arena.resolveProjs
    rw [hi.tag hs]
    by_cases ht : exprTag e = ETag.proj
    · cases e with
      | proj sn j b =>
        rw [Cached.resolveProjsM.eq_def]
        simp only [exprTag, BEq.rfl, ite_true]
        refine Sim.read (viewProj_rd hs hi) fun o ⟨n', b', ho, hn, hb⟩ => ?_
        subst ho
        exact ih hs hb (.cons ⟨hn, rfl⟩ hps)
      | _ => exact absurd ht (by simp [exprTag] <;> decide)
    · rw [resolveProjsM_base ht, ite_eq_right (by simpa using ht)]
      cases hps with
      | nil => exact Sim.pure hs (.some hi)
      | @cons p p' ps ps' h1 h2 =>
        obtain ⟨sn, j⟩ := p; obtain ⟨sn', j'⟩ := p'
        obtain ⟨h1, h3⟩ := h1
        cases h3
        dsimp only at h1 ⊢
        refine Sim.bind (foldProjs_sim hs j hi h1 h2) fun o o' s₁ cs₁ ho hs₁ hx _ => ?_
        cases ho with
        | some h => exact Sim.pure hs₁ (.some h)
        | none =>
          dsimp only
          refine Sim.twin (ctorField_sim hs₁ j (RelMono.mono hx h1) (RelMono.mono hx hi))
            fun o s₂ ho hs₂ hx₂ _ => ?_
          generalize Cached.ctorField? _ _ _ _ _ = o' at ho ⊢
          cases ho with
          | none => exact Sim.pure hs₂ .none
          | some h => exact ih hs₂ h (RelMono.mono hx₂ (RelMono.mono hx h2 : ListRel DenProj _ _ _))

/-- con-leche: ConLeche/Cached/CoreC.lean:382-389 resolveProjM -/
theorem resolveProj_sim (hs : CRel env fe s cs) (j : Nat) {sn : NIdx} {sn' : ConLeche.Name}
    (hn : DenN s.store sn sn') {i : EIdx} {e : Expr} (hi : DenE s.store i e) :
    Sim env fe (OptRel DenE) s cs (Arena.resolveProj mode fe sn j i)
      (Cached.resolveProjM (mkFEnv env) mode.verifiedChecks sn' j e) := by
  unfold Arena.resolveProj Cached.resolveProjM
  rw [hi.tag hs]
  cases e with
  | proj => exact resolveProjs_sim _ hs hi (.cons ⟨hn, rfl⟩ .nil)
  | _ => exact foldProjs_sim hs j hi hn .nil

/-- con-leche: ConLeche/Cached/CoreC.lean:391-395 resolveHeadM -/
theorem resolveHead_sim (hs : CRel env fe s cs) {i : EIdx} {e : Expr} (hi : DenE s.store i e) :
    Sim env fe (OptRel DenE) s cs (Arena.resolveHead mode fe i)
      (Cached.resolveHeadM (mkFEnv env) mode.verifiedChecks e) := by
  unfold Arena.resolveHead Cached.resolveHeadM
  rw [hi.tag hs]
  cases e with
  | proj sn j b =>
    refine Sim.read (viewProj_rd hs hi) fun o ⟨n', b', ho, hn, hb⟩ => ?_
    subst ho
    exact resolveProj_sim hs j hn hb
  | _ => exact Sim.pure hs .none

/-- con-leche: ConLeche/Cached/CoreC.lean:1697-1711 projInLoopI -/
theorem projInLoop_sim (K : KnotRel env fe r rc) (hs : CRel env fe s cs) (d i : Nat) {sn : NIdx}
    {sn' : ConLeche.Name} (hn : DenN s.store sn sn') {e p : EIdx} {p' : Expr}
    (he : DenE s.store e (.proj sn' i p')) (hp : DenE s.store p p') :
    Sim env fe StepRel s cs (Arena.projInLoop mode r fe d e sn i p)
      (Cached.projInLoopI mode (mkFEnv env) rc d sn' i p') := by
  unfold Arena.projInLoop Cached.projInLoopI
  refine Sim.bind (resolveProj_sim hs i hn hp) fun o o' s₁ cs₁ ho hs₁ hx _ => ?_
  have hn := (RelMono.mono hx hn : DenN _ _ _)
  have he := (RelMono.mono hx he : DenE _ _ _)
  have hp := (RelMono.mono hx hp : DenE _ _ _)
  cases ho with
  | some h => exact Sim.pure hs₁ (.cont h)
  | none =>
    dsimp only
    refine Sim.bind (K.whnfIn d hs₁ hp) fun c c' s₂ cs₂ hc hs₂ hx _ => ?_
    have hn := (RelMono.mono hx hn : DenN _ _ _)
    have he := (RelMono.mono hx he : DenE _ _ _)
    have hp := (RelMono.mono hx hp : DenE _ _ _)
    refine Sim.twin (isOpen_sim hs₂ hp) fun b s₃ hb hs₃ hx _ => ?_
    cases hb
    have hn := (RelMono.mono hx hn : DenN _ _ _)
    have he := (RelMono.mono hx he : DenE _ _ _)
    have hc := (RelMono.mono hx hc : DenE _ _ _)
    cases Cached.isOpen p' with
    | true =>
      simp only [ite_true]
      unfold Arena.projOpenIn
      refine Sim.twin (isNatSuccApp_sim hs₃ hc) fun b s₄ hb hs₄ hx _ => ?_
      cases hb
      have hn := (RelMono.mono hx hn : DenN _ _ _)
      have hc := (RelMono.mono hx hc : DenE _ _ _)
      cases c'.isNatSuccApp with
      | true => simp only [ite_true]; sim
      | false =>
        simp only [Bool.false_eq_true, ite_false]
        refine Sim.twin (reduceProjCore_sim hs₄ i hn hc) fun o s₅ ho hs₅ hx _ => ?_
        have hn := (RelMono.mono hx hn : DenN _ _ _)
        have hc := (RelMono.mono hx hc : DenE _ _ _)
        generalize Cached.reduceProjCoreF _ _ _ _ _ = o' at ho ⊢
        cases ho with
        | none => dsimp only; sim
        | some h => exact Sim.pure hs₅ (.cont h)
    | false =>
      simp only [Bool.false_eq_true, ite_false]
      unfold Arena.projClosedIn
      refine Sim.twin (isWhnfAnswer_sim hs₃ hc) fun b s₄ hb hs₄ hx _ => ?_
      cases hb
      have hn := (RelMono.mono hx hn : DenN _ _ _)
      have he := (RelMono.mono hx he : DenE _ _ _)
      have hc := (RelMono.mono hx hc : DenE _ _ _)
      cases Cached.isWhnfAnswer (mkFEnv env) c' with
      | false => exact Sim.pure hs₄ (.done he)
      | true =>
        simp only [ite_true]
        refine Sim.twin (reduceProjCore_sim hs₄ i hn hc) fun o s₅ ho hs₅ hx _ => ?_
        have he := (RelMono.mono hx he : DenE _ _ _)
        generalize Cached.reduceProjCoreF _ _ _ _ _ = o' at ho ⊢
        cases ho with
        | none => exact Sim.pure hs₅ (.done he)
        | some h => exact Sim.pure hs₅ (.cont h)

/-! ## The step -/

theorem getAppFn_mkAppN (as : List Expr) : ∀ f : Expr, (Expr.mkAppN f as).getAppFn = f.getAppFn := by
  induction as with
  | nil => intro f; rfl
  | cons a as ih => intro f; show (Expr.mkAppN (.app f a) as).getAppFn = _; rw [ih]; rfl

theorem whnfCoreHeadIn_sim (hR : RulesOK env) (K : KnotRel env fe r rc) (hs : CRel env fe s cs)
    (d : Nat) (spd : Bool) {e : EIdx} {e' : Expr} (he : DenE s.store e e') {sp : EIdx × Array EIdx × Array EIdx}
    (hsp : SpineOK s.store e' sp) :
    Sim env fe StepRel s cs (Arena.whnfCoreHeadIn mode r fe d spd e sp.1 sp.2.1 sp.2.2) (do
      let v ← rc.whnfCore .loops d e'.getAppFn
      if spd then
        if (Cached.specNum? (Expr.getAppFn v)).isSome then
          Cached.whnfStuckI mode (mkFEnv env) rc d .loops (Expr.getAppFn v)
            (Cached.mkAppRange v (Cached.getAppArgsArr e') 0 (Cached.getAppArgsArr e').size)
        else Cached.whnfAppI mode (mkFEnv env) rc d .loops (Cached.isOpen e') v (Cached.getAppArgsArr e') 0
      else Cached.whnfAppI mode (mkFEnv env) rc d .loops false v (Cached.getAppArgsArr e') 0) := by
  unfold Arena.whnfCoreHeadIn
  obtain ⟨h1, h2, h3, h4⟩ := hsp
  have h2 := denEs_iff.mpr h2
  refine Sim.bind (K.whnfCoreIn d hs h1) fun v v' s₁ cs₁ hv hs₁ hx _ => ?_
  refine Sim.read (headAndArgs_rd hs₁ hv) fun hv' ⟨h5, h6⟩ => ?_
  have he := (RelMono.mono hx he : DenE _ _ _)
  have ha : ArrRel DenE s₁.store sp.2.1 (Cached.getAppArgsArr e') := by
    unfold ArrRel; rw [Cached.getAppArgsArr_toList]; exact RelMono.mono hx h2
  have H : SpineInv e'.getAppFn (Cached.getAppArgsArr e') sp.2.1 sp.2.2 0 hv'.1 hv'.2 (v == sp.1)
      s₁.store v v' := ⟨hv, h5, h6, ha, h3, fun j hj => by
        rw [Cached.getAppArgsArr_toList]; exact RelMono.mono hx (h4 j hj : DenE _ _ _), fun h => by
        obtain rfl := eq_of_beq h
        exact DenE.fun _ _ _ hv (RelMono.mono hx (h1 : DenE _ _ _))⟩
  cases spd with
  | false => exact whnfAppIn_sim hR K d false _ (Nat.le_refl _) hs₁ H
  | true =>
    simp only [ite_true]
    refine Sim.twin (specNum?_sim hs₁ h5) fun o s₂ ho hs₂ hx _ => ?_
    cases ho
    have h5 := (RelMono.mono hx h5 : DenE _ _ _)
    have H := (RelMono.mono hx H)
    cases Cached.specNum? v'.getAppFn with
    | some j =>
      simp only [Option.isSome_some, ite_true]
      refine Sim.twin (mkAppNFrom_sim hs₂ H.v H.args 0) fun x s₃ hx' hs₃ hx _ => ?_
      rw [mkAppRange_size]
      exact whnfStuckIn_sim hR K hs₃ d (RelMono.mono hx h5) hx' (getAppFn_mkAppN _ _).symm
    | none =>
      simp only [Option.isSome_none, Bool.false_eq_true, ite_false]
      refine Sim.twin (isOpen_sim hs₂ (RelMono.mono hx he)) fun o s₃ ho hs₃ hx _ => ?_
      cases ho
      exact whnfAppIn_sim hR K d _ _ (Nat.le_refl _) hs₃ (RelMono.mono hx H)

/-- con-leche: ConLeche/Cached/CoreC.lean:1600-1670 whnfCoreStepI — **one head-normalisation step of
`whnf`'s loop**. -/
theorem whnfCoreStepIn_sim (hR : RulesOK env) (K : KnotRel env fe r rc) (hs : CRel env fe s cs)
    (d : Nat) {h e : EIdx} {e' : Expr} (hh : DenE s.store h e'.getAppFn) (he : DenE s.store e e') :
    Sim env fe StepRel s cs (Arena.whnfCoreStepIn mode r fe d h e)
      (Cached.whnfCoreStepI mode (mkFEnv env) rc .loops d e'.getAppFn e') := by
  unfold Arena.whnfCoreStepIn
  refine Sim.read (view_rd hs he) fun v hv => ?_
  cases e' with
  | app f a =>
    cases hv
    unfold Cached.whnfCoreStepI
    dsimp only
    rw [show isStuckHead h = _ from isStuckHead_rel hs hh]
    refine Sim.ite Iff.rfl (fun _ _ => whnfStuckIn_sim hR K hs d hh he rfl) fun _ _ => ?_
    unfold Arena.whnfCoreStepAppIn
    simp only [pure_bind]
    refine Sim.read (getAppSpine_rd hs he) fun sp hsp => ?_
    refine Sim.bind (hasSpecsAt_loops_sim hs) fun b b' s₁ cs₁ hb hs₁ hx _ => ?_
    cases hb
    have he := (RelMono.mono hx he : DenE _ _ _)
    have hsp : SpineOK s₁.store (.app f a) sp := ⟨hx.expr _ _ hsp.1, denEs_iff.mp
      (RelMono.mono hx (denEs_iff.mpr hsp.2.1) : ListRel DenE _ _ _), hsp.2.2.1,
        fun j hj => hx.expr _ _ (hsp.2.2.2 j hj)⟩
    cases b with
    | false => simpa only [Bool.false_eq_true, ite_false] using whnfCoreHeadIn_sim hR K hs₁ d false he hsp
    | true =>
      simp only [ite_true]
      refine Sim.bind (resolveHead_sim hs₁ hsp.1) fun o o' s₂ cs₂ ho hs₂ hx _ => ?_
      have he := (RelMono.mono hx he : DenE _ _ _)
      have hsp : SpineOK s₂.store (.app f a) sp := ⟨hx.expr _ _ hsp.1, denEs_iff.mp
        (RelMono.mono hx (denEs_iff.mpr hsp.2.1) : ListRel DenE _ _ _), hsp.2.2.1,
          fun j hj => hx.expr _ _ (hsp.2.2.2 j hj)⟩
      cases ho with
      | none => simpa only [ite_true] using whnfCoreHeadIn_sim hR K hs₂ d true he hsp
      | some h =>
        dsimp only
        have ha : ArrRel DenE s₂.store sp.2.1 (Cached.getAppArgsArr (.app f a)) := by
          unfold ArrRel; rw [Cached.getAppArgsArr_toList]; exact denEs_iff.mpr hsp.2.1
        refine Sim.twin (mkAppNFrom_sim hs₂ h ha 0) fun x s₃ hx' hs₃ _ _ => ?_
        rw [mkAppRange_size]
        exact Sim.pure hs₃ (.cont hx')
  | proj sn i p =>
    cases hv with | proj hn hp =>
    unfold Cached.whnfCoreStepI
    dsimp only
    refine Sim.bind (hasSpecsAt_loops_sim hs) fun b b' s₁ cs₁ hb hs₁ hx _ => ?_
    cases hb
    have he := (RelMono.mono hx he : DenE _ _ _)
    have hn := (RelMono.mono hx hn : DenN _ _ _)
    have hp := (RelMono.mono hx hp : DenE _ _ _)
    cases b with
    | true => exact projInLoop_sim K hs₁ d i hn he hp
    | false =>
      simp only [Bool.false_eq_true, ite_false, Cached.CoreAt.isCheap]
      unfold Arena.whnfCoreStepProj
      sim
  | letE t v b =>
    cases hv with | letE _ hv hb =>
    rename_i v₀ b₀ _
    unfold Cached.whnfCoreStepI Arena.whnfCoreStepLetIn
    dsimp only
    -- the substitution, at any later state
    have hin : ∀ {s₁ cs₁}, CRel env fe s₁ cs₁ → Ext s.store s₁.store → Sim env fe StepRel s₁ cs₁ (do
        let x ← instantiate1Fast coreWalkFuel b₀ v₀ 0
        pure (.cont x)) (do let e' ← Cached.inst1M b v; pure (.cont e')) := by
      intro s₁ cs₁ hs₁ hx
      have hv := (RelMono.mono hx hv : DenE _ _ _)
      have hb := (RelMono.mono hx hb : DenE _ _ _)
      sim
    cases ho : Cached.isOpen v with
    | true =>
      simp only [ite_true]
      refine Sim.bind (hasSpecsAt_loops_sim hs) fun b b' s₁ cs₁ hb' hs₁ hx _ => ?_
      cases hb'
      refine Sim.twin (isOpen_sim hs₁ (RelMono.mono hx hv)) fun o s₂ ho' hs₂ hx₂ _ => ?_
      cases ho'
      rw [ho, Bool.and_true]
      cases b with
      | true =>
        have hxx := hx.trans hx₂
        simp only [ite_true]
        refine Sim.twin (instantiateLiftFast_sim (vs := #[v₀]) (ws := [v]) hs₂ (RelMono.mono hxx hb)
          (.cons (RelMono.mono hxx hv) .nil) 0) fun x s₃ hx' hs₃ _ _ => ?_
        rw [Expr.instantiateLiftC_spec]
        exact Sim.pure hs₃ (.cont hx')
      | false => exact hin hs₂ (hx.trans hx₂)
    | false =>
      simp only [Bool.false_eq_true, ite_false, pure_bind]
      refine Sim.read (P := fun _ => True) (fun _ _ h => by cases h; exact ⟨rfl, trivial⟩) fun spd _ => ?_
      refine Sim.twin (isOpen_sim hs hv) fun o s₂ ho' hs₂ hx₂ _ => ?_
      cases ho'
      rw [ho, Bool.and_false]
      exact hin hs₂ hx₂
  | bvar i =>
    cases hv
    unfold Cached.whnfCoreStepI
    dsimp only
    refine Sim.bind (hasSpecsAt_loops_sim hs) fun b b' s₁ cs₁ hb hs₁ hx _ => ?_
    cases hb
    cases b with
    | true => exact Sim.pure hs₁ (.done (RelMono.mono hx he))
    | false => exact Sim.fail
  | _ => cases hv; exact Sim.pure hs (.done he)

end ConRon.Bridge.Core
