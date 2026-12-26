/-
# `ConRon.Bridge.Core.LoopIota` — the ι steps of `whnf`'s loop

The preparation of a major premise inside the loop, the recursor's own ι step there, the
normalisation of the bodies that are stored, and the ι step of a specialised recursor.
-/
module

public import ConRon.Bridge.Core.WhnfCore
public import ConRon.Bridge.Core.LoopAnswer
import ConRon.Bridge.ExprOps.Subst

public section

namespace ConRon.Bridge.Core

set_option autoImplicit false

open ConLeche ConRon.Arena ConRon.Bridge

variable {env : Env} {fe : IFEnv} {s : AState} {cs : Cached.CState} {r : CoreFnsA}
  {rc : Cached.CoreFnsC} {mode : CheckMode}

/-! ## The preparation -/

section Prepare

variable {c : NIdx} {c' : ConLeche.Name} {rs : List IRecRule} {rs' : List RecRule}

@[sim] theorem rescueInLoop_sim (K : KnotRel env fe r rc) (hs : CRel env fe s cs) (d : Nat)
    (isK : Bool) (hr : ListRel DenRule s.store rs rs') {m : EIdx} {m' : Expr} (hm : DenE s.store m m') :
    Sim env fe (DenMaj env) s cs (Arena.rescueInLoop mode r fe d c isK rs m)
      (Cached.rescueInLoopI mode (mkFEnv env) rc d c' isK rs' m') := by
  unfold Arena.rescueInLoop Cached.rescueInLoopI
  refine Sim.bind (unspec_sim hs hm) fun out out' s₁ cs₁ ho hs₁ hx _ => ?_
  have hr := (RelMono.mono hx hr : ListRel DenRule _ _ _)
  have hm := (RelMono.mono hx hm : DenE _ _ _)
  refine Sim.outside hs₁ (fun s₂ cs₂ hs₂ hst => majorToCtor_sim (c' := c') K hs₂ d isK
    (hst ▸ hr) (hst ▸ ho)) fun v v' s₂ cs₂ hv hs₂ hx₂ _ => ?_
  have hm := (RelMono.mono hx₂ hm : DenE _ _ _)
  sim

@[sim] theorem proofInLoop_sim (K : KnotRel env fe r rc) (hs : CRel env fe s cs) (d : Nat)
    (hr : ListRel DenRule s.store rs rs') {m : EIdx} {m' : Expr} (hm : DenE s.store m m') :
    Sim env fe EqV s cs (Arena.proofInLoop r fe d rs m) (do
      let out ← Cached.unspecM m'
      Cached.outsideM (Cached.majorIsProofI (mkFEnv env) rc d rs' out)) := by
  unfold Arena.proofInLoop
  refine Sim.bind (unspec_sim hs hm) fun out out' s₁ cs₁ ho hs₁ hx _ => ?_
  have hr := (RelMono.mono hx hr : ListRel DenRule _ _ _)
  exact Sim.outsideTail hs₁ fun s₂ cs₂ hs₂ hst => majorIsProof_sim K hs₂ d (hst ▸ hr) (hst ▸ ho)

theorem prepareOpen_sim (K : KnotRel env fe r rc) (hs : CRel env fe s cs) (d : Nat) (isK first : Bool)
    {m : EIdx} {m' : Expr} (hm : DenE s.store m m') {v : Arena.MajorView} {v' : Cached.MajorView}
    (hv : DenMaj env s.store v v') :
    Sim env fe (DenMaj env) s cs (Arena.prepareOpen r fe d isK first m v) (
      if v'.isCtor then
        if first || isK || !m'.isNatSuccApp then Cached.openMajorView v' else pure (.stuck m')
      else if first then do
        let w ← rc.whnfIn d m'
        let w ← Cached.litToCtorIfNatI (mkFEnv env) w
        Cached.openMajorView (Cached.ctorViewC (mkFEnv env) w)
      else pure v') := by
  unfold Arena.prepareOpen
  rw [hv.isCtor_eq]
  cases v'.isCtor <;> cases first <;> cases isK <;>
    simp only [Bool.or_false, Bool.or_true, Bool.true_or, Bool.false_or, Bool.false_eq_true, ite_true,
      ite_false] <;> sim

@[sim] theorem prepareWhnfIn_sim (K : KnotRel env fe r rc) (hs : CRel env fe s cs) (d : Nat)
    (isK first : Bool) (hr : ListRel DenRule s.store rs rs') {m : EIdx} {m' : Expr}
    (hm : DenE s.store m m') :
    Sim env fe (DenMaj env) s cs (Arena.prepareWhnfIn mode r fe d c isK first rs m) (do
      let w ← rc.whnfIn d m'
      if Cached.isWhnfAnswer (mkFEnv env) w then
        let w ← Cached.litToCtorIfNatI (mkFEnv env) w
        let v ← pure (Cached.ctorViewC (mkFEnv env) w)
        if v.isCtor || first then pure v
        else Cached.rescueInLoopI mode (mkFEnv env) rc d c' isK rs' w
      else pure (.stuck w)) := by
  unfold Arena.prepareWhnfIn; sim

theorem prepareAfter_sim (K : KnotRel env fe r rc) (hs : CRel env fe s cs) (d : Nat)
    (isK first : Bool) (hr : ListRel DenRule s.store rs rs') {v : Arena.MajorView}
    {v' : Cached.MajorView} (hv : DenMaj env s.store v v') :
    Sim env fe (DenMaj env) s cs (Arena.prepareAfter mode r fe d c isK first rs v) (
      if v'.isCtor && !v'.expr.isNatSuccApp then pure v'
      else do
        if ← (if first then pure false else do
          let out ← Cached.unspecM v'.expr
          Cached.outsideM (Cached.majorIsProofI (mkFEnv env) rc d rs' out)) then pure v'
        else do
          let w ← rc.whnfIn d v'.expr
          if Cached.isWhnfAnswer (mkFEnv env) w then
            let w ← Cached.litToCtorIfNatI (mkFEnv env) w
            let v ← pure (Cached.ctorViewC (mkFEnv env) w)
            if v.isCtor || first then pure v
            else Cached.rescueInLoopI mode (mkFEnv env) rc d c' isK rs' w
          else pure (.stuck w)) := by
  have hcl : ∀ {s cs}, CRel env fe s cs → ListRel DenRule s.store rs rs' → DenMaj env s.store v v' →
      Sim env fe (DenMaj env) s cs (Arena.prepareClosed mode r fe d c isK first rs v) (do
        if ← (if first then pure false else do
          let out ← Cached.unspecM v'.expr
          Cached.outsideM (Cached.majorIsProofI (mkFEnv env) rc d rs' out)) then pure v'
        else do
          let w ← rc.whnfIn d v'.expr
          if Cached.isWhnfAnswer (mkFEnv env) w then
            let w ← Cached.litToCtorIfNatI (mkFEnv env) w
            let v ← pure (Cached.ctorViewC (mkFEnv env) w)
            if v.isCtor || first then pure v
            else Cached.rescueInLoopI mode (mkFEnv env) rc d c' isK rs' w
          else pure (.stuck w)) := by
    intro s cs hs hr hv
    unfold Arena.prepareClosed
    cases first with
    | true => exact prepareWhnfIn_sim K hs d isK true hr hv.expr
    | false =>
      simp only [Bool.false_eq_true, ite_false]
      refine Sim.bind (proofInLoop_sim K hs d hr hv.expr) fun b b' s₁ cs₁ hb hs₁ hx _ => ?_
      cases hb
      have hv := (RelMono.mono hx hv : DenMaj env _ _ _)
      cases b with
      | true => exact Sim.pure hs₁ hv
      | false => exact prepareWhnfIn_sim K hs₁ d isK false (RelMono.mono hx hr) hv.expr
  unfold Arena.prepareAfter
  rw [hv.isCtor_eq]
  cases v'.isCtor with
  | false => exact hcl hs hr hv
  | true =>
    simp only [ite_true, Bool.true_and]
    refine Sim.twin (isNatSuccApp_sim hs hv.expr) fun b s₁ hb hs₁ hx _ => ?_
    cases hb
    have hv := (RelMono.mono hx hv : DenMaj env _ _ _)
    cases v'.expr.isNatSuccApp with
    | true => exact hcl hs₁ (RelMono.mono hx hr) hv
    | false => exact Sim.pure hs₁ hv

/-- con-leche: ConLeche/Cached/CoreC.lean:1165-1199 prepareInLoopI -/
@[sim] theorem prepareInLoop_sim (K : KnotRel env fe r rc) (hs : CRel env fe s cs) (d : Nat)
    (isK : Bool) (hr : ListRel DenRule s.store rs rs') {m : EIdx} {m' : Expr} (hm : DenE s.store m m') :
    Sim env fe (DenMaj env) s cs (Arena.prepareInLoop mode r fe d c isK rs m)
      (Cached.prepareInLoopI mode (mkFEnv env) rc d c' isK rs' m') := by
  unfold Arena.prepareInLoop Cached.prepareInLoopI
  rw [show Arena.headNormalisedFirst fe rs = _ from headNormalisedFirst_rel hs hr, pure_bind]
  refine Sim.twin (ctorView_sim hs hm) fun v s₁ hv hs₁ hx _ => ?_
  have hr := (RelMono.mono hx hr : ListRel DenRule _ _ _)
  have hm := (RelMono.mono hx hm : DenE _ _ _)
  clear hs hx
  generalize Cached.ctorViewC (mkFEnv env) m' = v' at hv ⊢
  generalize (!isK && Cached.headNormalisedFirst (mkFEnv env) rs') = first
  refine Sim.twin (isOpen_sim hs₁ hm) fun o s₂ ho hs₂ hx _ => ?_
  cases ho
  have hr := (RelMono.mono hx hr : ListRel DenRule _ _ _)
  have hm := (RelMono.mono hx hm : DenE _ _ _)
  have hv := (RelMono.mono hx hv : DenMaj env _ _ _)
  dsimp only
  cases Cached.isOpen m' with
  | true => exact prepareOpen_sim K hs₂ d isK first hm hv
  | false =>
    simp only [Bool.false_eq_true, ite_false]
    rw [hv.isCtor_eq]
    cases isK with
    | true =>
      cases v'.isCtor with
      | true => exact Sim.pure hs₂ hv
      | false => exact rescueInLoop_sim K hs₂ d true hr hm
    | false =>
      simp only [Bool.false_eq_true, ite_false, Bool.false_or]
      cases hc : v'.isCtor with
      | true =>
        have := prepareAfter_sim (c := c) (c' := c') (mode := mode) K hs₂ d false first hr hv
        simp only [hc, Bool.true_and, Bool.true_or, ite_true, pure_bind] at this ⊢
        cases hn : v'.expr.isNatSuccApp <;> simp only [hn, Bool.not_true, Bool.not_false,
          Bool.false_eq_true, ite_true, ite_false] at this ⊢ <;> exact this
      | false =>
        cases first with
        | true =>
          have := prepareAfter_sim (c := c) (c' := c') (mode := mode) K hs₂ d false true hr hv
          simpa only [hc, Bool.false_and, Bool.or_true, ite_true, pure_bind, Bool.false_eq_true,
            ite_false] using this
        | false =>
          simp only [Bool.false_and, Bool.or_false, Bool.false_eq_true, ite_false]
          refine Sim.bind (rescueInLoop_sim K hs₂ d false hr hm) fun v₁ v₁' s₃ cs₃ hv₁ hs₃ hx _ => ?_
          have hr := (RelMono.mono hx hr : ListRel DenRule _ _ _)
          have := prepareAfter_sim (c := c) (c' := c') (mode := mode) K hs₃ d false false hr hv₁
          simp only [Bool.or_false, Bool.false_eq_true, ite_false] at this ⊢
          exact this

end Prepare

/-! ## The recursor's own ι step -/

theorem iotaValsAt_rel' {st : EStore} {pn : EIdx} {pn' : Expr} (hp : DenE st pn pn')
    {as ms : Array EIdx} {A M : Array Expr} (ha : ArrRel DenE st as A) (hm : ArrRel DenE st ms M)
    (p q : Nat) : ArrRel DenE st (Arena.iotaValsAt pn as (clampTo p as.size) ms (clampTo q ms.size))
      (Cached.iotaValsAt pn' A p M q) := by
  have : Arena.iotaValsAt pn as (clampTo p as.size) ms (clampTo q ms.size) =
      Arena.iotaValsAt pn as p ms q := by
    unfold Arena.iotaValsAt; rw [eidxCopyUpto_clamp, eidxCopyUpto_clamp']
  rw [this]
  unfold ArrRel
  rw [iotaValsAt_toList, Cached.iotaValsAt, Cached.pushRange_toList, Cached.pushRange_toList,
    ← Array.length_toList (xs := M), List.take_length]
  simpa using ListRel.cons hp ((ListRel.take ha p).append (ListRel.drop hm q))

theorem spineArg_rel' {st : EStore} {as : Array EIdx} {A : Array Expr} (ha : ArrRel DenE st as A)
    {b : EIdx} (hb : DenE st b (.bvar 0)) (i : Nat) :
    DenE st (as.toList.getD i b) (Cached.spineArg A i) := by
  by_cases h : i < as.size
  · obtain ⟨x, h1, h2⟩ := ha.getElem h
    simpa [Cached.spineArg, Array.getD_eq_getD_getElem?, h1, List.getD_eq_getElem?_getD, h] using h2
  · have := ha.size
    simpa [Cached.spineArg, Array.getD_eq_getD_getElem?, List.getD_eq_getElem?_getD, h,
      show ¬ i < A.size by omega] using hb

section IotaIn

variable {c : NIdx} {c' : ConLeche.Name} {us : LsIdx} {us' : List Level} {cv : IConstantVal}
  {cv' : ConstantVal} {rs : List IRecRule} {rs' : List RecRule}

theorem iotaFireIn_sim (hs : CRel env fe s cs) {mI rP : Nat} {isK : Bool} (cnP : Nat)
    {rl : IRecRule} {rl' : RecRule} {cj : ConLeche.Name}
    (hc : DenN s.store c c') (hus : DenLs s.store us us') (hcv : DenCV s.store cv cv')
    (hl : DenRule s.store rl rl') {e : EIdx} {e' : Expr} (he : DenE s.store e e')
    (hf : env.find? c' = some (.recInfo cv' mI rP isK rs'))
    (hf' : rs'.find? (fun r => r.ctor == cj) = some rl') {as ms : Array EIdx} {A M : Array Expr}
    (ha : ArrRel DenE s.store as A) (hm : ArrRel DenE s.store ms M) :
    Sim env fe (OptRel DenE) s cs (do
      let red ← Arena.iotaFireIn c us cv rP cnP rl e as ms
      pure (some red)) (do
      let pn ← pure (Expr.dropArgs (A.size - rP) e')
      let body ← Cached.ruleBodyAtM (mkFEnv env) c' cj c' cj us'
      let vs ← pure (Cached.iotaValsAt pn A rP M cnP)
      let red ← pure (Cached.instRevRangeAt (Cached.isOpen e') body vs 0 vs.size)
      Cached.markHypsM c' cj red
      pure (some red)) := by
  obtain rfl : rl'.ctor = cj := eq_of_beq (by simpa using List.find?_some hf')
  have hsz := ha.size
  unfold Arena.iotaFireIn
  simp only [pure_bind, bind_assoc]
  rw [hsz]
  refine Sim.read (dropArgs_rd hs he _) fun pn hpn => ?_
  refine Sim.con (ruleBodyAtM_cn hs hf hf') fun cs₁ hs₁ => ?_
  refine Sim.twin (ruleBodyAt_sim hs₁ hf hf' hl.nfields hc hl.ctor hcv.lps hl.rhs hus)
    fun body s₂ hb hs₂ hx _ => ?_
  have hc := (RelMono.mono hx hc : DenN _ _ _)
  have he := (RelMono.mono hx he : DenE _ _ _)
  have hj := (RelMono.mono hx hl.ctor : DenN _ _ _)
  have hv := iotaValsAt_rel' (RelMono.mono hx hpn : DenE _ _ _) (RelMono.mono hx ha)
    (RelMono.mono hx hm) rP cnP
  rw [hsz] at hv
  generalize Arena.iotaValsAt _ _ _ _ _ = vs at hv ⊢
  generalize Cached.iotaValsAt _ _ _ _ _ = V at hv ⊢
  have hvs := hv.size
  rw [hvs]
  sim

/-- con-leche: ConLeche/Cached/CoreC.lean:1201-1227 iotaInLoopI -/
@[sim] theorem iotaInLoop_sim (hR : RulesOK env) (K : KnotRel env fe r rc) (hs : CRel env fe s cs)
    (d : Nat) {mI rP : Nat} {isK : Bool} (hc : DenN s.store c c') (hus : DenLs s.store us us')
    (hcv : DenCV s.store cv cv') (hrs : ListRel DenRule s.store rs rs') {e : EIdx} {e' : Expr}
    (he : DenE s.store e e') (hf : env.find? c' = some (.recInfo cv' mI rP isK rs')) {as : Array EIdx}
    {A : Array Expr} (ha : ArrRel DenE s.store as A) :
    Sim env fe (OptRel DenE) s cs (Arena.iotaInLoop mode r fe d c us cv mI rP isK rs e as)
      (Cached.iotaInLoopI mode (mkFEnv env) rc d c' us' cv' mI rP isK rs' e' A) := by
  unfold Arena.iotaInLoop Cached.iotaInLoopI
  refine Sim.read (peelPis_rd hs hcv.type _) fun o ho => ?_
  generalize Expr.peelPis (mI + 1) cv'.type = o' at ho ⊢
  cases ho with
  | none => exact Sim.pure hs .none
  | some _ =>
  simp only [Option.isSome_some, ite_true]
  refine Sim.twin (internBVar_sim hs 0) fun b s₁ hb hs₁ hx _ => ?_
  have hc := (RelMono.mono hx hc : DenN _ _ _)
  have hus := (RelMono.mono hx hus : DenLs _ _ _)
  have hcv := (RelMono.mono hx hcv : DenCV _ _ _)
  have hrs := (RelMono.mono hx hrs : ListRel DenRule _ _ _)
  have he := (RelMono.mono hx he : DenE _ _ _)
  have ha := (RelMono.mono hx ha : ArrRel DenE _ _ _)
  refine Sim.bind (prepareInLoop_sim (c := c) (c' := c') K hs₁ d isK hrs (spineArg_rel' ha hb mI))
    fun v v' s₂ cs₂ hv hs₂ hx _ => ?_
  have hc := (RelMono.mono hx hc : DenN _ _ _)
  have hus := (RelMono.mono hx hus : DenLs _ _ _)
  have hcv := (RelMono.mono hx hcv : DenCV _ _ _)
  have hrs := (RelMono.mono hx hrs : ListRel DenRule _ _ _)
  have he := (RelMono.mono hx he : DenE _ _ _)
  have ha := (RelMono.mono hx ha : ArrRel DenE _ _ _)
  have hsz := ha.size
  clear hb hs hs₁ hx
  cases hv with
  | stuck h => exact Sim.pure hs₂ .none
  | @ctor _ _ _ _ _ _ _ _ nP _ _ _ hm hcj _ hcvj hT =>
    unfold Arena.iotaInLoopAt
    dsimp only
    have h1 := findRule_rel hs₂ hcj hrs
    revert h1
    generalize Arena.findRule rs _ = o
    cases ho' : rs'.find? _ with
    | none => intro h1; cases h1; exact Sim.pure hs₂ .none
    | some rl' =>
    intro h1
    cases h1 with | some h1 =>
    obtain ⟨h1, _⟩ := h1
    dsimp only
    refine Sim.read (getAppArgs_rd _ hs₂ hm) fun ms hms => ?_
    have hms := argsArr_rel hms
    have hmz := hms.size
    simp only [pure_bind]
    refine Sim.ite' (by rw [hmz, h1.nfields, Decidable.not_not]) (fun _ _ => ?_) fun _ _ => Sim.pure hs₂ .none
    rw [show Arena.iotaNoCert fe isK _ _ = _ from iotaNoCert_rel hs₂ isK hT
      (recFireLevelCount_rel h1 hcvj.lps)]
    simp only [show (mkFEnv env).find? = env.find? from funext fun _ => mkFEnv_find? ..]
    split
    · have := iotaFireIn_sim hs₂ nP hc hus hcv h1 he hf ho' ha hms
      simp only [pure_bind] at this
      exact this
    · refine Sim.twin (isOpen_sim hs₂ he) fun o s₃ ho hs₃ hx _ => ?_
      cases ho
      split
      · exact Sim.pure hs₃ .none
      · unfold Arena.iotaOutside
        rw [hsz]
        refine Sim.read (dropArgs_rd hs₃ (RelMono.mono hx he : DenE _ _ _) _) fun e₁ he₁ => ?_
        refine Sim.bind (unspec_sim hs₃ he₁) fun out out' s₄ cs₄ ho hs₄ hx _ => ?_
        exact Sim.outsideTail hs₄ fun s₅ cs₅ hs₅ hst => iotaRecSpine_sim hR K hs₅ d (hst ▸ ho)

end IotaIn

end ConRon.Bridge.Core
