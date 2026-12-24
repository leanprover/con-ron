/-
# `ConRon.Bridge.Core.WhnfCore` — the head normalisation

The step (`whnfCoreStep`: the stuck spine with its ι step, the batched β spine, the
projection, ζ) and the loop with its memo policy.
-/
module

public import ConRon.Bridge.Core.Major
import ConRon.Bridge.ExprOps.Spine
import ConRon.Bridge.ExprOps.Subst
import ConLeche.Verify.Cached.DiscC3
public import ConRon.Bridge.Core.Walks.AppSpine

public section

namespace ConRon.Bridge.Core

set_option autoImplicit false

open ConLeche ConRon.Arena ConRon.Bridge

variable {env : Env} {fe : IFEnv} {s : AState} {cs : Cached.CState} {r : CoreFnsA}
  {rc : Cached.CoreFnsC} {mode : CheckMode}

/-- con-leche: ConLeche/Kernel/Core.lean:1077-1086 WhnfStep — the outcomes. -/
inductive StepRel (st : EStore) : Arena.WhnfStep → ConLeche.WhnfStep → Prop
  | done {i : EIdx} {e : Expr} : DenE st i e → StepRel st (.done i) (.done e)
  | cont {i : EIdx} {e : Expr} : DenE st i e → StepRel st (.cont i) (.cont e)

instance : RelMono StepRel := ⟨fun hx h => by
  cases h with
  | done h => exact .done (RelMono.mono hx h)
  | cont h => exact .cont (RelMono.mono hx h)⟩
instance : SimRel Arena.WhnfStep ConLeche.WhnfStep StepRel := ⟨⟩
attribute [simrel] StepRel.done StepRel.cont

/-- con-leche: none — the one fact about the environment the ι step needs
(`EnvWF.rules`): a rule's prefix ends before the major premise. -/
@[expose] def RulesOK (env : Env) : Prop :=
  ∀ c cv mI rP isK rs, env.find? c = some (.recInfo cv mI rP isK rs) → rP ≤ mI

@[sim] theorem noLoop_cn {α : Type} (hs : CRel env fe s cs) (b : Bool)
    (x : Unit → Cached.CheckCM (Option α)) :
    Cn env fe s cs (if b = true then Cached.ifHypsM x else pure none) none := by
  split
  · exact ifHypsM_cn hs x
  · exact ⟨cs, rfl, hs⟩

/-! ## The stuck spine -/

@[sim] theorem mkAppNFrom_sim (hs : CRel env fe s cs) {f : EIdx} {f' : Expr} {as : Array EIdx}
    {A : Array Expr} (hf : DenE s.store f f') (ha : ArrRel DenE s.store as A) (i : Nat) :
    Sim env fe DenE s cs (mkAppNFrom f as i) (pure (Expr.mkAppN f' (A.toList.drop i))) :=
  .of_triple (ExprOps.mkAppNFrom_spec _ s f as i rfl hs.state (by rw [hf]; rfl)
      (by rw [denEs_iff.mp (ha.drop i)]; rfl)) hs
    fun _ _ ⟨h1, h2, _, h4, h5, h6⟩ => ⟨h1, h2, h4, h5, by
      exact h6 _ _ hf (denEs_iff.mp (ha.drop i))⟩

@[sim] theorem iotaRecAt_sim' (hR : RulesOK env) (K : KnotRel env fe r rc)
    (hs : CRel env fe s cs) (d : Nat) {c : NIdx} {c' : ConLeche.Name} {us : LsIdx}
    {us' : List Level} {cv : IConstantVal} {cv' : ConstantVal} {mI rP : Nat} {isK : Bool}
    {rs : List IRecRule} {rs' : List RecRule} {e : EIdx} {e' : Expr} {ne : Nat} {sargs : Array EIdx}
    {args : Array Expr}
    (hc : DenN s.store c c') (hus : DenLs s.store us us') (hcv : DenCV s.store cv cv')
    (hrs : ListRel DenRule s.store rs rs') (he : DenE s.store e e')
    (hf : env.find? c' = some (.recInfo cv' mI rP isK rs'))
    (ha : ListRel DenE s.store sargs.toList (args.toList.take (mI + 1)))
    (hn : mI + 1 ≤ args.size) (hne : ne = args.size) :
    Sim env fe (OptRel DenE) s cs
      (Arena.iotaRecAt mode r fe d c us cv mI rP isK rs e ne sargs)
      (Cached.iotaRecI mode (mkFEnv env) rc d c' us' cv' mI rP isK rs' e' args) := by
  subst hne
  exact iotaRecAt_sim K (prepareMajor_sim K) hs d hc hus hcv hrs he hf (hR _ _ _ _ _ _ hf) ha
    (by rw [ha.length, List.length_take, Array.length_toList]; omega)

@[simrel] theorem argsArr_rel {st : EStore} {as : List EIdx} {e : Expr}
    (h : ListRel DenE st as e.getAppArgs) : ArrRel DenE st as.toArray (Cached.getAppArgsArr e) := by
  unfold ArrRel; rw [Cached.getAppArgsArr_toList]; simpa using h

@[simrel] theorem takeEidx_rel {st : EStore} {as : Array EIdx} {e : Expr}
    (h : ListRel DenE st as.toList e.getAppArgs) (k : Nat) :
    ListRel DenE st (takeEidx as k).toList ((Cached.getAppArgsArr e).toList.take k) := by
  rw [Cached.getAppArgsArr_toList]; rw [ExprOps.takeEidx_toList]; exact h.take k

attribute [sim_simp] Cached.iotaNumArgs_eq_length Nat.zero_add List.size_toArray

attribute [sim_grind =] Cached.getAppArgsArr_size Array.length_toList

@[sim_simp] theorem mkAppRange_size (f : Expr) (A : Array Expr) (i : Nat) :
    Cached.mkAppRange f A i A.size = Expr.mkAppN f (A.toList.drop i) := by
  rw [Cached.mkAppRange_eq, List.take_of_length_le (by simp)]

@[sim_simp] theorem mkAppRange_args (f e : Expr) (i : Nat) :
    Cached.mkAppRange f (Cached.getAppArgsArr e) i e.getAppArgs.length =
      Expr.mkAppN f (e.getAppArgs.drop i) := by
  rw [Cached.mkAppRange_eq, Cached.getAppArgsArr_toList, List.take_length]


@[sim] theorem whnfStuck_sim (hR : RulesOK env) (K : KnotRel env fe r rc) (hs : CRel env fe s cs)
    (d : Nat) {at' : Cached.CoreAt} (hl : at'.inLoops = false) {h e : EIdx} {h' e' : Expr}
    (hh : DenE s.store h h') (he : DenE s.store e e') :
    Sim env fe StepRel s cs (Arena.whnfStuck mode r fe d h e)
      (Cached.whnfStuckI mode (mkFEnv env) rc d at' h' e') := by
  unfold Arena.whnfStuck Cached.whnfStuckI Cached.iotaAtI; sim

/-! ## The β spine -/

@[sim] theorem instantiateRevRange_sim (hs : CRel env fe s cs) {e : EIdx} {e' : Expr}
    {as : Array EIdx} {A : Array Expr} (he : DenE s.store e e') (ha : ArrRel DenE s.store as A)
    (a b : Nat) : Sim env fe DenE s cs (instantiateRevRange coreWalkFuel e as a b 0)
      (pure (Cached.instRevRangeAt false e' A a b)) :=
  .of_triple (ExprOps.instantiateRevRange_spec coreWalkFuel s e as a b 0
      (A.extract a b).toList.reverse hs.state
      (by
        rw [ExprOps.InstLVec, List.reverse_reverse]
        refine denEs_iff.mp ?_
        simpa using (ha.drop a).take (b - a))
      (by rw [he]; rfl)) hs
    fun _ _ ⟨h1, h2, h3, h4, _, h6⟩ => ⟨h1, h2, h3, h4, by
      show DenE _ _ (Expr.instantiateRevRange e' A a b)
      rw [Expr.instantiateRevRange_spec]; exact h6 _ he⟩

theorem betaPeel_sim (d a : Nat) {as : Array EIdx} {A : Array Expr} (n : Nat) :
    ∀ {i : Nat} {t : EIdx} {t' : Expr} {s cs}, as.size - i ≤ n → CRel env fe s cs →
      DenE s.store t t' → ArrRel DenE s.store as A →
      Sim env fe StepRel s cs (Arena.betaPeel t a as i) (Cached.betaPeelI d false t' a A i) := by
  induction n with
  | zero =>
    intro i t t' s cs hn hs ht ha
    have hsz := ha.size
    unfold Arena.betaPeel Cached.betaPeelI
    rw [dite_eq_right (by omega), dite_eq_right (by omega)]; sim
  | succ n ih =>
    intro i t t' s cs hn hs ht ha
    have hsz := ha.size
    unfold Arena.betaPeel Cached.betaPeelI
    by_cases hi : i < as.size
    · rw [dite_eq_left hi, dite_eq_left (by omega)]
      cases t' <;> sim
    · rw [dite_eq_right hi, dite_eq_right (by omega)]; sim

@[sim] theorem betaPeel_sim' (hs : CRel env fe s cs) (d a i : Nat) {as : Array EIdx}
    {A : Array Expr} {t : EIdx} {t' : Expr} (ht : DenE s.store t t') (ha : ArrRel DenE s.store as A) :
    Sim env fe StepRel s cs (Arena.betaPeel t a as i) (Cached.betaPeelI d false t' a A i) :=
  betaPeel_sim d a _ (Nat.le_refl _) hs ht ha

@[simrel] theorem takeAll_rel {st : EStore} {as : List EIdx} {e : Expr} {k : Nat}
    (h : ListRel DenE st as e.getAppArgs) (hk : e.getAppArgs.length = k) :
    ListRel DenE st as ((Cached.getAppArgsArr e).toList.take k) := by
  rw [Cached.getAppArgsArr_toList, ← hk, List.take_length]; exact h

/-- con-leche: ConLeche/Cached/CoreC.lean:1477-1508 whnfAppI — the invariant of the
argument loop.  The twin keeps what con-leche recomputes: the head and the arguments
of the spine so far, and the input's own nodes with a flag that they are still what
the loop builds. -/
structure SpineInv (h₀ : Expr) (A : Array Expr) (as nodes : Array EIdx) (i : Nat)
    (hd : EIdx) (va : Array EIdx) (same : Bool) (st : EStore) (v : EIdx) (v' : Expr) : Prop where
  v : DenE st v v'
  hd : DenE st hd v'.getAppFn
  va : ListRel DenE st va.toList v'.getAppArgs
  args : ArrRel DenE st as A
  size : nodes.size = as.size
  nodes : ∀ j (hj : j < nodes.size), DenE st nodes[j] (Expr.mkAppN h₀ (A.toList.take (j + 1)))
  same : same = true → v' = Expr.mkAppN h₀ (A.toList.take i)

instance {h₀ : Expr} {A : Array Expr} {as nodes : Array EIdx} {i : Nat} {hd : EIdx}
    {va : Array EIdx} {same : Bool} : RelMono (SpineInv h₀ A as nodes i hd va same) :=
  ⟨fun hx h => ⟨RelMono.mono hx h.v, RelMono.mono hx h.hd, RelMono.mono hx h.va,
    RelMono.mono hx h.args, h.size, fun j hj => RelMono.mono hx (h.nodes j hj), h.same⟩⟩

theorem internAppRebuilt_sim (hs : CRel env fe s cs) {node f a : EIdx} {same : Bool} {f' a' : Expr}
    (hf : DenE s.store f f') (ha : DenE s.store a a')
    (hn : same = true → DenE s.store node (.app f' a')) :
    Sim env fe DenE s cs (internAppRebuilt node same f a) (pure (.app f' a')) := by
  unfold internAppRebuilt
  cases same with
  | true => have hn := hn rfl; sim
  | false => sim

/-- con-leche: ConLeche/Cached/CoreC.lean:1477-1508 whnfAppI — **the argument loop**. -/
theorem whnfApp_sim (hR : RulesOK env) (K : KnotRel env fe r rc) (d : Nat) {at' : Cached.CoreAt}
    (hl : at'.inLoops = false) {h₀ : Expr} {A : Array Expr} {as nodes : Array EIdx} (n : Nat) :
    ∀ {i : Nat} {v hd : EIdx} {va : Array EIdx} {same : Bool} {v' : Expr} {s cs}, as.size - i ≤ n →
      CRel env fe s cs → SpineInv h₀ A as nodes i hd va same s.store v v' →
      Sim env fe StepRel s cs (Arena.whnfApp mode r fe d v hd va same as nodes i)
        (Cached.whnfAppI mode (mkFEnv env) rc d at' false v' A i) := by
  induction n with
  | zero =>
    intro i v hd va same v' s cs hn hs H
    have hsz := H.args.size
    have := H.v
    unfold Arena.whnfApp Cached.whnfAppI
    rw [dite_eq_right (by omega), dite_eq_right (by omega)]; sim
  | succ n ih =>
    intro i v hd va same v' s cs hn hs H
    have hsz := H.args.size
    have hv := H.v
    unfold Arena.whnfApp Cached.whnfAppI
    by_cases hi : i < as.size
    case neg => rw [dite_eq_right hi, dite_eq_right (by omega)]; sim
    have hiA : i < A.size := by omega
    have hin : i < nodes.size := by rw [H.size]; exact hi
    rw [dite_eq_left hi, dite_eq_left hiA]
    have ha : DenE s.store as[i] A[i] := by
      have := H.args.get (i := i) (by simpa using hi) default (.bvar 0)
      simpa [List.getD_eq_getElem?_getD, hi, hiA] using this
    -- past the λ case, the loop at one argument more
    have next : Sim env fe StepRel s cs (do
        let ap ← internAppRebuilt nodes[i]! same v as[i]
        let same2 := ap == nodes[i]!
        let va := va.push as[i]
        match ← whnfAppIota mode r fe d ap hd va va.size with
        | none => Arena.whnfApp mode r fe d ap hd va same2 as nodes (i + 1)
        | some e2 => do
          let e3 ← mkAppNFrom e2 as (i + 1)
          pure (.cont e3)) (do
        let fa ← pure (Expr.app v' A[i])
        match Expr.getAppFn fa with
        | .const c us =>
          match (mkFEnv env).find? c with
          | some (.recInfo cv mI rP isK rules) =>
            if Cached.iotaNumArgs fa 0 = mI + 1 ∧ us.length = cv.levelParams.length then do
              let faArgs ← pure (Cached.getAppArgsArr fa)
              match ← (if at'.inLoops then Cached.ifHypsM (fun _ => Cached.loopIotaI mode (mkFEnv env)
                    rc d c us cv mI rP isK rules fa (Expr.dropArgs (mI + 1 - rP) fa)
                    (Cached.pushRange faArgs A (i + 1) A.size)) else pure none) with
              | some e'' => pure (.cont e'')
              | none =>
              match ← Cached.iotaAtI mode (mkFEnv env) rc at' d c us cv mI rP isK rules fa faArgs with
              | some e'' => pure (.cont (Cached.mkAppRange e'' A (i + 1) A.size))
              | none => Cached.whnfAppI mode (mkFEnv env) rc d at' false fa A (i + 1)
            else Cached.whnfAppI mode (mkFEnv env) rc d at' false fa A (i + 1)
          | _ => Cached.whnfAppI mode (mkFEnv env) rc d at' false fa A (i + 1)
        | _ => Cached.whnfAppI mode (mkFEnv env) rc d at' false fa A (i + 1)) := by
      have htk : A.toList.take (i + 1) = A.toList.take i ++ [A[i]] := by
        rw [List.take_add_one, List.getElem?_eq_getElem (by simpa using hiA)]; simp
      rw [getElem!_pos nodes i hin]
      have hnode := H.nodes i hin
      refine Sim.twin (internAppRebuilt_sim hs hv ha fun h => ?_) fun ap s₁ hap hs₁ hx => ?_
      · rw [htk, Expr.mkAppN_append_one] at hnode; rwa [H.same h]
      have hnode := (RelMono.mono hx hnode : DenE _ _ _)
      have H₁ : SpineInv h₀ A as nodes (i + 1) hd (va.push as[i]) (ap == nodes[i]) s₁.store ap
          (.app v' A[i]) :=
        ⟨hap, RelMono.mono hx H.hd, by
          rw [Array.toList_push]
          exact (RelMono.mono hx H.va : ListRel DenE _ _ _).append (.cons (RelMono.mono hx ha) .nil),
          RelMono.mono hx H.args, H.size, fun j hj => RelMono.mono hx (H.nodes j hj), fun h => by
            obtain rfl := eq_of_beq h
            exact DenE.fun _ _ _ hap hnode⟩
      have hargs := H₁.args
      have hhd := H₁.hd
      have hva := H₁.va
      clear hnode H hv ha hs
      simp only [pure_bind]
      generalize Expr.app v' A[i] = F at hap H₁ hhd hva ⊢
      have ih : ∀ {s cs}, CRel env fe s cs → SpineInv h₀ A as nodes (i + 1) hd (va.push as[i])
          (ap == nodes[i]) s.store ap F → Sim env fe StepRel s cs
            (Arena.whnfApp mode r fe d ap hd (va.push as[i]) (ap == nodes[i]) as nodes (i + 1))
            (Cached.whnfAppI mode (mkFEnv env) rc d at' false F A (i + 1)) :=
        fun hs h => ih (by omega) hs h
      generalize (va.push as[i]) = va at *
      generalize (ap == nodes[i]) = same at *
      clear hap
      have hap := H₁.v
      unfold Arena.whnfAppIota Cached.iotaAtI
      sim
    cases v' with
    | lam t b => have hargs := H.args; sim
    | _ =>
      have htag : (v.tag == ETag.lam) = false := by rw [hv.tag hs]; rfl
      simp only [htag, Bool.false_eq_true, ite_false]
      exact next

/-! ## The projection and the step -/

@[simrel] theorem isStuckHead_rel (hs : CRel env fe s cs) {h : EIdx} {e : Expr}
    (hd : DenE s.store h e) : EqV s.store (isStuckHead h) (Cached.isStuckHeadC e) := by
  simp only [isStuckHead, hd.tag hs, EqV]; cases e <;> rfl

theorem getAppSpine_rd (hs : CRel env fe s cs) {h : EIdx} {e : Expr} (hd : DenE s.store h e) :
    Rd s (getAppSpine coreWalkFuel h) (SpineOK s.store e) :=
  .of_triple (getAppSpine_spec coreWalkFuel s h e hs.state hd) fun _ h => h

theorem headAndArgs_rd (hs : CRel env fe s cs) {h : EIdx} {e : Expr} (hd : DenE s.store h e) :
    Rd s (headAndArgs h) (fun r => DenE s.store r.1 e.getAppFn ∧
      ListRel DenE s.store r.2.toList e.getAppArgs) :=
  .of_triple (headAndArgs_spec s h e hs.state hd) fun _ h => ⟨h.1, denEs_iff.mpr h.2⟩

/-- con-leche: ConLeche/Cached/CoreC.lean:1597-1598 whnfCoreStepI — the head normalised, the
argument loop entered. -/
theorem whnfCoreStepApp_sim (hR : RulesOK env) (K : KnotRel env fe r rc) (hs : CRel env fe s cs)
    (d : Nat) {cheap : Bool} {at' : Cached.CoreAt} (hc : at'.isCheap = cheap)
    (hl : at'.inLoops = false) {e : EIdx} {e' : Expr} (he : DenE s.store e e') :
    Sim env fe StepRel s cs (Arena.whnfCoreStepApp mode r fe cheap d e) (do
      let v ← rc.whnfCore at' d e'.getAppFn
      Cached.whnfAppI mode (mkFEnv env) rc d at' false v (Cached.getAppArgsArr e') 0) := by
  unfold Arena.whnfCoreStepApp
  refine Sim.read (getAppSpine_rd hs he) fun sp hsp => ?_
  obtain ⟨h1, h2, h3, h4⟩ := hsp
  have h2 := denEs_iff.mpr h2
  refine Sim.bind (K.whnfCore d hc hl hs h1) fun v v' s₁ cs₁ hv hs₁ hx => ?_
  refine Sim.read (headAndArgs_rd hs₁ hv) fun hv' ⟨h5, h6⟩ => ?_
  refine whnfApp_sim hR K d hl (h₀ := e'.getAppFn) _ (Nat.le_refl _) hs₁ ⟨hv, h5, h6, ?_, h3,
    fun j hj => ?_, fun h => ?_⟩
  · show ListRel _ _ _ _
    rw [Cached.getAppArgsArr_toList]; exact RelMono.mono hx h2
  · rw [Cached.getAppArgsArr_toList]; exact RelMono.mono hx (h4 j hj : DenE _ _ _)
  · obtain rfl := eq_of_beq h
    exact DenE.fun _ _ _ hv (RelMono.mono hx (h1 : DenE _ _ _))

/-- con-leche: none — the projection rule on a reduced scrutinee, outside the knot. -/
abbrev ProjRel (mode : CheckMode) (env : Env) (fe : IFEnv) : Prop :=
  ∀ {s cs sn sn' c c'} (i : Nat), CRel env fe s cs → DenN s.store sn sn' → DenE s.store c c' →
    Sim env fe (OptRel DenE) s cs (Arena.reduceProjCore mode fe sn i c)
      (pure (Cached.reduceProjCoreF (mkFEnv env) mode.verifiedChecks sn' i c'))

/-- con-leche: ConLeche/Cached/CoreC.lean:1569-1619 whnfCoreStepI — **one head-normalisation
step**. -/
theorem whnfCoreStep_sim (hR : RulesOK env) (hP : ProjRel mode env fe) (K : KnotRel env fe r rc)
    (hs : CRel env fe s cs)
    (d : Nat) {cheap : Bool} {at' : Cached.CoreAt} (hc : at'.isCheap = cheap)
    (hl : at'.inLoops = false) {h e : EIdx} {e' : Expr} (hh : DenE s.store h e'.getAppFn)
    (he : DenE s.store e e') :
    Sim env fe StepRel s cs (Arena.whnfCoreStep mode r fe cheap d h e)
      (Cached.whnfCoreStepI mode (mkFEnv env) rc at' d e'.getAppFn e') := by
  have hA := @whnfCoreStepApp_sim env fe
  unfold Arena.whnfCoreStep Cached.whnfCoreStepI Arena.whnfCoreStepProj
  cases cheap <;> sim

end ConRon.Bridge.Core
