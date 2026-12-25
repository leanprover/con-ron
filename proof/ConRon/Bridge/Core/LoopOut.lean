/-
# `ConRon.Bridge.Core.LoopOut` — the specialised recursors in a term, unfolded

`unspec` against con-leche's `unspecM`.  con-leche runs the walk in a state monad of its own, the two
memos (`outC`, `inC`) taken out of the state; the twin's walk works on the state.  `SimU` is the
judgement for that: a twin program against a program over the two memos, the rest of con-leche's state
`cs` standing still.
-/
module

public import ConRon.Bridge.Core.LoopBase
import ConRon.Bridge.Pers
import ConLeche.Verify.Cached.DiscC3

public section

namespace ConRon.Bridge.Core

set_option autoImplicit false

open ConLeche ConRon.Arena ConRon.Bridge

variable {env : Env} {fe : IFEnv} {s : AState} {cs : Cached.CState}

/-! ## A specialised recursor's constant, unfolded -/

theorem _root_.ConRon.Bridge.DenSpec.majorPos {st : EStore} {sr : ISpecRec} {sr' : Cached.SpecRec} (h : DenSpec st sr sr') :
    sr.majorPos = sr'.majorPos := by
  unfold ISpecRec.majorPos Cached.SpecRec.majorPos; rw [h.k, h.mI, h.rP]

@[sim] theorem mkProjs_sim : ∀ {ps : List (NIdx × Nat)} {ps' : List (ConLeche.Name × Nat)} {i : EIdx}
    {e : Expr} {s cs}, CRel env fe s cs → DenE s.store i e → ListRel DenProj s.store ps ps' →
    Sim env fe DenE s cs (mkProjs i ps)
      (pure (ps'.foldl (fun e (p : ConLeche.Name × Nat) => .proj p.1 p.2 e) e)) := by
  intro ps
  induction ps with
  | nil => intro ps' i e s cs hs hi hp; cases hp; exact Sim.pure hs hi
  | cons p ps ih =>
    intro ps' i e s cs hs hi hp
    cases hp with
    | @cons _ p' _ ps' h1 h2 =>
      obtain ⟨sn, j⟩ := p; obtain ⟨sn', j'⟩ := p'
      obtain ⟨h1, h3⟩ := h1
      cases h3
      unfold mkProjs
      simp only [List.foldl_cons]
      sim

@[sim] theorem specUnfold_sim (hs : CRel env fe s cs) {sr : ISpecRec} {sr' : Cached.SpecRec}
    {as : Array EIdx} {A : Array Expr} (hr : DenSpec s.store sr sr') (ha : ArrRel DenE s.store as A) :
    Sim env fe DenE s cs (specUnfold sr as) (pure (sr'.unfold A)) := by
  have hk := hr.k
  have hm := hr.majorPos
  have ho := hr.out
  have hp := hr.projs
  have hhead : Sim env fe DenE s cs (specUnfoldHead sr as)
      (pure (if sr'.k = 0 then sr'.out else Cached.instRevRangeAt (A.any Cached.isOpen) sr'.out A 0 sr'.k)) := by
    unfold specUnfoldHead
    rw [hk]
    split
    · exact Sim.pure hs ho
    · sim
  unfold specUnfold Cached.SpecRec.unfold
  rw [hk, hm]
  clear hr
  refine Sim.twin hhead fun f s₁ hf hs₁ hx _ => ?_
  have ha := (RelMono.mono hx ha : ArrRel DenE _ _ _)
  have hp := (RelMono.mono hx hp : ListRel DenProj _ _ _)
  generalize (if sr'.k = 0 then sr'.out else _) = F at hf ⊢
  clear ho hhead hs hx
  sim

theorem mkAppRev_sim {as : Array EIdx} : ∀ (n : Nat) {f : EIdx} {f' : Expr} {l : List Expr} {s cs},
    CRel env fe s cs → DenE s.store f f' → n ≤ as.size →
    ListRel DenE s.store (as.toList.take n).reverse l →
    Sim env fe DenE s cs (mkAppRev f as n) (pure (Expr.mkAppN f' l)) := by
  intro n
  induction n with
  | zero => intro f f' l s cs hs hf hn hl; cases hl; exact Sim.pure hs hf
  | succ n ih =>
    intro f f' l s cs hs hf hn hl
    rw [List.take_add_one, List.getElem?_eq_getElem (by simp; omega)] at hl
    simp only [Option.toList_some, List.reverse_append, List.reverse_cons, List.reverse_nil,
      List.nil_append, List.singleton_append, Array.getElem_toList] at hl
    cases hl with
    | @cons _ x _ l h1 h2 =>
      unfold mkAppRev
      rw [dite_eq_left (by omega)]
      show Sim _ _ _ _ _ _ (pure (Expr.mkAppN (.app f' x) l))
      have hn : n ≤ as.size := by omega
      sim

theorem eidxRevUpto_toList (as : Array EIdx) : ∀ (n : Nat) (out : Array EIdx), n ≤ as.size →
    (eidxRevUpto as n out).toList = out.toList ++ (as.toList.take n).reverse := by
  intro n
  induction n with
  | zero => intro out _; simp [eidxRevUpto]
  | succ n ih =>
    intro out hn
    unfold eidxRevUpto
    rw [dite_eq_left (by omega), ih _ (by omega), List.take_add_one,
      List.getElem?_eq_getElem (by simp; omega)]
    simp

/-- con-leche: ConLeche/Cached/LoopSpec.lean:131-171 unspecGo — its `spine`. -/
theorem unspecSpine_sim (hs : CRel env fe s cs) {i : EIdx} {e : Expr} {r : Option EIdx}
    {r' : Option Expr} {as : Array EIdx} {args : List (Expr × Bool)} {chg : Bool}
    (hi : DenE s.store i e) (hr : OptRel DenE s.store r r')
    (ha : ListRel DenE s.store as.toList.reverse (args.map (·.1))) (hc : chg = args.any (·.2)) :
    Sim env fe (OptRel DenE) s cs (unspecSpine i r as chg)
      (pure (Cached.unspecGo.spine e args r')) := by
  have key : ∀ {f f'}, DenE s.store f f' → Sim env fe DenE s cs (mkAppRev f as as.size)
      (pure (Expr.mkAppN f' (args.map (·.1)))) := fun hf =>
    mkAppRev_sim _ hs hf (Nat.le_refl _) (by rwa [List.take_of_length_le (by simp)])
  have hall : args.all (fun p => !p.2) = !chg := by
    rw [hc, ← List.not_any_eq_all_not]
  unfold unspecSpine Cached.unspecGo.spine
  rw [hall]
  cases hr with
  | none =>
    cases chg with
    | false => exact Sim.pure hs .none
    | true => exact Sim.twin (key hi) fun x s₁ h1 h2 _ _ => Sim.pure h2 (.some h1)
  | some h => exact Sim.twin (key h) fun x s₁ h1 h2 _ _ => Sim.pure h2 (.some h1)

/-! ## The judgement for the walk -/

/-- con-leche: ConLeche/Cached/LoopSpec.lean:131-171 unspecGo — the walk's own state. -/
abbrev OutT := Std.HashMap Expr (Option Expr) × Std.HashMap Expr Expr

/-- con-leche: none — con-leche's state with these two memos. -/
@[expose] def setOut (cs : Cached.CState) (t : OutT) : Cached.CState :=
  { cs with loops := { cs.loops with outC := t.1, inC := t.2 } }

/-- con-leche: none — a twin program against one over the two memos. -/
@[expose] def SimU {α β : Type} (env : Env) (fe : IFEnv) (dv : EStore → α → β → Prop) (s : AState)
    (cs : Cached.CState) (t : OutT) (m : AM α) (x : StateM OutT β) : Prop :=
  ∀ r s', m s = .ok (r, s') →
    dv s'.store r (x.run t).1 ∧ CRel env fe s' (setOut cs (x.run t).2) ∧ Grow s s'

section Rules

variable {α β γ δ : Type} {dv : EStore → α → β → Prop} {dw : EStore → γ → δ → Prop} {t : OutT}

theorem SimU.bind {m : AM α} {x : StateM OutT β} {f : α → AM γ} {g : β → StateM OutT δ}
    (h : SimU env fe dv s cs t m x)
    (hk : ∀ a b s' t', dv s'.store a b → CRel env fe s' (setOut cs t') → Ext s.store s'.store →
      SimU env fe dw s' cs t' (f a) (g b)) :
    SimU env fe dw s cs t (m >>= f) (x >>= g) := by
  intro r s' hr
  obtain ⟨a, s₁, h1, h2⟩ := ConRon.Bridge.AM.bind_ok hr
  obtain ⟨h3, h4, h5⟩ := h _ _ h1
  obtain ⟨h6, h7, h8⟩ := hk _ _ _ _ h3 h4 h5.ext _ _ h2
  exact ⟨h6, h7, h5.trans h8⟩

theorem SimU.twin {m : AM α} {v : β} {f : α → AM γ} {x : StateM OutT δ}
    (h : Sim env fe dv s (setOut cs t) m (pure v))
    (hk : ∀ a s', dv s'.store a v → CRel env fe s' (setOut cs t) → Ext s.store s'.store →
      SimU env fe dw s' cs t (f a) x) :
    SimU env fe dw s cs t (m >>= f) x := by
  intro r s' hr
  obtain ⟨a, s₁, h1, h2⟩ := ConRon.Bridge.AM.bind_ok hr
  obtain ⟨_, _, h3, h4, h5, h6⟩ := h _ _ h1
  cases h3
  obtain ⟨h7, h8, h9⟩ := hk _ _ h4 h5 h6.ext _ _ h2
  exact ⟨h7, h8, h6.trans h9⟩

theorem SimU.tail {m : AM α} {v : β} (h : Sim env fe dv s (setOut cs t) m (pure v)) :
    SimU env fe dv s cs t m (pure v) := by
  intro r s' hr
  obtain ⟨_, _, h3, h4, h5, h6⟩ := h _ _ hr
  cases h3
  exact ⟨h4, h5, h6⟩

theorem SimU.read {m : AM α} {P : α → Prop} {f : α → AM γ} {x : StateM OutT δ} (h : Rd s m P)
    (hk : ∀ a, P a → SimU env fe dw s cs t (f a) x) : SimU env fe dw s cs t (m >>= f) x := by
  intro r s' hr
  obtain ⟨a, s₁, h1, h2⟩ := ConRon.Bridge.AM.bind_ok hr
  obtain ⟨rfl, h3⟩ := h _ _ h1
  exact hk a h3 _ _ h2

end Rules

/-! ## The memo -/

theorem recordOut_run (hs : CRel env fe s cs) {i : EIdx} {e : Expr} {r : Option EIdx}
    {r' : Option Expr} (hi : DenE s.store i e) (hr : OptRel DenE s.store r r') {t : OutT}
    (ht : cs = setOut cs t) {s' : AState} (h : Arena.recordOut i r s = .ok ((), s')) :
    CRel env fe s' (setOut cs (Cached.recordOut e r' t)) ∧ Grow s s' := by
  have hl := hs.loops
  have h1 : cs.loops.outC = t.1 := congrArg (fun c : Cached.CState => c.loops.outC) ht
  have h2 : cs.loops.inC = t.2 := congrArg (fun c : Cached.CState => c.loops.inC) ht
  have ho := hl.outC.insert DenE.fun (DenE.inj hs.state.wf) hi hr
  rw [h1] at ho
  cases hr with
  | none =>
    cases h
    refine ⟨hs.setLoops { hl with outC := ho, inC := ?_ } rfl hs.stored, .of_store rfl rfl⟩
    show TblRel _ _ _ t.2
    rw [← h2]; exact hl.inC
  | some h3 =>
    cases h
    refine ⟨hs.setLoops { hl with outC := ho, inC := ?_ } rfl hs.stored, .of_store rfl rfl⟩
    have := hl.inC.insert DenE.fun (DenE.inj hs.state.wf) h3 hi
    rwa [h2] at this

/-- con-leche: ConLeche/Cached/LoopSpec.lean:120-129 memoOut — the walk under its memo; `f` is what
follows it on both sides. -/
theorem memoOut_simU {γ δ : Type} {dw : EStore → γ → δ → Prop} {t : OutT} {i : EIdx} {e : Expr}
    {m : AM (Option EIdx)} {x : StateM OutT (Option Expr)} {f : Option EIdx → AM γ}
    {g : Option Expr → StateM OutT δ} (hs : CRel env fe s (setOut cs t)) (hi : DenE s.store i e)
    (h : SimU env fe (OptRel DenE) s cs t m x)
    (hk : ∀ a b s' t', OptRel DenE s'.store a b → CRel env fe s' (setOut cs t') →
      Ext s.store s'.store → SimU env fe dw s' cs t' (f a) (g b)) :
    SimU env fe dw s cs t (do
      match ← outCProbe i with
      | some r => f r
      | none => do
        let r ← m
        Arena.recordOut i r
        f r) (Cached.memoOut e x >>= g) := by
  refine SimU.read (outCProbe_rd i) fun o ho => ?_
  subst ho
  have h0 := outC_rel hs hi
  have hrun : ∀ t, (Cached.memoOut e x >>= g).run t = match t.1[e]? with
      | some r => (g r).run t
      | none => (g (x.run t).1).run (Cached.recordOut e (x.run t).1 (x.run t).2) := by
    intro t
    simp only [Cached.memoOut, bind, StateT.bind, StateT.run, get, getThe, MonadStateOf.get, StateT.get,
      pure]
    cases h : t.1[e]? <;> rfl
  generalize s.caches.loops.outC[i]? = a at h0 ⊢
  intro r s' hr
  rw [hrun]
  have hl : OptRel (OptRel DenE) s.store a t.1[e]? := h0
  clear h0
  generalize t.1[e]? = b at hl ⊢
  cases hl with
  | some hl => exact hk _ _ _ _ hl hs (.refl _) _ _ hr
  | none =>
    obtain ⟨a, s₁, h1, h2⟩ := ConRon.Bridge.AM.bind_ok hr
    obtain ⟨h3, h4, h5⟩ := h _ _ h1
    obtain ⟨u, s₂, h6, h7⟩ := ConRon.Bridge.AM.bind_ok h2
    obtain ⟨h8, h9⟩ := recordOut_run h4 (h5.ext.expr _ _ hi) h3 rfl h6
    obtain ⟨h10, h11, h12⟩ := hk _ _ _ _ (RelMono.mono h9.ext h3) h8 (h5.ext.trans h9.ext) _ _ h7
    exact ⟨h10, h11, (h5.trans h9).trans h12⟩

/-! ## The walk -/

section Walk

variable (env fe cs)

/-- con-leche: ConLeche/Cached/LoopSpec.lean:131-171 unspecGo — the statement at a fuel. -/
@[expose] def GoOK (n : Nat) : Prop := ∀ {i : EIdx} {e : Expr} {as : Array EIdx} {args : List (Expr × Bool)}
    {chg : Bool} {s : AState} {t : OutT}, CRel env fe s (setOut cs t) → DenE s.store i e →
    ListRel DenE s.store as.toList.reverse (args.map (·.1)) → chg = args.any (·.2) →
    SimU env fe (OptRel DenE) s cs t (Arena.unspecGo n i as chg)
      (Cached.unspecGo cs.loops.specs e args)

variable {env fe cs}

theorem unspecApp_simU {n : Nat} (ih : GoOK env fe cs n) {i : EIdx} {f a : Expr} {as : Array EIdx}
    {args : List (Expr × Bool)} {chg : Bool} {s : AState} {t : OutT}
    (hs : CRel env fe s (setOut cs t)) (hi : DenE s.store i (.app f a))
    (ha : ListRel DenE s.store as.toList.reverse (args.map (·.1))) (hc : chg = args.any (·.2)) :
    SimU env fe (OptRel DenE) s cs t (Arena.unspecApp (n + 1) i as chg) (do
      let a' ← Cached.unspecGo cs.loops.specs a []
      Cached.unspecGo cs.loops.specs f ((a'.getD a, a'.isSome) :: args)) := by
  unfold Arena.unspecApp
  refine SimU.read (viewApp_rd hs hi) fun o ho => ?_
  obtain ⟨f₁, a₁, rfl, hf, h1⟩ := ho
  refine SimU.bind (ih hs h1 (args := []) .nil rfl) fun x x' s₁ t₁ hx hs₁ he => ?_
  have hf := he.expr _ _ hf
  have h1 := he.expr _ _ h1
  have ha := (RelMono.mono he ha : ListRel DenE _ _ _)
  cases hx with
  | none =>
    refine ih hs₁ hf ?_ (by simp [hc])
    simpa using ListRel.cons h1 ha
  | some hx =>
    refine ih hs₁ hf ?_ (by simp)
    simpa using ListRel.cons hx ha

theorem unspecFVar_sim (hs : CRel env fe s cs) {i : EIdx} {k : Nat} {ty : Expr} {as : Array EIdx}
    {args : List (Expr × Bool)} {chg : Bool} (hi : DenE s.store i (.fvar k ty))
    (ha : ListRel DenE s.store as.toList.reverse (args.map (·.1))) (hc : chg = args.any (·.2)) :
    Sim env fe (OptRel DenE) s cs (unspecFVar i as chg) (pure
      (match (Cached.specNum? (.fvar k ty)).bind (cs.loops.specs[·]?) with
        | some sr => some (sr.unfold (args.map (·.1)).toArray)
        | none => Cached.unspecGo.spine (.fvar k ty) args none)) := by
  unfold unspecFVar
  refine Sim.twin (specNum?_sim hs hi) fun o s₁ ho hs₁ hx _ => ?_
  cases ho
  have hi := hx.expr _ _ hi
  have ha := (RelMono.mono hx ha : ListRel DenE _ _ _)
  cases Cached.specNum? (.fvar k ty) with
  | none => exact unspecSpine_sim hs₁ hi .none ha hc
  | some j =>
    refine Sim.read (specAt_rd j) fun o ho => ?_
    subst ho
    have h := specs_rel hs₁ j
    simp only [Option.bind_some]
    revert h
    generalize s₁.caches.loops.specs[j]? = a; generalize cs.loops.specs[j]? = b
    intro h
    cases h with
    | none => exact unspecSpine_sim hs₁ hi .none ha hc
    | some h =>
      refine Sim.twin (specUnfold_sim hs₁ h (A := (args.map (·.1)).toArray) ?_) fun x s₂ h1 h2 _ _ =>
        Sim.pure h2 (.some h1)
      unfold ArrRel
      rw [eidxRevUpto_toList _ _ _ (Nat.le_refl _), List.take_of_length_le (by simp)]
      simpa using ha

/-- con-leche: ConLeche/Cached/LoopSpec.lean:131-171 unspecGo — its clauses for the other nodes. -/
@[expose] def unspecNode' (specs : Array Cached.SpecRec) : Expr → StateM OutT (Option Expr)
  | .lam t b => do
    let t' ← Cached.unspecGo specs t []
    let b' ← Cached.unspecGo specs b []
    pure (if t'.isNone && b'.isNone then none else some (Expr.lam (t'.getD t) (b'.getD b)))
  | .forallE t b => do
    let t' ← Cached.unspecGo specs t []
    let b' ← Cached.unspecGo specs b []
    pure (if t'.isNone && b'.isNone then none else some (Expr.forallE (t'.getD t) (b'.getD b)))
  | .letE t v b => do
    let t' ← Cached.unspecGo specs t []
    let v' ← Cached.unspecGo specs v []
    let b' ← Cached.unspecGo specs b []
    pure (if t'.isNone && v'.isNone && b'.isNone then none
      else some (Expr.letE (t'.getD t) (v'.getD v) (b'.getD b)))
  | .proj sn i b => do
    let b' ← Cached.unspecGo specs b []
    pure (b'.map (Expr.proj sn i ·))
  | _ => pure none

theorem orSelf_rel {st : EStore} {o : Option EIdx} {o' : Option Expr} {i : EIdx} {e : Expr}
    (h : OptRel DenE st o o') (hi : DenE st i e) : DenE st (orSelf o i) (o'.getD e) := by
  cases h with
  | none => exact hi
  | some h => exact h

theorem isNone_rel {st : EStore} {o : Option EIdx} {o' : Option Expr} (h : OptRel DenE st o o') :
    o.isNone = o'.isNone := by cases h <;> rfl

theorem unspecNode_simU {n : Nat} (ih : GoOK env fe cs n) {i : EIdx} {e : Expr} {s : AState} {t : OutT}
    (hs : CRel env fe s (setOut cs t)) (hi : DenE s.store i e) :
    SimU env fe (OptRel DenE) s cs t (Arena.unspecNode (n + 1) i) (unspecNode' cs.loops.specs e) := by
  have go : ∀ {i : EIdx} {e : Expr} {s : AState} {t : OutT}, CRel env fe s (setOut cs t) →
      DenE s.store i e → SimU env fe (OptRel DenE) s cs t (Arena.unspecGo n i #[] false)
        (Cached.unspecGo cs.loops.specs e []) := fun hs hi => ih hs hi (args := []) .nil rfl
  unfold Arena.unspecNode
  refine SimU.read (view_rd hs hi) fun v hv => ?_
  cases hv with
  | lam h1 h2 =>
    refine SimU.bind (go hs h1) fun x x' s₁ t₁ hx hs₁ e₁ => ?_
    have h1 := e₁.expr _ _ h1; have h2 := e₁.expr _ _ h2
    refine SimU.bind (go hs₁ h2) fun y y' s₂ t₂ hy hs₂ e₂ => ?_
    have h1 := e₂.expr _ _ h1; have h2 := e₂.expr _ _ h2
    have hx := (RelMono.mono e₂ hx : OptRel DenE _ _ _)
    refine SimU.tail ?_
    simp only [isNone_rel hx, isNone_rel hy]
    split
    · exact Sim.pure hs₂ .none
    · exact Sim.twin (internLamE_sim hs₂ (orSelf_rel hx h1) (orSelf_rel hy h2)) fun z s₃ hz hs₃ _ _ =>
        Sim.pure hs₃ (.some hz)
  | forallE h1 h2 =>
    refine SimU.bind (go hs h1) fun x x' s₁ t₁ hx hs₁ e₁ => ?_
    have h1 := e₁.expr _ _ h1; have h2 := e₁.expr _ _ h2
    refine SimU.bind (go hs₁ h2) fun y y' s₂ t₂ hy hs₂ e₂ => ?_
    have h1 := e₂.expr _ _ h1; have h2 := e₂.expr _ _ h2
    have hx := (RelMono.mono e₂ hx : OptRel DenE _ _ _)
    refine SimU.tail ?_
    simp only [isNone_rel hx, isNone_rel hy]
    split
    · exact Sim.pure hs₂ .none
    · exact Sim.twin (internForallEE_sim hs₂ (orSelf_rel hx h1) (orSelf_rel hy h2))
        fun z s₃ hz hs₃ _ _ => Sim.pure hs₃ (.some hz)
  | letE h1 h2 h3 =>
    refine SimU.bind (go hs h1) fun x x' s₁ t₁ hx hs₁ e₁ => ?_
    have h1 := e₁.expr _ _ h1; have h2 := e₁.expr _ _ h2; have h3 := e₁.expr _ _ h3
    refine SimU.bind (go hs₁ h2) fun y y' s₂ t₂ hy hs₂ e₂ => ?_
    have h1 := e₂.expr _ _ h1; have h2 := e₂.expr _ _ h2; have h3 := e₂.expr _ _ h3
    have hx := (RelMono.mono e₂ hx : OptRel DenE _ _ _)
    refine SimU.bind (go hs₂ h3) fun z z' s₃ t₃ hz hs₃ e₃ => ?_
    have h1 := e₃.expr _ _ h1; have h2 := e₃.expr _ _ h2; have h3 := e₃.expr _ _ h3
    have hx := (RelMono.mono e₃ hx : OptRel DenE _ _ _)
    have hy := (RelMono.mono e₃ hy : OptRel DenE _ _ _)
    refine SimU.tail ?_
    simp only [isNone_rel hx, isNone_rel hy, isNone_rel hz]
    split
    · exact Sim.pure hs₃ .none
    · exact Sim.twin (internLetE_sim hs₃ (orSelf_rel hx h1) (orSelf_rel hy h2) (orSelf_rel hz h3))
        fun w s₄ hw hs₄ _ _ => Sim.pure hs₄ (.some hw)
  | proj h1 h2 =>
    refine SimU.bind (go hs h2) fun x x' s₁ t₁ hx hs₁ e₁ => ?_
    have h1 := (RelMono.mono e₁ h1 : DenN _ _ _)
    refine SimU.tail ?_
    cases hx with
    | none => exact Sim.pure hs₁ .none
    | some hx =>
      exact Sim.twin (internProj_sim hs₁ _ h1 hx) fun w s₄ hw hs₄ _ _ => Sim.pure hs₄ (.some hw)
  | _ => exact SimU.tail (Sim.pure hs .none)

theorem unspecGo_simU : ∀ n, GoOK env fe cs n := by
  intro n
  induction n using Nat.strongRecOn with | ind n ih => ?_
  intro i e as args chg s t hs hi ha hc
  cases n with
  | zero => intro r s' hr; exact nomatch hr
  | succ n =>
    have hsz : as.size = args.length := by
      have := ha.length; simpa using this
    unfold Arena.unspecGo
    refine SimU.read (mentionsSpec_rd hs hi) fun b hb => ?_
    subst hb
    rw [Cached.unspecGo.eq_def]
    cases hm : Cached.mentionsSpec e with
    | false => exact SimU.tail (unspecSpine_sim hs hi .none ha hc)
    | true =>
      have htag := hi.tag hs
      -- a node other than an application or a variable
      have node : (i.tag == ETag.app) = false → (i.tag == ETag.fvar) = false →
          SimU env fe (OptRel DenE) s cs t (do
            match ← outCProbe i with
            | some r => unspecSpine i r as chg
            | none => do
              let r ← Arena.unspecNode n i
              Arena.recordOut i r
              unspecSpine i r as chg)
            (Cached.memoOut e (unspecNode' cs.loops.specs e) >>= fun r =>
              pure (Cached.unspecGo.spine e args r)) := fun _ _ => by
        refine memoOut_simU hs hi ?_ fun a b s' t' h1 h2 h3 => SimU.tail
          (unspecSpine_sim h2 (h3.expr _ _ hi) h1 (RelMono.mono h3 ha) hc)
        cases n with
        | zero => intro r s' hr; exact nomatch hr
        | succ n => exact unspecNode_simU (ih n (by omega)) hs hi
      cases e with
      | app f a =>
        rw [htag]
        simp only [exprTag, beq_self_eq_true, ite_true, Bool.not_true, Bool.false_eq_true, ite_false]
        have app : ∀ {s : AState} {t : OutT}, CRel env fe s (setOut cs t) →
            DenE s.store i (.app f a) → ListRel DenE s.store as.toList.reverse (args.map (·.1)) →
            SimU env fe (OptRel DenE) s cs t (Arena.unspecApp n i as chg) (do
              let a' ← Cached.unspecGo cs.loops.specs a []
              Cached.unspecGo cs.loops.specs f ((a'.getD a, a'.isSome) :: args)) := by
          intro s t hs hi ha
          cases n with
          | zero => intro r s' hr; exact nomatch hr
          | succ n => exact unspecApp_simU (ih n (by omega)) hs hi ha hc
        cases args with
        | nil =>
          rw [ite_eq_left (by simpa using hsz)]
          have := memoOut_simU (f := fun r => (pure r : AM _)) (g := fun r => pure r) hs hi (app hs hi ha)
            fun a b s' t' h1 h2 h3 => SimU.tail (Sim.pure h2 h1)
          rw [bind_pure] at this
          exact this
        | cons p args =>
          rw [ite_eq_right (by rw [hsz]; simp)]
          exact app hs hi ha
      | fvar k ty =>
        rw [htag]
        have h : SimU env fe (OptRel DenE) s cs t (unspecFVar i as chg) (pure
          (match (Cached.specNum? (.fvar k ty)).bind (cs.loops.specs[·]?) with
            | some sr => some (sr.unfold (args.map (·.1)).toArray)
            | none => Cached.unspecGo.spine (.fvar k ty) args none)) :=
          SimU.tail (unspecFVar_sim hs hi ha hc)
        show SimU _ _ _ _ _ _ (unspecFVar i as chg)
          (match (Cached.specNum? (.fvar k ty)).bind (cs.loops.specs[·]?) with
            | some sr => pure _
            | none => pure _)
        revert h
        cases (Cached.specNum? (.fvar k ty)).bind (cs.loops.specs[·]?) <;> exact id
      | lam _ _ => rw [htag] at node ⊢; exact node rfl rfl
      | forallE _ _ => rw [htag] at node ⊢; exact node rfl rfl
      | letE _ _ _ => rw [htag] at node ⊢; exact node rfl rfl
      | proj _ _ _ => rw [htag] at node ⊢; exact node rfl rfl
      | bvar _ => exact absurd hm (by simp [Cached.mentionsSpec, satRange])
      | sort _ => exact absurd hm (by simp [Cached.mentionsSpec, satRange])
      | lit _ => exact absurd hm (by simp [Cached.mentionsSpec, satRange])
      | const _ _ => exact absurd hm (by simp [Cached.mentionsSpec, satRange])

end Walk

/-- con-leche: ConLeche/Cached/LoopSpec.lean:173-182 unspecM — **a term that leaves the loop**. -/
@[sim] theorem unspec_sim (hs : CRel env fe s cs) {i : EIdx} {e : Expr} (hi : DenE s.store i e) :
    Sim env fe DenE s cs (Arena.unspec i) (Cached.unspecM e) := by
  have hsp := hasSpecs_eq hs
  intro r s' hr
  unfold Arena.unspec at hr
  obtain ⟨b, s₁, h1, h2⟩ := ConRon.Bridge.AM.bind_ok hr
  cases h1
  rw [hsp] at h2
  unfold Cached.unspecM
  show ∃ v cs', (if cs.loops.specs.isEmpty = true then _ else _ : Cached.CheckCM Expr) cs = _ ∧ _
  cases hb : cs.loops.specs.isEmpty with
  | true => rw [hb] at h2; cases h2; exact ⟨e, cs, rfl, hi, hs, .refl _⟩
  | false =>
    rw [hb] at h2
    simp only [Bool.not_false, ite_true] at h2
    obtain ⟨o, s₂, h3, h4⟩ := ConRon.Bridge.AM.bind_ok h2
    cases h4
    obtain ⟨h5, h6, h7⟩ := unspecGo_simU (cs := cs) coreWalkFuel (t := (cs.loops.outC, cs.loops.inC)) hs hi
      (args := []) .nil rfl _ _ h3
    exact ⟨_, _, rfl, orSelf_rel h5 (h7.ext.expr _ _ hi), h6, h7⟩

end ConRon.Bridge.Core
