/-
# `ConRon.Bridge.Core.DefeqLazy` — the lazy δ comparison

The largest arm of the comparison (`Bridge/Core/Arms/DefeqLazy.lean` today), from the
binder telescopes to the two loops, over any two related records.
-/
module

public import ConRon.Bridge.Core.Nat
public import ConRon.Bridge.Core.Proj
public import ConRon.Bridge.Core.Unfold
import ConRon.Bridge.ExprOps.Ranges
import ConRon.Bridge.ExprOps.Walks

public section

namespace ConRon.Bridge.Core

set_option autoImplicit false

open ConLeche ConRon.Arena ConRon.Bridge

variable {env : Env} {fe : IFEnv} {s : AState} {cs : Cached.CState} {r : CoreFnsA}
  {rc : Cached.CoreFnsC} {mode : CheckMode}

inductive DeltaRel (st : EStore) : DeltaStepA → DeltaStep → Prop
  | cont {a b : EIdx} {a' b' : Expr} : DenE st a a' → DenE st b b' → DeltaRel st (.cont a b) (.cont a' b')
  | eq : DeltaRel st .eq .eq
  | diff : DeltaRel st .diff .diff
  | unknown : DeltaRel st .unknown .unknown

inductive LazyRel (st : EStore) : LazyResA → LazyRes → Prop
  | verdict {v : Bool} : LazyRel st (.verdict v) (.verdict v)
  | unknown {a b : EIdx} {a' b' : Expr} : DenE st a a' → DenE st b b' →
      LazyRel st (.unknown a b) (.unknown a' b')

instance : RelMono DeltaRel := ⟨fun hx h => by
  cases h with
  | cont h1 h2 => exact .cont (RelMono.mono hx h1) (RelMono.mono hx h2)
  | eq => exact .eq
  | diff => exact .diff
  | unknown => exact .unknown⟩
instance : SimRel DeltaStepA DeltaStep DeltaRel := ⟨⟩
attribute [simrel] DeltaRel.cont DeltaRel.eq DeltaRel.diff DeltaRel.unknown LazyRel.verdict
  LazyRel.unknown

/-! ## Equality of terms, by handle -/

/-! ## Spines and heads -/

@[sim] theorem defeqSpine_sim (K : KnotRel env fe r rc) (hs : CRel env fe s cs) (d : Nat)
    {a b : EIdx} {a' b' : Expr} (ha : DenE s.store a a') (hb : DenE s.store b b') :
    Sim env fe EqV s cs (Arena.defeqSpine r fe d a b) (Cached.defeqSpineI rc d a' b') := by
  unfold Arena.defeqSpine Cached.defeqSpineI; sim

@[sim] theorem unfoldableHead_sim (hs : CRel env fe s cs) {a : EIdx} {a' : Expr}
    (ha : DenE s.store a a') : Sim env fe EqV s cs (Arena.unfoldableHead fe a)
      (pure (Cached.unfoldableHeadC (mkFEnv env) a')) := by
  unfold Arena.unfoldableHead Cached.unfoldableHeadC; sim

@[sim] theorem headHint_sim (hs : CRel env fe s cs) {a : EIdx} {a' : Expr}
    (ha : DenE s.store a a') : Sim env fe EqV s cs (Arena.headHint fe a)
      (pure (Cached.headHintC (mkFEnv env) a')) := by
  unfold Arena.headHint Cached.headHintC; sim

@[sim] theorem sameConstHeads_sim (hs : CRel env fe s cs) {a b : EIdx} {a' b' : Expr}
    (ha : DenE s.store a a') (hb : DenE s.store b b') :
    Sim env fe EqV s cs (Arena.sameConstHeads a b) (pure (Cached.sameConstHeadsC a' b')) := by
  unfold Arena.sameConstHeads Cached.sameConstHeadsC; sim

@[sim] theorem headIsProj_sim (hs : CRel env fe s cs) {a : EIdx} {a' : Expr}
    (ha : DenE s.store a a') :
    Sim env fe EqV s cs (Arena.headIsProj a) (pure a'.headIsProj) := by
  unfold Arena.headIsProj Expr.headIsProj; sim

@[sim] theorem tryUnfoldProjApp_sim (K : KnotRel env fe r rc) (hs : CRel env fe s cs) (d : Nat)
    {a : EIdx} {a' : Expr} (ha : DenE s.store a a') :
    Sim env fe (OptRel DenE) s cs (Arena.tryUnfoldProjApp r d a)
      (Cached.tryUnfoldProjAppI rc d a') := by
  unfold Arena.tryUnfoldProjApp Cached.tryUnfoldProjAppI; sim

/-! ## Offsets -/

@[sim] theorem isNatZero_sim (hs : CRel env fe s cs) {a : EIdx} {a' : Expr}
    (ha : DenE s.store a a') : Sim env fe EqV s cs (Arena.isNatZero a) (pure a'.isNatZero) := by
  unfold Arena.isNatZero Expr.isNatZero; cases a' <;> sim

@[sim] theorem natPred?_sim (hs : CRel env fe s cs) {a : EIdx} {a' : Expr}
    (ha : DenE s.store a a') :
    Sim env fe (OptRel DenE) s cs (Arena.natPred? a) (pure a'.natPred?) := by
  unfold Arena.natPred? Expr.natPred?; cases a' <;> sim

@[sim] theorem defeqOffset_sim (K : KnotRel env fe r rc) (hs : CRel env fe s cs) (d : Nat)
    {a b : EIdx} {a' b' : Expr} (ha : DenE s.store a a') (hb : DenE s.store b b') :
    Sim env fe (OptRel EqV) s cs (Arena.defeqOffset r d a b) (Cached.defeqOffsetI rc d a' b') := by
  unfold Arena.defeqOffset Cached.defeqOffsetI; sim

/-! ## The binder telescopes -/

@[sim] theorem binderPair?_sim (hs : CRel env fe s cs) (lam : Bool) {a b : EIdx} {a' b' : Expr}
    (ha : DenE s.store a a') (hb : DenE s.store b b') :
    Sim env fe (OptRel fun st p p' => DenE st p.1 p'.1 ∧ DenE st p.2.1 p'.2.1 ∧
      DenE st p.2.2.1 p'.2.2.1 ∧ DenE st p.2.2.2 p'.2.2.2) s cs (Arena.binderPair? lam a b)
      (pure (Expr.binderPair? lam a' b')) := by
  cases lam <;> unfold Arena.binderPair? Expr.binderPair? <;> sim

@[sim] theorem defeqBindersInner_sim (K : KnotRel env fe r rc) (hs : CRel env fe s cs) (lam : Bool)
    (d : Nat) {a b : EIdx} {a' b' : Expr} (ha : DenE s.store a a') (hb : DenE s.store b b') :
    Sim env fe EqV s cs (Arena.defeqBindersInner mode r lam d a b)
      (Cached.defeqBindersInnerI mode rc lam d a' b') := by
  unfold Arena.defeqBindersInner Cached.defeqBindersInnerI; sim

@[sim] theorem defeqDomain_sim (K : KnotRel env fe r rc) (hs : CRel env fe s cs) (d : Nat)
    {fvs : Array EIdx} {fvs' : Array Expr} (hv : ArrRel DenE s.store fvs fvs')
    {a b c : EIdx} {a' b' c' : Expr} (ha : DenE s.store a a') (hb : DenE s.store b b')
    (hc : DenE s.store c c') :
    Sim env fe EqV s cs (Arena.defeqDomain r d fvs a b c) (Cached.defeqDomainI rc d fvs' a' b' c') := by
  unfold Arena.defeqDomain Cached.defeqDomainI; sim

@[sim] theorem defeqBinders_sim (K : KnotRel env fe r rc) (lam : Bool) (n : Nat) :
    ∀ {d : Nat} {fvs : Array EIdx} {fvs' : Array Expr} {t₁ b₁ t₂ b₂ : EIdx}
      {t₁' b₁' t₂' b₂' : Expr} {s cs}, CRel env fe s cs → ArrRel DenE s.store fvs fvs' →
      DenE s.store t₁ t₁' → DenE s.store b₁ b₁' → DenE s.store t₂ t₂' → DenE s.store b₂ b₂' →
      Sim env fe EqV s cs (Arena.defeqBinders mode r lam n d fvs t₁ b₁ t₂ b₂)
        (Cached.defeqBindersI mode rc lam n d fvs' t₁' b₁' t₂' b₂') := by
  induction n with
  | zero =>
    intro d fvs fvs' t₁ b₁ t₂ b₂ t₁' b₁' t₂' b₂' s cs hs h1 h2 h3 h4 h5
    unfold Arena.defeqBinders Cached.defeqBindersI; sim
  | succ n ih =>
    intro d fvs fvs' t₁ b₁ t₂ b₂ t₁' b₁' t₂' b₂' s cs hs h1 h2 h3 h4 h5
    unfold Arena.defeqBinders Cached.defeqBindersI; sim

unseal ConLeche.bindersFuel in
theorem bindersFuel_eq : Arena.bindersFuel = ConLeche.bindersFuel := rfl

@[sim] theorem quickDefEq_sim (K : KnotRel env fe r rc) (hs : CRel env fe s cs) (d : Nat)
    {a b : EIdx} {a' b' : Expr} (ha : DenE s.store a a') (hb : DenE s.store b b') :
    Sim env fe (OptRel EqV) s cs (Arena.quickDefEq mode r d a b)
      (Cached.quickDefEqI mode rc d a' b') := by
  unfold Arena.quickDefEq Cached.quickDefEqI
  rw [bindersFuel_eq]
  simp only [tagNe hs ha hb]
  cases a' <;> cases b' <;> simp only [exprTag] <;> sim

@[sim] theorem deltaQuick_sim (K : KnotRel env fe r rc) (hs : CRel env fe s cs) (d : Nat)
    {a b : EIdx} {a' b' : Expr} (ha : DenE s.store a a') (hb : DenE s.store b b') :
    Sim env fe DeltaRel s cs (Arena.deltaQuick mode r d a b) (Cached.deltaQuickI mode rc d a' b') := by
  unfold Arena.deltaQuick Cached.deltaQuickI; sim

/-! ## The step and the loops -/

@[sim] theorem lazyDeltaStep_sim (K : KnotRel env fe r rc)
    (hs : CRel env fe s cs) (d : Nat)
    {a b : EIdx} {a' b' : Expr} (ha : DenE s.store a a') (hb : DenE s.store b b') :
    Sim env fe DeltaRel s cs (Arena.lazyDeltaStep mode r fe d a b)
      (Cached.lazyDeltaStepI mode (mkFEnv env) rc d a' b') := by
  unfold Arena.lazyDeltaStep Cached.lazyDeltaStepI; sim

@[sim] theorem lazyFoldOk_sim (hs : CRel env fe s cs) (eager : Bool)
    {a b : EIdx} {a' b' : Expr} (ha : DenE s.store a a') (hb : DenE s.store b b') :
    Sim env fe EqV s cs (Arena.lazyFoldOk eager a b)
      (pure (eager || (!Expr.hasFvar a' && !Expr.hasFvar b'))) := by
  unfold Arena.lazyFoldOk Arena.defeqNoFvars; sim

theorem lazyDeltaReduction_sim (K : KnotRel env fe r rc) (eager : Bool) (d : Nat) (n : Nat) :
    ∀ {a b : EIdx} {a' b' : Expr} {s cs}, CRel env fe s cs → DenE s.store a a' → DenE s.store b b' →
    Sim env fe LazyRel s cs (Arena.lazyDeltaReduction mode eager r fe d n a b)
      (Cached.lazyDeltaReductionI mode (mkFEnv env) eager rc d a' b') := by
  induction n with
  | zero => intros; exact Sim.fail
  | succ n ih =>
    intro a b a' b' s cs hs ha hb
    rw [Cached.lazyDeltaReductionI.eq_def, Arena.lazyDeltaReduction]
    sim

theorem lazyDeltaProjReduction_sim (K : KnotRel env fe r rc) (d : Nat) {sn : NIdx} {sn' : ConLeche.Name} (i n : Nat) :
    ∀ {a b : EIdx} {a' b' : Expr} {s cs}, CRel env fe s cs → DenN s.store sn sn' →
      DenE s.store a a' → DenE s.store b b' →
    Sim env fe EqV s cs (Arena.lazyDeltaProjReduction mode r fe d sn i n a b)
      (Cached.lazyDeltaProjReductionI mode (mkFEnv env) rc d sn' i a' b') := by
  induction n with
  | zero => intros; exact Sim.fail
  | succ n ih =>
    intro a b a' b' s cs hs hn ha hb
    rw [Cached.lazyDeltaProjReductionI.eq_def, Arena.lazyDeltaProjReduction]
    sim

end ConRon.Bridge.Core
