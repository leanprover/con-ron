/-
# `ConRon.Bridge.Core.LoopBracket` — into a rule's body, and out of the loop

`inBodyM` and `outsideM` (`Cached/LoopSpec.lean`) run a program with tables of its own; the twin does
so by a pair of steps before and after it.  And the small tests that the loops' core takes.
-/
module

public import ConRon.Bridge.Core.LoopSpecialise
public import ConRon.Bridge.Core.LoopHot
import ConRon.Bridge.Pers
import ConRon.Bridge.Specs
public import ConRon.Bridge.Core.Walks.Nat

public section

namespace ConRon.Bridge.Core

set_option autoImplicit false

open ConLeche ConRon.Arena ConRon.Bridge

variable {env : Env} {fe : IFEnv} {s : AState} {cs : Cached.CState} {α β γ δ : Type}
  {dv : EStore → α → β → Prop} {dw : EStore → γ → δ → Prop}

/-- con-leche: ConLeche/Cached/LoopSpec.lean:474-484 inBodyM -/
theorem Sim.inBody {v : Option Nat} {m : AM EIdx} {c : Cached.CheckCM Expr} {k : EIdx → AM γ}
    {g : Expr → Cached.CheckCM δ} (hs : CRel env fe s cs)
    (h : ∀ s₁ cs₁, CRel env fe s₁ cs₁ → s₁.store = s.store → Sim env fe DenE s₁ cs₁ m c)
    (hk : ∀ a b s' cs', DenE s'.store a b → CRel env fe s' cs' → Ext s.store s'.store →
      s'.pins = s.pins → Sim env fe dw s' cs' (k a) (g b)) :
    Sim env fe dw s cs (do let b ← enterBody v; let w ← m; leaveBody b; k w)
      (Cached.inBodyM v c >>= g) := by
  have hl := hs.loops
  have h1 := h _ _ (hs.setLoops
    (l' := { s.caches.loops with openCoreC := ∅, openWhnfC := ∅, natVar := v })
    (c := { cs.loops with openCoreC := {}, openWhnfC := {}, natVar := v })
    { hl with openCoreC := .empty, openWhnfC := .empty, natVar := rfl } rfl hs.stored) rfl
  intro r s' hr
  obtain ⟨b, s₁, hb, hr⟩ := AM.bind_ok hr
  cases hb
  obtain ⟨w, s₂, hw, hr⟩ := AM.bind_ok hr
  obtain ⟨u, s₃, hu, hr⟩ := AM.bind_ok hr
  cases hu
  obtain ⟨w', cs₂, hc, hd, hs₂, hx₂⟩ := h1 _ _ hw
  have hl₂ := hs₂.loops
  have hlx := hl.mono hx₂.ext
  have hs₃ := hs₂.setLoops (l' := { s₂.caches.loops with
      openCoreC := s.caches.loops.openCoreC, openWhnfC := s.caches.loops.openWhnfC,
      natVar := s.caches.loops.natVar }) (c := { cs₂.loops with
      openCoreC := cs.loops.openCoreC, openWhnfC := cs.loops.openWhnfC, natVar := cs.loops.natVar })
    { hl₂ with openCoreC := hlx.openCoreC, openWhnfC := hlx.openWhnfC, natVar := hlx.natVar } rfl
      hs₂.stored
  obtain ⟨x, cs', hx, h2, h3, h4⟩ := (fun h => hk w w' _ _ h hs₃ hx₂.ext hx₂.pins) hd _ _ hr
  refine ⟨x, cs', ?_, h2, h3, ⟨hx₂.ext.trans h4.ext, h4.pins.trans hx₂.pins⟩⟩
  have hin : Cached.inBodyM v c cs = .ok (w', { cs₂ with loops := { cs₂.loops with
      openCoreC := cs.loops.openCoreC, openWhnfC := cs.loops.openWhnfC,
      natVar := cs.loops.natVar } }) := by
    unfold Cached.inBodyM Cached.modifyLoops
    show Except.bind (c _) _ = _
    rw [hc]; rfl
  show Except.bind (Cached.inBodyM v c cs) _ = _
  rw [hin]; exact hx

/-- con-leche: ConLeche/Cached/LoopSpec.lean:196-202 outsideM -/
theorem Sim.outside {m : AM α} {c : Cached.CheckCM β} {k : α → AM γ}
    {g : β → Cached.CheckCM δ} (hs : CRel env fe s cs)
    (h : ∀ s₁ cs₁, CRel env fe s₁ cs₁ → s₁.store = s.store → Sim env fe dv s₁ cs₁ m c)
    (hk : ∀ a b s' cs', dv s'.store a b → CRel env fe s' cs' → Ext s.store s'.store →
      s'.pins = s.pins → Sim env fe dw s' cs' (k a) (g b)) :
    Sim env fe dw s cs (do let l ← takeLoops; let w ← m; putLoops l; k w)
      (Cached.outsideM c >>= g) := by
  have h1 := h _ _ (hs.setLoops (c := { enabled := cs.loops.enabled }) .empty rfl
    (fun _ h => absurd h (Array.not_mem_empty _))) rfl
  intro r s' hr
  obtain ⟨b, s₁, hb, hr⟩ := AM.bind_ok hr
  cases hb
  obtain ⟨w, s₂, hw, hr⟩ := AM.bind_ok hr
  obtain ⟨u, s₃, hu, hr⟩ := AM.bind_ok hr
  cases hu
  obtain ⟨w', cs₂, hc, hd, hs₂, hx₂⟩ := h1 _ _ hw
  have hs₃ := hs₂.setLoops (c := cs.loops) (hs.loops.mono hx₂.ext) (by
    rw [hs₂.flag, hs.flag, hx₂.pins]) hs.stored
  obtain ⟨x, cs', hx, h2, h3, h4⟩ := (fun h => hk w w' _ _ h hs₃ hx₂.ext hx₂.pins) hd _ _ hr
  refine ⟨x, cs', ?_, h2, h3, ⟨hx₂.ext.trans h4.ext, h4.pins.trans hx₂.pins⟩⟩
  have hin : Cached.outsideM c cs = .ok (w', { cs₂ with loops := cs.loops }) := by
    unfold Cached.outsideM
    show Except.bind (c _) _ = _
    rw [hc]; rfl
  show Except.bind (Cached.outsideM c cs) _ = _
  rw [hin]; exact hx

/-- con-leche: none — `Sim.outside` at the end of a program. -/
theorem Sim.outsideTail {m : AM α} {c : Cached.CheckCM β} (hs : CRel env fe s cs)
    (h : ∀ s₁ cs₁, CRel env fe s₁ cs₁ → s₁.store = s.store → Sim env fe dv s₁ cs₁ m c) :
    Sim env fe dv s cs (do let l ← takeLoops; let w ← m; putLoops l; Pure.pure w)
      (Cached.outsideM c) := by
  have := Sim.outside (dw := dv) (k := Pure.pure) (g := Pure.pure) hs h
    fun a b s' cs' hd hs' _ _ => Sim.pure hs' hd
  rwa [bind_pure] at this

/-- con-leche: ConLeche/Cached/LoopSpec.lean:191-194 enterLoopM -/
theorem enterLoop_sim (hs : CRel env fe s cs) {i : EIdx} {e : Expr} (hi : DenE s.store i e) :
    Rd s (enterLoop i) (fun r => DenE s.store r (cs.loops.inC[e]?.getD e)) := by
  intro r s' hr
  unfold enterLoop at hr
  obtain ⟨o, s₁, ho, hr⟩ := AM.bind_ok hr
  cases ho
  have h := inC_rel hs hi
  revert hr h
  generalize s.caches.loops.inC[i]? = a; generalize cs.loops.inC[e]? = b
  intro hr h
  cases h with
  | none => cases hr; exact ⟨rfl, hi⟩
  | some h => cases hr; exact ⟨rfl, h⟩

/-- con-leche: ConLeche/Cached/LoopSpec.lean:469-472 ruleNatVar -/
@[sim] theorem ruleNatVar_sim (hs : CRel env fe s cs) (b : Bool) {n : NIdx} {n' : ConLeche.Name}
    (hn : DenN s.store n n') :
    Sim env fe EqV s cs (Arena.ruleNatVar b n) (pure (Cached.ruleNatVar b n')) := by
  unfold Arena.ruleNatVar
  refine Sim.read (pinNatSucc_rd hs) fun x hx => Sim.pure hs ?_
  unfold Cached.ruleNatVar
  have : (n == x) = (n' == natSuccName) := by
    rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]
    exact ⟨fun h => DenN.fun _ _ _ hn (h ▸ hx), fun h => DenN.inj hs.state.wf _ _ _ hn (h ▸ hx)⟩
  rw [this]; rfl

attribute [sim_simp] Cached.nameIsC_eq

/-- con-leche: none — the operations of the two sides. -/
@[sim] theorem natBinOpOfName?_sim (hs : CRel env fe s cs) {c : NIdx} {c' : ConLeche.Name}
    (hc : DenN s.store c c') :
    Sim env fe (OptRel fun _ op op' => op' = natBinOpSpec op) s cs (Arena.natBinOpOfName? c)
      (pure (Cached.NatBinOp.ofName? c')) := by
  intro o s' hr
  obtain ⟨rfl, h⟩ := run_of_triple (natBinOpOfName?_spec s c c' hs.checkOK hc) hr
  refine ⟨_, cs, rfl, ?_, hs, .refl _⟩
  rw [← h]
  cases o with
  | none => exact .none
  | some op => exact .some rfl

/-- con-leche: ConLeche/Cached/LoopSpec.lean:488-501 isPendingLitOp -/
@[sim] theorem isPendingLitOp_sim (hs : CRel env fe s cs) (opn : Bool) {n : NIdx} {n' : ConLeche.Name}
    (hn : DenN s.store n n') (k : Nat) :
    Sim env fe EqV s cs (Arena.isPendingLitOp opn n k) (pure (Cached.isPendingLitOp opn n' k)) := by
  unfold Arena.isPendingLitOp Arena.litOpArity? Cached.isPendingLitOp Cached.litOpArity?
  sim

end ConRon.Bridge.Core
