/-
# `ConRon.Bridge.Core.LoopBracket` — into a rule's body, and out of the loop

`inBodyM` (`Cached/LoopSpec.lean`) runs a program with memos of its own for the open terms, and `outsideM`
is `inBodyM` in no body; the twin does so by a pair of steps before and after it.  And the small tests that the loops' core takes.
-/
module

public import ConRon.Bridge.Core.LoopSpecialise
import ConRon.Bridge.Pers
import ConRon.Bridge.Specs
public import ConRon.Bridge.Core.Walks.Nat

public section

namespace ConRon.Bridge.Core

set_option autoImplicit false

open ConLeche ConRon.Arena ConRon.Bridge

variable {env : Env} {fe : IFEnv} {s : AState} {cs : Cached.CState} {α β γ δ : Type}
  {dv : EStore → α → β → Prop} {dw : EStore → γ → δ → Prop}

/-- con-leche: ConLeche/Cached/LoopSpec.lean:196-207 inBodyM -/
theorem Sim.inBody {v : Option Nat} {m : AM α} {c : Cached.CheckCM β} {k : α → AM γ}
    {g : β → Cached.CheckCM δ} (hs : CRel env fe s cs)
    (h : ∀ s₁ cs₁, CRel env fe s₁ cs₁ → s₁.store = s.store → Sim env fe dv s₁ cs₁ m c)
    (hk : ∀ a b s' cs', dv s'.store a b → CRel env fe s' cs' → Ext s.store s'.store →
      s'.pins = s.pins → Sim env fe dw s' cs' (k a) (g b)) :
    Sim env fe dw s cs (do let b ← enterBody v; let w ← m; leaveBody b; k w)
      (Cached.inBodyM v c >>= g) := by
  have hl := hs.loops
  have h1 := h _ _ (hs.setLoops
    (l' := { s.caches.loops with openCoreC := ∅, openWhnfC := ∅, natVar := v })
    (c := { cs.loops with openCoreC := {}, openWhnfC := {}, natVar := v })
    { hl with openCoreC := .empty, openWhnfC := .empty, natVar := rfl } rfl) rfl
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

/-- con-leche: ConLeche/Cached/LoopSpec.lean:209-213 outsideM -/
theorem Sim.outside {m : AM α} {c : Cached.CheckCM β} {k : α → AM γ}
    {g : β → Cached.CheckCM δ} (hs : CRel env fe s cs)
    (h : ∀ s₁ cs₁, CRel env fe s₁ cs₁ → s₁.store = s.store → Sim env fe dv s₁ cs₁ m c)
    (hk : ∀ a b s' cs', dv s'.store a b → CRel env fe s' cs' → Ext s.store s'.store →
      s'.pins = s.pins → Sim env fe dw s' cs' (k a) (g b)) :
    Sim env fe dw s cs (do let b ← enterBody none; let w ← m; leaveBody b; k w)
      (Cached.outsideM c >>= g) := Sim.inBody hs h hk

/-- con-leche: none — `Sim.outside` at the end of a program. -/
theorem Sim.outsideTail {m : AM α} {c : Cached.CheckCM β} (hs : CRel env fe s cs)
    (h : ∀ s₁ cs₁, CRel env fe s₁ cs₁ → s₁.store = s.store → Sim env fe dv s₁ cs₁ m c) :
    Sim env fe dv s cs (do let b ← enterBody none; let w ← m; leaveBody b; Pure.pure w)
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

/-- con-leche: ConLeche/Cached/LoopSpec.lean:512-516 litOpArity? -/
@[sim] theorem litOpArity?_sim (hs : CRel env fe s cs) {n : NIdx} {n' : ConLeche.Name}
    (hn : DenN s.store n n') :
    Sim env fe EqV s cs (Arena.litOpArity? n) (pure (Cached.litOpArity? n')) := by
  unfold Arena.litOpArity? Cached.litOpArity?
  sim

/-- con-leche: ConLeche/Cached/LoopSpec.lean:212-215 knownAsM -/
@[sim] theorem knownAs_sim (hs : CRel env fe s cs) {i : EIdx} {e : Expr} (hi : DenE s.store i e) :
    Sim env fe (OptRel DenE) s cs (Arena.knownAs i) (Cached.knownAsM e) := by
  unfold Arena.knownAs Cached.knownAsM
  refine Sim.twin (isOpen_sim hs hi) fun b s₁ hb hs₁ hx _ => ?_
  cases hb
  have hi := (RelMono.mono hx hi : DenE _ _ _)
  cases Cached.isOpen e with
  | true => exact Sim.pure hs₁ .none
  | false =>
    simp only [Bool.false_or, Bool.false_eq_true, ite_false]
    refine Sim.read (mentionsSpec_rd hs₁ hi) fun b hb => ?_
    subst hb
    split
    · exact Sim.pure hs₁ .none
    · refine Sim.conGet (Sim.readTail (inCProbe_rd _) fun o ho => ?_)
      subst ho
      exact Sim.pure hs₁ (inC_rel hs₁ hi)

/-- con-leche: ConLeche/Cached/LoopSpec.lean:488-501 isPendingLitOp -/
@[sim] theorem isPendingLitOp_sim (hs : CRel env fe s cs) (body opn : Bool) {n : NIdx} {n' : ConLeche.Name}
    (hn : DenN s.store n n') (k : Nat) :
    Sim env fe EqV s cs (Arena.isPendingLitOp body opn n k) (pure (Cached.isPendingLitOp body opn n' k)) := by
  unfold Arena.isPendingLitOp Cached.isPendingLitOp
  sim

end ConRon.Bridge.Core
