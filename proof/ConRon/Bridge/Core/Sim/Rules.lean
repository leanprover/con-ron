/-
# `ConRon.Bridge.Core.Sim.Rules` — the relational judgement and its rules

`Sim s cs m c`: if the twin's program `m` answers from `s`, then con-leche's `c`
answers from `cs`, answers and states related.  A twin function whose
counterpart is a PURE function of con-leche's is the case `c = pure v`, so one
judgement carries the leaves and the knot.  Two companions carry the steps one
side takes alone: `Rd` (the twin reads its store) and `Cn` (con-leche reads or
marks its loops' state, which the twin does not have).

The rules are what the tactic `sim` (`Core/SimTac.lean`) applies.
-/
module

public import ConRon.Bridge.Core.Sim.Den
public import ConLeche.Cached.CoreC
public import ConRon.Arena.Core

public section

namespace ConRon.Bridge.Core

set_option autoImplicit false

open ConLeche ConRon.Arena ConRon.Bridge Std.WP
open scoped Lean.Order

/-- con-leche: none — the run's flag for the partial evaluation of loops, at a state.  No step
changes it: `sim` carries this over with the relations, for the steps that put tables with their own
copy of the flag aside and back (`takeLoops`, `enterEager`). -/
@[expose] def FlagIs (s : AState) (b : Bool) : Prop := s.pins.loopPartialEval = b

/-- con-leche: none — what a step may do to the twin's state beside the caches: the store grows,
the pins stay. -/
structure Grow (s s' : AState) : Prop where
  ext : Ext s.store s'.store
  pins : s'.pins = s.pins

theorem Grow.refl (s : AState) : Grow s s := ⟨.refl _, rfl⟩

theorem Grow.of_store {s s' : AState} (h : s'.store = s.store) (hp : s'.pins = s.pins) : Grow s s' :=
  ⟨by rw [h]; exact .refl _, hp⟩

theorem Grow.trans {a b c : AState} (h : Grow a b) (h' : Grow b c) : Grow a c :=
  ⟨h.ext.trans h'.ext, h'.pins.trans h.pins⟩

/-- con-leche: none — **the twin's program against con-leche's cached one**: if
`m` answers from `s`, then `c` answers from `cs`, the answers related by `dv`
over the final store, the states by `CRel`, and the store only extended (`Grow`). -/
@[expose] def Sim {α β : Type} (env : Env) (fe : IFEnv) (dv : EStore → α → β → Prop)
    (s : AState) (cs : Cached.CState) (m : AM α) (c : Cached.CheckCM β) : Prop :=
  ∀ r s', m s = .ok (r, s') →
    ∃ v cs', c cs = .ok (v, cs') ∧ dv s'.store r v ∧ CRel env fe s' cs' ∧ Grow s s'

/-- con-leche: none — a step of the twin alone that only reads. -/
@[expose] def Rd {α : Type} (s : AState) (m : AM α) (P : α → Prop) : Prop :=
  ∀ r s', m s = .ok (r, s') → s' = s ∧ P r

/-- con-leche: none — a step of con-leche alone, answering `b`. -/
@[expose] def Cn {β : Type} (env : Env) (fe : IFEnv) (s : AState) (cs : Cached.CState)
    (c : Cached.CheckCM β) (b : β) : Prop :=
  ∃ cs', c cs = .ok (b, cs') ∧ CRel env fe s cs'

section Rules

variable {env : Env} {fe : IFEnv} {α β γ δ : Type} {dv : EStore → α → β → Prop}
  {dw : EStore → γ → δ → Prop} {s : AState} {cs : Cached.CState}

theorem Sim.pure {a : α} {b : β} (hs : CRel env fe s cs) (hab : dv s.store a b) :
    Sim env fe dv s cs (pure a) (pure b) := by
  intro r s' hr; cases hr; exact ⟨b, cs, rfl, hab, hs, .refl _⟩

theorem Sim.fail {e : Arena.CheckError} {c : Cached.CheckCM β} :
    Sim env fe dv s cs (Arena.fail e) c := fun _ _ h => nomatch h
theorem Sim.bind {m : AM α} {c : Cached.CheckCM β} {f : α → AM γ} {g : β → Cached.CheckCM δ}
    (h : Sim env fe dv s cs m c)
    (hk : ∀ a b s' cs', dv s'.store a b → CRel env fe s' cs' → Ext s.store s'.store →
      s'.pins = s.pins →
      Sim env fe dw s' cs' (f a) (g b)) :
    Sim env fe dw s cs (m >>= f) (c >>= g) := by
  intro r s' hr
  simp only [Bind.bind, StateT.bind, Except.bind] at hr ⊢
  cases hm : m s with
  | error e => rw [hm] at hr; cases hr
  | ok p =>
    obtain ⟨a, s₁⟩ := p
    rw [hm] at hr
    obtain ⟨b, cs₁, hc, hd, hs₁, hx₁⟩ := h a s₁ hm
    obtain ⟨v, cs', hv, hd', hs', hx'⟩ := hk a b s₁ cs₁ hd hs₁ hx₁.ext hx₁.pins r s' hr
    exact ⟨v, cs', by simp only [hc]; exact hv, hd', hs', hx₁.trans hx'⟩

/-- con-leche: none — a branching step on both sides, its answer related as its
type says. -/
theorem Sim.bindR [SimRel α β dv] {m : AM α} {c : Cached.CheckCM β} {f : α → AM γ}
    {g : β → Cached.CheckCM δ} (h : Sim env fe dv s cs m c)
    (hk : ∀ a b s' cs', dv s'.store a b → CRel env fe s' cs' → Ext s.store s'.store →
      s'.pins = s.pins →
      Sim env fe dw s' cs' (f a) (g b)) :
    Sim env fe dw s cs (m >>= f) (c >>= g) := Sim.bind h hk

/-- con-leche: none — a step of the twin whose counterpart is a pure term. -/
theorem Sim.twin {m : AM α} {v : β} {f : α → AM γ} {c : Cached.CheckCM δ}
    (h : Sim env fe dv s cs m (Pure.pure v))
    (hk : ∀ a s', dv s'.store a v → CRel env fe s' cs → Ext s.store s'.store →
      s'.pins = s.pins →
      Sim env fe dw s' cs (f a) c) :
    Sim env fe dw s cs (m >>= f) c := by
  intro r s' hr
  simp only [Bind.bind, StateT.bind, Except.bind] at hr
  cases hm : m s with
  | error e => rw [hm] at hr; cases hr
  | ok p =>
    obtain ⟨a, s₁⟩ := p
    rw [hm] at hr
    obtain ⟨b, cs₁, hc, hd, hs₁, hx₁⟩ := h a s₁ hm
    cases hc
    obtain ⟨v, cs', hv, hd', hs', hx'⟩ := hk a s₁ hd hs₁ hx₁.ext hx₁.pins r s' hr
    exact ⟨v, cs', hv, hd', hs', hx₁.trans hx'⟩

/-- con-leche: none — a step of the twin that reads. -/
theorem Sim.read {m : AM α} {P : α → Prop} {f : α → AM γ} {c : Cached.CheckCM δ}
    (h : Rd s m P) (hk : ∀ a, P a → Sim env fe dw s cs (f a) c) :
    Sim env fe dw s cs (m >>= f) c := by
  intro r s' hr
  simp only [Bind.bind, StateT.bind, Except.bind] at hr
  cases hm : m s with
  | error e => rw [hm] at hr; cases hr
  | ok p =>
    obtain ⟨a, s₁⟩ := p
    rw [hm] at hr
    obtain ⟨rfl, hp⟩ := h a s₁ hm
    exact hk a hp r s' hr

/-- con-leche: none — a step of con-leche alone. -/
theorem Sim.con {m : AM γ} {c : Cached.CheckCM β} {b : β} {g : β → Cached.CheckCM δ}
    (h : Cn env fe s cs c b) (hk : ∀ cs', CRel env fe s cs' → Sim env fe dw s cs' m (g b)) :
    Sim env fe dw s cs m (c >>= g) := by
  obtain ⟨cs', hc, hs'⟩ := h
  intro r s' hr
  obtain ⟨v, cs'', hv, h1, h2, h3⟩ := hk cs' hs' r s' hr
  exact ⟨v, cs'', by simp only [Bind.bind, StateT.bind, Except.bind, hc]; exact hv, h1, h2, h3⟩

/-- con-leche: none — con-leche's last step. -/
theorem Sim.conTail {m : AM γ} {c : Cached.CheckCM δ} {b : δ} (h : Cn env fe s cs c b)
    (hk : ∀ cs', CRel env fe s cs' → Sim env fe dw s cs' m (Pure.pure b)) :
    Sim env fe dw s cs m c := by
  obtain ⟨cs', hc, hs'⟩ := h
  intro r s' hr
  obtain ⟨v, cs'', hv, h1, h2, h3⟩ := hk cs' hs' r s' hr
  cases hv
  exact ⟨_, _, hc, h1, h2, h3⟩

/-- con-leche: none — the twin's last step, a read. -/
theorem Sim.readTail {m : AM γ} {P : γ → Prop} {c : Cached.CheckCM δ} (h : Rd s m P)
    (hk : ∀ a, P a → Sim env fe dw s cs (Pure.pure a) c) : Sim env fe dw s cs m c := by
  intro r s' hr
  obtain ⟨rfl, hp⟩ := h r s' hr
  exact hk r hp r s' rfl

/-- con-leche: none — both programs read their state. -/
theorem Sim.get {f : AState → AM γ} {g : Cached.CState → Cached.CheckCM δ}
    (h : Sim env fe dw s cs (f s) (g cs)) :
    Sim env fe dw s cs (MonadState.get >>= f) (MonadState.get >>= g) := h

/-- con-leche: none — con-leche reads its state where the twin calls a reader. -/
theorem Sim.conGet {m : AM γ} {g : Cached.CState → Cached.CheckCM δ}
    (h : Sim env fe dw s cs m (g cs)) : Sim env fe dw s cs m (MonadState.get >>= g) := h

/-- con-leche: none — the twin reads its state alone. -/
theorem Sim.twinGet {f : AState → AM γ} {c : Cached.CheckCM δ}
    (h : Sim env fe dw s cs (f s) c) : Sim env fe dw s cs (MonadState.get >>= f) c := h

/-- con-leche: none — a test on both sides. -/
theorem Sim.ite {p q : Prop} [Decidable p] [Decidable q] {a b : AM γ} {c d : Cached.CheckCM δ}
    (h : p ↔ q) (ht : p → q → Sim env fe dw s cs a c) (hf : ¬ p → ¬ q → Sim env fe dw s cs b d) :
    Sim env fe dw s cs (if p then a else b) (if q then c else d) := by
  by_cases hp : p
  · rw [ite_eq_left hp, ite_eq_left (h.mp hp)]; exact ht hp (h.mp hp)
  · rw [ite_eq_right hp, ite_eq_right (fun hq => hp (h.mpr hq))]; exact hf hp (fun hq => hp (h.mpr hq))

/-- con-leche: none — a test on both sides, the twin's negated. -/
theorem Sim.ite' {p q : Prop} [Decidable p] [Decidable q] {a b : AM γ} {c d : Cached.CheckCM δ}
    (h : ¬ p ↔ q) (ht : ¬ p → q → Sim env fe dw s cs a c) (hf : p → ¬ q → Sim env fe dw s cs b d) :
    Sim env fe dw s cs (if p then b else a) (if q then c else d) := by
  by_cases hp : p
  · rw [ite_eq_left hp, ite_eq_right (fun hq => h.mpr hq hp)]; exact hf hp (fun hq => h.mpr hq hp)
  · rw [ite_eq_right hp, ite_eq_left (h.mp hp)]; exact ht hp (h.mp hp)

/-- con-leche: none — the test under a bind on con-leche's side alone. -/
theorem Sim.iteR {p q : Prop} [Decidable p] [Decidable q] {a b : AM γ} {c d : Cached.CheckCM β}
    {k : β → Cached.CheckCM δ}
    (h : p ↔ q) (ht : p → q → Sim env fe dw s cs a (c >>= k))
    (hf : ¬ p → ¬ q → Sim env fe dw s cs b (d >>= k)) :
    Sim env fe dw s cs (if p then a else b) ((if q then c else d) >>= k) := by
  have : ((if q then c else d) >>= k) = if q then c >>= k else d >>= k := by split <;> rfl
  rw [this]; exact Sim.ite h ht hf

/-- con-leche: none — the test under a bind on the twin's side alone. -/
theorem Sim.iteL {p q : Prop} [Decidable p] [Decidable q] {a b : AM α} {k : α → AM γ}
    {c d : Cached.CheckCM δ}
    (h : p ↔ q) (ht : p → q → Sim env fe dw s cs (a >>= k) c)
    (hf : ¬ p → ¬ q → Sim env fe dw s cs (b >>= k) d) :
    Sim env fe dw s cs ((if p then a else b) >>= k) (if q then c else d) := by
  have : ((if p then a else b) >>= k) = if p then a >>= k else b >>= k := by split <;> rfl
  rw [this]; exact Sim.ite h ht hf

/-! ### From the triples of `Bridge/**` -/

/-- con-leche: none — a triple read as a statement about one run. -/
theorem run_of_triple {m : AM α} {s s' : AState} {r : α} {Q : α → AState → Prop}
    (ht : ⦃fun t => t = s⦄ m ⦃fun r s' => Q r s'; ⊤⦄) (h : m s = .ok (r, s')) : Q r s' :=
  AM.of_run (P := fun t => t = s) rfl h ht

/-- con-leche: none — a reader's triple as a reading step. -/
theorem Rd.of_triple {m : AM α} {P Q : α → Prop}
    (ht : ⦃fun t => t = s⦄ m ⦃fun r s' => s' = s ∧ Q r; ⊤⦄) (h : ∀ r, Q r → P r) : Rd s m P :=
  fun _ _ hr => let ⟨h1, h2⟩ := run_of_triple ht hr; ⟨h1, h _ h2⟩

/-- con-leche: none — a triple of the `StateOK` tier (the caches and the pins
stand still) as a twin-only step. -/
theorem Sim.of_triple {m : AM α} {v : β} {Q : α → AState → Prop}
    (ht : ⦃fun t => t = s⦄ m ⦃fun r s' => Q r s'; ⊤⦄) (hs : CRel env fe s cs)
    (h : ∀ r s', Q r s' → StateOK s' ∧ Ext s.store s'.store ∧ s'.caches = s.caches ∧
      s'.pins = s.pins ∧ dv s'.store r v) : Sim env fe dv s cs m (Pure.pure v) :=
  fun _ _ hr => let ⟨h1, h2, h3, h4, h5⟩ := h _ _ (run_of_triple ht hr)
    ⟨v, cs, rfl, h5, hs.mono h1 h2 h3 h4, ⟨h2, h4⟩⟩

end Rules

end ConRon.Bridge.Core
