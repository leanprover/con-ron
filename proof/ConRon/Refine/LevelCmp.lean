/-
`ConRon.Refine.LevelCmp` -- `level::leq` and `level::is_equiv` refine
con-leche's `Level.leq` and `Level.isEquiv` (task #220, con-leche #678).

The proof is semantic (`ConRon/Refine/LevelCmpBase.lean` says why): each
stage of the port is sound against `Level.eval` — syntactic equality
(`level_beq_exact'`), the cheap stage (`LevelFlat.lean`), the normal forms
(`LevelNF.lean`, `LevelCanon.lean`) — and the normal-form stage is also
complete, so the port's `Bool` is `true` exactly when the levels compare at
every assignment, which is what con-leche's `leq_iff`/`isEquiv_iff` say of
its own functions.
-/
import ConRon.Refine.LevelFlat
import ConRon.Refine.LevelCanon
import ConRon.Refine.LevelNF

open Aeneas Aeneas.Std Result
open ConRon.Generated ConRon.Generated.kernel

namespace ConRon.Refine.Level

open ConLeche.Level (Key pieceEval evalList Holds pieceLe listLe eval)

/-- `kernel::level::is_always_zero` is `Level.isAlwaysZero` of the abstraction. -/
theorem is_always_zero_refines {l : level.Level} (hl : LevelWF l) {b : Bool}
    (h : level.is_always_zero l = ok b) :
    b = ConLeche.Level.isAlwaysZero (absLevel l) := by
  rw [level.is_always_zero] at h
  obtain ⟨pw, hpw, h⟩ := bind_eq_ok_iff.mp h
  obtain ⟨habs, -⟩ := ConRon.Refine.ExprOps.zeroness_of_refines hl pw hpw
  rw [ConLeche.Level.isAlwaysZero, ← habs]
  cases pw with
  | Never => cases Result.ok_injective h; rfl
  | IfAllZero ps =>
    cases Result.ok_injective h
    simp only [ConRon.Refine.absPropWhen, ConRon.Refine.absNames]
    rcases hps : ps.val with _ | ⟨p, ps'⟩
    · have : alloc.vec.Vec.len ps = 0#usize := by
        apply Std.UScalar.eq_of_val_eq; simp [alloc.vec.Vec.len, hps]
      simp [this]
    · have : alloc.vec.Vec.len ps ≠ 0#usize := by
        intro h0; have := congrArg Std.UScalar.val h0; simp [alloc.vec.Vec.len, hps] at this
      simp [this]

/-- The two normal forms of `leq_nf`/`is_equiv_nf`, one memo for both sides,
are exact. -/
theorem norm_go_pair {l r : level.Level} (hl : LevelWF l) (hr : LevelWF r) {m0 : Memo}
    (h0 : ron.hashmap.HashMap.new level.Level (alloc.vec.Vec level.Piece) = ok m0)
    {a : alloc.vec.Vec level.Piece} {memo : Memo} (ha : level.norm_go l none m0 = ok (a, memo))
    {b : alloc.vec.Vec level.Piece} {memo' : Memo} (hb : level.norm_go r none memo = ok (b, memo')) :
    (NFWF a ∧ NFOK (absNF a) ∧ ∀ φ, evalList φ (absNF a) = eval φ (absLevel l)) ∧
    (NFWF b ∧ NFOK (absNF b) ∧ ∀ φ, evalList φ (absNF b) = eval φ (absLevel r)) := by
  obtain ⟨hm1, wa, oa, ea⟩ := norm_go_spec hl (by simp) (memo_new_inv h0) ha
  obtain ⟨-, wb, ob, eb⟩ := norm_go_spec hr (by simp) hm1 hb
  exact ⟨⟨wa, oa, fun φ => by rw [ea φ]; rfl⟩, ⟨wb, ob, fun φ => by rw [eb φ]; rfl⟩⟩

/-- The normal forms decide `≤`. -/
theorem norm_le_iff {l r : level.Level} {a b : alloc.vec.Vec level.Piece} (wa : NFWF a)
    (oa : NFOK (absNF a)) (ea : ∀ φ, evalList φ (absNF a) = eval φ (absLevel l)) (wb : NFWF b)
    (eb : ∀ φ, evalList φ (absNF b) = eval φ (absLevel r)) {c : Bool}
    (h : level.norm_le a b = ok c) :
    c = true ↔ ∀ φ, eval φ (absLevel l) ≤ eval φ (absLevel r) := by
  rw [norm_le_refines wa wb h]
  constructor
  · intro H φ
    have := ConLeche.Level.listLe_sound H φ
    rwa [ea, eb] at this
  · intro H
    exact ConLeche.Level.listLe_complete oa.nozero fun φ => by rw [ea, eb]; exact H φ

theorem leq_nf_iff {l r : level.Level} (hl : LevelWF l) (hr : LevelWF r) {c : Bool}
    (h : level.leq_nf l r = ok c) :
    c = true ↔ ∀ φ, eval φ (absLevel l) ≤ eval φ (absLevel r) := by
  rw [level.leq_nf] at h
  obtain ⟨s1, hs1, h⟩ := bind_eq_ok_iff.mp h
  have e1 := is_simple_refines hl hs1
  -- the normal-form branch, shared by both `else`s
  have nf : (do
      let hm ← ron.hashmap.HashMap.new level.Level (alloc.vec.Vec level.Piece)
      let (a, memo) ← level.norm_go l none hm
      let (b2, _) ← level.norm_go r none memo
      level.norm_le a b2) = ok c →
      (c = true ↔ ∀ φ, eval φ (absLevel l) ≤ eval φ (absLevel r)) := by
    intro h
    obtain ⟨m0, h0, h⟩ := bind_eq_ok_iff.mp h
    obtain ⟨⟨a, memo⟩, ha, h⟩ := bind_eq_ok_iff.mp h
    obtain ⟨⟨b, memo'⟩, hb, h⟩ := bind_eq_ok_iff.mp h
    obtain ⟨⟨wa, oa, ea⟩, ⟨wb, -, eb⟩⟩ := norm_go_pair hl hr h0 ha hb
    exact norm_le_iff wa oa ea wb eb h
  cases s1
  · exact nf (by simpa using h)
  · simp only [ite_true] at h
    obtain ⟨s2, hs2, h⟩ := bind_eq_ok_iff.mp h
    have e2 := is_simple_refines hr hs2
    cases s2
    · exact nf (by simpa using h)
    · simp only [ite_true] at h
      rw [simple_le_refines hl hr h]
      exact ConLeche.Level.simpleLe_iff e1.symm e2.symm

/-- **`level::leq` refines `Level.leq`.** -/
theorem leq_refines' {l r : level.Level} (hl : LevelWF l) (hr : LevelWF r) {o : Bool}
    (h : level.leq l r = ok o) : ConLeche.Level.leq (absLevel l) (absLevel r) = o := by
  suffices o = true ↔ ∀ φ, eval φ (absLevel l) ≤ eval φ (absLevel r) by
    rw [Bool.eq_iff_iff, ConLeche.Level.leq_iff, this]
  rw [level.leq] at h
  obtain ⟨c, hc, h⟩ := bind_eq_ok_iff.mp h
  have ec := level_beq_exact' hl hr hc
  cases c
  · simp only [Bool.false_eq_true, ite_false] at h
    obtain ⟨fl, hfl, h⟩ := bind_eq_ok_iff.mp h
    obtain ⟨fr, hfr, h⟩ := bind_eq_ok_iff.mp h
    obtain ⟨c1, hc1, h⟩ := bind_eq_ok_iff.mp h
    obtain ⟨wl, el⟩ := flat_exact hl hfl
    obtain ⟨wr, er⟩ := flat_exact hr hfr
    have e1 := flat_le_from_refines wl wr hc1
    cases c1
    · simp only [Bool.false_eq_true, ite_false] at h
      exact leq_nf_iff hl hr h
    · simp only [ite_true, Result.ok.injEq] at h
      subst h
      refine ⟨fun _ φ => ?_, fun _ => rfl⟩
      have := ConLeche.Level.flatLe_sound e1.symm φ
      rwa [el, er] at this
  · simp only [ite_true, Result.ok.injEq] at h
    subst h
    have : absLevel l = absLevel r := by simpa using ec.symm
    exact ⟨fun _ φ => by rw [this], fun _ => rfl⟩

/-- The normal-form stage of `is_equiv`: sound, and complete up to syntactic
equality (two simple levels equal at every assignment are equal). -/
theorem is_equiv_nf_spec {l r : level.Level} (hl : LevelWF l) (hr : LevelWF r) {c : Bool}
    (h : level.is_equiv_nf l r = ok c) :
    (c = true → ∀ φ, eval φ (absLevel l) = eval φ (absLevel r)) ∧
    ((∀ φ, eval φ (absLevel l) = eval φ (absLevel r)) → absLevel l = absLevel r ∨ c = true) := by
  rw [level.is_equiv_nf] at h
  obtain ⟨z, hz, h⟩ := bind_eq_ok_iff.mp h
  have ez := is_zero_level_refines hr hz
  -- the canonical-form branch, shared by both `else`s
  have nf : (do
      let hm ← ron.hashmap.HashMap.new level.Level (alloc.vec.Vec level.Piece)
      let (a, memo) ← level.norm_go l none hm
      let (b2, _) ← level.norm_go r none memo
      let v ← level.nf_minimize a
      let v1 ← level.nf_minimize b2
      level.nf_canon_eq v v1) = ok c →
      (c = true ↔ ∀ φ, eval φ (absLevel l) = eval φ (absLevel r)) := by
    intro h
    obtain ⟨m0, h0, h⟩ := bind_eq_ok_iff.mp h
    obtain ⟨⟨a, memo⟩, ha, h⟩ := bind_eq_ok_iff.mp h
    obtain ⟨⟨b, memo'⟩, hb, h⟩ := bind_eq_ok_iff.mp h
    obtain ⟨⟨wa, oa, ea⟩, ⟨wb, ob, eb⟩⟩ := norm_go_pair hl hr h0 ha hb
    obtain ⟨ma, hma, h⟩ := bind_eq_ok_iff.mp h
    obtain ⟨mb, hmb, h⟩ := bind_eq_ok_iff.mp h
    rw [canon_eq_iff wa oa wb ob hma hmb h]
    exact ⟨fun H φ => by rw [← ea, ← eb, H], fun H φ => by rw [ea, eb, H]⟩
  cases z
  · simp only [Bool.false_eq_true, ite_false] at h
    obtain ⟨s1, hs1, h⟩ := bind_eq_ok_iff.mp h
    have e1 := is_simple_refines hl hs1
    cases s1
    · have := nf (by simpa using h)
      exact ⟨this.mp, fun H => .inr (this.mpr H)⟩
    · simp only [ite_true] at h
      obtain ⟨s2, hs2, h⟩ := bind_eq_ok_iff.mp h
      have e2 := is_simple_refines hr hs2
      cases s2
      · have := nf (by simpa using h)
        exact ⟨this.mp, fun H => .inr (this.mpr H)⟩
      · simp only [ite_true, Result.ok.injEq] at h
        subst h
        refine ⟨fun hf => ?_, fun H => Or.inl (ConLeche.Level.eq_of_simple e1.symm e2.symm H)⟩
        cases hf
  · simp only [ite_true] at h
    have hr0 : absLevel r = .zero := by simpa using ez.symm
    rw [is_always_zero_refines hl h, hr0]
    have := ConLeche.Level.isAlwaysZero_iff (s := absLevel l)
    refine ⟨fun H φ => by rw [this.mp H φ]; rfl, fun H => .inr (this.mpr fun φ => ?_)⟩
    rw [H φ]; rfl

/-- **`level::is_equiv` refines `Level.isEquiv`.** -/
theorem is_equiv_refines' {l r : level.Level} (hl : LevelWF l) (hr : LevelWF r) {o : Bool}
    (h : level.is_equiv l r = ok o) : ConLeche.Level.isEquiv (absLevel l) (absLevel r) = o := by
  suffices o = true ↔ ∀ φ, eval φ (absLevel l) = eval φ (absLevel r) by
    rw [Bool.eq_iff_iff, ConLeche.Level.isEquiv_iff, this]
  rw [level.is_equiv] at h
  obtain ⟨c, hc, h⟩ := bind_eq_ok_iff.mp h
  have ec := level_beq_exact' hl hr hc
  cases c
  · have hne : absLevel l ≠ absLevel r := by simpa using ec
    simp only [Bool.false_eq_true, ite_false] at h
    obtain ⟨fl, hfl, h⟩ := bind_eq_ok_iff.mp h
    obtain ⟨fr, hfr, h⟩ := bind_eq_ok_iff.mp h
    obtain ⟨c1, hc1, h⟩ := bind_eq_ok_iff.mp h
    obtain ⟨wl, el⟩ := flat_exact hl hfl
    obtain ⟨wr, er⟩ := flat_exact hr hfr
    cases c1
    · simp only [Bool.false_eq_true, ite_false] at h
      obtain ⟨hs, hc⟩ := is_equiv_nf_spec hl hr h
      exact ⟨hs, fun H => (hc H).resolve_left hne⟩
    · simp only [ite_true, Result.ok.injEq] at h
      subst h
      have e1 := flat_beq_from_sound wl wr hc1
      refine ⟨fun _ φ => ?_, fun _ => rfl⟩
      rw [← el, ← er, e1]
  · simp only [ite_true, Result.ok.injEq] at h
    subst h
    have : absLevel l = absLevel r := by simpa using ec.symm
    exact ⟨fun _ φ => by rw [this], fun _ => rfl⟩

/-! ## The task-#5 names -/

theorem leq_refines {l r : level.Level} {o : Bool} (hl : LevelWF l) (hr : LevelWF r) :
    level.leq l r = ok o → ConLeche.Level.leq (absLevel l) (absLevel r) = o :=
  leq_refines' hl hr

theorem is_equiv_refines {l r : level.Level} {o : Bool}
    (hl : LevelWF l) (hr : LevelWF r) :
    level.is_equiv l r = ok o → ConLeche.Level.isEquiv (absLevel l) (absLevel r) = o :=
  is_equiv_refines' hl hr

/-! ## Axiom census (DESIGN.md §5, the P3 gate) -/

/-- info: 'ConRon.Refine.Level.leq_refines' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms leq_refines

/-- info: 'ConRon.Refine.Level.is_equiv_refines' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms is_equiv_refines

end ConRon.Refine.Level
