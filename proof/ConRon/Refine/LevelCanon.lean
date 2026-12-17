/-
`ConRon.Refine.LevelCanon` -- domination and the canonical forms of the port's
normal forms (task #220, con-leche #678): `piece_le` is con-leche's `pieceLe`,
`norm_le` is con-leche's `listLe` of the abstracted lists, and comparing the
minimised normal forms as sets (`nf_minimize`, `nf_canon_eq`) decides equality
at every assignment for `NFOK` normal forms (con-leche's `minimize_ext`, on the
port's lists and set-guards).
-/
import ConRon.Refine.LevelCmpBase

open Aeneas Aeneas.Std Result
open ConRon.Generated ConRon.Generated.kernel

namespace ConRon.Refine.Level

open ConLeche.Level (Key pieceEval evalList Holds pieceLe listLe)

theorem piece_le_refines {a b : level.Piece} (ha : PieceWF a) (hb : PieceWF b) {c : Bool}
    (h : level.piece_le a b = ok c) : c = pieceLe (absKey a) a.k.val (absKey b) b.k.val := by
  obtain ⟨ga, va, ka⟩ := a
  obtain ⟨gb, vb, kb⟩ := b
  obtain ⟨hga, hva⟩ := ha
  obtain ⟨hgb, hvb⟩ := hb
  simp only at hga hva hgb hvb
  cases va with
  | none =>
    cases vb with
    | none =>
      simp only [level.piece_le] at h
      simp only [absKey, absOptName, pieceLe]
      split at h
      · rw [subset_names_refines hgb hga h]; simp [show ka.val ≤ kb.val by scalar_tac]
      · cases Result.ok_injective h; simp [show ¬ ka.val ≤ kb.val by scalar_tac]
    | some y =>
      simp only [level.piece_le, bind_eq_ok_iff] at h
      obtain ⟨i, hi, h⟩ := h
      have hiv := u64_add_one_val hi
      simp only [absKey, absOptName, pieceLe]
      split at h
      · obtain ⟨b1, hb1, h⟩ := bind_eq_ok_iff.mp h
        have hc1 := ConRon.Refine.Name.contains_refines hga (hvb y rfl) hb1
        have hk : ka.val ≤ kb.val + 1 := by scalar_tac
        rw [← hc1]
        cases b1
        · simp only [Bool.false_eq_true, ite_false, Result.ok.injEq] at h
          subst h; simp
        · simp only [ite_true] at h
          rw [subset_names_refines hgb hga h]; simp [hk]
      · cases Result.ok_injective h; simp [show ¬ ka.val ≤ kb.val + 1 by scalar_tac]
  | some x =>
    cases vb with
    | none =>
      simp only [level.piece_le, Result.ok.injEq] at h
      subst h; rfl
    | some y =>
      simp only [level.piece_le, bind_eq_ok_iff] at h
      obtain ⟨b1, hb1, h⟩ := h
      have hxy := ConRon.Refine.Name.name_beq_exact' (hva x rfl) (hvb y rfl) hb1
      have hb2 : (absName x == absName y) = b1 := by
        rw [hxy, Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff]
      simp only [absKey, absOptName, pieceLe]
      rw [hb2]
      cases b1
      · simp only [Bool.false_eq_true, ite_false, Result.ok.injEq] at h
        subst h; simp
      · simp only [ite_true] at h
        split at h
        · have := subset_names_cons_from_val hgb hga (hva x rfl) gb.length 0#usize
            (by scalar_tac) c h
          rw [this, ConLeche.Level.subsetNames]
          simp only [show ka.val ≤ kb.val by scalar_tac, decide_true, Bool.true_and]
          simp only [show (0#usize : Std.Usize).val = 0 from rfl, List.drop_zero]
          congr 1
          funext n
          rw [List.contains_cons]
        · cases Result.ok_injective h; simp [show ¬ ka.val ≤ kb.val by scalar_tac]

theorem any_le_from_val {t : level.Piece} {b : alloc.vec.Vec level.Piece}
    (ht : PieceWF t) (hb : NFWF b) :
    ∀ k (j : Std.Usize), b.length - j.val ≤ k → ∀ c,
      level.any_le_from t b j = ok c →
      c = (b.val.drop j.val).any (fun q => pieceLe (absKey t) t.k.val (absKey q) q.k.val) := by
  intro k
  induction k with
  | zero =>
    intro j hk c h
    rw [level.any_le_from.eq_def] at h; dsimp only at h
    split at h
    · cases Result.ok_injective h
      rw [List.drop_eq_nil_of_le (by scalar_tac)]; rfl
    · scalar_tac
  | succ k ih =>
    intro j hk c h
    rw [level.any_le_from.eq_def] at h; dsimp only at h
    split at h
    · cases Result.ok_injective h
      rw [List.drop_eq_nil_of_le (by scalar_tac)]; rfl
    · have hj : j.val < b.val.length := by scalar_tac
      have hmax : j.val + 1 ≤ Std.Usize.max := by have := b.slice.property; scalar_tac
      obtain ⟨j2, hj2, hj2v⟩ := usize_add_ok hmax
      obtain ⟨y, hy, hyv⟩ := WP.spec_imp_exists (alloc.vec.Vec.index_usize_spec b j hj)
      simp only [alloc.vec.Vec.index_slice_index, bind_eq_ok_iff, hy, bind_ok] at h
      obtain ⟨b1, hb1, h⟩ := h
      have hyWF : PieceWF y := by rw [hyv]; exact hb _ (List.getElem_mem hj)
      have hle := piece_le_refines ht hyWF hb1
      rw [List.drop_eq_getElem_cons hj]
      simp only [List.any_cons]
      rw [← hyv, ← hle]
      cases b1
      · simp only [Bool.false_eq_true, ite_false, hj2, bind_ok] at h
        have := ih j2 (by scalar_tac) c h
        rw [this, hj2v]; rfl
      · simp only [ite_true, Result.ok.injEq] at h
        subst h; rfl

theorem norm_le_from_val {a b : alloc.vec.Vec level.Piece} (ha : NFWF a) (hb : NFWF b) :
    ∀ k (i : Std.Usize), a.length - i.val ≤ k → ∀ c,
      level.norm_le_from a b i = ok c →
      c = (a.val.drop i.val).all
        (fun t => b.val.any (fun q => pieceLe (absKey t) t.k.val (absKey q) q.k.val)) := by
  intro k
  induction k with
  | zero =>
    intro i hk c h
    rw [level.norm_le_from.eq_def] at h; dsimp only at h
    split at h
    · cases Result.ok_injective h
      rw [List.drop_eq_nil_of_le (by scalar_tac)]; rfl
    · scalar_tac
  | succ k ih =>
    intro i hk c h
    rw [level.norm_le_from.eq_def] at h; dsimp only at h
    split at h
    · cases Result.ok_injective h
      rw [List.drop_eq_nil_of_le (by scalar_tac)]; rfl
    · have hi : i.val < a.val.length := by scalar_tac
      have hmax : i.val + 1 ≤ Std.Usize.max := by have := a.slice.property; scalar_tac
      obtain ⟨i2, hi2, hi2v⟩ := usize_add_ok hmax
      obtain ⟨y, hy, hyv⟩ := WP.spec_imp_exists (alloc.vec.Vec.index_usize_spec a i hi)
      simp only [alloc.vec.Vec.index_slice_index, bind_eq_ok_iff, hy, bind_ok] at h
      obtain ⟨b1, hb1, h⟩ := h
      have hyWF : PieceWF y := by rw [hyv]; exact ha _ (List.getElem_mem hi)
      have hany := any_le_from_val hyWF hb b.length 0#usize (by scalar_tac) b1 hb1
      simp only [List.drop_zero, show (0#usize : Std.Usize).val = 0 from rfl] at hany
      rw [List.drop_eq_getElem_cons hi]
      simp only [List.all_cons]
      rw [← hyv, ← hany]
      cases b1
      · simp only [Bool.false_eq_true, ite_false, Result.ok.injEq] at h
        subst h; rfl
      · simp only [ite_true, hi2, bind_ok] at h
        have := ih i2 (by scalar_tac) c h
        rw [this, hi2v]; rfl

theorem norm_le_refines {a b : alloc.vec.Vec level.Piece} (ha : NFWF a) (hb : NFWF b) {c : Bool}
    (h : level.norm_le a b = ok c) : c = listLe (absNF a) (absNF b) := by
  rw [level.norm_le] at h
  have := norm_le_from_val ha hb a.length 0#usize (by scalar_tac) c h
  rw [this, listLe, absNF, absNF]
  simp [absPiece, List.all_map, List.any_map, Function.comp_def]
/-- Mutually dominating pieces whose parameter is not in their guard have
`KeyEq` keys and the same offset. -/
theorem pieceLe_antisymmK {key key' : Key} {k k' : Nat}
    (hk : ∀ x, key.2 = some x → x ∉ key.1) (hk' : ∀ x, key'.2 = some x → x ∉ key'.1)
    (h1 : pieceLe key k key' k' = true) (h2 : pieceLe key' k' key k = true) :
    KeyEq key key' ∧ k = k' := by
  obtain ⟨g, _ | x⟩ := key <;> obtain ⟨h, _ | y⟩ := key' <;>
    simp only [pieceLe, Bool.and_eq_true, decide_eq_true_eq, ConLeche.Level.subsetNames_iff,
      List.contains_iff_mem, List.mem_cons, beq_iff_eq, Bool.false_eq_true] at h1 h2
  · obtain ⟨hkk, hs1⟩ := h1
    obtain ⟨hkk', hs2⟩ := h2
    exact ⟨⟨rfl, fun z => ⟨hs2 z, hs1 z⟩⟩, by omega⟩
  · obtain ⟨⟨rfl, hkk⟩, hs1⟩ := h1
    obtain ⟨⟨-, hkk'⟩, hs2⟩ := h2
    have hx := hk x rfl
    have hx' := hk' x rfl
    simp only at hx hx'
    refine ⟨⟨rfl, fun z => ⟨fun hz => ?_, fun hz => ?_⟩⟩, by omega⟩
    · rcases hs2 z hz with rfl | hz'
      · exact absurd hz hx
      · exact hz'
    · rcases hs1 z hz with rfl | hz'
      · exact absurd hz hx'
      · exact hz'

/-- Two pieces of an `NFOK` list at `KeyEq` keys are the same piece. -/
theorem NFOK.key_unique {L : List (Key × Nat)} (hL : NFOK L) {p q : Key × Nat}
    (hp : p ∈ L) (hq : q ∈ L) (h : KeyEq p.1 q.1) : p = q := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hp
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hq
  have hd := List.pairwise_iff_getElem.mp hL.distinct
  rcases Nat.lt_trichotomy i j with hij | rfl | hij
  · exact absurd h (hd i j hi hj hij)
  · rfl
  · exact absurd h.symm (hd j i hj hi hij)

theorem NFOK.nz {L : List (Key × Nat)} (hL : NFOK L) {p : Key × Nat} (hp : p ∈ L) :
    p.1.2 = none → p.2 ≠ 0 := hL.nozero p hp

theorem NFOK.ok {L : List (Key × Nat)} (hL : NFOK L) {p : Key × Nat} (hp : p ∈ L) :
    ∀ x, p.1.2 = some x → x ∉ p.1.1 := hL.keyok p hp

/-- The `i`th piece of `L` is dominated by no piece at another index. -/
def Undom (L : List (Key × Nat)) (i : Nat) : Prop :=
  ∀ (hi : i < L.length) j (hj : j < L.length), j ≠ i →
    pieceLe L[i].1 L[i].2 L[j].1 L[j].2 = false

/-- The piece `p` is dominated by no piece of `L` at another key. -/
def UndomK (L : List (Key × Nat)) (p : Key × Nat) : Prop :=
  ∀ q ∈ L, ¬ KeyEq q.1 p.1 → pieceLe p.1 p.2 q.1 q.2 = false

theorem undom_iff {L : List (Key × Nat)} (hL : NFOK L) {i : Nat} (hi : i < L.length) :
    Undom L i ↔ UndomK L L[i] := by
  have hd := List.pairwise_iff_getElem.mp hL.distinct
  constructor
  · intro H q hq hne
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hq
    refine H hi j hj fun e => ?_
    subst e; exact hne (KeyEq.refl _)
  · intro H _ j hj hne
    refine H _ (List.getElem_mem hj) fun hk => ?_
    rcases Nat.lt_or_gt_of_ne hne with hij | hij
    · exact hd j i hj hi hij hk
    · exact hd i j hi hj hij hk.symm

/-- Every piece of an `NFOK` list is dominated by an undominated one. -/
theorem exists_maxK {L : List (Key × Nat)} (hL : NFOK L) {p : Key × Nat} (hp : p ∈ L) :
    ∃ q ∈ L, UndomK L q ∧ pieceLe p.1 p.2 q.1 q.2 = true := by
  let above (p : Key × Nat) : Key × Nat → Bool :=
    fun q => !decide (KeyEq q.1 p.1) && pieceLe p.1 p.2 q.1 q.2
  suffices ∀ n p, p ∈ L → (L.filter (above p)).length < n →
      ∃ q ∈ L, UndomK L q ∧ pieceLe p.1 p.2 q.1 q.2 = true from
    this _ p hp (Nat.lt_succ_self _)
  intro n
  induction n with
  | zero => intro _ _ h; omega
  | succ n ih =>
    intro p hp hn
    by_cases hd : ∃ q ∈ L, ¬ KeyEq q.1 p.1 ∧ pieceLe p.1 p.2 q.1 q.2 = true
    · obtain ⟨q, hq, hne, hle⟩ := hd
      have hlt : (L.filter (above q)).length < (L.filter (above p)).length := by
        refine ConLeche.Level.length_filter_lt (fun r hr hP => ?_) q hq ?_ ?_
        · simp only [above, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not]
            at hP ⊢
          refine ⟨fun e => ?_, ConLeche.Level.pieceLe_trans (hL.nz hp) hle hP.2⟩
          have hrp := hL.key_unique hr hp e
          subst hrp
          exact hne (pieceLe_antisymmK (hL.ok hp) (hL.ok hq) hle hP.2).1.symm
        · simp [above, hne, hle]
        · simp [above, KeyEq.refl]
      obtain ⟨q2, hq2, hu, hle2⟩ := ih q hq (by omega)
      exact ⟨q2, hq2, hu, ConLeche.Level.pieceLe_trans (hL.nz hp) hle hle2⟩
    · refine ⟨p, hp, fun q hq hne => ?_, ConLeche.Level.pieceLe_refl _ _⟩
      cases hb : pieceLe p.1 p.2 q.1 q.2
      · rfl
      · exact absurd ⟨q, hq, hne, hb⟩ hd

/-- An undominated piece of `a` is, up to `KeyEq`, an undominated piece of `b`
when `a` and `b` have the same value everywhere. -/
theorem minimize_someK {La Lb : List (Key × Nat)} (hoa : NFOK La) (hob : NFOK Lb)
    (hab : ∀ φ, evalList φ La = evalList φ Lb) {p : Key × Nat} (hp : p ∈ La)
    (hu : UndomK La p) : ∃ q ∈ Lb, UndomK Lb q ∧ KeyEq q.1 p.1 ∧ q.2 = p.2 := by
  obtain ⟨q, hq, hle⟩ := ConLeche.Level.exists_pieceLe (hoa.nz hp) (b := Lb) fun φ => by
    rw [← hab]; exact ConLeche.Level.le_evalList_of_mem hp φ
  obtain ⟨q2, hq2, hu2, hle2⟩ := exists_maxK hob hq
  obtain ⟨q3, hq3, hle3⟩ := ConLeche.Level.exists_pieceLe (hob.nz hq2) (b := La) fun φ => by
    rw [hab]; exact ConLeche.Level.le_evalList_of_mem hq2 φ
  have h13 := ConLeche.Level.pieceLe_trans (hoa.nz hp)
    (ConLeche.Level.pieceLe_trans (hoa.nz hp) hle hle2) hle3
  have hkey : KeyEq q3.1 p.1 := by
    refine Classical.byContradiction fun hne => ?_
    rw [hu q3 hq3 hne] at h13; cases h13
  have e := hoa.key_unique hq3 hp hkey
  subst e
  obtain ⟨e1, e2⟩ := pieceLe_antisymmK (hob.ok hq2) (hoa.ok hp) hle3
    (ConLeche.Level.pieceLe_trans (hoa.nz hp) hle hle2)
  exact ⟨q2, hq2, hu2, e1, e2⟩

/-- If every undominated piece of `a` is, up to `KeyEq`, a piece of `b`, then
`a` is below `b` everywhere. -/
theorem evalList_le_of_undom {La Lb : List (Key × Nat)} (hoa : NFOK La)
    (h : ∀ p ∈ La, UndomK La p → ∃ q ∈ Lb, KeyEq q.1 p.1 ∧ q.2 = p.2) (φ : ConLeche.Name → Nat) :
    evalList φ La ≤ evalList φ Lb := by
  refine ConLeche.Level.evalList_le_iff.mpr fun p hp => ?_
  obtain ⟨p2, hp2, hu, hle⟩ := exists_maxK hoa hp
  obtain ⟨q, hq, hk, he⟩ := h p2 hp2 hu
  refine Nat.le_trans (ConLeche.Level.pieceLe_sound hle φ) ?_
  rw [← he, ← pieceEval_congr hk]
  exact ConLeche.Level.le_evalList_of_mem hq φ

/-- The abstract canonical-form theorem: the minimised lists agree as sets up
to `KeyEq` iff the lists have the same value everywhere. -/
theorem canon_abs {La Lb Ma Mb : List (Key × Nat)} (hoa : NFOK La) (hob : NFOK Lb)
    (hMa : ∀ p, p ∈ Ma ↔ p ∈ La ∧ UndomK La p) (hMb : ∀ p, p ∈ Mb ↔ p ∈ Lb ∧ UndomK Lb p) :
    ((∀ p ∈ Ma, ∃ q ∈ Mb, KeyEq q.1 p.1 ∧ q.2 = p.2) ∧
      (∀ p ∈ Mb, ∃ q ∈ Ma, KeyEq q.1 p.1 ∧ q.2 = p.2)) ↔
      ∀ φ, evalList φ La = evalList φ Lb := by
  constructor
  · rintro ⟨h1, h2⟩ φ
    refine Nat.le_antisymm (evalList_le_of_undom hoa (fun p hp hu => ?_) φ)
      (evalList_le_of_undom hob (fun p hp hu => ?_) φ)
    · obtain ⟨q, hq, hk⟩ := h1 p ((hMa p).mpr ⟨hp, hu⟩)
      exact ⟨q, ((hMb q).mp hq).1, hk⟩
    · obtain ⟨q, hq, hk⟩ := h2 p ((hMb p).mpr ⟨hp, hu⟩)
      exact ⟨q, ((hMa q).mp hq).1, hk⟩
  · intro hab
    refine ⟨fun p hp => ?_, fun p hp => ?_⟩
    · obtain ⟨hp, hu⟩ := (hMa p).mp hp
      obtain ⟨q, hq, hu2, hk⟩ := minimize_someK hoa hob hab hp hu
      exact ⟨q, (hMb q).mpr ⟨hq, hu2⟩, hk⟩
    · obtain ⟨hp, hu⟩ := (hMb p).mp hp
      obtain ⟨q, hq, hu2, hk⟩ := minimize_someK hob hoa (fun φ => (hab φ).symm) hp hu
      exact ⟨q, (hMa q).mpr ⟨hq, hu2⟩, hk⟩

theorem undominated_from_val {m : alloc.vec.Vec level.Piece} (hm : NFWF m) {i : Std.Usize}
    (hi : i.val < m.val.length) :
    ∀ k (j : Std.Usize), m.length - j.val ≤ k → ∀ c,
      level.undominated_from m i j = ok c →
      (c = true ↔ ∀ l (hl : l < m.val.length), j.val ≤ l → l ≠ i.val →
        pieceLe (absKey m.val[i.val]) m.val[i.val].k.val (absKey m.val[l]) m.val[l].k.val
          = false) := by
  intro k
  induction k with
  | zero =>
    intro j hk c h
    rw [level.undominated_from.eq_def] at h; dsimp only at h
    split at h
    · cases Result.ok_injective h
      simp only [true_iff]
      intro l hl hjl; scalar_tac
    · scalar_tac
  | succ k ih =>
    intro j hk c h
    rw [level.undominated_from.eq_def] at h; dsimp only at h
    split at h
    · cases Result.ok_injective h
      simp only [true_iff]
      intro l hl hjl; scalar_tac
    · have hj : j.val < m.val.length := by scalar_tac
      have hmax : j.val + 1 ≤ Std.Usize.max := by have := m.slice.property; scalar_tac
      obtain ⟨j2, hj2, hj2v⟩ := usize_add_ok hmax
      have step : ∀ (hn : (j.val ≠ i.val → pieceLe (absKey m.val[i.val]) m.val[i.val].k.val
          (absKey m.val[j.val]) m.val[j.val].k.val = false)),
          level.undominated_from m i j2 = ok c →
          (c = true ↔ ∀ l (hl : l < m.val.length), j.val ≤ l → l ≠ i.val →
            pieceLe (absKey m.val[i.val]) m.val[i.val].k.val (absKey m.val[l]) m.val[l].k.val
              = false) := by
        intro hn h
        rw [ih j2 (by scalar_tac) c h]
        constructor
        · intro H l hl hjl hli
          rcases Nat.eq_or_lt_of_le hjl with e | hlt
          · subst e; exact hn hli
          · exact H l hl (by scalar_tac) hli
        · intro H l hl hjl hli
          exact H l hl (by scalar_tac) hli
      split at h
      · rename_i hne
        have hne' : j.val ≠ i.val := by
          intro e
          have : j = i := by scalar_tac
          subst this; simp at hne
        obtain ⟨x, hx, hxv⟩ := WP.spec_imp_exists (alloc.vec.Vec.index_usize_spec m i hi)
        obtain ⟨y, hy, hyv⟩ := WP.spec_imp_exists (alloc.vec.Vec.index_usize_spec m j hj)
        simp only [alloc.vec.Vec.index_slice_index, bind_eq_ok_iff, hx, hy, bind_ok] at h
        obtain ⟨b1, hb1, h⟩ := h
        have hxWF : PieceWF x := by rw [hxv]; exact hm _ (List.getElem_mem hi)
        have hyWF : PieceWF y := by rw [hyv]; exact hm _ (List.getElem_mem hj)
        have hle := piece_le_refines hxWF hyWF hb1
        rw [hxv, hyv] at hle
        cases b1
        · simp only [Bool.false_eq_true, ite_false, hj2, bind_ok] at h
          exact step (fun _ => hle.symm) h
        · simp only [ite_true, Result.ok.injEq] at h
          subst h
          simp only [Bool.false_eq_true, false_iff, not_forall]
          exact ⟨j.val, hj, Nat.le_refl _, hne', by rw [← hle]; simp⟩
      · rename_i heq
        have he : j.val = i.val := by
          simp only [bne_iff_ne, ne_eq, Decidable.not_not] at heq; scalar_tac
        simp only [hj2, bind_ok] at h
        exact step (fun h => absurd he h) h

theorem undominated_val {m : alloc.vec.Vec level.Piece} (hm : NFWF m) {i : Std.Usize}
    (hi : i.val < m.val.length) {c : Bool} (h : level.undominated_from m i 0#usize = ok c) :
    c = true ↔ Undom (absNF m) i.val := by
  rw [undominated_from_val hm hi m.length 0#usize (by scalar_tac) c h]
  simp only [Undom, absNF, List.getElem_map, List.length_map, absPiece]
  constructor
  · intro H _ j hj hne; exact H j hj (Nat.zero_le _) hne
  · intro H j hj _ hne; exact H hi j hj hne

theorem nf_minimize_from_val {m : alloc.vec.Vec level.Piece} (hm : NFWF m) :
    ∀ k (i : Std.Usize), m.length - i.val ≤ k → ∀ acc w,
      level.nf_minimize_from m i acc = ok w →
      ∀ p, p ∈ w.val ↔ p ∈ acc.val ∨
        ∃ l, ∃ hl : l < m.val.length, i.val ≤ l ∧ Undom (absNF m) l ∧ m.val[l] = p := by
  intro k
  induction k with
  | zero =>
    intro i hk acc w h p
    rw [level.nf_minimize_from.eq_def] at h; dsimp only at h
    split at h
    · cases Result.ok_injective h
      constructor
      · exact .inl
      · rintro (h | ⟨l, hl, hil, -⟩)
        · exact h
        · scalar_tac
    · scalar_tac
  | succ k ih =>
    intro i hk acc w h p
    rw [level.nf_minimize_from.eq_def] at h; dsimp only at h
    split at h
    · cases Result.ok_injective h
      constructor
      · exact .inl
      · rintro (h | ⟨l, hl, hil, -⟩)
        · exact h
        · scalar_tac
    · have hi : i.val < m.val.length := by scalar_tac
      have hmax : i.val + 1 ≤ Std.Usize.max := by have := m.slice.property; scalar_tac
      obtain ⟨i2, hi2, hi2v⟩ := usize_add_ok hmax
      obtain ⟨b, hb, h⟩ := bind_eq_ok_iff.mp h
      have hu := undominated_val hm hi hb
      have shift : ∀ (P : Prop), (P ↔ Undom (absNF m) i.val ∧ m.val[i.val] = p) →
          ((∃ l, ∃ hl : l < m.val.length, i2.val ≤ l ∧ Undom (absNF m) l ∧ m.val[l] = p) ∨ P ↔
          ∃ l, ∃ hl : l < m.val.length, i.val ≤ l ∧ Undom (absNF m) l ∧ m.val[l] = p) := by
        intro P hP
        rw [hP]
        constructor
        · rintro (⟨l, hl, hil, hu, he⟩ | ⟨hu, he⟩)
          · exact ⟨l, hl, by scalar_tac, hu, he⟩
          · exact ⟨i.val, hi, Nat.le_refl _, hu, he⟩
        · rintro ⟨l, hl, hil, hu, he⟩
          rcases Nat.eq_or_lt_of_le hil with e | hlt
          · subst e; exact .inr ⟨hu, he⟩
          · exact .inl ⟨l, hl, by scalar_tac, hu, he⟩
      cases b
      · simp only [Bool.false_eq_true, ite_false, hi2, bind_ok] at h
        rw [ih i2 (by scalar_tac) acc w h p, ← shift False (by simp at hu; simp [hu])]
        simp
      · simp only [ite_true] at h
        obtain ⟨y, hy, hyv⟩ := WP.spec_imp_exists (alloc.vec.Vec.index_usize_spec m i hi)
        simp only [alloc.vec.Vec.index_slice_index, bind_eq_ok_iff, hy, bind_ok, hi2] at h
        obtain ⟨q, hq, a1, ha1, h⟩ := h
        have hq := piece_dup_eq hq
        subst hq
        rw [ih i2 (by scalar_tac) a1 w h p, vec_push_val ha1, ← shift (q = p)
          (by simp only [true_iff] at hu; simp [hu, hyv])]
        simp only [List.mem_append, List.mem_singleton]
        constructor
        · rintro ((h | h) | h)
          · exact .inl h
          · exact .inr (.inr h.symm)
          · exact .inr (.inl h)
        · rintro (h | h | h)
          · exact .inl (.inl h)
          · exact .inr h
          · exact .inl (.inr h.symm)

theorem nf_minimize_mem {m w : alloc.vec.Vec level.Piece} (hm : NFWF m)
    (h : level.nf_minimize m = ok w) (p : level.Piece) :
    p ∈ w.val ↔ ∃ l, ∃ hl : l < m.val.length, Undom (absNF m) l ∧ m.val[l] = p := by
  rw [level.nf_minimize] at h
  rw [nf_minimize_from_val hm m.length 0#usize (by scalar_tac) _ w h p]
  simp

theorem nf_has_from_val {b : alloc.vec.Vec level.Piece} {p : level.Piece} (hb : NFWF b)
    (hp : PieceWF p) :
    ∀ k (j : Std.Usize), b.length - j.val ≤ k → ∀ c,
      level.nf_has_from b p j = ok c →
      (c = true ↔ ∃ q ∈ b.val.drop j.val, KeyEq (absKey q) (absKey p) ∧ q.k.val = p.k.val) := by
  intro k
  induction k with
  | zero =>
    intro j hk c h
    rw [level.nf_has_from.eq_def] at h; dsimp only at h
    split at h
    · cases Result.ok_injective h
      rw [List.drop_eq_nil_of_le (by scalar_tac)]; simp
    · scalar_tac
  | succ k ih =>
    intro j hk c h
    rw [level.nf_has_from.eq_def] at h; dsimp only at h
    split at h
    · cases Result.ok_injective h
      rw [List.drop_eq_nil_of_le (by scalar_tac)]; simp
    · have hj : j.val < b.val.length := by scalar_tac
      have hmax : j.val + 1 ≤ Std.Usize.max := by have := b.slice.property; scalar_tac
      obtain ⟨j2, hj2, hj2v⟩ := usize_add_ok hmax
      obtain ⟨y, hy, hyv⟩ := WP.spec_imp_exists (alloc.vec.Vec.index_usize_spec b j hj)
      simp only [alloc.vec.Vec.index_slice_index, bind_eq_ok_iff, hy, bind_ok] at h
      obtain ⟨b1, hb1, h⟩ := h
      have hyWF : PieceWF y := by rw [hyv]; exact hb _ (List.getElem_mem hj)
      have hk := key_eq_refines hyWF hp.1 hp.2 hb1
      rw [List.drop_eq_getElem_cons hj, ← hyv]
      simp only [List.mem_cons, exists_eq_or_imp]
      have rest : level.nf_has_from b p j2 = ok c →
          (c = true ↔ ∃ q ∈ b.val.drop (j.val + 1), KeyEq (absKey q) (absKey p) ∧
            q.k.val = p.k.val) := by
        intro h; rw [← hj2v]; exact ih j2 (by scalar_tac) c h
      cases b1
      · simp only [Bool.false_eq_true, ite_false, hj2, bind_ok] at h
        have hne : ¬ KeyEq (absKey y) (absKey p) := fun H => by
          have := hk.mpr H; cases this
        rw [rest h]; simp [hne]
      · simp only [ite_true] at h
        have he : KeyEq (absKey y) (absKey p) := hk.mp rfl
        split at h
        · rename_i hkk
          cases Result.ok_injective h
          simp [he, hkk]
        · rename_i hkk
          simp only [hj2, bind_ok] at h
          have : y.k.val ≠ p.k.val := fun e => hkk (by scalar_tac)
          rw [rest h]; simp [this]

theorem nf_all_in_from_val {a b : alloc.vec.Vec level.Piece} (ha : NFWF a) (hb : NFWF b) :
    ∀ k (i : Std.Usize), a.length - i.val ≤ k → ∀ c,
      level.nf_all_in_from a b i = ok c →
      (c = true ↔ ∀ p ∈ a.val.drop i.val,
        ∃ q ∈ b.val, KeyEq (absKey q) (absKey p) ∧ q.k.val = p.k.val) := by
  intro k
  induction k with
  | zero =>
    intro i hk c h
    rw [level.nf_all_in_from.eq_def] at h; dsimp only at h
    split at h
    · cases Result.ok_injective h
      rw [List.drop_eq_nil_of_le (by scalar_tac)]; simp
    · scalar_tac
  | succ k ih =>
    intro i hk c h
    rw [level.nf_all_in_from.eq_def] at h; dsimp only at h
    split at h
    · cases Result.ok_injective h
      rw [List.drop_eq_nil_of_le (by scalar_tac)]; simp
    · have hi : i.val < a.val.length := by scalar_tac
      have hmax : i.val + 1 ≤ Std.Usize.max := by have := a.slice.property; scalar_tac
      obtain ⟨i2, hi2, hi2v⟩ := usize_add_ok hmax
      obtain ⟨y, hy, hyv⟩ := WP.spec_imp_exists (alloc.vec.Vec.index_usize_spec a i hi)
      simp only [alloc.vec.Vec.index_slice_index, bind_eq_ok_iff, hy, bind_ok] at h
      obtain ⟨b1, hb1, h⟩ := h
      have hyWF : PieceWF y := by rw [hyv]; exact ha _ (List.getElem_mem hi)
      have hhas := nf_has_from_val hb hyWF b.length 0#usize (by scalar_tac) b1 hb1
      simp only [List.drop_zero, show (0#usize : Std.Usize).val = 0 from rfl] at hhas
      rw [List.drop_eq_getElem_cons hi, ← hyv]
      simp only [List.mem_cons, forall_eq_or_imp]
      cases b1
      · simp only [Bool.false_eq_true, ite_false, Result.ok.injEq] at h
        subst h
        simp only [Bool.false_eq_true, false_iff, not_and]
        intro H; exact absurd (hhas.mpr H) (by simp)
      · simp only [ite_true, hi2, bind_ok] at h
        rw [ih i2 (by scalar_tac) c h, hi2v]
        simp only [iff_and_self]
        intro _; exact hhas.mp rfl

theorem nf_all_in_val {a b : alloc.vec.Vec level.Piece} (ha : NFWF a) (hb : NFWF b) {c : Bool}
    (h : level.nf_all_in_from a b 0#usize = ok c) :
    c = true ↔ ∀ p ∈ absNF a, ∃ q ∈ absNF b, KeyEq q.1 p.1 ∧ q.2 = p.2 := by
  rw [nf_all_in_from_val ha hb a.length 0#usize (by scalar_tac) c h]
  simp [absNF, absPiece]

theorem nf_minimize_abs {m w : alloc.vec.Vec level.Piece} (hm : NFWF m) (ho : NFOK (absNF m))
    (h : level.nf_minimize m = ok w) :
    NFWF w ∧ ∀ p, p ∈ absNF w ↔ p ∈ absNF m ∧ UndomK (absNF m) p := by
  have hmem := nf_minimize_mem hm h
  refine ⟨fun p hp => ?_, fun p => ?_⟩
  · obtain ⟨l, hl, -, rfl⟩ := (hmem p).mp hp
    exact hm _ (List.getElem_mem hl)
  · constructor
    · intro hp
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
      obtain ⟨l, hl, hu, rfl⟩ := (hmem q).mp hq
      have hl' : l < (absNF m).length := by simp [absNF, hl]
      have e : (absNF m)[l] = absPiece m.val[l] := by simp [absNF]
      rw [← e]
      exact ⟨List.getElem_mem hl', (undom_iff ho hl').mp hu⟩
    · rintro ⟨hp, hu⟩
      obtain ⟨l, hl', rfl⟩ := List.getElem_of_mem hp
      have hl : l < m.val.length := by simpa [absNF] using hl'
      have e : (absNF m)[l] = absPiece m.val[l] := by simp [absNF]
      rw [e]
      exact List.mem_map_of_mem ((hmem _).mpr ⟨l, hl, (undom_iff ho hl').mpr hu, rfl⟩)

/-- **The canonical forms decide equality.** -/
theorem canon_eq_iff {a b ma mb : alloc.vec.Vec level.Piece} (ha : NFWF a) (hoa : NFOK (absNF a))
    (hb : NFWF b) (hob : NFOK (absNF b)) (hma : level.nf_minimize a = ok ma)
    (hmb : level.nf_minimize b = ok mb) {c : Bool} (h : level.nf_canon_eq ma mb = ok c) :
    c = true ↔ ∀ φ, evalList φ (absNF a) = evalList φ (absNF b) := by
  obtain ⟨hwa, hMa⟩ := nf_minimize_abs ha hoa hma
  obtain ⟨hwb, hMb⟩ := nf_minimize_abs hb hob hmb
  rw [← canon_abs hoa hob hMa hMb]
  rw [level.nf_canon_eq] at h
  obtain ⟨b1, hb1, h⟩ := bind_eq_ok_iff.mp h
  have e1 := nf_all_in_val hwa hwb hb1
  cases b1
  · simp only [Bool.false_eq_true, ite_false, Result.ok.injEq] at h
    subst h
    simp only [Bool.false_eq_true, false_iff, not_and]
    intro H; exact absurd (e1.mpr H) (by simp)
  · simp only [ite_true] at h
    rw [nf_all_in_val hwb hwa h]
    exact ⟨fun H => ⟨e1.mp rfl, H⟩, fun H => H.2⟩

end ConRon.Refine.Level
