/-
`ConRon.Refine.LevelNF` -- the port's normal form is exact (task #220,
con-leche #678): every operation of `level::norm_go` keeps `NFOK` and computes
con-leche's value (`evalList`), and so does `norm_go`, under the memo's
invariant `MemoInv`.
-/
import ConRon.Refine.LevelCmpBase

open Aeneas Aeneas.Std Result
open ConRon.Generated ConRon.Generated.kernel

namespace ConRon.Refine.Level

open ConLeche.Level (Key pieceEval evalList Holds pieceLe listLe)

/-- What `norm_go l pre` computes: `l`, or `imax u l` where `pre` is the
normal form of `u`. -/
def preEvalL (φ : ConLeche.Name → Nat) : Option (List (Key × Nat)) → ConLeche.Level → Nat
  | none, l => ConLeche.Level.eval φ l
  | some a, l => if ConLeche.Level.eval φ l = 0 then 0 else Max.max (evalList φ a) (ConLeche.Level.eval φ l)


/-! ## Lists of pieces -/

instance : Inhabited level.Piece := ⟨⟨alloc.vec.Vec.new _, none, 0#u64⟩⟩

theorem evalList_le_iff_get {φ : ConLeche.Name → Nat} {n : Nat} {L : List (Key × Nat)} :
    evalList φ L ≤ n ↔ ∀ i (h : i < L.length), pieceEval φ L[i].1 L[i].2 ≤ n := by
  rw [ConLeche.Level.evalList_le_iff]
  constructor
  · intro H i h; exact H _ (List.getElem_mem h)
  · intro H q hq
    obtain ⟨i, h, rfl⟩ := List.mem_iff_getElem.mp hq
    exact H i h

theorem evalList_append (φ : ConLeche.Name → Nat) (a b : List (Key × Nat)) :
    evalList φ (a ++ b) = Max.max (evalList φ a) (evalList φ b) := by
  induction a with
  | nil => simp [ConLeche.Level.evalList]
  | cons q qs ih => simp only [List.cons_append, ConLeche.Level.evalList, ih]; omega

theorem evalList_drop (φ : ConLeche.Name → Nat) {L : List (Key × Nat)} {i : Nat}
    (h : i < L.length) :
    evalList φ (L.drop i) = Max.max (pieceEval φ L[i].1 L[i].2) (evalList φ (L.drop (i + 1))) := by
  rw [List.drop_eq_getElem_cons h]; rfl

/-- A piece the port may add to a normal form: not a constant `0`, its
parameter not in its guard. -/
def PieceOK (q : Key × Nat) : Prop := (q.1.2 = none → q.2 ≠ 0) ∧ ∀ x, q.1.2 = some x → x ∉ q.1.1

theorem NFOK.nil : NFOK [] := ⟨by simp, by simp, List.Pairwise.nil⟩

theorem NFOK.pieceOK {L : List (Key × Nat)} (h : NFOK L) {q : Key × Nat} (hq : q ∈ L) :
    PieceOK q := ⟨h.nozero q hq, h.keyok q hq⟩

/-! ## `nf_find_from` and `nf_insert_max` -/

theorem nf_find_from_spec {m : alloc.vec.Vec level.Piece} {p : level.Piece} (hm : NFWF m)
    (hp : PieceWF p) :
    ∀ k (i : Std.Usize), m.length - i.val ≤ k → ∀ j, level.nf_find_from m p i = ok j →
      (j.val < m.val.length → KeyEq (absPiece m.val[j.val]!).1 (absKey p)) ∧
      (m.val.length ≤ j.val → ∀ q ∈ (absNF m).drop i.val, ¬ KeyEq q.1 (absKey p)) := by
  intro k
  induction k with
  | zero =>
    intro i hk j h
    rw [level.nf_find_from.eq_def] at h; dsimp only at h
    split at h
    · cases Result.ok_injective h
      refine ⟨fun h => by scalar_tac, fun _ q hq => ?_⟩
      rw [absNF, ← List.map_drop, List.drop_eq_nil_of_le (by scalar_tac)] at hq; cases hq
    · scalar_tac
  | succ k ih =>
    intro i hk j h
    rw [level.nf_find_from.eq_def] at h; dsimp only at h
    split at h
    · cases Result.ok_injective h
      refine ⟨fun h => by scalar_tac, fun _ q hq => ?_⟩
      rw [absNF, ← List.map_drop, List.drop_eq_nil_of_le (by scalar_tac)] at hq; cases hq
    · have hb : i.val < m.val.length := by scalar_tac
      have hmax : i.val + 1 ≤ Std.Usize.max := by have := m.slice.property; scalar_tac
      obtain ⟨i2, hi2, hi2v⟩ := usize_add_ok hmax
      obtain ⟨y, hy, hyv⟩ := WP.spec_imp_exists (alloc.vec.Vec.index_usize_spec m i hb)
      simp only [alloc.vec.Vec.index_slice_index, bind_eq_ok_iff, hy, bind_ok] at h
      obtain ⟨b, hb', h⟩ := h
      have hyWF : PieceWF y := by rw [hyv]; exact hm _ (List.getElem_mem hb)
      have e := key_eq_refines hyWF hp.1 hp.2 hb'
      have hyabs : absPiece m.val[i.val]! = absPiece y := by
        rw [hyv, getElem!_pos m.val i.val hb]
      cases b
      · simp only [Bool.false_eq_true, ite_false, hi2, bind_ok] at h
        obtain ⟨h1, h2⟩ := ih i2 (by scalar_tac) j h
        refine ⟨h1, fun hj q hq => ?_⟩
        rw [absNF, ← List.map_drop, List.drop_eq_getElem_cons hb, List.map_cons] at hq
        rcases List.mem_cons.mp hq with rfl | hq
        · intro hk; rw [← hyv] at hk; exact absurd (e.mpr hk) Bool.false_ne_true
        · exact h2 hj q (by rw [hi2v, absNF, ← List.map_drop]; exact hq)
      · simp only [ite_true, Result.ok.injEq] at h
        subst h
        refine ⟨fun _ => ?_, fun h => by scalar_tac⟩
        rw [hyabs]; exact e.mp rfl

/-- Insert into the piece list at the key: the larger offset at an equal
key, else a new piece. -/
theorem nf_insert_max_spec {m w : alloc.vec.Vec level.Piece} {p : level.Piece} (hm : NFWF m)
    (ho : NFOK (absNF m)) (hp : PieceWF p) (hpo : PieceOK (absPiece p))
    (h : level.nf_insert_max m p = ok w) :
    NFWF w ∧ NFOK (absNF w) ∧
      ∀ φ, evalList φ (absNF w) = Max.max (evalList φ (absNF m)) (pieceEval φ (absKey p) p.k.val) := by
  rw [level.nf_insert_max] at h
  obtain ⟨j, hj, h⟩ := bind_eq_ok_iff.mp h
  obtain ⟨hfound, hnot⟩ := nf_find_from_spec hm hp m.length 0#usize (by scalar_tac) j hj
  dsimp only at h
  split at h
  · have hjl : j.val < m.val.length := by scalar_tac
    obtain ⟨y, hy, hyv⟩ := WP.spec_imp_exists (alloc.vec.Vec.index_usize_spec m j hjl)
    simp only [alloc.vec.Vec.index_slice_index, hy, bind_ok] at h
    have hyj : m.val[j.val]! = y := by rw [hyv, getElem!_pos m.val j.val hjl]
    have hke : KeyEq (absKey y) (absKey p) := by have := hfound hjl; rw [hyj] at this; exact this
    have hyWF : PieceWF y := by rw [hyv]; exact hm _ (List.getElem_mem hjl)
    have hjl' : j.val < (absNF m).length := by simp [absNF, hjl]
    have hyabs : (absNF m)[j.val]'hjl' = absPiece y := by
      subst hyv; simp only [absNF, List.getElem_map]
    -- the value at the key, before and after
    have hval : ∀ φ, pieceEval φ (absKey y) (Max.max y.k.val p.k.val)
        = Max.max (pieceEval φ (absKey y) y.k.val) (pieceEval φ (absKey p) p.k.val) := by
      intro φ
      rw [show Max.max y.k.val p.k.val = Nat.max y.k.val p.k.val from rfl,
        ConLeche.Level.pieceEval_max, pieceEval_congr hke p.k.val]
    have hyle : ∀ φ, pieceEval φ (absKey y) y.k.val ≤ evalList φ (absNF m) := by
      intro φ
      have := ConLeche.Level.le_evalList_of_mem (List.getElem_mem hjl') φ
      rwa [hyabs] at this
    by_cases hlt : y.k < p.k
    · simp only [hlt, ↓reduceIte] at h
      obtain ⟨⟨p2, back⟩, hmut, h⟩ := bind_eq_ok_iff.mp h
      simp only [uncurry_apply_pair] at h
      obtain ⟨-, hp2, hback⟩ := ConRon.Refine.HashMap.vec_index_mut_eq hmut
      cases Result.ok_injective h
      subst hback
      have hp2y : p2 = y := by rw [hp2, hyj]
      subst hp2y
      have hltv : p2.k.val < p.k.val := hlt
      have hw : absNF (alloc.vec.Vec.set m j { p2 with k := p.k })
          = (absNF m).set j.val (absKey p2, p.k.val) := by
        rw [absNF, alloc.vec.Vec.set_val_eq, List.map_set]; rfl
      have hkmax : p.k.val = Max.max p2.k.val p.k.val := (Nat.max_eq_right (Nat.le_of_lt hltv)).symm
      refine ⟨?_, ?_, fun φ => ?_⟩
      · intro q hq
        rw [alloc.vec.Vec.set_val_eq] at hq
        rcases List.mem_or_eq_of_mem_set hq with hq | rfl
        · exact hm q hq
        · exact hyWF
      · rw [hw]
        refine ⟨fun q hq hn => ?_, fun q hq x hx => ?_, ?_⟩
        · rcases List.mem_or_eq_of_mem_set hq with hq | rfl
          · exact ho.nozero q hq hn
          · simp only; omega
        · rcases List.mem_or_eq_of_mem_set hq with hq | rfl
          · exact ho.keyok q hq x hx
          · have := ho.keyok _ (List.getElem_mem hjl')
            rw [hyabs] at this
            exact this x hx
        · have hd := ho.distinct
          rw [← List.pairwise_map (R := fun a b => ¬ KeyEq a b)] at hd ⊢
          have : ((absNF m).set j.val (absKey p2, p.k.val)).map Prod.fst = (absNF m).map Prod.fst := by
            apply List.ext_getElem (by simp)
            intro i h1 h2
            simp only [List.getElem_map, List.getElem_set]
            split
            · next hij => subst hij; rw [hyabs]; rfl
            · rfl
          rw [this]; exact hd
      · rw [hw]
        refine ConLeche.Level.eq_of_le_iff fun n => ?_
        rw [evalList_le_iff_get, Nat.max_le, evalList_le_iff_get]
        constructor
        · intro H
          refine ⟨fun i hi => ?_, ?_⟩
          · by_cases hij : i = j.val
            · subst hij
              have := H j.val (by simpa using hi)
              simp only [List.getElem_set_self] at this
              rw [hyabs]; rw [hkmax, hval] at this; exact (Nat.max_le.mp this).1
            · have := H i (by simpa using hi)
              rwa [List.getElem_set_ne (Ne.symm hij)] at this
          · have := H j.val (by simpa using hjl')
            simp only [List.getElem_set_self] at this
            rw [hkmax, hval] at this; exact (Nat.max_le.mp this).2
        · intro ⟨H1, H2⟩ i hi
          by_cases hij : i = j.val
          · subst hij
            simp only [List.getElem_set_self]
            rw [hkmax, hval]
            have := H1 j.val hjl'
            rw [hyabs] at this
            exact Nat.max_le.mpr ⟨this, H2⟩
          · rw [List.getElem_set_ne (Ne.symm hij)]
            exact H1 i (by simpa using hi)
    · simp only [hlt, ↓reduceIte] at h
      cases Result.ok_injective h
      have hkle : p.k.val ≤ y.k.val := Nat.le_of_not_lt hlt
      refine ⟨hm, ho, fun φ => ?_⟩
      have hle : pieceEval φ (absKey p) p.k.val ≤ evalList φ (absNF m) := by
        have := hval φ
        rw [Nat.max_eq_left hkle] at this
        have h2 := hyle φ
        omega
      omega
  · have hv := vec_push_val h
    have hjge : m.val.length ≤ j.val := by scalar_tac
    have hn : ∀ q ∈ absNF m, ¬ KeyEq q.1 (absKey p) := fun q hq => hnot hjge q (by simpa using hq)
    have hw : absNF w = absNF m ++ [absPiece p] := by simp [absNF, hv]
    refine ⟨?_, ?_, fun φ => ?_⟩
    · intro q hq; rw [hv] at hq
      rcases List.mem_append.mp hq with hq | hq
      · exact hm q hq
      · simp at hq; subst hq; exact hp
    · rw [hw]
      refine ⟨fun q hq hn' => ?_, fun q hq x hx => ?_, ?_⟩
      · rcases List.mem_append.mp hq with hq | hq
        · exact ho.nozero q hq hn'
        · simp at hq; subst hq; exact hpo.1 hn'
      · rcases List.mem_append.mp hq with hq | hq
        · exact ho.keyok q hq x hx
        · simp at hq; subst hq; exact hpo.2 x hx
      · refine List.pairwise_append.mpr ⟨ho.distinct, List.pairwise_singleton _ _, ?_⟩
        intro a ha b hb
        simp at hb; subst hb
        exact hn a ha
    · rw [hw, evalList_append]
      simp [ConLeche.Level.evalList, absPiece]

/-! ## `nf_union`, `nf_shift` -/

theorem nf_union_from_spec {b : alloc.vec.Vec level.Piece} (hb : NFWF b) (hob : NFOK (absNF b)) :
    ∀ k (i : Std.Usize) (acc w : alloc.vec.Vec level.Piece), b.length - i.val ≤ k →
      NFWF acc → NFOK (absNF acc) → level.nf_union_from acc b i = ok w →
      NFWF w ∧ NFOK (absNF w) ∧
        ∀ φ, evalList φ (absNF w) = Max.max (evalList φ (absNF acc)) (evalList φ ((absNF b).drop i.val)) := by
  intro k
  induction k with
  | zero =>
    intro i acc w hk ha hoa h
    rw [level.nf_union_from.eq_def] at h; dsimp only at h
    split at h
    · cases Result.ok_injective h
      refine ⟨ha, hoa, fun φ => ?_⟩
      rw [List.drop_eq_nil_of_le (by simp only [absNF, List.length_map]; scalar_tac)]
      simp [ConLeche.Level.evalList]
    · scalar_tac
  | succ k ih =>
    intro i acc w hk ha hoa h
    rw [level.nf_union_from.eq_def] at h; dsimp only at h
    split at h
    · cases Result.ok_injective h
      refine ⟨ha, hoa, fun φ => ?_⟩
      rw [List.drop_eq_nil_of_le (by simp only [absNF, List.length_map]; scalar_tac)]
      simp [ConLeche.Level.evalList]
    · have hbi : i.val < b.val.length := by scalar_tac
      have hmax : i.val + 1 ≤ Std.Usize.max := by have := b.slice.property; scalar_tac
      obtain ⟨i2, hi2, hi2v⟩ := usize_add_ok hmax
      obtain ⟨y, hy, hyv⟩ := WP.spec_imp_exists (alloc.vec.Vec.index_usize_spec b i hbi)
      simp only [alloc.vec.Vec.index_slice_index, hy, hi2, bind_ok, bind_eq_ok_iff] at h
      obtain ⟨y1, hy1, a1, ha1, h⟩ := h
      cases piece_dup_eq hy1
      have hyWF : PieceWF y := by rw [hyv]; exact hb _ (List.getElem_mem hbi)
      have hbi' : i.val < (absNF b).length := by simp [absNF, hbi]
      have hyabs : (absNF b)[i.val]'hbi' = absPiece y := by
        subst hyv; simp only [absNF, List.getElem_map]
      have hyo : PieceOK (absPiece y) := by rw [← hyabs]; exact hob.pieceOK (List.getElem_mem _)
      obtain ⟨w1, o1, e1⟩ := nf_insert_max_spec ha hoa hyWF hyo ha1
      obtain ⟨w2, o2, e2⟩ := ih i2 a1 w (by scalar_tac) w1 o1 h
      refine ⟨w2, o2, fun φ => ?_⟩
      rw [e2, e1, hi2v, evalList_drop φ hbi', hyabs]
      simp only [absPiece]
      omega

theorem nf_union_spec {a b w : alloc.vec.Vec level.Piece} (ha : NFWF a) (hoa : NFOK (absNF a))
    (hb : NFWF b) (hob : NFOK (absNF b)) (h : level.nf_union a b = ok w) :
    NFWF w ∧ NFOK (absNF w) ∧
      ∀ φ, evalList φ (absNF w) = Max.max (evalList φ (absNF a)) (evalList φ (absNF b)) := by
  rw [level.nf_union] at h
  have := nf_union_from_spec hb hob b.length 0#usize a w (by scalar_tac) ha hoa h
  simpa using this

/-- `nf_add_from`: the offsets from `i` on, `+ s`. -/
theorem nf_add_from_spec {s : Std.U64} :
    ∀ k (i : Std.Usize) (m w : alloc.vec.Vec level.Piece), m.length - i.val ≤ k →
      level.nf_add_from m s i = ok w →
      w.val.length = m.val.length ∧
      ∀ j (hj : j < m.val.length), ∃ hw : j < w.val.length,
        (w.val[j]).guard = (m.val[j]).guard ∧ (w.val[j]).var = (m.val[j]).var ∧
        (w.val[j]).k.val = (m.val[j]).k.val + (if j < i.val then 0 else s.val) := by
  intro k
  induction k with
  | zero =>
    intro i m w hk h
    rw [level.nf_add_from.eq_def] at h; dsimp only at h
    split at h
    · cases Result.ok_injective h
      refine ⟨rfl, fun j hj => ⟨hj, rfl, rfl, ?_⟩⟩
      rw [ite_eq_left (by scalar_tac)]; rfl
    · scalar_tac
  | succ k ih =>
    intro i m w hk h
    rw [level.nf_add_from.eq_def] at h; dsimp only at h
    split at h
    · cases Result.ok_injective h
      refine ⟨rfl, fun j hj => ⟨hj, rfl, rfl, ?_⟩⟩
      rw [ite_eq_left (by scalar_tac)]; rfl
    · have hmi : i.val < m.val.length := by scalar_tac
      have hmax : i.val + 1 ≤ Std.Usize.max := by have := m.slice.property; scalar_tac
      obtain ⟨i3, hi3, hi3v⟩ := usize_add_ok hmax
      obtain ⟨y, hy, hyv⟩ := WP.spec_imp_exists (alloc.vec.Vec.index_usize_spec m i hmi)
      simp only [alloc.vec.Vec.index_slice_index, hy, hi3, bind_ok, bind_eq_ok_iff] at h
      obtain ⟨i2, hi2, ⟨p1, back⟩, hmut, h⟩ := h
      obtain ⟨-, hp1, hback⟩ := ConRon.Refine.HashMap.vec_index_mut_eq hmut
      subst hback
      have hi2v : i2.val = y.k.val + s.val := by
        have he := Std.UScalar.add_equiv y.k s
        rw [hi2] at he; simp only [Result.match.ok] at he; exact he.2.1
      have hp1y : p1 = y := by rw [hp1, hyv, getElem!_pos m.val i.val hmi]
      subst hp1y
      obtain ⟨hl, hj⟩ := ih i3 _ w (by simp [alloc.vec.Vec.set_val_eq]; scalar_tac) h
      simp only [alloc.vec.Vec.set_val_eq, List.length_set] at hl hj
      refine ⟨hl, fun j hjm => ?_⟩
      obtain ⟨hw, g1, v1, k1⟩ := hj j hjm
      refine ⟨hw, ?_, ?_, ?_⟩
      · rw [g1, List.getElem_set]; split
        · next he => subst he; rw [hyv]
        · rfl
      · rw [v1, List.getElem_set]; split
        · next he => subst he; rw [hyv]
        · rfl
      · rw [k1, List.getElem_set, hi3v]
        split
        · next he =>
          subst he
          simp only [hi2v, hyv]
          rw [ite_eq_left (by omega), ite_eq_right (by omega)]
          omega
        · next he =>
          by_cases hji : j < i.val
          · rw [ite_eq_left (by omega), ite_eq_left hji]
          · rw [ite_eq_right (by omega), ite_eq_right hji]

/-- `nf_shift m s`: the normal form of `l + s` from that of `l`. -/
theorem nf_shift_spec {m w : alloc.vec.Vec level.Piece} {s : Std.U64} (hs : s.val ≠ 0)
    (hm : NFWF m) (ho : NFOK (absNF m)) (h : level.nf_shift m s = ok w) :
    NFWF w ∧ NFOK (absNF w) ∧ ∀ φ, evalList φ (absNF w) = evalList φ (absNF m) + s.val := by
  rw [level.nf_shift] at h
  obtain ⟨m1, hm1, h⟩ := bind_eq_ok_iff.mp h
  obtain ⟨hl, hj⟩ := nf_add_from_spec m.length 0#usize m m1 (by scalar_tac) hm1
  have hlen : (absNF m1).length = (absNF m).length := by simp [absNF, hl]
  have hget : ∀ j (hj1 : j < (absNF m1).length),
      (absNF m1)[j] = (((absNF m)[j]'(by rw [← hlen]; exact hj1)).1,
        ((absNF m)[j]'(by rw [← hlen]; exact hj1)).2 + s.val) := by
    intro j hj1
    have hjm : j < m.val.length := by simpa [absNF, hl] using hj1
    obtain ⟨_, g1, v1, k1⟩ := hj j hjm
    simp only [show (0#usize).val = 0 from rfl, Nat.not_lt_zero, ↓reduceIte] at k1
    simp only [absNF, List.getElem_map, absPiece, absKey, g1, v1, k1]
  have hw1 : NFWF m1 := by
    intro q hq
    obtain ⟨j, hj1, rfl⟩ := List.mem_iff_getElem.mp hq
    have hjm : j < m.val.length := by rw [← hl]; exact hj1
    obtain ⟨_, g1, v1, _⟩ := hj j hjm
    have := hm _ (List.getElem_mem hjm)
    exact ⟨by rw [g1]; exact this.1, by rw [v1]; exact this.2⟩
  have ho1 : NFOK (absNF m1) := by
    refine ⟨fun q hq hn => ?_, fun q hq x hx => ?_, ?_⟩
    · obtain ⟨j, hj1, rfl⟩ := List.mem_iff_getElem.mp hq
      rw [hget j hj1]; simp only; omega
    · obtain ⟨j, hj1, rfl⟩ := List.mem_iff_getElem.mp hq
      rw [hget j hj1] at hx ⊢
      exact ho.keyok _ (List.getElem_mem _) x hx
    · have hd := ho.distinct
      rw [← List.pairwise_map (R := fun a b => ¬ KeyEq a b)] at hd ⊢
      have : (absNF m1).map Prod.fst = (absNF m).map Prod.fst := by
        apply List.ext_getElem (by simp [hlen])
        intro j h1 h2
        simp only [List.getElem_map]
        rw [hget j (by simpa using h1)]
      rw [this]; exact hd
  have hpo : PieceOK (absPiece { guard := alloc.vec.Vec.new name.Name, var := none, k := s }) :=
    ⟨fun _ => hs, fun x hx => by cases hx⟩
  have hpw : PieceWF { guard := alloc.vec.Vec.new name.Name, var := none, k := s } :=
    ⟨fun n hn => by simp [alloc.vec.Vec.new] at hn, fun x hx => by cases hx⟩
  obtain ⟨w2, o2, e2⟩ := nf_insert_max_spec hw1 ho1 hpw hpo h
  refine ⟨w2, o2, fun φ => ?_⟩
  rw [e2]
  have hc : pieceEval φ (absKey { guard := alloc.vec.Vec.new name.Name, var := none, k := s }) s.val
      = s.val := by
    simp [absKey, absNames, absOptName, alloc.vec.Vec.new, ConLeche.Level.pieceEval,
      ConLeche.Level.Holds]
  rw [hc]
  refine ConLeche.Level.eq_of_le_iff fun n => ?_
  rw [Nat.max_le]
  constructor
  · intro ⟨H1, H2⟩
    have : evalList φ (absNF m) ≤ n - s.val := by
      rw [evalList_le_iff_get] at H1 ⊢
      intro j hj1
      have := H1 j (by rw [hlen]; exact hj1)
      rw [hget j (by rw [hlen]; exact hj1)] at this
      exact (ConLeche.Level.pieceEval_add_le H2).mp this
    omega
  · intro H
    have hsn : s.val ≤ n := by omega
    refine ⟨?_, hsn⟩
    rw [evalList_le_iff_get] at ⊢
    intro j hj1
    rw [hget j hj1]
    refine (ConLeche.Level.pieceEval_add_le hsn).mpr ?_
    have : evalList φ (absNF m) ≤ n - s.val := by omega
    exact evalList_le_iff_get.mp this j _

/-! ## `ext_piece` and `nf_extend` -/

theorem guard_union_from_spec {g : alloc.vec.Vec name.Name} (hg : NamesWF g) :
    ∀ k (i : Std.Usize) (acc w : alloc.vec.Vec name.Name), g.length - i.val ≤ k → NamesWF acc →
      level.guard_union_from acc g i = ok w →
      NamesWF w ∧ ∀ z, z ∈ absNames w ↔ z ∈ absNames acc ∨ z ∈ (absNames g).drop i.val := by
  intro k
  induction k with
  | zero =>
    intro i acc w hk ha h
    rw [level.guard_union_from.eq_def] at h; dsimp only at h
    split at h
    · cases Result.ok_injective h
      refine ⟨ha, fun z => ?_⟩
      rw [List.drop_eq_nil_of_le (by simp only [absNames, List.length_map]; scalar_tac)]; simp
    · scalar_tac
  | succ k ih =>
    intro i acc w hk ha h
    rw [level.guard_union_from.eq_def] at h; dsimp only at h
    split at h
    · cases Result.ok_injective h
      refine ⟨ha, fun z => ?_⟩
      rw [List.drop_eq_nil_of_le (by simp only [absNames, List.length_map]; scalar_tac)]; simp
    · have hgi : i.val < g.val.length := by scalar_tac
      have hmax : i.val + 1 ≤ Std.Usize.max := by have := g.slice.property; scalar_tac
      obtain ⟨i2, hi2, hi2v⟩ := usize_add_ok hmax
      obtain ⟨y, hy, hyv⟩ := WP.spec_imp_exists (alloc.vec.Vec.index_usize_spec g i hgi)
      simp only [alloc.vec.Vec.index_slice_index, hy, hi2, bind_ok, bind_eq_ok_iff] at h
      obtain ⟨b, hb, h⟩ := h
      have hyWF : NameWF y := by rw [hyv]; exact hg _ (List.getElem_mem hgi)
      have hc := ConRon.Refine.Name.contains_refines ha hyWF hb
      have hdrop : (absNames g).drop i.val = absName y :: (absNames g).drop i2.val := by
        rw [hi2v, absNames, ← List.map_drop, List.drop_eq_getElem_cons hgi, ← hyv, List.map_cons,
          List.map_drop]
      cases b
      · simp only [Bool.false_eq_true, ↓reduceIte, name_dup_eq, bind_ok,
          bind_eq_ok_iff] at h
        obtain ⟨a1, ha1, h⟩ := h
        have hv := vec_push_val ha1
        have ha1WF : NamesWF a1 := by
          intro n hn; rw [hv] at hn
          rcases List.mem_append.mp hn with hn | hn
          · exact ha n hn
          · simp at hn; subst hn; exact hyWF
        obtain ⟨w1, e1⟩ := ih i2 a1 w (by scalar_tac) ha1WF h
        refine ⟨w1, fun z => ?_⟩
        rw [e1, hdrop]
        simp only [absNames, hv, List.map_append, List.mem_append, List.map_cons, List.map_nil,
          List.mem_cons]
        tauto
      · simp only [↓reduceIte] at h
        obtain ⟨w1, e1⟩ := ih i2 acc w (by scalar_tac) ha h
        have hm : absName y ∈ absNames acc := by
          simpa [List.contains_iff_mem] using hc.symm
        refine ⟨w1, fun z => ?_⟩
        rw [e1, hdrop, List.mem_cons]
        constructor
        · rintro (h | h); exacts [.inl h, .inr (.inr h)]
        · rintro (h | rfl | h); exacts [.inl h, .inl hm, .inr h]

theorem guard_erase_from_spec {g : alloc.vec.Vec name.Name} {y : name.Name} (hg : NamesWF g)
    (hy : NameWF y) :
    ∀ k (i : Std.Usize) (acc w : alloc.vec.Vec name.Name), g.length - i.val ≤ k → NamesWF acc →
      level.guard_erase_from g y i acc = ok w →
      NamesWF w ∧ ∀ z, z ∈ absNames w ↔ z ∈ absNames acc ∨ (z ∈ (absNames g).drop i.val ∧ z ≠ absName y) := by
  intro k
  induction k with
  | zero =>
    intro i acc w hk ha h
    rw [level.guard_erase_from.eq_def] at h; dsimp only at h
    split at h
    · cases Result.ok_injective h
      refine ⟨ha, fun z => ?_⟩
      rw [List.drop_eq_nil_of_le (by simp only [absNames, List.length_map]; scalar_tac)]; simp
    · scalar_tac
  | succ k ih =>
    intro i acc w hk ha h
    rw [level.guard_erase_from.eq_def] at h; dsimp only at h
    split at h
    · cases Result.ok_injective h
      refine ⟨ha, fun z => ?_⟩
      rw [List.drop_eq_nil_of_le (by simp only [absNames, List.length_map]; scalar_tac)]; simp
    · have hgi : i.val < g.val.length := by scalar_tac
      have hmax : i.val + 1 ≤ Std.Usize.max := by have := g.slice.property; scalar_tac
      obtain ⟨i2, hi2, hi2v⟩ := usize_add_ok hmax
      obtain ⟨n, hn, hnv⟩ := WP.spec_imp_exists (alloc.vec.Vec.index_usize_spec g i hgi)
      simp only [alloc.vec.Vec.index_slice_index, hn, hi2, bind_ok, bind_eq_ok_iff] at h
      obtain ⟨b, hb, h⟩ := h
      have hnWF : NameWF n := by rw [hnv]; exact hg _ (List.getElem_mem hgi)
      have hc := ConRon.Refine.Name.beq_refines hnWF hy hb
      have hdrop : (absNames g).drop i.val = absName n :: (absNames g).drop i2.val := by
        rw [hi2v, absNames, ← List.map_drop, List.drop_eq_getElem_cons hgi, ← hnv, List.map_cons,
          List.map_drop]
      cases b
      · simp only [Bool.false_eq_true, ↓reduceIte, name_dup_eq, bind_ok,
          bind_eq_ok_iff] at h
        obtain ⟨a1, ha1, h⟩ := h
        have hv := vec_push_val ha1
        have ha1WF : NamesWF a1 := by
          intro n' hn'; rw [hv] at hn'
          rcases List.mem_append.mp hn' with hn' | hn'
          · exact ha n' hn'
          · simp at hn'; subst hn'; exact hnWF
        have hne : absName n ≠ absName y := by simpa using hc
        obtain ⟨w1, e1⟩ := ih i2 a1 w (by scalar_tac) ha1WF h
        refine ⟨w1, fun z => ?_⟩
        rw [e1, hdrop]
        simp only [absNames, hv, List.map_append, List.mem_append, List.map_cons, List.map_nil,
          List.mem_cons, List.not_mem_nil, or_false]
        constructor
        · rintro ((h | rfl) | h)
          · exact .inl h
          · exact .inr ⟨.inl rfl, hne⟩
          · exact .inr ⟨.inr h.1, h.2⟩
        · rintro (h | ⟨rfl | h, h'⟩)
          · exact .inl (.inl h)
          · exact .inl (.inr rfl)
          · exact .inr ⟨h, h'⟩
      · simp only [↓reduceIte] at h
        have heq : absName n = absName y := by simpa using hc.symm
        obtain ⟨w1, e1⟩ := ih i2 acc w (by scalar_tac) ha h
        refine ⟨w1, fun z => ?_⟩
        rw [e1, hdrop, List.mem_cons]
        constructor
        · rintro (h | h); exacts [.inl h, .inr ⟨.inr h.1, h.2⟩]
        · rintro (h | ⟨rfl | h, h'⟩)
          · exact .inl h
          · exact absurd heq h'
          · exact .inr ⟨h, h'⟩

theorem holds_of_mem_iff {φ : ConLeche.Name → Nat} {A : List ConLeche.Name}
    {P : ConLeche.Name → Prop} (h : ∀ z, z ∈ A ↔ P z) :
    Holds φ A ↔ ∀ z, P z → φ z ≠ 0 := by
  simp only [ConLeche.Level.Holds]
  exact ⟨fun H z hz => H z ((h z).mpr hz), fun H z hz => H z ((h z).mp hz)⟩

/-- `ext_piece c p`: the piece `p` under the condition `c` too. -/
theorem ext_piece_spec {c : alloc.vec.Vec name.Name} {p e : level.Piece} (hc : NamesWF c)
    (hp : PieceWF p) (hpo : PieceOK (absPiece p)) (h : level.ext_piece c p = ok e) :
    PieceWF e ∧ PieceOK (absPiece e) ∧ ∀ φ, pieceEval φ (absKey e) e.k.val
      = if Holds φ (absNames c) then pieceEval φ (absKey p) p.k.val else 0 := by
  rw [level.ext_piece] at h
  obtain ⟨v, hv, h⟩ := bind_eq_ok_iff.mp h
  cases guard_dup_eq hv
  obtain ⟨g, hgu, h⟩ := bind_eq_ok_iff.mp h
  obtain ⟨wg, eg⟩ := guard_union_from_spec hp.1 p.guard.length 0#usize c g (by scalar_tac) hc hgu
  simp only [show (0#usize).val = 0 from rfl, List.drop_zero] at eg
  cases hvar : p.var with
  | none =>
    rw [hvar] at h
    cases Result.ok_injective h
    refine ⟨⟨wg, fun x hx => by cases hx⟩, ⟨fun _ => ?_, fun x hx => by cases hx⟩, fun φ => ?_⟩
    · exact hpo.1 (by simp [absPiece, absKey, hvar, absOptName])
    · have hH : Holds φ (absNames g) ↔ Holds φ (absNames c) ∧ Holds φ (absNames p.guard) := by
        rw [holds_of_mem_iff eg]; simp only [ConLeche.Level.Holds]
        exact ⟨fun H => ⟨fun z hz => H z (.inl hz), fun z hz => H z (.inr hz)⟩,
          fun H z hz => hz.elim (H.1 z) (H.2 z)⟩
      simp only [absKey, hvar, absOptName, ConLeche.Level.pieceEval]
      by_cases h1 : Holds φ (absNames c) <;> by_cases h2 : Holds φ (absNames p.guard) <;>
        simp [hH, h1, h2]
  | some y =>
    rw [hvar] at h
    have hyWF : NameWF y := hp.2 y hvar
    simp only [bind_eq_ok_iff, name_dup_eq, bind_ok] at h
    obtain ⟨g2, hg2, h⟩ := h
    cases Result.ok_injective h
    obtain ⟨wg2, eg2⟩ := guard_erase_from_spec wg hyWF g.length 0#usize _ g2 (by scalar_tac)
      (fun n hn => by simp [alloc.vec.Vec.new] at hn) hg2
    have hnil : absNames (alloc.vec.Vec.new name.Name) = [] := rfl
    simp only [show (0#usize).val = 0 from rfl, List.drop_zero, hnil, List.not_mem_nil,
      false_or] at eg2
    have eg2' : ∀ z, z ∈ absNames g2 ↔ (z ∈ absNames c ∨ z ∈ absNames p.guard) ∧ z ≠ absName y := by
      intro z; rw [← eg z]; exact eg2 z
    refine ⟨⟨wg2, fun x hx => (by cases hx; exact hyWF)⟩,
      ⟨fun hn => (by cases hn), fun x hx => ?_⟩, fun φ => ?_⟩
    · simp only [absPiece, absKey, absOptName, Option.some.injEq] at hx
      subst hx
      intro hm; exact ((eg2' _).mp hm).2 rfl
    · have hy' : absName y ∉ absNames p.guard :=
        hpo.2 _ (by simp [absPiece, absKey, hvar, absOptName])
      have hH : φ (absName y) ≠ 0 → (Holds φ (absNames g2) ↔
          Holds φ (absNames c) ∧ Holds φ (absNames p.guard)) := by
        intro h0
        rw [holds_of_mem_iff eg2']; simp only [ConLeche.Level.Holds]
        refine ⟨fun H => ⟨fun z hz => ?_, fun z hz => H z ⟨.inr hz, fun e => hy' (e ▸ hz)⟩⟩,
          fun H z hz => hz.1.elim (H.1 z) (H.2 z)⟩
        by_cases e : z = absName y
        · subst e; exact h0
        · exact H z ⟨.inl hz, e⟩
      simp only [absKey, hvar, absOptName, ConLeche.Level.pieceEval]
      by_cases h0 : φ (absName y) = 0
      · simp [h0]
      · have hH := hH h0
        by_cases h1 : Holds φ (absNames c) <;> by_cases h2 : Holds φ (absNames p.guard) <;>
          simp [hH, h0, h1, h2]

theorem nf_extend_from_spec {c : alloc.vec.Vec name.Name} {u : alloc.vec.Vec level.Piece}
    (hc : NamesWF c) (hu : NFWF u) (hou : NFOK (absNF u)) :
    ∀ k (i : Std.Usize) (acc w : alloc.vec.Vec level.Piece), u.length - i.val ≤ k →
      NFWF acc → NFOK (absNF acc) → level.nf_extend_from c u i acc = ok w →
      NFWF w ∧ NFOK (absNF w) ∧ ∀ φ, evalList φ (absNF w) = Max.max (evalList φ (absNF acc))
        (if Holds φ (absNames c) then evalList φ ((absNF u).drop i.val) else 0) := by
  intro k
  induction k with
  | zero =>
    intro i acc w hk ha hoa h
    rw [level.nf_extend_from.eq_def] at h; dsimp only at h
    split at h
    · cases Result.ok_injective h
      refine ⟨ha, hoa, fun φ => ?_⟩
      rw [List.drop_eq_nil_of_le (by simp only [absNF, List.length_map]; scalar_tac)]
      simp [ConLeche.Level.evalList]
    · scalar_tac
  | succ k ih =>
    intro i acc w hk ha hoa h
    rw [level.nf_extend_from.eq_def] at h; dsimp only at h
    split at h
    · cases Result.ok_injective h
      refine ⟨ha, hoa, fun φ => ?_⟩
      rw [List.drop_eq_nil_of_le (by simp only [absNF, List.length_map]; scalar_tac)]
      simp [ConLeche.Level.evalList]
    · have hui : i.val < u.val.length := by scalar_tac
      have hmax : i.val + 1 ≤ Std.Usize.max := by have := u.slice.property; scalar_tac
      obtain ⟨i2, hi2, hi2v⟩ := usize_add_ok hmax
      obtain ⟨y, hy, hyv⟩ := WP.spec_imp_exists (alloc.vec.Vec.index_usize_spec u i hui)
      simp only [alloc.vec.Vec.index_slice_index, hy, hi2, bind_ok, bind_eq_ok_iff] at h
      obtain ⟨e, he, a1, ha1, h⟩ := h
      have hyWF : PieceWF y := by rw [hyv]; exact hu _ (List.getElem_mem hui)
      have hui' : i.val < (absNF u).length := by simp [absNF, hui]
      have hyabs : (absNF u)[i.val]'hui' = absPiece y := by
        subst hyv; simp only [absNF, List.getElem_map]
      have hyo : PieceOK (absPiece y) := by rw [← hyabs]; exact hou.pieceOK (List.getElem_mem _)
      obtain ⟨weWF, eo, ee⟩ := ext_piece_spec hc hyWF hyo he
      obtain ⟨w1, o1, e1⟩ := nf_insert_max_spec ha hoa weWF eo ha1
      obtain ⟨w2, o2, e2⟩ := ih i2 a1 w (by scalar_tac) w1 o1 h
      refine ⟨w2, o2, fun φ => ?_⟩
      rw [e2, e1, ee, hi2v, evalList_drop φ hui', hyabs]
      simp only [absPiece]
      split <;> omega

theorem nf_extend_spec {c : alloc.vec.Vec name.Name} {u acc w : alloc.vec.Vec level.Piece}
    (hc : NamesWF c) (hu : NFWF u) (hou : NFOK (absNF u)) (ha : NFWF acc) (hoa : NFOK (absNF acc))
    (h : level.nf_extend c u acc = ok w) :
    NFWF w ∧ NFOK (absNF w) ∧ ∀ φ, evalList φ (absNF w) = Max.max (evalList φ (absNF acc))
      (if Holds φ (absNames c) then evalList φ (absNF u) else 0) := by
  rw [level.nf_extend] at h
  have := nf_extend_from_spec hc hu hou u.length 0#usize acc w (by scalar_tac) ha hoa h
  simpa using this

/-! ## The conditions and `nf_imax` -/

/-- A list of conditions, abstracted. -/
def absConds (cs : alloc.vec.Vec (alloc.vec.Vec name.Name)) : List (List ConLeche.Name) :=
  cs.val.map absNames

/-- Every condition's names are well formed. -/
def CondsWF (cs : alloc.vec.Vec (alloc.vec.Vec name.Name)) : Prop := ∀ c ∈ cs.val, NamesWF c

theorem any_cond_in_from_spec {cs : alloc.vec.Vec (alloc.vec.Vec name.Name)}
    {c : alloc.vec.Vec name.Name} (hcs : CondsWF cs) (hc : NamesWF c) :
    ∀ k (i : Std.Usize), cs.length - i.val ≤ k → level.any_cond_in_from cs c i = ok true →
      ∃ c' ∈ (absConds cs).drop i.val, ∀ z ∈ c', z ∈ absNames c := by
  intro k
  induction k with
  | zero =>
    intro i hk h
    rw [level.any_cond_in_from.eq_def] at h; dsimp only at h
    split at h
    · cases Result.ok_injective h
    · scalar_tac
  | succ k ih =>
    intro i hk h
    rw [level.any_cond_in_from.eq_def] at h; dsimp only at h
    split at h
    · cases Result.ok_injective h
    · have hci : i.val < cs.val.length := by scalar_tac
      have hmax : i.val + 1 ≤ Std.Usize.max := by have := cs.slice.property; scalar_tac
      obtain ⟨i2, hi2, hi2v⟩ := usize_add_ok hmax
      obtain ⟨y, hy, hyv⟩ := WP.spec_imp_exists (alloc.vec.Vec.index_usize_spec cs i hci)
      simp only [alloc.vec.Vec.index_slice_index, hy, bind_ok, bind_eq_ok_iff] at h
      obtain ⟨b, hb, h⟩ := h
      have hyWF : NamesWF y := by rw [hyv]; exact hcs _ (List.getElem_mem hci)
      have hdrop : (absConds cs).drop i.val = absNames y :: (absConds cs).drop i2.val := by
        rw [hi2v, absConds, ← List.map_drop, List.drop_eq_getElem_cons hci, ← hyv, List.map_cons,
          List.map_drop]
      rw [hdrop]
      cases b
      · simp only [Bool.false_eq_true, ↓reduceIte, hi2, bind_ok] at h
        obtain ⟨c', hc', hs⟩ := ih i2 (by scalar_tac) h
        exact ⟨c', List.mem_cons_of_mem _ hc', hs⟩
      · have := subset_names_iff hyWF hc hb
        exact ⟨absNames y, List.mem_cons_self, by simpa using this.symm⟩

theorem conds_without_from_spec {cs : alloc.vec.Vec (alloc.vec.Vec name.Name)}
    {c : alloc.vec.Vec name.Name} (hcs : CondsWF cs) (hc : NamesWF c) :
    ∀ k (i : Std.Usize) (acc w : alloc.vec.Vec (alloc.vec.Vec name.Name)),
      cs.length - i.val ≤ k → CondsWF acc → level.conds_without_from cs c i acc = ok w →
      CondsWF w ∧ (∀ x ∈ absConds w, x ∈ absConds acc ∨ x ∈ (absConds cs).drop i.val) ∧
        (∀ x ∈ absConds acc, x ∈ absConds w) ∧
        (∀ x ∈ (absConds cs).drop i.val, x ∈ absConds w ∨ ∀ z ∈ absNames c, z ∈ x) := by
  intro k
  induction k with
  | zero =>
    intro i acc w hk ha h
    rw [level.conds_without_from.eq_def] at h; dsimp only at h
    split at h
    · cases Result.ok_injective h
      rw [List.drop_eq_nil_of_le (by simp only [absConds, List.length_map]; scalar_tac)]
      exact ⟨ha, fun x hx => .inl hx, fun x hx => hx, fun x hx => by cases hx⟩
    · scalar_tac
  | succ k ih =>
    intro i acc w hk ha h
    rw [level.conds_without_from.eq_def] at h; dsimp only at h
    split at h
    · cases Result.ok_injective h
      rw [List.drop_eq_nil_of_le (by simp only [absConds, List.length_map]; scalar_tac)]
      exact ⟨ha, fun x hx => .inl hx, fun x hx => hx, fun x hx => by cases hx⟩
    · have hci : i.val < cs.val.length := by scalar_tac
      have hmax : i.val + 1 ≤ Std.Usize.max := by have := cs.slice.property; scalar_tac
      obtain ⟨i2, hi2, hi2v⟩ := usize_add_ok hmax
      obtain ⟨y, hy, hyv⟩ := WP.spec_imp_exists (alloc.vec.Vec.index_usize_spec cs i hci)
      simp only [alloc.vec.Vec.index_slice_index, hy, bind_ok, bind_eq_ok_iff] at h
      obtain ⟨b, hb, h⟩ := h
      have hyWF : NamesWF y := by rw [hyv]; exact hcs _ (List.getElem_mem hci)
      have hdrop : (absConds cs).drop i.val = absNames y :: (absConds cs).drop i2.val := by
        rw [hi2v, absConds, ← List.map_drop, List.drop_eq_getElem_cons hci, ← hyv, List.map_cons,
          List.map_drop]
      rw [hdrop]
      cases b
      · simp only [Bool.false_eq_true, ↓reduceIte, hi2, bind_ok, bind_eq_ok_iff] at h
        obtain ⟨y1, hy1, a1, ha1, h⟩ := h
        cases guard_dup_eq hy1
        have hv := vec_push_val ha1
        have ha1WF : CondsWF a1 := by
          intro n hn; rw [hv] at hn
          rcases List.mem_append.mp hn with hn | hn
          · exact ha n hn
          · simp at hn; subst hn; exact hyWF
        have habs : absConds a1 = absConds acc ++ [absNames y] := by simp [absConds, hv]
        obtain ⟨w1, e1, e2, e3⟩ := ih i2 a1 w (by scalar_tac) ha1WF h
        refine ⟨w1, fun x hx => ?_, fun x hx => e2 x (by rw [habs]; simp [hx]), fun x hx => ?_⟩
        · rcases e1 x hx with hx | hx
          · rw [habs] at hx
            rcases List.mem_append.mp hx with hx | hx
            · exact .inl hx
            · simp at hx; subst hx; exact .inr List.mem_cons_self
          · exact .inr (List.mem_cons_of_mem _ hx)
        · rcases List.mem_cons.mp hx with rfl | hx
          · exact .inl (e2 _ (by rw [habs]; simp))
          · exact e3 x hx
      · simp only [↓reduceIte, hi2, bind_ok] at h
        have hs := subset_names_iff hc hyWF hb
        obtain ⟨w1, e1, e2, e3⟩ := ih i2 acc w (by scalar_tac) ha h
        refine ⟨w1, fun x hx => ?_, e2, fun x hx => ?_⟩
        · rcases e1 x hx with hx | hx
          · exact .inl hx
          · exact .inr (List.mem_cons_of_mem _ hx)
        · rcases List.mem_cons.mp hx with rfl | hx
          · exact .inr (by simpa using hs.symm)
          · exact e3 x hx

/-- `add_cond c cs`: one of the conditions holds exactly where `c` or one of
`cs` does. -/
theorem add_cond_spec {c : alloc.vec.Vec name.Name} {cs w : alloc.vec.Vec (alloc.vec.Vec name.Name)}
    (hc : NamesWF c) (hcs : CondsWF cs) (h : level.add_cond c cs = ok w) :
    CondsWF w ∧ ∀ φ, ConLeche.Level.AnyHolds φ (absConds w)
      ↔ Holds φ (absNames c) ∨ ConLeche.Level.AnyHolds φ (absConds cs) := by
  rw [level.add_cond] at h
  obtain ⟨b, hb, h⟩ := bind_eq_ok_iff.mp h
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte, bind_eq_ok_iff] at h
    obtain ⟨out, hout, h⟩ := h
    have hnil : absConds (alloc.vec.Vec.new (alloc.vec.Vec name.Name)) = [] := rfl
    obtain ⟨w1, e1, -, e3⟩ := conds_without_from_spec hcs hc cs.length 0#usize _ out
      (by scalar_tac) (fun n hn => by simp [alloc.vec.Vec.new] at hn) hout
    simp only [hnil, List.not_mem_nil, false_or, show (0#usize).val = 0 from rfl,
      List.drop_zero] at e1 e3
    have hv := vec_push_val h
    have habs : absConds w = absConds out ++ [absNames c] := by simp [absConds, hv]
    refine ⟨?_, fun φ => ?_⟩
    · intro n hn; rw [hv] at hn
      rcases List.mem_append.mp hn with hn | hn
      · exact w1 n hn
      · simp at hn; subst hn; exact hc
    · simp only [ConLeche.Level.AnyHolds, habs, List.mem_append, List.mem_singleton]
      constructor
      · rintro ⟨x, hx | rfl, hh⟩
        · exact .inr ⟨x, e1 x hx, hh⟩
        · exact .inl hh
      · rintro (hh | ⟨x, hx, hh⟩)
        · exact ⟨_, .inr rfl, hh⟩
        · rcases e3 x hx with hx' | hsub
          · exact ⟨x, .inl hx', hh⟩
          · exact ⟨_, .inr rfl, fun z hz => hh z (hsub z hz)⟩
  · simp only [↓reduceIte, Result.ok.injEq] at h
    subst h
    obtain ⟨c', hc', hsub⟩ := any_cond_in_from_spec hcs hc cs.length 0#usize (by scalar_tac) hb
    simp only [show (0#usize).val = 0 from rfl, List.drop_zero] at hc'
    refine ⟨hcs, fun φ => ⟨.inr, ?_⟩⟩
    rintro (hh | hh)
    · exact ⟨c', hc', fun z hz => hh z (hsub z hz)⟩
    · exact hh

theorem add_cond_of_spec {cs w : alloc.vec.Vec (alloc.vec.Vec name.Name)} {p : level.Piece}
    (hcs : CondsWF cs) (hp : PieceWF p) (h : level.add_cond_of cs p = ok w) :
    CondsWF w ∧ ∀ φ, ConLeche.Level.AnyHolds φ (absConds w)
      ↔ ConLeche.Level.AnyHolds φ (absConds cs) ∨ pieceEval φ (absKey p) p.k.val ≠ 0 := by
  rw [level.add_cond_of.eq_def] at h
  cases hvar : p.var with
  | none =>
    rw [hvar] at h; dsimp only at h
    by_cases hk : p.k = 0#u64
    · simp only [hk, ↓reduceIte, Result.ok.injEq] at h
      subst h
      refine ⟨hcs, fun φ => ?_⟩
      simp [absKey, hvar, absOptName, ConLeche.Level.pieceEval, hk]
    · simp only [hk, ↓reduceIte, bind_eq_ok_iff] at h
      obtain ⟨v, hv, h⟩ := h
      cases guard_dup_eq hv
      obtain ⟨w1, e1⟩ := add_cond_spec hp.1 hcs h
      have hk' : p.k.val ≠ 0 := fun h0 => hk (by scalar_tac)
      refine ⟨w1, fun φ => ?_⟩
      rw [e1]
      simp only [absKey, hvar, absOptName, ConLeche.Level.pieceEval]
      by_cases hh : Holds φ (absNames p.guard) <;> simp [hh, hk']
  | some x =>
    rw [hvar] at h; dsimp only at h
    obtain ⟨v, hv, h⟩ := bind_eq_ok_iff.mp h
    have hxWF : NameWF x := hp.2 x hvar
    obtain ⟨ev, wv⟩ := add_guard_refines hxWF hp.1 hv
    obtain ⟨w1, e1⟩ := add_cond_spec wv hcs h
    refine ⟨w1, fun φ => ?_⟩
    rw [e1]
    simp only [absKey, hvar, absOptName, ConLeche.Level.pieceEval]
    rw [holds_of_mem_iff ev]
    have hP : (∀ z, (z = absName x ∨ z ∈ absNames p.guard) → φ z ≠ 0) ↔
        (φ (absName x) ≠ 0 ∧ Holds φ (absNames p.guard)) := by
      simp only [ConLeche.Level.Holds]
      exact ⟨fun H => ⟨H _ (.inl rfl), fun z hz => H z (.inr hz)⟩,
        fun H z hz => hz.elim (fun e => e ▸ H.1) (H.2 z)⟩
    have hQ : ((if φ (absName x) ≠ 0 ∧ Holds φ (absNames p.guard) then φ (absName x) + p.k.val
        else 0) ≠ 0) ↔ (φ (absName x) ≠ 0 ∧ Holds φ (absNames p.guard)) := by
      split
      · next hh => exact ⟨fun _ => hh, fun _ => by omega⟩
      · next hh => exact ⟨fun h => absurd rfl h, fun h => absurd h hh⟩
    rw [hP, hQ]
    exact or_comm

theorem nf_conds_from_spec {v : alloc.vec.Vec level.Piece} (hv : NFWF v) :
    ∀ k (i : Std.Usize) (cs w : alloc.vec.Vec (alloc.vec.Vec name.Name)), v.length - i.val ≤ k →
      CondsWF cs → level.nf_conds_from v i cs = ok w →
      CondsWF w ∧ ∀ φ, ConLeche.Level.AnyHolds φ (absConds w) ↔ ConLeche.Level.AnyHolds φ (absConds cs) ∨
        ∃ q ∈ (absNF v).drop i.val, pieceEval φ q.1 q.2 ≠ 0 := by
  intro k
  induction k with
  | zero =>
    intro i cs w hk hcs h
    rw [level.nf_conds_from.eq_def] at h; dsimp only at h
    split at h
    · cases Result.ok_injective h
      rw [List.drop_eq_nil_of_le (by simp only [absNF, List.length_map]; scalar_tac)]
      exact ⟨hcs, fun φ => by simp⟩
    · scalar_tac
  | succ k ih =>
    intro i cs w hk hcs h
    rw [level.nf_conds_from.eq_def] at h; dsimp only at h
    split at h
    · cases Result.ok_injective h
      rw [List.drop_eq_nil_of_le (by simp only [absNF, List.length_map]; scalar_tac)]
      exact ⟨hcs, fun φ => by simp⟩
    · have hvi : i.val < v.val.length := by scalar_tac
      have hmax : i.val + 1 ≤ Std.Usize.max := by have := v.slice.property; scalar_tac
      obtain ⟨i2, hi2, hi2v⟩ := usize_add_ok hmax
      obtain ⟨y, hy, hyv⟩ := WP.spec_imp_exists (alloc.vec.Vec.index_usize_spec v i hvi)
      simp only [alloc.vec.Vec.index_slice_index, hy, hi2, bind_ok, bind_eq_ok_iff] at h
      obtain ⟨c1, hc1, h⟩ := h
      have hyWF : PieceWF y := by rw [hyv]; exact hv _ (List.getElem_mem hvi)
      have hvi' : i.val < (absNF v).length := by simp [absNF, hvi]
      have hdrop : (absNF v).drop i.val = absPiece y :: (absNF v).drop i2.val := by
        rw [hi2v, List.drop_eq_getElem_cons hvi']
        congr 1; subst hyv; simp only [absNF, List.getElem_map]
      obtain ⟨w1, e1⟩ := add_cond_of_spec hcs hyWF hc1
      obtain ⟨w2, e2⟩ := ih i2 c1 w (by scalar_tac) w1 h
      refine ⟨w2, fun φ => ?_⟩
      rw [e2, e1, hdrop]
      simp only [List.mem_cons, exists_eq_or_imp, absPiece]
      tauto

theorem nf_conds_spec {v : alloc.vec.Vec level.Piece} {w : alloc.vec.Vec (alloc.vec.Vec name.Name)}
    (hv : NFWF v) (h : level.nf_conds v = ok w) :
    CondsWF w ∧ ∀ φ, ConLeche.Level.AnyHolds φ (absConds w) ↔ evalList φ (absNF v) ≠ 0 := by
  rw [level.nf_conds] at h
  obtain ⟨w1, e1⟩ := nf_conds_from_spec hv v.length 0#usize _ w (by scalar_tac)
    (fun n hn => by simp [alloc.vec.Vec.new] at hn) h
  refine ⟨w1, fun φ => ?_⟩
  rw [e1, ConLeche.Level.evalList_ne_zero]
  have hnil : absConds (alloc.vec.Vec.new (alloc.vec.Vec name.Name)) = [] := rfl
  simp [hnil, ConLeche.Level.AnyHolds]

theorem nf_imax_from_spec {u : alloc.vec.Vec level.Piece} {cs : alloc.vec.Vec (alloc.vec.Vec name.Name)}
    (hu : NFWF u) (hou : NFOK (absNF u)) (hcs : CondsWF cs) :
    ∀ k (i : Std.Usize) (acc w : alloc.vec.Vec level.Piece), cs.length - i.val ≤ k →
      NFWF acc → NFOK (absNF acc) → level.nf_imax_from u cs i acc = ok w →
      NFWF w ∧ NFOK (absNF w) ∧ ∀ φ, evalList φ (absNF w) = Max.max (evalList φ (absNF acc))
        (if ConLeche.Level.AnyHolds φ ((absConds cs).drop i.val) then evalList φ (absNF u) else 0) := by
  intro k
  induction k with
  | zero =>
    intro i acc w hk ha hoa h
    rw [level.nf_imax_from.eq_def] at h; dsimp only at h
    split at h
    · cases Result.ok_injective h
      rw [List.drop_eq_nil_of_le (by simp only [absConds, List.length_map]; scalar_tac)]
      exact ⟨ha, hoa, fun φ => by simp [ConLeche.Level.AnyHolds]⟩
    · scalar_tac
  | succ k ih =>
    intro i acc w hk ha hoa h
    rw [level.nf_imax_from.eq_def] at h; dsimp only at h
    split at h
    · cases Result.ok_injective h
      rw [List.drop_eq_nil_of_le (by simp only [absConds, List.length_map]; scalar_tac)]
      exact ⟨ha, hoa, fun φ => by simp [ConLeche.Level.AnyHolds]⟩
    · have hci : i.val < cs.val.length := by scalar_tac
      have hmax : i.val + 1 ≤ Std.Usize.max := by have := cs.slice.property; scalar_tac
      obtain ⟨i2, hi2, hi2v⟩ := usize_add_ok hmax
      obtain ⟨y, hy, hyv⟩ := WP.spec_imp_exists (alloc.vec.Vec.index_usize_spec cs i hci)
      simp only [alloc.vec.Vec.index_slice_index, hy, hi2, bind_ok, bind_eq_ok_iff] at h
      obtain ⟨a1, ha1, h⟩ := h
      have hyWF : NamesWF y := by rw [hyv]; exact hcs _ (List.getElem_mem hci)
      have hdrop : (absConds cs).drop i.val = absNames y :: (absConds cs).drop i2.val := by
        rw [hi2v, absConds, ← List.map_drop, List.drop_eq_getElem_cons hci, ← hyv, List.map_cons,
          List.map_drop]
      obtain ⟨w1, o1, e1⟩ := nf_extend_spec hyWF hu hou ha hoa ha1
      obtain ⟨w2, o2, e2⟩ := ih i2 a1 w (by scalar_tac) w1 o1 h
      refine ⟨w2, o2, fun φ => ?_⟩
      rw [e2, e1, hdrop]
      have : ConLeche.Level.AnyHolds φ (absNames y :: (absConds cs).drop i2.val) ↔
          Holds φ (absNames y) ∨ ConLeche.Level.AnyHolds φ ((absConds cs).drop i2.val) := by
        simp [ConLeche.Level.AnyHolds]
      by_cases h1 : Holds φ (absNames y) <;>
        by_cases h2 : ConLeche.Level.AnyHolds φ ((absConds cs).drop i2.val) <;>
        simp only [this, h1, h2, ↓reduceIte, or_self, or_true, true_or] <;> omega

/-- `nf_imax u v`: the normal form of `imax u v` from those of `u` and `v`. -/
theorem nf_imax_spec {u v w : alloc.vec.Vec level.Piece} (hu : NFWF u) (hou : NFOK (absNF u))
    (hv : NFWF v) (hov : NFOK (absNF v)) (h : level.nf_imax u v = ok w) :
    NFWF w ∧ NFOK (absNF w) ∧ ∀ φ, evalList φ (absNF w) =
      if evalList φ (absNF v) = 0 then 0 else Max.max (evalList φ (absNF u)) (evalList φ (absNF v)) := by
  rw [level.nf_imax] at h
  obtain ⟨cs, hcs, h⟩ := bind_eq_ok_iff.mp h
  obtain ⟨wc, ec⟩ := nf_conds_spec hv hcs
  obtain ⟨w1, o1, e1⟩ := nf_imax_from_spec hu hou wc cs.length 0#usize v w (by scalar_tac) hv hov h
  refine ⟨w1, o1, fun φ => ?_⟩
  rw [e1]
  simp only [show (0#usize).val = 0 from rfl, List.drop_zero]
  by_cases h0 : evalList φ (absNF v) = 0
  · have : ¬ ConLeche.Level.AnyHolds φ (absConds cs) := fun H => (ec φ).mp H h0
    simp [h0, this]
  · have : ConLeche.Level.AnyHolds φ (absConds cs) := (ec φ).mpr h0
    simp only [h0, this, ↓reduceIte]
    omega

/-! ## The memo -/

theorem memo_new_inv {m : Memo}
    (h : ron.hashmap.HashMap.new level.Level (alloc.vec.Vec level.Piece) = ok m) : MemoInv m := by
  obtain ⟨hinv, hav, hnone⟩ := HashMap.new_refines (HashableInst := levelHashable) h
  refine ⟨hinv, fun q hq => ?_, fun l r hr => ?_⟩
  · rw [hav] at hq; cases hq
  · rw [hnone l] at hr; cases hr

/-- A probe of the memo hands out a normal form exact for the level. -/
theorem memo_probe_spec {memo : Memo} {l : level.Level} (hm : MemoInv memo) (hl : LevelWF l)
    {o : Option (alloc.vec.Vec level.Piece)} (h : level.memo_probe memo l = ok o) :
    ∀ r, o = some r → NFWF r ∧ NFOK (absNF r) ∧
      ∀ φ, evalList φ (absNF r) = ConLeche.Level.eval φ (absLevel l) := by
  rw [level.memo_probe] at h
  obtain ⟨o0, ho0, h⟩ := bind_eq_ok_iff.mp h
  have e0 := HashMap.get_refines_wf level_eq2_fwd hm.inv hm.keys hl ho0
  intro r hr
  cases o0 with
  | none => cases Result.ok_injective h; cases hr
  | some r0 =>
    simp only [bind_eq_ok_iff] at h
    obtain ⟨v, hv, h⟩ := h
    rw [nf_dup_eq hv] at h
    cases Result.ok_injective h
    cases hr
    exact hm.vals l r e0.symm

/-- Recording an exact normal form keeps the memo's invariant. -/
theorem memo_insert_inv {memo memo' : Memo} {l : level.Level} {r : alloc.vec.Vec level.Piece}
    {old : Option (alloc.vec.Vec level.Piece)} (hm : MemoInv memo) (hl : LevelWF l) (hr : NFWF r)
    (hor : NFOK (absNF r)) (he : ∀ φ, evalList φ (absNF r) = ConLeche.Level.eval φ (absLevel l))
    (h : ron.hashmap.HashMap.insert levelHashable level.Level.Insts.Con_ron_coreRonHashmapEq2
      memo l r = ok (old, memo')) : MemoInv memo' := by
  obtain ⟨hinv, -, htf, hkeys⟩ := HashMap.insert_refines_wf level_eq2_fwd hm.inv hm.keys hl h
  refine ⟨hinv, hkeys, fun l' r' h' => ?_⟩
  rw [htf, Function.update_apply] at h'
  split at h'
  · next e => subst e; cases h'; exact ⟨hr, hor, he⟩
  · exact hm.vals l' r' h'

/-! ## `norm_go` -/

/-- What `norm_go l pre memo` returns: a memo with the invariant and the
normal form of `l` (or of `imax u l`, `pre` being that of `u`). -/
def NGPost (l : level.Level) (pre : Option (alloc.vec.Vec level.Piece))
    (r : alloc.vec.Vec level.Piece) (memo' : Memo) : Prop :=
  MemoInv memo' ∧ NFWF r ∧ NFOK (absNF r) ∧
    ∀ φ, evalList φ (absNF r) = preEvalL φ (pre.map absNF) (absLevel l)

/-- The memoised `max` arm. -/
theorem norm_go_max_block {l u v : level.Level} {memo memo' : Memo} {r : alloc.vec.Vec level.Piece}
    (hl : LevelWF l) (hm : MemoInv memo)
    (hex : ∀ φ, ConLeche.Level.eval φ (absLevel l)
      = Max.max (ConLeche.Level.eval φ (absLevel u)) (ConLeche.Level.eval φ (absLevel v)))
    (ihu : ∀ memo0 a m1, MemoInv memo0 → level.norm_go u none memo0 = ok (a, m1) → NGPost u none a m1)
    (ihv : ∀ memo0 a m1, MemoInv memo0 → level.norm_go v none memo0 = ok (a, m1) → NGPost v none a m1)
    (h : (do
      let o ← level.memo_probe memo l
      match o with
      | none =>
        let (a, memo1) ← level.norm_go u none memo
        let (b2, memo2) ← level.norm_go v none memo1
        let r ← level.nf_union a b2
        let l1 ← level.dup l
        let v1 ← level.nf_dup r
        let (_, memo21) ←
          ron.hashmap.HashMap.insert levelHashable level.Level.Insts.Con_ron_coreRonHashmapEq2
            memo2 l1 v1
        ok (r, memo21)
      | some r => ok (r, memo)) = ok (r, memo')) : NGPost l none r memo' := by
  obtain ⟨o, ho, h⟩ := bind_eq_ok_iff.mp h
  have hp := memo_probe_spec hm hl ho
  cases o with
  | some r0 =>
    cases Result.ok_injective h
    obtain ⟨w, o', e⟩ := hp r rfl
    exact ⟨hm, w, o', fun φ => e φ⟩
  | none =>
    simp only [level_dup_eq, bind_ok, bind_eq_ok_iff, Prod.exists, uncurry_apply_pair] at h
    obtain ⟨a, m1, ha, b, m2, hb, r1, hr1, v1, hv1, old, m3, hins, h⟩ := h
    cases Result.ok_injective h
    rw [nf_dup_eq hv1] at hins
    obtain ⟨hm1, wa, oa, ea⟩ := ihu memo a m1 hm ha
    obtain ⟨hm2, wb, ob, eb⟩ := ihv m1 b m2 hm1 hb
    obtain ⟨wr, or, er⟩ := nf_union_spec wa oa wb ob hr1
    have he : ∀ φ, evalList φ (absNF r) = ConLeche.Level.eval φ (absLevel l) := by
      intro φ; rw [er, ea, eb, hex]; rfl
    exact ⟨memo_insert_inv hm2 hl wr or he hins, wr, or, he⟩

/-- The memoised `imax` arm. -/
theorem norm_go_imax_block {l u v : level.Level} {memo memo' : Memo} {r : alloc.vec.Vec level.Piece}
    (hl : LevelWF l) (hm : MemoInv memo)
    (hex : ∀ φ, ConLeche.Level.eval φ (absLevel l)
      = if ConLeche.Level.eval φ (absLevel v) = 0 then 0
        else Max.max (ConLeche.Level.eval φ (absLevel u)) (ConLeche.Level.eval φ (absLevel v)))
    (ihu : ∀ memo0 a m1, MemoInv memo0 → level.norm_go u none memo0 = ok (a, m1) → NGPost u none a m1)
    (ihv : ∀ memo0 a b m1, MemoInv memo0 → NFWF a → NFOK (absNF a) →
      level.norm_go v (some a) memo0 = ok (b, m1) → NGPost v (some a) b m1)
    (h : (do
      let o ← level.memo_probe memo l
      match o with
      | none =>
        let (a, memo1) ← level.norm_go u none memo
        let (r, memo2) ← level.norm_go v (some a) memo1
        let l1 ← level.dup l
        let v1 ← level.nf_dup r
        let (_, memo21) ←
          ron.hashmap.HashMap.insert levelHashable level.Level.Insts.Con_ron_coreRonHashmapEq2
            memo2 l1 v1
        ok (r, memo21)
      | some r => ok (r, memo)) = ok (r, memo')) : NGPost l none r memo' := by
  obtain ⟨o, ho, h⟩ := bind_eq_ok_iff.mp h
  have hp := memo_probe_spec hm hl ho
  cases o with
  | some r0 =>
    cases Result.ok_injective h
    obtain ⟨w, o', e⟩ := hp r rfl
    exact ⟨hm, w, o', fun φ => e φ⟩
  | none =>
    simp only [level_dup_eq, bind_ok, bind_eq_ok_iff, Prod.exists, uncurry_apply_pair] at h
    obtain ⟨a, m1, ha, r1, m2, hr1, v1, hv1, old, m3, hins, h⟩ := h
    cases Result.ok_injective h
    rw [nf_dup_eq hv1] at hins
    obtain ⟨hm1, wa, oa, ea⟩ := ihu memo a m1 hm ha
    obtain ⟨hm2, wr, or, er⟩ := ihv m1 a r m2 hm1 wa oa hr1
    have he : ∀ φ, evalList φ (absNF r) = ConLeche.Level.eval φ (absLevel l) := by
      intro φ; rw [er, hex]; simp only [Option.map_some, preEvalL]; rw [ea]; rfl
    exact ⟨memo_insert_inv hm2 hl wr or he hins, wr, or, he⟩

theorem norm_go_spec_aux : ∀ (n : Nat) (l : level.Level) (pre : Option (alloc.vec.Vec level.Piece))
    (memo : Memo) (r : alloc.vec.Vec level.Piece) (memo' : Memo), LevelWF l →
    2 * sizeOf (absLevel l) + (if pre.isSome then 1 else 0) < n →
    (∀ a, pre = some a → NFWF a ∧ NFOK (absNF a)) → MemoInv memo →
    level.norm_go l pre memo = ok (r, memo') → NGPost l pre r memo' := by
  intro n
  induction n with
  | zero => intro l pre memo r memo' _ hn; omega
  | succ n ih =>
    intro l pre memo r memo' hl hn hpre hm h
    rw [level.norm_go.eq_def] at h
    obtain ⟨⟨hh, kl⟩⟩ := l
    cases pre with
    | none =>
      simp only [alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref, bind_ok] at h
      simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hn
      cases kl with
      | Zero =>
        cases Result.ok_injective h
        refine ⟨hm, fun q hq => by simp [alloc.vec.Vec.new] at hq, ?_, fun φ => ?_⟩
        · have : absNF (alloc.vec.Vec.new level.Piece) = [] := rfl
          rw [this]; exact NFOK.nil
        · rfl
      | Param x =>
        have hx := LevelWF.param_inv hl
        simp only [name_dup_eq, bind_ok] at h
        obtain ⟨out, hout, h⟩ := bind_eq_ok_iff.mp h
        have hv := vec_push_val hout
        have habs : absNF out = [((([] : List ConLeche.Name), some (absName x)), 0)] := by
          simp [absNF, hv, alloc.vec.Vec.new, absPiece, absKey, absNames, absOptName]
        have hwf : NFWF out := by
          intro q hq
          rw [hv] at hq; simp [alloc.vec.Vec.new] at hq; subst hq
          exact ⟨fun n hn => by simp at hn, fun y hy => by cases hy; exact hx⟩
        have hok : NFOK (absNF out) := by
          rw [habs]
          refine ⟨fun q hq hn => ?_, fun q hq y hy => ?_, List.pairwise_singleton _ _⟩
          · simp at hq; subst hq; cases hn
          · simp at hq; subst hq; simp
        have hex : ∀ φ, evalList φ (absNF out)
            = preEvalL φ (none.map absNF) (absLevel (.mk (.mk hh (.Param x)))) := by
          intro φ
          rw [habs]
          simp only [ConLeche.Level.evalList, ConLeche.Level.pieceEval, ConLeche.Level.Holds,
            List.not_mem_nil, preEvalL, Option.map_none, absLevel_mk, absLevelKind,
            ConLeche.Level.eval]
          by_cases h0 : φ (absName x) = 0 <;> simp [h0]
        cases Result.ok_injective h
        exact ⟨hm, hwf, hok, hex⟩
      | Succ u =>
        have hu := LevelWF.succ_inv hl
        obtain ⟨⟨a, m1⟩, ha, h⟩ := bind_eq_ok_iff.mp h
        simp only [uncurry_apply_pair] at h
        obtain ⟨v, hv, h⟩ := bind_eq_ok_iff.mp h
        simp only [absLevel_mk, absLevelKind, ConLeche.Level.succ.sizeOf_spec] at hn
        obtain ⟨hm1, wa, oa, ea⟩ := ih u none memo a m1 hu (by simp; omega) (by simp) hm ha
        obtain ⟨wv, ov, ev⟩ := nf_shift_spec (by decide) wa oa hv
        have hex : ∀ φ, evalList φ (absNF v)
            = preEvalL φ (none.map absNF) (absLevel (.mk (.mk hh (.Succ u)))) := by
          intro φ
          rw [ev, ea]
          simp [preEvalL, absLevel_mk, absLevelKind, ConLeche.Level.eval]
        cases Result.ok_injective h
        exact ⟨hm1, wv, ov, hex⟩
      | Max u v =>
        obtain ⟨hu, hv⟩ := LevelWF.max_inv hl
        simp only [absLevel_mk, absLevelKind, ConLeche.Level.max.sizeOf_spec] at hn
        have ihu : ∀ memo0 a m1, MemoInv memo0 → level.norm_go u none memo0 = ok (a, m1) →
            NGPost u none a m1 := fun memo0 a m1 hm0 h0 =>
          ih u none memo0 a m1 hu (by simp; omega) (by simp) hm0 h0
        have ihv : ∀ memo0 a m1, MemoInv memo0 → level.norm_go v none memo0 = ok (a, m1) →
            NGPost v none a m1 := fun memo0 a m1 hm0 h0 =>
          ih v none memo0 a m1 hv (by simp; omega) (by simp) hm0 h0
        have hex : ∀ φ, ConLeche.Level.eval φ (absLevel (.mk (.mk hh (.Max u v))))
            = Max.max (ConLeche.Level.eval φ (absLevel u)) (ConLeche.Level.eval φ (absLevel v)) :=
          fun φ => by simp [absLevel_mk, absLevelKind, ConLeche.Level.eval]
        obtain ⟨b, hb, h⟩ := bind_eq_ok_iff.mp h
        cases b
        · exact norm_go_max_block hl hm hex ihu ihv (by
            simp only [Bool.false_eq_true, ↓reduceIte] at h; exact h)
        · simp only [↓reduceIte] at h
          obtain ⟨b1, hb1, h⟩ := bind_eq_ok_iff.mp h
          cases b1
          · exact norm_go_max_block hl hm hex ihu ihv (by
            simp only [Bool.false_eq_true, ↓reduceIte] at h; exact h)
          · simp only [↓reduceIte, bind_eq_ok_iff, Prod.exists, uncurry_apply_pair] at h
            obtain ⟨a, m1, ha, b2, m2, hb2, v1, hv1, h⟩ := h
            obtain ⟨hm1, wa, oa, ea⟩ := ihu memo a m1 hm ha
            obtain ⟨hm2, wb, ob, eb⟩ := ihv m1 b2 m2 hm1 hb2
            obtain ⟨wr, or, er⟩ := nf_union_spec wa oa wb ob hv1
            have hx : ∀ φ, evalList φ (absNF v1)
                = preEvalL φ (none.map absNF) (absLevel (.mk (.mk hh (.Max u v)))) := by
              intro φ
              rw [er, ea, eb]
              simp only [preEvalL, Option.map_none, hex]
            cases Result.ok_injective h
            exact ⟨hm2, wr, or, hx⟩
      | Imax u v =>
        obtain ⟨hu, hv⟩ := LevelWF.imax_inv hl
        simp only [absLevel_mk, absLevelKind, ConLeche.Level.imax.sizeOf_spec] at hn
        have ihu : ∀ memo0 a m1, MemoInv memo0 → level.norm_go u none memo0 = ok (a, m1) →
            NGPost u none a m1 := fun memo0 a m1 hm0 h0 =>
          ih u none memo0 a m1 hu (by simp; omega) (by simp) hm0 h0
        have ihv : ∀ memo0 a b m1, MemoInv memo0 → NFWF a → NFOK (absNF a) →
            level.norm_go v (some a) memo0 = ok (b, m1) → NGPost v (some a) b m1 :=
          fun memo0 a b m1 hm0 wa oa h0 =>
            ih v (some a) memo0 b m1 hv (by simp; omega) (by rintro a' ⟨⟩; exact ⟨wa, oa⟩) hm0 h0
        have hex : ∀ φ, ConLeche.Level.eval φ (absLevel (.mk (.mk hh (.Imax u v))))
            = if ConLeche.Level.eval φ (absLevel v) = 0 then 0
              else Max.max (ConLeche.Level.eval φ (absLevel u)) (ConLeche.Level.eval φ (absLevel v)) :=
          fun φ => by simp [absLevel_mk, absLevelKind, ConLeche.Level.eval]
        obtain ⟨b, hb, h⟩ := bind_eq_ok_iff.mp h
        cases b
        · exact norm_go_imax_block hl hm hex ihu ihv (by
            simp only [Bool.false_eq_true, ↓reduceIte] at h; exact h)
        · simp only [↓reduceIte] at h
          obtain ⟨b1, hb1, h⟩ := bind_eq_ok_iff.mp h
          cases b1
          · exact norm_go_imax_block hl hm hex ihu ihv (by
            simp only [Bool.false_eq_true, ↓reduceIte] at h; exact h)
          · simp only [↓reduceIte, bind_eq_ok_iff] at h
            obtain ⟨⟨a, m1⟩, ha, h⟩ := h
            obtain ⟨hm1, wa, oa, ea⟩ := ihu memo a m1 hm ha
            obtain ⟨hm2, wr, or, er⟩ := ihv m1 a r memo' hm1 wa oa h
            refine ⟨hm2, wr, or, fun φ => ?_⟩
            rw [er]
            simp only [preEvalL, Option.map_none, Option.map_some, hex, ea]
    | some a =>
      obtain ⟨wa, oa⟩ := hpre a rfl
      simp only [alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref, bind_ok] at h
      simp only [Option.isSome_some, ↓reduceIte] at hn
      -- every arm but `imax`: the normal form of the level, then `nf_imax`
      have other : ∀ (b v : alloc.vec.Vec level.Piece) (m1 : Memo),
          level.norm_go (.mk (.mk hh kl)) none memo = ok (b, m1) →
          level.nf_imax a b = ok v → NGPost (.mk (.mk hh kl)) (some a) v m1 := by
        intro b v m1 hb hr
        have hn' : 2 * sizeOf (absLevel (.mk (.mk hh kl))) + (if (none : Option (alloc.vec.Vec level.Piece)).isSome then 1 else 0) < n := by
          simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]; omega
        obtain ⟨hm1, wb, ob, eb⟩ := ih _ none memo b m1 hl hn' (by simp) hm hb
        obtain ⟨wr, or, er⟩ := nf_imax_spec wa oa wb ob hr
        refine ⟨hm1, wr, or, fun φ => ?_⟩
        rw [er, eb]
        simp only [preEvalL, Option.map_none, Option.map_some]
        simp
      cases kl with
      | Imax v w =>
        obtain ⟨hv, hw⟩ := LevelWF.imax_inv hl
        simp only [absLevel_mk, absLevelKind, ConLeche.Level.imax.sizeOf_spec] at hn
        obtain ⟨⟨b, m1⟩, hb, h⟩ := bind_eq_ok_iff.mp h
        simp only [uncurry_apply_pair] at h
        obtain ⟨v1, hv1, h⟩ := bind_eq_ok_iff.mp h
        obtain ⟨hm1, wb, ob, eb⟩ := ih v none memo b m1 hv (by simp; omega) (by simp) hm hb
        obtain ⟨w1, o1, e1⟩ := nf_union_spec wa oa wb ob hv1
        obtain ⟨hm2, wr, or, er⟩ := ih w (some v1) m1 r memo' hw (by simp; omega)
          (by rintro a' ⟨⟩; exact ⟨w1, o1⟩) hm1 h
        refine ⟨hm2, wr, or, fun φ => ?_⟩
        rw [er]
        simp only [preEvalL, Option.map_some, e1, eb, Option.map_none, absLevel_mk, absLevelKind,
          ConLeche.Level.eval]
        split <;> split <;> omega
      | Zero =>
        obtain ⟨⟨b, m1⟩, hb, h⟩ := bind_eq_ok_iff.mp h
        simp only [uncurry_apply_pair] at h
        obtain ⟨v, hv, h⟩ := bind_eq_ok_iff.mp h
        have := other b v m1 hb hv
        cases Result.ok_injective h
        exact this
      | Succ _ =>
        obtain ⟨⟨b, m1⟩, hb, h⟩ := bind_eq_ok_iff.mp h
        simp only [uncurry_apply_pair] at h
        obtain ⟨v, hv, h⟩ := bind_eq_ok_iff.mp h
        have := other b v m1 hb hv
        cases Result.ok_injective h
        exact this
      | Max _ _ =>
        obtain ⟨⟨b, m1⟩, hb, h⟩ := bind_eq_ok_iff.mp h
        simp only [uncurry_apply_pair] at h
        obtain ⟨v, hv, h⟩ := bind_eq_ok_iff.mp h
        have := other b v m1 hb hv
        cases Result.ok_injective h
        exact this
      | Param _ =>
        obtain ⟨⟨b, m1⟩, hb, h⟩ := bind_eq_ok_iff.mp h
        simp only [uncurry_apply_pair] at h
        obtain ⟨v, hv, h⟩ := bind_eq_ok_iff.mp h
        have := other b v m1 hb hv
        cases Result.ok_injective h
        exact this

theorem norm_go_spec {l : level.Level} {pre : Option (alloc.vec.Vec level.Piece)} {memo : Memo}
    {r : alloc.vec.Vec level.Piece} {memo' : Memo} (hl : LevelWF l)
    (hpre : ∀ a, pre = some a → NFWF a ∧ NFOK (absNF a)) (hm : MemoInv memo)
    (h : level.norm_go l pre memo = ok (r, memo')) :
    MemoInv memo' ∧ NFWF r ∧ NFOK (absNF r) ∧
      ∀ φ, evalList φ (absNF r) = preEvalL φ (pre.map absNF) (absLevel l) :=
  norm_go_spec_aux _ l pre memo r memo' hl (Nat.lt_succ_self _) hpre hm h

end ConRon.Refine.Level
