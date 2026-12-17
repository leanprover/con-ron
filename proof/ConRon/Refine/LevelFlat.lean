/-
`ConRon.Refine.LevelFlat` -- the cheap stage of the level comparison (task
#220, con-leche #678): `level::flat` is exact, `flat_le_from` and
`flat_beq_from` are con-leche's `flatLe` and list equality of the abstracted
readings, and the two simple-level fast paths are con-leche's.

The port's `flat_ins_from` orders bases by the port's hash, not Lean's
(DESIGN.md §3.2), so `flat` is not con-leche's `flat` literally; only its value
`evalFlat` is, which is all the soundness of the cheap stage reads.
-/
import ConRon.Refine.LevelCmpBase

open Aeneas Aeneas.Std Result
open ConRon.Generated ConRon.Generated.kernel

namespace ConRon.Refine.Level

/-- An offset base, abstracted. -/
def absFlatPiece (e : level.FlatPiece) : ConLeche.Level × Nat := (absLevel e.base, e.k.val)

/-- A cheap reading, as con-leche's `Flat`. -/
def absFlat (v : alloc.vec.Vec level.FlatPiece) : ConLeche.Level.Flat := v.val.map absFlatPiece

/-- Every base is a well-formed level. -/
def FlatWF (v : alloc.vec.Vec level.FlatPiece) : Prop := ∀ e ∈ v.val, LevelWF e.base

open ConLeche.Level (evalFlat eval)

/-! ## The simple-level fast paths -/

theorem is_zero_level_refines {l : level.Level} {b : Bool}
    (h : level.is_zero_level l = ok b) : b = (absLevel l == .zero) := by
  obtain ⟨⟨hh, k⟩⟩ := l
  cases k <;> simp [level.is_zero_level] at h <;> subst h <;> rfl

theorem is_simple_refines : ∀ (l : level.Level) {b : Bool},
    level.is_simple l = ok b → b = ConLeche.Level.isSimple (absLevel l) := by
  intro l
  induction l using Level.ind' with
  | succ hh u ih =>
    intro b h; rw [level.is_simple.eq_def] at h; simp only [arc_deref_eq, bind_ok] at h
    simpa [ConLeche.Level.isSimple] using ih h
  | _ =>
    intro b h; rw [level.is_simple.eq_def] at h; simp at h
    simp [← h, ConLeche.Level.isSimple]

theorem simple_view_val : ∀ (l : level.Level), LevelWF l → ∀ {x k},
    level.simple_view l = ok (x, k) →
      (absOptName x, k.val) = ConLeche.Level.simpleView (absLevel l) ∧
      ∀ n, x = some n → NameWF n := by
  intro l
  induction l using Level.ind' with
  | succ hh u ih =>
    intro hl x k h; rw [level.simple_view.eq_def] at h
    simp only [arc_deref_eq, bind_ok] at h
    obtain ⟨⟨y, j⟩, hy, h⟩ := bind_eq_ok_iff.mp h
    obtain ⟨i, hi, h⟩ := bind_eq_ok_iff.mp h
    cases Result.ok_injective h
    obtain ⟨e1, e2⟩ := ih (LevelWF.succ_inv hl) hy
    refine ⟨?_, e2⟩
    simp only [absLevel_mk, absLevelKind, ConLeche.Level.simpleView, ← e1, u64_add_one_val hi]
  | param hh n =>
    intro hl x k h; rw [level.simple_view.eq_def] at h; simp at h
    obtain ⟨rfl, rfl⟩ := h
    refine ⟨by simp [absOptName, ConLeche.Level.simpleView], ?_⟩
    rintro m ⟨⟩; exact LevelWF.param_inv hl
  | _ =>
    intro hl x k h; rw [level.simple_view.eq_def] at h; simp at h
    obtain ⟨rfl, rfl⟩ := h
    simp [absOptName, ConLeche.Level.simpleView]

theorem simple_le_refines {l r : level.Level} (hl : LevelWF l) (hr : LevelWF r) {c : Bool}
    (h : level.simple_le l r = ok c) : c = ConLeche.Level.simpleLe (absLevel l) (absLevel r) := by
  rw [level.simple_le] at h
  obtain ⟨⟨x, k⟩, hx, h⟩ := bind_eq_ok_iff.mp h
  obtain ⟨⟨y, m⟩, hy, h⟩ := bind_eq_ok_iff.mp h
  obtain ⟨e1, w1⟩ := simple_view_val l hl hx
  obtain ⟨e2, w2⟩ := simple_view_val r hr hy
  rw [ConLeche.Level.simpleLe, ← e1, ← e2]
  cases x with
  | none =>
    cases Result.ok_injective h
    simp [absOptName]
  | some x1 =>
    cases y with
    | none => cases Result.ok_injective h; simp [absOptName]
    | some y1 =>
      simp only at h
      obtain ⟨b, hb, h⟩ := bind_eq_ok_iff.mp h
      have := ConRon.Refine.Name.beq_refines (w1 x1 rfl) (w2 y1 rfl) hb
      subst this
      by_cases hxy : absName x1 = absName y1 <;> simp [hxy] at h <;> subst h <;>
        simp [absOptName, hxy]

/-! ## Vector plumbing -/

@[simp] theorem flat_piece_dup_eq (e : level.FlatPiece) : level.flat_piece_dup e = ok e := by
  simp [level.flat_piece_dup]

@[simp] theorem vec_new_val' (α : Type) : (alloc.vec.Vec.new α).val = [] := rfl

@[simp] theorem usize_zero_val' : (0#usize).val = 0 := rfl

theorem evalFlat_append (φ : ConLeche.Name → Nat) :
    ∀ a b : ConLeche.Level.Flat, evalFlat φ (a ++ b) = max (evalFlat φ a) (evalFlat φ b)
  | [], b => by simp [evalFlat]
  | e :: a, b => by simp only [List.cons_append, evalFlat, evalFlat_append φ a b]; omega

theorem absFlat_eq (w : alloc.vec.Vec level.FlatPiece) : absFlat w = w.val.map absFlatPiece := rfl

theorem absFlat_drop (fs : alloc.vec.Vec level.FlatPiece) (n : Nat) :
    (absFlat fs).drop n = (fs.val.drop n).map absFlatPiece := by
  rw [absFlat, List.map_drop]

theorem flatWF_drop {fs : alloc.vec.Vec level.FlatPiece} (h : FlatWF fs) (n : Nat) :
    ∀ e ∈ fs.val.drop n, LevelWF e.base := fun e he => h e (List.mem_of_mem_drop he)

theorem flatWF_of {w : alloc.vec.Vec level.FlatPiece} {l : List level.FlatPiece} (hw : w.val = l)
    (h : ∀ e ∈ l, LevelWF e.base) : FlatWF w := fun e he => h e (hw ▸ he)

theorem flat_copy_from_val {fs : alloc.vec.Vec level.FlatPiece} :
    ∀ k (i : Std.Usize) (acc w : alloc.vec.Vec level.FlatPiece), fs.length - i.val ≤ k →
      level.flat_copy_from fs i acc = ok w → w.val = acc.val ++ fs.val.drop i.val := by
  intro k
  induction k with
  | zero =>
    intro i acc w hk h
    rw [level.flat_copy_from.eq_def] at h; dsimp only at h
    split at h
    · cases Result.ok_injective h
      rw [List.drop_eq_nil_of_le (by scalar_tac)]; simp
    · scalar_tac
  | succ k ih =>
    intro i acc w hk h
    rw [level.flat_copy_from.eq_def] at h; dsimp only at h
    split at h
    · cases Result.ok_injective h
      rw [List.drop_eq_nil_of_le (by scalar_tac)]; simp
    · have hb : i.val < fs.val.length := by scalar_tac
      have hmax : i.val + 1 ≤ Std.Usize.max := by have := fs.slice.property; scalar_tac
      obtain ⟨i2, hi2, hi2v⟩ := usize_add_ok hmax
      obtain ⟨y, hy, hyv⟩ := WP.spec_imp_exists (alloc.vec.Vec.index_usize_spec fs i hb)
      simp only [alloc.vec.Vec.index_slice_index, bind_eq_ok_iff, hy, hi2, flat_piece_dup_eq,
        bind_ok] at h
      obtain ⟨o1, ho1, h⟩ := h
      have h2 := ih i2 o1 w (by scalar_tac) h
      rw [h2, vec_push_val ho1, hyv, hi2v, List.drop_eq_getElem_cons hb]
      simp

/-! ## Insertion and union, by value -/

theorem flat_ins_from_val {e : level.FlatPiece} (he : LevelWF e.base)
    {fs : alloc.vec.Vec level.FlatPiece} (hfs : FlatWF fs) :
    ∀ k (i : Std.Usize) (acc w : alloc.vec.Vec level.FlatPiece), fs.length - i.val ≤ k →
      FlatWF acc → level.flat_ins_from e fs i acc = ok w →
      FlatWF w ∧ ∀ φ, evalFlat φ (absFlat w) = max (evalFlat φ (absFlat acc))
        (max (eval φ (absLevel e.base) + e.k.val) (evalFlat φ ((absFlat fs).drop i.val))) := by
  intro k
  induction k with
  | zero =>
    intro i acc w hk hacc h
    rw [level.flat_ins_from.eq_def] at h; dsimp only at h
    split at h
    · have hw := vec_push_val h
      refine ⟨flatWF_of hw ?_, fun φ => ?_⟩
      · intro x hx
        rcases List.mem_append.mp hx with hx | hx
        · exact hacc x hx
        · rw [List.mem_singleton.mp hx]; exact he
      rw [absFlat_eq, hw, absFlat_drop, List.drop_eq_nil_of_le (by scalar_tac)]
      simp only [List.map_append, evalFlat_append, List.map_nil, List.map_cons, evalFlat,
        absFlatPiece, ← absFlat_eq]
    · scalar_tac
  | succ k ih =>
    intro i acc w hk hacc h
    rw [level.flat_ins_from.eq_def] at h; dsimp only at h
    split at h
    · have hw := vec_push_val h
      refine ⟨flatWF_of hw ?_, fun φ => ?_⟩
      · intro x hx
        rcases List.mem_append.mp hx with hx | hx
        · exact hacc x hx
        · rw [List.mem_singleton.mp hx]; exact he
      rw [absFlat_eq, hw, absFlat_drop, List.drop_eq_nil_of_le (by scalar_tac)]
      simp only [List.map_append, evalFlat_append, List.map_nil, List.map_cons, evalFlat,
        absFlatPiece, ← absFlat_eq]
    · have hb : i.val < fs.val.length := by scalar_tac
      have hmax : i.val + 1 ≤ Std.Usize.max := by have := fs.slice.property; scalar_tac
      obtain ⟨i2, hi2, hi2v⟩ := usize_add_ok hmax
      obtain ⟨y, hy, hyv⟩ := WP.spec_imp_exists (alloc.vec.Vec.index_usize_spec fs i hb)
      have hyWF : LevelWF y.base := by rw [hyv]; exact hfs _ (List.getElem_mem hb)
      have hdrop0 : fs.val.drop i.val = y :: fs.val.drop i2.val := by
        rw [List.drop_eq_getElem_cons hb, hyv, hi2v]
      have hdrop : (absFlat fs).drop i.val = absFlatPiece y :: (absFlat fs).drop i2.val := by
        rw [absFlat_drop, absFlat_drop, hdrop0]; rfl
      simp only [alloc.vec.Vec.index_slice_index, bind_eq_ok_iff, hy, bind_ok] at h
      obtain ⟨b, hb', h⟩ := h
      have hbeq := level_beq_exact' he hyWF hb'
      rw [hdrop]
      cases b
      · simp only [Bool.false_eq_true, ite_false, bind_eq_ok_iff] at h
        obtain ⟨h1, -, h2, -, h⟩ := h
        split at h
        · obtain ⟨a1, ha1, h⟩ := bind_eq_ok_iff.mp h
          have hw := flat_copy_from_val _ i a1 w (Nat.le_refl _) h
          rw [vec_push_val ha1, hdrop0] at hw
          refine ⟨flatWF_of hw ?_, fun φ => ?_⟩
          · intro x hx
            simp only [List.append_assoc, List.mem_append, List.mem_cons,
              List.cons_append, List.nil_append] at hx
            rcases hx with hx | rfl | rfl | hx
            · exact hacc x hx
            · exact he
            · exact hyWF
            · exact flatWF_drop hfs _ x hx
          rw [absFlat_eq, hw]
          simp only [List.map_append, evalFlat_append, List.map_nil, List.map_cons, evalFlat,
            absFlatPiece, ← absFlat_eq, ← absFlat_drop]
          omega
        · simp only [flat_piece_dup_eq, bind_ok, bind_eq_ok_iff, hi2] at h
          obtain ⟨a1, ha1, h⟩ := h
          obtain ⟨hw1, hw2⟩ := ih i2 a1 w (by scalar_tac)
            (flatWF_of (vec_push_val ha1) (by
              intro x hx
              rcases List.mem_append.mp hx with hx | hx
              · exact hacc x hx
              · rw [List.mem_singleton.mp hx]; exact hyWF)) h
          refine ⟨hw1, fun φ => ?_⟩
          rw [hw2, absFlat_eq a1, vec_push_val ha1]
          simp only [List.map_append, evalFlat_append, List.map_cons, List.map_nil, evalFlat,
            absFlatPiece, ← absFlat_eq]
          omega
      · simp only [ite_true, bind_eq_ok_iff] at h
        obtain ⟨kk, hkk, a1, ha1, i3, hi3, h⟩ := h
        rw [hi2] at hi3; cases Result.ok_injective hi3
        have hw := flat_copy_from_val _ i2 a1 w (Nat.le_refl _) h
        rw [vec_push_val ha1] at hw
        have hbase : absLevel e.base = absLevel y.base := by simpa using hbeq.symm
        have hkv : kk.val = max y.k.val e.k.val := by
          split at hkk <;> cases Result.ok_injective hkk <;> scalar_tac
        refine ⟨flatWF_of hw ?_, fun φ => ?_⟩
        · intro x hx
          simp only [List.append_assoc, List.mem_append, List.mem_cons,
            List.cons_append, List.nil_append] at hx
          rcases hx with hx | rfl | hx
          · exact hacc x hx
          · exact he
          · exact flatWF_drop hfs _ x hx
        rw [absFlat_eq, hw]
        simp only [List.map_append, evalFlat_append, List.map_cons, List.map_nil, evalFlat,
          absFlatPiece, hkv, hbase, ← absFlat_eq, ← absFlat_drop]
        omega

theorem flat_union_from_val {b : alloc.vec.Vec level.FlatPiece} (hb : FlatWF b) :
    ∀ k (i : Std.Usize) (acc w : alloc.vec.Vec level.FlatPiece), b.length - i.val ≤ k →
      FlatWF acc → level.flat_union_from acc b i = ok w →
      FlatWF w ∧ ∀ φ, evalFlat φ (absFlat w) =
        max (evalFlat φ (absFlat acc)) (evalFlat φ ((absFlat b).drop i.val)) := by
  intro k
  induction k with
  | zero =>
    intro i acc w hk hacc h
    rw [level.flat_union_from.eq_def] at h; dsimp only at h
    split at h
    · cases Result.ok_injective h
      refine ⟨hacc, fun φ => ?_⟩
      rw [absFlat_drop, List.drop_eq_nil_of_le (by scalar_tac)]; simp [evalFlat]
    · scalar_tac
  | succ k ih =>
    intro i acc w hk hacc h
    rw [level.flat_union_from.eq_def] at h; dsimp only at h
    split at h
    · cases Result.ok_injective h
      refine ⟨hacc, fun φ => ?_⟩
      rw [absFlat_drop, List.drop_eq_nil_of_le (by scalar_tac)]; simp [evalFlat]
    · have hb' : i.val < b.val.length := by scalar_tac
      have hmax : i.val + 1 ≤ Std.Usize.max := by have := b.slice.property; scalar_tac
      obtain ⟨i2, hi2, hi2v⟩ := usize_add_ok hmax
      obtain ⟨y, hy, hyv⟩ := WP.spec_imp_exists (alloc.vec.Vec.index_usize_spec b i hb')
      have hyWF : LevelWF y.base := by rw [hyv]; exact hb _ (List.getElem_mem hb')
      have hdrop : (absFlat b).drop i.val = absFlatPiece y :: (absFlat b).drop i2.val := by
        rw [absFlat_drop, absFlat_drop, List.drop_eq_getElem_cons hb', hyv, hi2v]; rfl
      simp only [alloc.vec.Vec.index_slice_index, bind_eq_ok_iff, hy, flat_piece_dup_eq, hi2,
        bind_ok] at h
      obtain ⟨a1, ha1, h⟩ := h
      obtain ⟨w1, e1⟩ := flat_ins_from_val hyWF hacc acc.length 0#usize _ a1 (by scalar_tac)
        (fun x hx => by simp at hx) ha1
      obtain ⟨w2, e2⟩ := ih i2 a1 w (by scalar_tac) w1 h
      refine ⟨w2, fun φ => ?_⟩
      rw [e2, e1, hdrop]
      simp only [evalFlat, absFlatPiece, absFlat_eq, vec_new_val', List.map_nil,
        usize_zero_val', List.drop_zero]
      omega

/-! ## `flat_prune`, literally -/

/-- `flatPrune`'s fold. -/
def pruneStep (c : Nat) (e : ConLeche.Level × Nat) : Nat :=
  if e.1 == .zero then Nat.max c e.2 else c

theorem flat_const_from_val {fs : alloc.vec.Vec level.FlatPiece} :
    ∀ k (i : Std.Usize) (c c' : Std.U64), fs.length - i.val ≤ k →
      level.flat_const_from fs i c = ok c' →
      c'.val = ((absFlat fs).drop i.val).foldl pruneStep c.val := by
  intro k
  induction k with
  | zero =>
    intro i c c' hk h
    rw [level.flat_const_from.eq_def] at h; dsimp only at h
    split at h
    · cases Result.ok_injective h
      rw [absFlat_drop, List.drop_eq_nil_of_le (by scalar_tac)]; rfl
    · scalar_tac
  | succ k ih =>
    intro i c c' hk h
    rw [level.flat_const_from.eq_def] at h; dsimp only at h
    split at h
    · cases Result.ok_injective h
      rw [absFlat_drop, List.drop_eq_nil_of_le (by scalar_tac)]; rfl
    · have hb : i.val < fs.val.length := by scalar_tac
      have hmax : i.val + 1 ≤ Std.Usize.max := by have := fs.slice.property; scalar_tac
      obtain ⟨i2, hi2, hi2v⟩ := usize_add_ok hmax
      obtain ⟨y, hy, hyv⟩ := WP.spec_imp_exists (alloc.vec.Vec.index_usize_spec fs i hb)
      have hdrop : (absFlat fs).drop i.val = absFlatPiece y :: (absFlat fs).drop i2.val := by
        rw [absFlat_drop, absFlat_drop, List.drop_eq_getElem_cons hb, hyv, hi2v]; rfl
      simp only [alloc.vec.Vec.index_slice_index, bind_eq_ok_iff, hy, hi2, bind_ok] at h
      obtain ⟨b, hb', h⟩ := h
      have hz := is_zero_level_refines hb'
      rw [hdrop, List.foldl_cons]
      cases b
      · simp only [Bool.false_eq_true, ite_false] at h
        rw [ih i2 c c' (by scalar_tac) h]
        simp only [pruneStep, absFlatPiece, ← hz, Bool.false_eq_true, ite_false]
      · simp only [ite_true] at h
        split at h
        · rw [ih i2 _ c' (by scalar_tac) h]
          simp only [pruneStep, absFlatPiece, ← hz, ite_true]
          congr 1; scalar_tac
        · rw [ih i2 _ c' (by scalar_tac) h]
          simp only [pruneStep, absFlatPiece, ← hz, ite_true]
          congr 1; scalar_tac

theorem flat_above_from_val {fs : alloc.vec.Vec level.FlatPiece} (c : Std.U64) :
    ∀ k (i : Std.Usize) (b : Bool), fs.length - i.val ≤ k →
      level.flat_above_from fs i c = ok b →
      b = ((absFlat fs).drop i.val).any
        (fun e => !(e.1 == .zero) && decide (c.val ≤ e.2)) := by
  intro k
  induction k with
  | zero =>
    intro i b hk h
    rw [level.flat_above_from.eq_def] at h; dsimp only at h
    split at h
    · cases Result.ok_injective h
      rw [absFlat_drop, List.drop_eq_nil_of_le (by scalar_tac)]; rfl
    · scalar_tac
  | succ k ih =>
    intro i b hk h
    rw [level.flat_above_from.eq_def] at h; dsimp only at h
    split at h
    · cases Result.ok_injective h
      rw [absFlat_drop, List.drop_eq_nil_of_le (by scalar_tac)]; rfl
    · have hb : i.val < fs.val.length := by scalar_tac
      have hmax : i.val + 1 ≤ Std.Usize.max := by have := fs.slice.property; scalar_tac
      obtain ⟨i2, hi2, hi2v⟩ := usize_add_ok hmax
      obtain ⟨y, hy, hyv⟩ := WP.spec_imp_exists (alloc.vec.Vec.index_usize_spec fs i hb)
      have hdrop : (absFlat fs).drop i.val = absFlatPiece y :: (absFlat fs).drop i2.val := by
        rw [absFlat_drop, absFlat_drop, List.drop_eq_getElem_cons hb, hyv, hi2v]; rfl
      simp only [alloc.vec.Vec.index_slice_index, bind_eq_ok_iff, hy, hi2, bind_ok] at h
      obtain ⟨z, hz', h⟩ := h
      have hz := is_zero_level_refines hz'
      rw [hdrop, List.any_cons]
      cases z
      · simp only [Bool.false_eq_true, ite_false] at h
        split at h
        · cases Result.ok_injective h
          simp only [absFlatPiece, ← hz, Bool.not_false, Bool.true_and]
          have : c.val ≤ y.k.val := by scalar_tac
          simp [this]
        · rw [ih i2 b (by scalar_tac) h]
          simp only [absFlatPiece, ← hz, Bool.not_false, Bool.true_and]
          have : ¬ c.val ≤ y.k.val := by scalar_tac
          simp [this]
      · simp only [ite_true] at h
        rw [ih i2 b (by scalar_tac) h]
        simp [absFlatPiece, ← hz]

theorem flat_drop_consts_from_val {fs : alloc.vec.Vec level.FlatPiece} :
    ∀ k (i : Std.Usize) (acc w : alloc.vec.Vec level.FlatPiece), fs.length - i.val ≤ k →
      level.flat_drop_consts_from fs i acc = ok w →
      w.val = acc.val ++ (fs.val.drop i.val).filter (fun e => !(absLevel e.base == .zero)) := by
  intro k
  induction k with
  | zero =>
    intro i acc w hk h
    rw [level.flat_drop_consts_from.eq_def] at h; dsimp only at h
    split at h
    · cases Result.ok_injective h
      rw [List.drop_eq_nil_of_le (by scalar_tac)]; simp
    · scalar_tac
  | succ k ih =>
    intro i acc w hk h
    rw [level.flat_drop_consts_from.eq_def] at h; dsimp only at h
    split at h
    · cases Result.ok_injective h
      rw [List.drop_eq_nil_of_le (by scalar_tac)]; simp
    · have hb : i.val < fs.val.length := by scalar_tac
      have hmax : i.val + 1 ≤ Std.Usize.max := by have := fs.slice.property; scalar_tac
      obtain ⟨i2, hi2, hi2v⟩ := usize_add_ok hmax
      obtain ⟨y, hy, hyv⟩ := WP.spec_imp_exists (alloc.vec.Vec.index_usize_spec fs i hb)
      have hdrop : fs.val.drop i.val = y :: fs.val.drop i2.val := by
        rw [List.drop_eq_getElem_cons hb, hyv, hi2v]
      simp only [alloc.vec.Vec.index_slice_index, bind_eq_ok_iff, hy, hi2, bind_ok,
        flat_piece_dup_eq] at h
      obtain ⟨z, hz', h⟩ := h
      have hz := is_zero_level_refines hz'
      rw [hdrop, List.filter_cons]
      cases z
      · simp only [Bool.false_eq_true, ite_false, bind_eq_ok_iff] at h
        obtain ⟨a1, ha1, h⟩ := h
        rw [ih i2 a1 w (by scalar_tac) h, vec_push_val ha1, ← hz]
        simp
      · simp only [ite_true] at h
        rw [ih i2 acc w (by scalar_tac) h, ← hz]
        simp

theorem flat_prune_val {fs w : alloc.vec.Vec level.FlatPiece} (hfs : FlatWF fs)
    (h : level.flat_prune fs = ok w) :
    FlatWF w ∧ absFlat w = ConLeche.Level.flatPrune (absFlat fs) := by
  rw [level.flat_prune] at h
  obtain ⟨c, hc, h⟩ := bind_eq_ok_iff.mp h
  obtain ⟨b, hb, h⟩ := bind_eq_ok_iff.mp h
  have ec := flat_const_from_val fs.length 0#usize 0#u64 c (by scalar_tac) hc
  have eb := flat_above_from_val c fs.length 0#usize b (by scalar_tac) hb
  simp only [usize_zero_val', List.drop_zero] at ec eb
  have hfold : ConLeche.Level.flatPrune (absFlat fs) = if (absFlat fs).any
      (fun e => !(e.1 == .zero) && decide (c.val ≤ e.2))
      then (absFlat fs).filter (fun e => !(e.1 == .zero)) else absFlat fs := by
    rw [ConLeche.Level.flatPrune, ec]; rfl
  rw [hfold, ← eb]
  cases b
  · cases Result.ok_injective h
    exact ⟨hfs, rfl⟩
  · simp only [ite_true] at h ⊢
    have hw := flat_drop_consts_from_val fs.length 0#usize _ w (by scalar_tac) h
    simp only [vec_new_val', List.nil_append, usize_zero_val', List.drop_zero] at hw
    refine ⟨fun x hx => hfs x (List.mem_of_mem_filter (hw ▸ hx)), ?_⟩
    rw [absFlat_eq, hw, absFlat_eq, List.filter_map]
    rfl

/-! ## `flat_succ`, literally -/

theorem vec_index_mut_set {α : Type} {v : alloc.vec.Vec α} {i : Std.Usize} {x : α}
    {f : α → alloc.vec.Vec α}
    (h : alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice α) v i = ok (x, f)) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) v i = ok x ∧
      f = alloc.vec.Vec.set v i := by
  rw [alloc.vec.Vec.index_mut_slice_index, alloc.vec.Vec.index_mut_usize] at h
  simp only [bind_tc_eq, bind_eq_ok_iff] at h
  obtain ⟨y, hy, h⟩ := h
  have e := Result.ok_injective h
  simp only [Prod.mk.injEq] at e
  obtain ⟨rfl, rfl⟩ := e
  exact ⟨by rw [alloc.vec.Vec.index_slice_index]; exact hy, rfl⟩

/-- `flatSucc`'s offset step. -/
def succPiece (e : ConLeche.Level × Nat) : ConLeche.Level × Nat := (e.1, e.2 + 1)

theorem flat_succ_from_val :
    ∀ k (fs : alloc.vec.Vec level.FlatPiece) (i : Std.Usize) (w : alloc.vec.Vec level.FlatPiece),
      fs.length - i.val ≤ k → FlatWF fs → level.flat_succ_from fs i = ok w →
      FlatWF w ∧ absFlat w = (absFlat fs).take i.val ++ ((absFlat fs).drop i.val).map succPiece := by
  intro k
  induction k with
  | zero =>
    intro fs i w hk hfs h
    rw [level.flat_succ_from.eq_def] at h; dsimp only at h
    split at h
    · cases Result.ok_injective h
      refine ⟨hfs, ?_⟩
      rw [List.drop_eq_nil_of_le (by simp [absFlat]; scalar_tac),
        List.take_of_length_le (by simp [absFlat]; scalar_tac)]; simp
    · scalar_tac
  | succ k ih =>
    intro fs i w hk hfs h
    rw [level.flat_succ_from.eq_def] at h; dsimp only at h
    split at h
    · cases Result.ok_injective h
      refine ⟨hfs, ?_⟩
      rw [List.drop_eq_nil_of_le (by simp [absFlat]; scalar_tac),
        List.take_of_length_le (by simp [absFlat]; scalar_tac)]; simp
    · have hb : i.val < fs.val.length := by scalar_tac
      have hmax : i.val + 1 ≤ Std.Usize.max := by have := fs.slice.property; scalar_tac
      obtain ⟨i3, hi3, hi3v⟩ := usize_add_ok hmax
      obtain ⟨y, hy, hyv⟩ := WP.spec_imp_exists (alloc.vec.Vec.index_usize_spec fs i hb)
      simp only [alloc.vec.Vec.index_slice_index, bind_eq_ok_iff, hy, hi3, bind_ok] at h
      obtain ⟨i2, hi2, ⟨fp1, back⟩, hm, h⟩ := h
      obtain ⟨hm1, hback⟩ := vec_index_mut_set hm
      rw [alloc.vec.Vec.index_slice_index, hy] at hm1
      cases Result.ok_injective hm1
      subst hback
      have hi2v := u64_add_one_val hi2
      have hfs1v : (alloc.vec.Vec.set fs i { y with k := i2 }).val =
          fs.val.set i.val { y with k := i2 } := by
        rw [alloc.vec.Vec.set_val_eq]
      have hwf1 : FlatWF (alloc.vec.Vec.set fs i { y with k := i2 }) := by
        intro x hx; rw [hfs1v] at hx
        rcases List.mem_or_eq_of_mem_set hx with hx | rfl
        · exact hfs x hx
        · show LevelWF y.base
          rw [hyv]; exact hfs _ (List.getElem_mem hb)
      have hlen1 : (alloc.vec.Vec.set fs i { y with k := i2 }).length = fs.length := by
        simp only [alloc.vec.Vec.length, hfs1v, List.length_set]
      obtain ⟨hw1, hw2⟩ := ih _ i3 w (by rw [hlen1]; scalar_tac) hwf1 h
      refine ⟨hw1, ?_⟩
      rw [hw2]
      have hsplit : fs.val = fs.val.take i.val ++ y :: fs.val.drop (i.val + 1) := by
        rw [hyv, List.getElem_cons_drop, List.take_append_drop]
      have hset : (alloc.vec.Vec.set fs i { y with k := i2 }).val =
          fs.val.take i.val ++ { y with k := i2 } :: fs.val.drop (i.val + 1) := by
        rw [hfs1v, List.set_eq_take_append_cons_drop]; simp only [hb, ↓reduceIte]
      have hT : ((fs.val.take i.val).map absFlatPiece).length = i.val := by simp; omega
      have hA : absFlat fs = (fs.val.take i.val).map absFlatPiece ++
          absFlatPiece y :: (fs.val.drop (i.val + 1)).map absFlatPiece := by
        rw [absFlat_eq]; conv_lhs => rw [hsplit]
        simp
      have hB : absFlat (alloc.vec.Vec.set fs i { y with k := i2 }) =
          (fs.val.take i.val).map absFlatPiece ++
          absFlatPiece { y with k := i2 } :: (fs.val.drop (i.val + 1)).map absFlatPiece := by
        rw [absFlat_eq, hset]; simp
      rw [hA, hB, hi3v]
      generalize (fs.val.take i.val).map absFlatPiece = T at hT ⊢
      generalize (fs.val.drop (i.val + 1)).map absFlatPiece = D
      rw [← hT]
      simp [succPiece, absFlatPiece, hi2v, List.take_length_add_append]

theorem flat_succ_val {fs w : alloc.vec.Vec level.FlatPiece} (hfs : FlatWF fs)
    (h : level.flat_succ fs = ok w) :
    FlatWF w ∧ absFlat w = ConLeche.Level.flatSucc (absFlat fs) := by
  rw [level.flat_succ] at h
  dsimp only at h
  split at h
  · obtain ⟨z, hz, h⟩ := bind_eq_ok_iff.mp h
    have hw := push_new_val h
    have he : fs.val = [] := ConRon.Refine.HashMap.vec_len_eq_zero_iff.mp ‹_›
    refine ⟨fun x hx => ?_, ?_⟩
    · rw [hw] at hx; simp at hx; subst hx; exact zero_wf' hz
    · rw [absFlat_eq, hw, absFlat_eq, he]
      simp [ConLeche.Level.flatSucc, absFlatPiece, zero_refines hz]
  · obtain ⟨hw1, hw2⟩ := flat_succ_from_val fs.length fs 0#usize w (by scalar_tac) hfs h
    refine ⟨hw1, ?_⟩
    have hne : fs.val ≠ [] := by intro he; apply ‹¬_›; scalar_tac
    rw [hw2]
    simp [ConLeche.Level.flatSucc, absFlat_eq, hne, succPiece]

/-! ## The readers, literally -/

theorem u64_sub_one_val {m i : Std.U64} (h : m - 1#u64 = ok i) : i.val + 1 = m.val := by
  have he := Std.UScalar.sub_equiv m 1#u64
  rw [h] at he
  simp only [Result.match.ok] at he
  have := he.2.1
  simp at this; omega

theorem add_offset_val {b : level.Level} (hb : LevelWF b) :
    ∀ n (k : Std.U64) (w : level.Level), k.val = n → level.add_offset b k = ok w →
      absLevel w = ConLeche.Level.addOffset (absLevel b) n ∧ LevelWF w := by
  intro n
  induction n with
  | zero =>
    intro k w hk h
    rw [level.add_offset.eq_def] at h
    have hk0 : k = 0#u64 := by scalar_tac
    simp only [hk0, ↓reduceIte, level_dup_eq] at h
    cases Result.ok_injective h
    exact ⟨rfl, hb⟩
  | succ n ih =>
    intro k w hk h
    rw [level.add_offset.eq_def] at h
    have hk0 : k ≠ 0#u64 := by intro e; subst e; simp at hk
    simp only [hk0, ↓reduceIte] at h
    obtain ⟨i, hi, h⟩ := bind_eq_ok_iff.mp h
    obtain ⟨l, hl, h⟩ := bind_eq_ok_iff.mp h
    have hiv := u64_sub_one_val hi
    obtain ⟨e1, w1⟩ := ih i l (by omega) hl
    exact ⟨by rw [succ_refines h, e1]; rfl, succ_wf w1 h⟩

theorem flat_to_level_from_val {fs : alloc.vec.Vec level.FlatPiece} (hfs : FlatWF fs) :
    ∀ k (i : Std.Usize) (w : level.Level), fs.length - i.val ≤ k →
      level.flat_to_level_from fs i = ok w →
      absLevel w = ConLeche.Level.flatToLevel ((absFlat fs).drop i.val) ∧ LevelWF w := by
  intro k
  induction k with
  | zero =>
    intro i w hk h
    rw [level.flat_to_level_from.eq_def] at h; dsimp only at h
    split at h
    · rw [absFlat_drop, List.drop_eq_nil_of_le (by scalar_tac)]
      exact ⟨zero_refines h, zero_wf' h⟩
    · scalar_tac
  | succ k ih =>
    intro i w hk h
    rw [level.flat_to_level_from.eq_def] at h; dsimp only at h
    split at h
    · rw [absFlat_drop, List.drop_eq_nil_of_le (by scalar_tac)]
      exact ⟨zero_refines h, zero_wf' h⟩
    · have hb : i.val < fs.val.length := by scalar_tac
      have hmax : i.val + 1 ≤ Std.Usize.max := by have := fs.slice.property; scalar_tac
      obtain ⟨i2, hi2, hi2v⟩ := usize_add_ok hmax
      obtain ⟨y, hy, hyv⟩ := WP.spec_imp_exists (alloc.vec.Vec.index_usize_spec fs i hb)
      have hyWF : LevelWF y.base := by rw [hyv]; exact hfs _ (List.getElem_mem hb)
      have hdrop : (absFlat fs).drop i.val = absFlatPiece y :: (absFlat fs).drop i2.val := by
        rw [absFlat_drop, absFlat_drop, List.drop_eq_getElem_cons hb, hyv, hi2v]; rfl
      simp only [alloc.vec.Vec.index_slice_index, hy, hi2, bind_ok] at h
      rw [hdrop]
      split at h
      · have hnil : (absFlat fs).drop i2.val = [] := by
          rw [absFlat_drop, List.drop_eq_nil_of_le (by scalar_tac)]; rfl
        rw [hnil]
        obtain ⟨e1, w1⟩ := add_offset_val hyWF _ y.k w rfl h
        exact ⟨e1, w1⟩
      · obtain ⟨l, hl, h⟩ := bind_eq_ok_iff.mp h
        obtain ⟨l1, hl1, h⟩ := bind_eq_ok_iff.mp h
        obtain ⟨e1, w1⟩ := add_offset_val hyWF _ y.k l rfl hl
        obtain ⟨e2, w2⟩ := ih i2 l1 (by scalar_tac) hl1
        have hb2 : i2.val < fs.val.length := by scalar_tac
        have hcons : (absFlat fs).drop i2.val =
            absFlatPiece fs.val[i2.val] :: (absFlat fs).drop (i2.val + 1) := by
          rw [absFlat_drop, absFlat_drop, List.drop_eq_getElem_cons hb2]; rfl
        refine ⟨?_, max_wf w1 w2 h⟩
        rw [max_refines h, e1, e2, hcons]
        rfl

theorem flat_any_offset_from_val {fs : alloc.vec.Vec level.FlatPiece} :
    ∀ k (i : Std.Usize) (b : Bool), fs.length - i.val ≤ k →
      level.flat_any_offset_from fs i = ok b →
      b = ((absFlat fs).drop i.val).any (fun e => e.2 != 0) := by
  intro k
  induction k with
  | zero =>
    intro i b hk h
    rw [level.flat_any_offset_from.eq_def] at h; dsimp only at h
    split at h
    · cases Result.ok_injective h
      rw [absFlat_drop, List.drop_eq_nil_of_le (by scalar_tac)]; rfl
    · scalar_tac
  | succ k ih =>
    intro i b hk h
    rw [level.flat_any_offset_from.eq_def] at h; dsimp only at h
    split at h
    · cases Result.ok_injective h
      rw [absFlat_drop, List.drop_eq_nil_of_le (by scalar_tac)]; rfl
    · have hb : i.val < fs.val.length := by scalar_tac
      have hmax : i.val + 1 ≤ Std.Usize.max := by have := fs.slice.property; scalar_tac
      obtain ⟨i2, hi2, hi2v⟩ := usize_add_ok hmax
      obtain ⟨y, hy, hyv⟩ := WP.spec_imp_exists (alloc.vec.Vec.index_usize_spec fs i hb)
      have hdrop : (absFlat fs).drop i.val = absFlatPiece y :: (absFlat fs).drop i2.val := by
        rw [absFlat_drop, absFlat_drop, List.drop_eq_getElem_cons hb, hyv, hi2v]; rfl
      simp only [alloc.vec.Vec.index_slice_index, hy, hi2, bind_ok] at h
      rw [hdrop, List.any_cons]
      split at h
      · cases Result.ok_injective h
        have : y.k.val ≠ 0 := by scalar_tac
        simp [absFlatPiece, this]
      · rw [ih i2 b (by scalar_tac) h]
        have : y.k.val = 0 := by scalar_tac
        simp [absFlatPiece, this]

theorem flat_beq_from_val {a b : alloc.vec.Vec level.FlatPiece} (ha : FlatWF a) (hb : FlatWF b) :
    ∀ k (i : Std.Usize), a.length - i.val ≤ k →
      level.flat_beq_from a b i = ok true → (absFlat a).drop i.val = (absFlat b).drop i.val := by
  intro k
  induction k with
  | zero =>
    intro i hk h
    rw [level.flat_beq_from.eq_def] at h; dsimp only at h
    split at h
    · split at h
      · rw [absFlat_drop, absFlat_drop, List.drop_eq_nil_of_le (by scalar_tac),
          List.drop_eq_nil_of_le (by scalar_tac)]
      · simp at h
    · scalar_tac
  | succ k ih =>
    intro i hk h
    rw [level.flat_beq_from.eq_def] at h; dsimp only at h
    split at h
    · split at h
      · rw [absFlat_drop, absFlat_drop, List.drop_eq_nil_of_le (by scalar_tac),
          List.drop_eq_nil_of_le (by scalar_tac)]
      · simp at h
    · split at h
      · simp at h
      · have hia : i.val < a.val.length := by scalar_tac
        have hib : i.val < b.val.length := by scalar_tac
        have hmax : i.val + 1 ≤ Std.Usize.max := by have := a.slice.property; scalar_tac
        obtain ⟨i2, hi2, hi2v⟩ := usize_add_ok hmax
        obtain ⟨y, hy, hyv⟩ := WP.spec_imp_exists (alloc.vec.Vec.index_usize_spec a i hia)
        obtain ⟨z, hz, hzv⟩ := WP.spec_imp_exists (alloc.vec.Vec.index_usize_spec b i hib)
        have hyWF : LevelWF y.base := by rw [hyv]; exact ha _ (List.getElem_mem hia)
        have hzWF : LevelWF z.base := by rw [hzv]; exact hb _ (List.getElem_mem hib)
        have hda : (absFlat a).drop i.val = absFlatPiece y :: (absFlat a).drop i2.val := by
          rw [absFlat_drop, absFlat_drop, List.drop_eq_getElem_cons hia, hyv, hi2v]; rfl
        have hdb : (absFlat b).drop i.val = absFlatPiece z :: (absFlat b).drop i2.val := by
          rw [absFlat_drop, absFlat_drop, List.drop_eq_getElem_cons hib, hzv, hi2v]; rfl
        simp only [alloc.vec.Vec.index_slice_index, bind_eq_ok_iff, hy, hz, hi2,
          bind_ok] at h
        obtain ⟨c, hc, h⟩ := h
        have hbeq := level_beq_exact' hyWF hzWF hc
        cases c
        · simp at h
        · simp only [ite_true] at h
          split at h
          · next hk' =>
            rw [hda, hdb, ih i2 (by scalar_tac) h]
            have e1 : absLevel y.base = absLevel z.base := by simpa using hbeq.symm
            simp only [absFlatPiece, e1, hk']
          · simp at h

theorem flat_any_le_from_val {e : level.FlatPiece} (he : LevelWF e.base)
    {b : alloc.vec.Vec level.FlatPiece} (hb : FlatWF b) :
    ∀ k (j : Std.Usize) (c : Bool), b.length - j.val ≤ k →
      level.flat_any_le_from e b j = ok c →
      c = ((absFlat b).drop j.val).any (fun f =>
        (absLevel e.base == f.1 || absLevel e.base == .zero) && decide (e.k.val ≤ f.2)) := by
  intro k
  induction k with
  | zero =>
    intro j c hk h
    rw [level.flat_any_le_from.eq_def] at h; dsimp only at h
    split at h
    · cases Result.ok_injective h
      rw [absFlat_drop, List.drop_eq_nil_of_le (by scalar_tac)]; rfl
    · scalar_tac
  | succ k ih =>
    intro j c hk h
    rw [level.flat_any_le_from.eq_def] at h; dsimp only at h
    split at h
    · cases Result.ok_injective h
      rw [absFlat_drop, List.drop_eq_nil_of_le (by scalar_tac)]; rfl
    · have hjb : j.val < b.val.length := by scalar_tac
      have hmax : j.val + 1 ≤ Std.Usize.max := by have := b.slice.property; scalar_tac
      obtain ⟨i2, hi2, hi2v⟩ := usize_add_ok hmax
      obtain ⟨y, hy, hyv⟩ := WP.spec_imp_exists (alloc.vec.Vec.index_usize_spec b j hjb)
      have hyWF : LevelWF y.base := by rw [hyv]; exact hb _ (List.getElem_mem hjb)
      have hdrop : (absFlat b).drop j.val = absFlatPiece y :: (absFlat b).drop i2.val := by
        rw [absFlat_drop, absFlat_drop, List.drop_eq_getElem_cons hjb, hyv, hi2v]; rfl
      simp only [alloc.vec.Vec.index_slice_index, bind_eq_ok_iff, hy, hi2, bind_ok] at h
      obtain ⟨c1, hc1, h⟩ := h
      have hbeq := level_beq_exact' he hyWF hc1
      rw [hdrop, List.any_cons]
      cases c1
      · simp only [Bool.false_eq_true, ite_false, bind_eq_ok_iff] at h
        obtain ⟨c2, hc2, h⟩ := h
        have hz := (is_zero_level_refines hc2).symm
        have hne : (absLevel e.base == absLevel y.base) = false := by simpa using hbeq.symm
        simp only [absFlatPiece, hne, Bool.false_or]
        cases c2
        · simp only [Bool.false_eq_true, ite_false] at h
          rw [ih i2 c (by scalar_tac) h]; simp [hz]
        · simp only [ite_true] at h
          split at h
          · cases Result.ok_injective h
            have : e.k.val ≤ y.k.val := by scalar_tac
            simp [this, hz]
          · rw [ih i2 c (by scalar_tac) h]
            have : ¬ e.k.val ≤ y.k.val := by scalar_tac
            simp [this, hz]
      · simp only [ite_true] at h
        have heq : (absLevel e.base == absLevel y.base) = true := by simpa using hbeq.symm
        simp only [absFlatPiece, heq, Bool.true_or, Bool.true_and]
        split at h
        · cases Result.ok_injective h
          have : e.k.val ≤ y.k.val := by scalar_tac
          simp [this]
        · rw [ih i2 c (by scalar_tac) h]
          have : ¬ e.k.val ≤ y.k.val := by scalar_tac
          simp [this]

theorem flat_le_from_val {a b : alloc.vec.Vec level.FlatPiece} (ha : FlatWF a) (hb : FlatWF b) :
    ∀ k (i : Std.Usize) (c : Bool), a.length - i.val ≤ k →
      level.flat_le_from a b i = ok c →
      c = ((absFlat a).drop i.val).all (fun e => (absFlat b).any fun f =>
        (e.1 == f.1 || e.1 == .zero) && decide (e.2 ≤ f.2)) := by
  intro k
  induction k with
  | zero =>
    intro i c hk h
    rw [level.flat_le_from.eq_def] at h; dsimp only at h
    split at h
    · cases Result.ok_injective h
      rw [absFlat_drop, List.drop_eq_nil_of_le (by scalar_tac)]; rfl
    · scalar_tac
  | succ k ih =>
    intro i c hk h
    rw [level.flat_le_from.eq_def] at h; dsimp only at h
    split at h
    · cases Result.ok_injective h
      rw [absFlat_drop, List.drop_eq_nil_of_le (by scalar_tac)]; rfl
    · have hia : i.val < a.val.length := by scalar_tac
      have hmax : i.val + 1 ≤ Std.Usize.max := by have := a.slice.property; scalar_tac
      obtain ⟨i2, hi2, hi2v⟩ := usize_add_ok hmax
      obtain ⟨y, hy, hyv⟩ := WP.spec_imp_exists (alloc.vec.Vec.index_usize_spec a i hia)
      have hyWF : LevelWF y.base := by rw [hyv]; exact ha _ (List.getElem_mem hia)
      have hdrop : (absFlat a).drop i.val = absFlatPiece y :: (absFlat a).drop i2.val := by
        rw [absFlat_drop, absFlat_drop, List.drop_eq_getElem_cons hia, hyv, hi2v]; rfl
      simp only [alloc.vec.Vec.index_slice_index, bind_eq_ok_iff, hy, hi2, bind_ok] at h
      obtain ⟨c1, hc1, h⟩ := h
      have e1 := flat_any_le_from_val hyWF hb b.length 0#usize c1 (by scalar_tac) hc1
      simp only [usize_zero_val', List.drop_zero] at e1
      have e1' : ((absFlat b).any fun f => ((absFlatPiece y).1 == f.1 ||
          (absFlatPiece y).1 == .zero) && decide ((absFlatPiece y).2 ≤ f.2)) = c1 := e1.symm
      rw [hdrop, List.all_cons, e1']
      cases c1
      · cases Result.ok_injective h; rfl
      · simp only [ite_true] at h
        rw [ih i2 c (by scalar_tac) h, Bool.true_and]

theorem union_prune_val {fa fb w : alloc.vec.Vec level.FlatPiece} (ha : FlatWF fa)
    (hb : FlatWF fb)
    (h : (do let v ← level.flat_union_from fa fb 0#usize; level.flat_prune v) = ok w) :
    FlatWF w ∧ ∀ φ, evalFlat φ (absFlat w) =
      max (evalFlat φ (absFlat fa)) (evalFlat φ (absFlat fb)) := by
  obtain ⟨v, hv, h⟩ := bind_eq_ok_iff.mp h
  obtain ⟨wv, ev⟩ := flat_union_from_val hb fb.length 0#usize fa v (by scalar_tac) ha hv
  obtain ⟨ww, ew⟩ := flat_prune_val wv h
  refine ⟨ww, fun φ => ?_⟩
  rw [ew, ConLeche.Level.evalFlat_flatPrune, ev]
  simp

/-- **The cheap reading is exact.** -/
theorem flat_exact {l : level.Level} (hl : LevelWF l) {fs : alloc.vec.Vec level.FlatPiece}
    (h : level.flat l = ok fs) :
    FlatWF fs ∧ ∀ φ, ConLeche.Level.evalFlat φ (absFlat fs) = ConLeche.Level.eval φ (absLevel l) := by
  induction l, hl using ConRon.Refine.LevelWF.ind_node generalizing fs with
  | zero hh w =>
    rw [level.flat.eq_def] at h; simp only [arc_deref_eq, bind_ok] at h
    cases Result.ok_injective h
    exact ⟨fun x hx => by simp at hx, fun φ => rfl⟩
  | param hh n w =>
    rw [level.flat.eq_def] at h; simp only [arc_deref_eq, bind_ok, level_dup_eq] at h
    have hw := push_new_val h
    refine ⟨flatWF_of hw (by simpa using w), fun φ => ?_⟩
    rw [absFlat_eq, hw]
    simp [evalFlat, absFlatPiece]
  | succ hh u w ih =>
    rw [level.flat.eq_def] at h; simp only [arc_deref_eq, bind_ok] at h
    obtain ⟨v, hv, h⟩ := bind_eq_ok_iff.mp h
    obtain ⟨wv, ev⟩ := ih (LevelWF.succ_inv w) hv
    obtain ⟨ww, ew⟩ := flat_succ_val wv h
    refine ⟨ww, fun φ => ?_⟩
    rw [ew, ConLeche.Level.evalFlat_flatSucc, ev]
    rfl
  | max hh a b w iha ihb =>
    obtain ⟨wa, wb⟩ := LevelWF.max_inv w
    rw [level.flat.eq_def] at h; simp only [arc_deref_eq, bind_ok] at h
    obtain ⟨c, hc, h⟩ := bind_eq_ok_iff.mp h
    have hceq := level_beq_exact' wa wb hc
    cases c
    · simp only [Bool.false_eq_true, ite_false] at h
      obtain ⟨fa, hfa, h⟩ := bind_eq_ok_iff.mp h
      obtain ⟨fb, hfb, h⟩ := bind_eq_ok_iff.mp h
      obtain ⟨wfa, efa⟩ := iha wa hfa
      obtain ⟨wfb, efb⟩ := ihb wb hfb
      obtain ⟨ww, ew⟩ := union_prune_val wfa wfb h
      refine ⟨ww, fun φ => ?_⟩
      rw [ew, efa, efb]; rfl
    · simp only [ite_true] at h
      obtain ⟨wfa, efa⟩ := iha wa h
      have hab : absLevel a = absLevel b := by simpa using hceq.symm
      refine ⟨wfa, fun φ => ?_⟩
      simp only [absLevel_mk, absLevelKind, ConLeche.Level.eval, efa, ← hab]
      omega
  | imax hh a b w iha ihb =>
    obtain ⟨wa, wb⟩ := LevelWF.imax_inv w
    rw [level.flat.eq_def] at h; simp only [arc_deref_eq, bind_ok] at h
    obtain ⟨fb, hfb, h⟩ := bind_eq_ok_iff.mp h
    obtain ⟨wfb, efb⟩ := ihb wb hfb
    obtain ⟨c, hc, h⟩ := bind_eq_ok_iff.mp h
    have ec := flat_any_offset_from_val fb.length 0#usize c (by scalar_tac) hc
    simp only [usize_zero_val', List.drop_zero] at ec
    simp only [absLevel_mk, absLevelKind, ConLeche.Level.eval]
    cases c
    · simp only [Bool.false_eq_true, ite_false] at h
      split at h
      · next hlen =>
        cases Result.ok_injective h
        have he : fb.val = [] := ConRon.Refine.HashMap.vec_len_eq_zero_iff.mp hlen
        refine ⟨fun x hx => by simp at hx, fun φ => ?_⟩
        have := efb φ
        rw [absFlat_eq, he] at this
        simp only [List.map_nil, evalFlat] at this
        simp [evalFlat, ← this, absFlat_eq]
      · obtain ⟨fa, hfa, h⟩ := bind_eq_ok_iff.mp h
        obtain ⟨wfa, efa⟩ := iha wa hfa
        split at h
        · next hlen =>
          cases Result.ok_injective h
          have he : fa.val = [] := ConRon.Refine.HashMap.vec_len_eq_zero_iff.mp hlen
          refine ⟨wfb, fun φ => ?_⟩
          have := efa φ
          rw [absFlat_eq, he] at this
          simp only [List.map_nil, evalFlat] at this
          rw [efb, ← this]
          split <;> omega
        · obtain ⟨c2, hc2, h⟩ := bind_eq_ok_iff.mp h
          cases c2
          · simp only [Bool.false_eq_true, ite_false] at h
            obtain ⟨l1, hl1, h⟩ := bind_eq_ok_iff.mp h
            obtain ⟨l2, hl2, h⟩ := bind_eq_ok_iff.mp h
            obtain ⟨l3, hl3, h⟩ := bind_eq_ok_iff.mp h
            obtain ⟨e1, w1⟩ := flat_to_level_from_val wfa fa.length 0#usize l1 (by scalar_tac) hl1
            obtain ⟨e2, w2⟩ := flat_to_level_from_val wfb fb.length 0#usize l2 (by scalar_tac) hl2
            simp only [usize_zero_val', List.drop_zero] at e1 e2
            have hw := push_new_val h
            refine ⟨flatWF_of hw (by simpa using imax_wf w1 w2 hl3), fun φ => ?_⟩
            rw [absFlat_eq, hw]
            simp only [List.map_cons, List.map_nil, evalFlat, absFlatPiece, imax_refines hl3,
              ConLeche.Level.eval, e1, e2, ConLeche.Level.eval_flatToLevel, efa, efb]
            simp
          · simp only [ite_true] at h
            have hab := flat_beq_from_val wfa wfb fa.length 0#usize (by scalar_tac) hc2
            cases Result.ok_injective h
            simp only [usize_zero_val', List.drop_zero] at hab
            refine ⟨wfa, fun φ => ?_⟩
            have e := efb φ
            rw [← hab, efa] at e
            rw [efa, e]
            split <;> omega
    · simp only [ite_true] at h
      obtain ⟨fa, hfa, h⟩ := bind_eq_ok_iff.mp h
      obtain ⟨wfa, efa⟩ := iha wa hfa
      obtain ⟨ww, ew⟩ := union_prune_val wfa wfb h
      refine ⟨ww, fun φ => ?_⟩
      obtain ⟨e, he, hk⟩ := List.any_eq_true.mp ec.symm
      have hle := ConLeche.Level.le_evalFlat_of_mem (φ := φ) he
      simp only [bne_iff_ne, ne_eq] at hk
      rw [ew, efa, efb] at *
      split <;> omega

theorem flat_le_from_refines {a b : alloc.vec.Vec level.FlatPiece} (ha : FlatWF a)
    (hb : FlatWF b) {c : Bool} (h : level.flat_le_from a b 0#usize = ok c) :
    c = ConLeche.Level.flatLe (absFlat a) (absFlat b) := by
  rw [flat_le_from_val ha hb a.length 0#usize c (by scalar_tac) h]
  simp only [usize_zero_val', List.drop_zero]
  rfl

theorem flat_beq_from_sound {a b : alloc.vec.Vec level.FlatPiece} (ha : FlatWF a)
    (hb : FlatWF b) (h : level.flat_beq_from a b 0#usize = ok true) : absFlat a = absFlat b := by
  simpa using flat_beq_from_val ha hb a.length 0#usize (by scalar_tac) h

end ConRon.Refine.Level
