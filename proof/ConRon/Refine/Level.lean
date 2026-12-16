/-
`ConRon.Refine.Level` -- the refinement lemmas of
`crates/con-ron-core/src/level.rs` against the `Level` part of
`ConLeche/Kernel/Expr.lean` (lines 40-139) and `ConLeche/Kernel/Level.lean`
(DESIGN.md §3.5; P3.3 of §5).

Ported at task #17 from `ConRon/Spike/LevelName/Refine.lean` (task #5) by
renaming `level_name.` to `ConRon.Generated.` -- i.e. by nothing, since this
file `open`s `ConRon.Generated` -- and by qualifying the four `Name` helpers
that now live in `ConRon/Refine/Name.lean`.  All 63 generated `name.*`/`level.*`
definitions are byte-identical to the spike's, so every proof script transfers
verbatim; the crate's `level.rs` gained only the two `crate::hashmap`
dictionaries and unit tests at task #9, neither of which Charon turns into a
changed function body.

Shape, as fixed by task #5: **exact result on success**.  `ptr_eq` is `false`
in the model (DESIGN.md §3.2), so `level_beq_refl` is what makes the real
program's fast path agree.  The comparison is con-leche #677's guarded normal
form (task #219): `norm_aux` is proved by induction on a bound of con-leche's
own termination measure `normWeight`, the list walks by induction on the
remaining length, and the reversed `Vec`s by `List.all_reverse`.
-/
import ConRon.Refine.Name

open Aeneas Aeneas.Std Result
open ConRon.Generated ConRon.Generated.kernel

namespace ConRon.Refine.Level

/-! ## `absLevel` is injective on well-formed input -/

theorem absLevel_injective {a b : level.Level} (ha : LevelWF a) (hb : LevelWF b) :
    absLevel a = absLevel b → a = b := by
  induction ha generalizing b with
  | @zero u1 h1 =>
    obtain rfl := level_zero_inv h1
    intro hab
    cases hb with
    | @zero u2 h2 =>
      obtain rfl := level_zero_inv h2
      rfl
    | @succ x2 u2 hx2 h2 =>
      obtain ⟨_, rfl⟩ := level_succ_inv h2
      simp at hab
    | @max x2 y2 u2 hx2 hy2 h2 =>
      obtain ⟨_, rfl⟩ := level_max_inv h2
      simp at hab
    | @imax x2 y2 u2 hx2 hy2 h2 =>
      obtain ⟨_, rfl⟩ := level_imax_inv h2
      simp at hab
    | @param n2 u2 hn2 h2 =>
      obtain ⟨_, rfl⟩ := level_param_inv h2
      simp at hab
  | @succ x1 u1 hx1 h1 ih1 =>
    obtain ⟨_, rfl⟩ := level_succ_inv h1
    intro hab
    cases hb with
    | @zero u2 h2 =>
      obtain rfl := level_zero_inv h2
      simp at hab
    | @succ x2 u2 hx2 h2 =>
      obtain ⟨_, rfl⟩ := level_succ_inv h2
      simp at hab
      have e1 := ih1 hx2 hab
      subst e1
      exact Result.ok_injective (h1.symm.trans h2)
    | @max x2 y2 u2 hx2 hy2 h2 =>
      obtain ⟨_, rfl⟩ := level_max_inv h2
      simp at hab
    | @imax x2 y2 u2 hx2 hy2 h2 =>
      obtain ⟨_, rfl⟩ := level_imax_inv h2
      simp at hab
    | @param n2 u2 hn2 h2 =>
      obtain ⟨_, rfl⟩ := level_param_inv h2
      simp at hab
  | @max x1 y1 u1 hx1 hy1 h1 ih1 ih2 =>
    obtain ⟨_, rfl⟩ := level_max_inv h1
    intro hab
    cases hb with
    | @zero u2 h2 =>
      obtain rfl := level_zero_inv h2
      simp at hab
    | @succ x2 u2 hx2 h2 =>
      obtain ⟨_, rfl⟩ := level_succ_inv h2
      simp at hab
    | @max x2 y2 u2 hx2 hy2 h2 =>
      obtain ⟨_, rfl⟩ := level_max_inv h2
      simp at hab
      have e1 := ih1 hx2 hab.1
      have e2 := ih2 hy2 hab.2
      subst e1
      subst e2
      exact Result.ok_injective (h1.symm.trans h2)
    | @imax x2 y2 u2 hx2 hy2 h2 =>
      obtain ⟨_, rfl⟩ := level_imax_inv h2
      simp at hab
    | @param n2 u2 hn2 h2 =>
      obtain ⟨_, rfl⟩ := level_param_inv h2
      simp at hab
  | @imax x1 y1 u1 hx1 hy1 h1 ih1 ih2 =>
    obtain ⟨_, rfl⟩ := level_imax_inv h1
    intro hab
    cases hb with
    | @zero u2 h2 =>
      obtain rfl := level_zero_inv h2
      simp at hab
    | @succ x2 u2 hx2 h2 =>
      obtain ⟨_, rfl⟩ := level_succ_inv h2
      simp at hab
    | @max x2 y2 u2 hx2 hy2 h2 =>
      obtain ⟨_, rfl⟩ := level_max_inv h2
      simp at hab
    | @imax x2 y2 u2 hx2 hy2 h2 =>
      obtain ⟨_, rfl⟩ := level_imax_inv h2
      simp at hab
      have e1 := ih1 hx2 hab.1
      have e2 := ih2 hy2 hab.2
      subst e1
      subst e2
      exact Result.ok_injective (h1.symm.trans h2)
    | @param n2 u2 hn2 h2 =>
      obtain ⟨_, rfl⟩ := level_param_inv h2
      simp at hab
  | @param n1 u1 hn1 h1 =>
    obtain ⟨_, rfl⟩ := level_param_inv h1
    intro hab
    cases hb with
    | @zero u2 h2 =>
      obtain rfl := level_zero_inv h2
      simp at hab
    | @succ x2 u2 hx2 h2 =>
      obtain ⟨_, rfl⟩ := level_succ_inv h2
      simp at hab
    | @max x2 y2 u2 hx2 hy2 h2 =>
      obtain ⟨_, rfl⟩ := level_max_inv h2
      simp at hab
    | @imax x2 y2 u2 hx2 hy2 h2 =>
      obtain ⟨_, rfl⟩ := level_imax_inv h2
      simp at hab
    | @param n2 u2 hn2 h2 =>
      obtain ⟨_, rfl⟩ := level_param_inv h2
      simp at hab
      have e1 := Name.absName_injective hn1 hn2 hab
      subst e1
      exact Result.ok_injective (h1.symm.trans h2)

theorem level_beq_refl {a : level.Level} (h : LevelWF a) : level.beq a a = ok true := by
  induction h with
  | @zero u h =>
    obtain rfl := level_zero_inv h
    rw [level.beq.eq_def]; simp [level.ptr_eq, level.hash_data]
  | @succ x u hx h ih =>
    obtain ⟨hh, rfl⟩ := level_succ_inv h
    rw [level.beq.eq_def]; simp [level.ptr_eq, level.hash_data, ih]
  | @max x y u hx hy h ih1 ih2 =>
    obtain ⟨hh, rfl⟩ := level_max_inv h
    rw [level.beq.eq_def]; simp [level.ptr_eq, level.hash_data, ih1, ih2]
  | @imax x y u hx hy h ih1 ih2 =>
    obtain ⟨hh, rfl⟩ := level_imax_inv h
    rw [level.beq.eq_def]; simp [level.ptr_eq, level.hash_data, ih1, ih2]
  | @param n u hn h =>
    obtain ⟨hh, rfl⟩ := level_param_inv h
    rw [level.beq.eq_def]; simp [level.ptr_eq, level.hash_data, Name.name_beq_refl hn]

theorem level_beq_abs {a : level.Level} (ha : LevelWF a) :
    ∀ b, level.beq a b = ok true → absLevel a = absLevel b := by
  induction ha with
  | @zero u h =>
    obtain rfl := level_zero_inv h
    intro b hb
    rw [level.beq.eq_def] at hb
    obtain ⟨⟨h2, kb⟩⟩ := b
    cases kb with
    | Zero =>
      simp [level.ptr_eq, level.hash_data] at hb ⊢
    | Succ y =>
      simp [level.ptr_eq, level.hash_data] at hb
    | Max y1 y2 =>
      simp [level.ptr_eq, level.hash_data] at hb
    | Imax y1 y2 =>
      simp [level.ptr_eq, level.hash_data] at hb
    | Param m =>
      simp [level.ptr_eq, level.hash_data] at hb
  | @succ x u hx h ih =>
    obtain ⟨hh, rfl⟩ := level_succ_inv h
    intro b hb
    rw [level.beq.eq_def] at hb
    obtain ⟨⟨h2, kb⟩⟩ := b
    cases kb with
    | Zero =>
      simp [level.ptr_eq, level.hash_data] at hb
    | Succ y =>
      simp [level.ptr_eq, level.hash_data] at hb
      split at hb
      case isFalse => simp at hb
      case isTrue => simp [ih y hb]
    | Max y1 y2 =>
      simp [level.ptr_eq, level.hash_data] at hb
    | Imax y1 y2 =>
      simp [level.ptr_eq, level.hash_data] at hb
    | Param m =>
      simp [level.ptr_eq, level.hash_data] at hb
  | @max x1 x2 u hx1 hx2 h ih1 ih2 =>
    obtain ⟨hh, rfl⟩ := level_max_inv h
    intro b hb
    rw [level.beq.eq_def] at hb
    obtain ⟨⟨h2, kb⟩⟩ := b
    cases kb with
    | Zero =>
      simp [level.ptr_eq, level.hash_data] at hb
    | Succ y =>
      simp [level.ptr_eq, level.hash_data] at hb
    | Max y1 y2 =>
      simp [level.ptr_eq, level.hash_data] at hb
      split at hb
      case isFalse => simp at hb
      case isTrue =>
        simp only [bind_eq_ok_iff] at hb
        obtain ⟨z, hz, hb⟩ := hb
        cases z
        · simp at hb
        · simp [ih1 y1 hz, ih2 y2 (by simpa using hb)]
    | Imax y1 y2 =>
      simp [level.ptr_eq, level.hash_data] at hb
    | Param m =>
      simp [level.ptr_eq, level.hash_data] at hb
  | @imax x1 x2 u hx1 hx2 h ih1 ih2 =>
    obtain ⟨hh, rfl⟩ := level_imax_inv h
    intro b hb
    rw [level.beq.eq_def] at hb
    obtain ⟨⟨h2, kb⟩⟩ := b
    cases kb with
    | Zero =>
      simp [level.ptr_eq, level.hash_data] at hb
    | Succ y =>
      simp [level.ptr_eq, level.hash_data] at hb
    | Max y1 y2 =>
      simp [level.ptr_eq, level.hash_data] at hb
    | Imax y1 y2 =>
      simp [level.ptr_eq, level.hash_data] at hb
      split at hb
      case isFalse => simp at hb
      case isTrue =>
        simp only [bind_eq_ok_iff] at hb
        obtain ⟨z, hz, hb⟩ := hb
        cases z
        · simp at hb
        · simp [ih1 y1 hz, ih2 y2 (by simpa using hb)]
    | Param m =>
      simp [level.ptr_eq, level.hash_data] at hb
  | @param n u hn h =>
    obtain ⟨hh, rfl⟩ := level_param_inv h
    intro b hb
    rw [level.beq.eq_def] at hb
    obtain ⟨⟨h2, kb⟩⟩ := b
    cases kb with
    | Zero =>
      simp [level.ptr_eq, level.hash_data] at hb
    | Succ y =>
      simp [level.ptr_eq, level.hash_data] at hb
    | Max y1 y2 =>
      simp [level.ptr_eq, level.hash_data] at hb
    | Imax y1 y2 =>
      simp [level.ptr_eq, level.hash_data] at hb
    | Param m =>
      simp [level.ptr_eq, level.hash_data] at hb
      split at hb
      case isFalse => simp at hb
      case isTrue => simp [Name.name_beq_abs hn m hb]

/-! ## The per-function refinements

The two structural induction principles these use (`Level.ind'`, `Name.ind'`)
live in `ConRon/Refine/Abs.lean`. -/

theorem LevelWF.succ_inv {h a} (w : LevelWF (.mk (.mk h (.Succ a)))) : LevelWF a := by
  cases w with
  | @zero u hu =>
    exact absurd (level_zero_inv hu) (by simp)
  | @succ x u hx hu =>
    obtain ⟨_, hu⟩ := level_succ_inv hu
    cases hu
    exact hx
  | @max x y u hx hy hu =>
    obtain ⟨_, hu⟩ := level_max_inv hu
    simp at hu
  | @imax x y u hx hy hu =>
    obtain ⟨_, hu⟩ := level_imax_inv hu
    simp at hu
  | @param m u hm hu =>
    obtain ⟨_, hu⟩ := level_param_inv hu
    simp at hu

theorem LevelWF.max_inv {h a b} (w : LevelWF (.mk (.mk h (.Max a b)))) : LevelWF a ∧ LevelWF b := by
  cases w with
  | @zero u hu =>
    exact absurd (level_zero_inv hu) (by simp)
  | @succ x u hx hu =>
    obtain ⟨_, hu⟩ := level_succ_inv hu
    simp at hu
  | @max x y u hx hy hu =>
    obtain ⟨_, hu⟩ := level_max_inv hu
    cases hu
    exact ⟨hx, hy⟩
  | @imax x y u hx hy hu =>
    obtain ⟨_, hu⟩ := level_imax_inv hu
    simp at hu
  | @param m u hm hu =>
    obtain ⟨_, hu⟩ := level_param_inv hu
    simp at hu

theorem LevelWF.imax_inv {h a b} (w : LevelWF (.mk (.mk h (.Imax a b)))) : LevelWF a ∧ LevelWF b := by
  cases w with
  | @zero u hu =>
    exact absurd (level_zero_inv hu) (by simp)
  | @succ x u hx hu =>
    obtain ⟨_, hu⟩ := level_succ_inv hu
    simp at hu
  | @max x y u hx hy hu =>
    obtain ⟨_, hu⟩ := level_max_inv hu
    simp at hu
  | @imax x y u hx hy hu =>
    obtain ⟨_, hu⟩ := level_imax_inv hu
    cases hu
    exact ⟨hx, hy⟩
  | @param m u hm hu =>
    obtain ⟨_, hu⟩ := level_param_inv hu
    simp at hu

theorem LevelWF.param_inv {h n} (w : LevelWF (.mk (.mk h (.Param n)))) : NameWF n := by
  cases w with
  | @zero u hu =>
    exact absurd (level_zero_inv hu) (by simp)
  | @succ x u hx hu =>
    obtain ⟨_, hu⟩ := level_succ_inv hu
    simp at hu
  | @max x y u hx hy hu =>
    obtain ⟨_, hu⟩ := level_max_inv hu
    simp at hu
  | @imax x y u hx hy hu =>
    obtain ⟨_, hu⟩ := level_imax_inv hu
    simp at hu
  | @param m u hm hu =>
    obtain ⟨_, hu⟩ := level_param_inv hu
    cases hu
    exact hm

theorem is_never_zero_refines' (u : level.Level) :
    ∀ b, level.is_never_zero u = ok b → b = ConLeche.Level.isNeverZero (absLevel u) := by
  induction u using Level.ind' with
  | zero h => intro b hb; rw [level.is_never_zero.eq_def] at hb; simp at hb
              simp [← hb, ConLeche.Level.isNeverZero]
  | param h n => intro b hb; rw [level.is_never_zero.eq_def] at hb; simp at hb
                 simp [← hb, ConLeche.Level.isNeverZero]
  | succ h x ih => intro b hb; rw [level.is_never_zero.eq_def] at hb; simp at hb
                   simp [← hb, ConLeche.Level.isNeverZero]
  | imax h x y ih1 ih2 => intro b hb; rw [level.is_never_zero.eq_def] at hb; simp at hb
                          simp [ConLeche.Level.isNeverZero, ih2 b hb]
  | max h x y ih1 ih2 =>
    intro b hb; rw [level.is_never_zero.eq_def] at hb; simp at hb
    rcases hb with ⟨h1, h2⟩ | ⟨h1, rfl⟩
    · simp [ConLeche.Level.isNeverZero, ← ih1 _ h1, ih2 _ h2]
    · simp [ConLeche.Level.isNeverZero, ← ih1 _ h1]

theorem subst_go_refines {ks : alloc.vec.Vec name.Name} {vs : alloc.vec.Vec level.Level}
    {n : name.Name} (hks : ∀ k ∈ ks.val, NameWF k) (hvs : ∀ v ∈ vs.val, LevelWF v)
    (hn : NameWF n) :
    ∀ m (i : Std.Usize), ks.length - i.val ≤ m → ∀ u', level.subst_go ks vs i n = ok u' →
      absLevel u' = ConLeche.Level.subst.go ((ks.val.map absName).drop i.val)
        ((vs.val.map absLevel).drop i.val) (absName n) ∧ LevelWF u' := by
  intro m
  induction m with
  | zero =>
    intro i hi u' hu'
    rw [level.subst_go.eq_def] at hu'
    rw [ite_eq_left (by scalar_tac)] at hu'
    simp at hu'
    obtain ⟨_, rfl⟩ := level_param_inv hu'
    rw [List.drop_eq_nil_of_le (by simp; scalar_tac)]
    exact ⟨by simp [ConLeche.Level.subst.go], LevelWF.param hn hu'⟩
  | succ m ih =>
    intro i hi u' hu'
    rw [level.subst_go.eq_def] at hu'
    simp only [] at hu'
    split at hu'
    · simp at hu'
      obtain ⟨_, rfl⟩ := level_param_inv hu'
      rw [List.drop_eq_nil_of_le (by simp; scalar_tac)]
      exact ⟨by simp [ConLeche.Level.subst.go], LevelWF.param hn hu'⟩
    · rename_i hlt
      have hbk : i.val < ks.length := by scalar_tac
      split at hu'
      · rename_i hlt2
        simp at hu'
        obtain ⟨_, rfl⟩ := level_param_inv hu'
        rw [show (vs.val.map absLevel).drop i.val = [] from
          List.drop_eq_nil_of_le (by simp; scalar_tac)]
        rw [List.drop_eq_getElem_cons (l := ks.val.map absName) (by simp; scalar_tac)]
        exact ⟨by simp [ConLeche.Level.subst.go], LevelWF.param hn hu'⟩
      · rename_i hlt2
        have hbv : i.val < vs.length := by scalar_tac
        have hmax : i.val + 1 ≤ Std.Usize.max := by have := ks.slice.property; scalar_tac
        obtain ⟨w, hw, hwv⟩ := usize_add_ok hmax
        obtain ⟨k, hk, hkv⟩ := WP.spec_imp_exists (alloc.vec.Vec.index_usize_spec ks i hbk)
        obtain ⟨v, hv, hvv⟩ := WP.spec_imp_exists (alloc.vec.Vec.index_usize_spec vs i hbv)
        simp only [alloc.vec.Vec.index_slice_index, bind_eq_ok_iff, hk, hv, hw,
          Result.ok.injEq] at hu'
        obtain ⟨k', rfl, c, hc, hu'⟩ := hu'
        rw [show (ks.val.map absName).drop i.val
              = absName ks.val[i.val] :: (ks.val.map absName).drop (i.val + 1) from by
            rw [List.drop_eq_getElem_cons (by simp; scalar_tac)]; simp]
        rw [show (vs.val.map absLevel).drop i.val
              = absLevel vs.val[i.val] :: (vs.val.map absLevel).drop (i.val + 1) from by
            rw [List.drop_eq_getElem_cons (by simp; scalar_tac)]; simp]
        simp only [ConLeche.Level.subst.go]
        have hce : c = decide (absName k = absName n) :=
          Name.name_beq_exact' (hks k (hkv ▸ List.getElem_mem _)) hn hc
        cases c
        · simp only [Bool.false_eq, decide_eq_false_iff_not] at hce
          rw [ite_eq_right (by rw [← hkv]; exact hce)]
          simp at hu'
          rw [← hwv]
          exact ih w (by scalar_tac) u' hu'
        · simp only [Bool.true_eq, decide_eq_true_eq] at hce
          rw [ite_eq_left (by rw [← hkv]; exact hce)]
          simp at hu'
          subst hu'
          exact ⟨by rw [hvv], hvs v (hvv ▸ List.getElem_mem _)⟩

theorem subst_refines' : ∀ (u : level.Level), LevelWF u →
    ∀ (ks : alloc.vec.Vec name.Name) (vs : alloc.vec.Vec level.Level),
      (∀ k ∈ ks.val, NameWF k) → (∀ v ∈ vs.val, LevelWF v) →
      ∀ u', level.subst ks vs u = ok u' →
        absLevel u' =
          ConLeche.Level.subst (ks.val.map absName) (vs.val.map absLevel) (absLevel u)
        ∧ LevelWF u' := by
  intro u
  induction u using Level.ind' with
  | zero h =>
    intro hu ks vs hks hvs u' hu'
    rw [level.subst.eq_def] at hu'; simp at hu'
    obtain rfl := (level_zero_inv hu').symm
    exact ⟨by simp [ConLeche.Level.subst], LevelWF.zero hu'⟩
  | param h n =>
    intro hu ks vs hks hvs u' hu'
    rw [level.subst.eq_def] at hu'; simp at hu'
    have := subst_go_refines hks hvs (LevelWF.param_inv hu) ks.length 0#usize
      (by scalar_tac) u' hu'
    simpa [ConLeche.Level.subst] using this
  | succ h x ih =>
    intro hu ks vs hks hvs u' hu'
    rw [level.subst.eq_def] at hu'; simp at hu'
    obtain ⟨l1, hl1, hu'⟩ := hu'
    obtain ⟨e1, e2⟩ := ih (LevelWF.succ_inv hu) ks vs hks hvs l1 hl1
    obtain ⟨_, rfl⟩ := level_succ_inv hu'
    exact ⟨by simp [ConLeche.Level.subst, e1], LevelWF.succ e2 hu'⟩
  | max h x y ih1 ih2 =>
    intro hu ks vs hks hvs u' hu'
    rw [level.subst.eq_def] at hu'; simp at hu'
    obtain ⟨l1, hl1, l2, hl2, hu'⟩ := hu'
    obtain ⟨hx, hy⟩ := LevelWF.max_inv hu
    obtain ⟨e1, e2⟩ := ih1 hx ks vs hks hvs l1 hl1
    obtain ⟨f1, f2⟩ := ih2 hy ks vs hks hvs l2 hl2
    obtain ⟨_, rfl⟩ := level_max_inv hu'
    exact ⟨by simp [ConLeche.Level.subst, e1, f1], LevelWF.max e2 f2 hu'⟩
  | imax h x y ih1 ih2 =>
    intro hu ks vs hks hvs u' hu'
    rw [level.subst.eq_def] at hu'; simp at hu'
    obtain ⟨l1, hl1, l2, hl2, hu'⟩ := hu'
    obtain ⟨hx, hy⟩ := LevelWF.imax_inv hu
    obtain ⟨e1, e2⟩ := ih1 hx ks vs hks hvs l1 hl1
    obtain ⟨f1, f2⟩ := ih2 hy ks vs hks hvs l2 hl2
    obtain ⟨_, rfl⟩ := level_imax_inv hu'
    exact ⟨by simp [ConLeche.Level.subst, e1, f1], LevelWF.imax e2 f2 hu'⟩

theorem level_beq_exact' {a b : level.Level} (ha : LevelWF a) (hb : LevelWF b) {c : Bool}
    (h : level.beq a b = ok c) : c = decide (absLevel a = absLevel b) := by
  cases c
  · symm; simp only [decide_eq_false_iff_not]
    intro heq
    have hab : a = b := absLevel_injective ha hb heq
    subst hab
    rw [level_beq_refl ha] at h
    simp at h
  · symm; simp only [decide_eq_true_eq]
    exact level_beq_abs ha b h

/-! ## The guarded normal form (task #219, con-leche #677)

The Rust keeps a guard and the piece list as `Vec`s in the REVERSE order of
con-leche's `List`s (Lean's prepends are pushes), so the abstraction reverses
them.  Every reader of either is blind to the order (`contains`, `all`,
`any`), and the comparison's refinement says so with `List.all_reverse`. -/

/-- A guard, as con-leche's `List Name`: reversed. -/
def absGuard (g : alloc.vec.Vec name.Name) : List ConLeche.Name := (absNames g).reverse

/-- A piece of the normal form, as con-leche's `Level.Guarded`. -/
def absGuarded : level.Guarded → ConLeche.Level.Guarded
  | .Const g k => .const (absGuard g) k.val
  | .Var g x k => .var (absGuard g) (absName x) k.val

/-- A piece's names are well formed. -/
def GuardedWF : level.Guarded → Prop
  | .Const g _ => NamesWF g
  | .Var g x _ => NamesWF g ∧ NameWF x

/-- The piece list, as con-leche's `List Guarded`: reversed. -/
def absPieces (v : alloc.vec.Vec level.Guarded) : List ConLeche.Level.Guarded :=
  (v.val.map absGuarded).reverse

/-- Every piece is well formed. -/
def PiecesWF (v : alloc.vec.Vec level.Guarded) : Prop := ∀ t ∈ v.val, GuardedWF t

theorem contains_reverse_fun (l : List ConLeche.Name) : l.reverse.contains = l.contains := by
  funext a; rw [Bool.eq_iff_iff]; simp only [List.contains_iff_mem, List.mem_reverse]

theorem absGuard_contains (g : alloc.vec.Vec name.Name) :
    (absGuard g).contains = (absNames g).contains := by
  rw [absGuard, contains_reverse_fun]

theorem absPieces_push {v w : alloc.vec.Vec level.Guarded} {x : level.Guarded}
    (h : alloc.vec.Vec.push v x = ok w) : absPieces w = absGuarded x :: absPieces v := by
  simp [absPieces, vec_push_val h]

theorem piecesWF_push {v w : alloc.vec.Vec level.Guarded} {x : level.Guarded}
    (h : alloc.vec.Vec.push v x = ok w) (hv : PiecesWF v) (hx : GuardedWF x) :
    PiecesWF w := by
  intro t ht
  rw [vec_push_val h] at ht
  rcases List.mem_append.mp ht with ht | ht
  · exact hv t ht
  · simp at ht; subst ht; exact hx

theorem absPieces_new : absPieces (alloc.vec.Vec.new level.Guarded) = [] := rfl
theorem absGuard_new : absGuard (alloc.vec.Vec.new name.Name) = [] := rfl

theorem guard_dup_loop_val {g : alloc.vec.Vec name.Name} :
    ∀ k (i : Std.Usize) (out w : alloc.vec.Vec name.Name), g.length - i.val ≤ k →
      level.guard_dup_loop g out i = ok w → w.val = out.val ++ g.val.drop i.val := by
  intro k
  induction k with
  | zero =>
    intro i out w hk h
    rw [level.guard_dup_loop.eq_def] at h; dsimp only at h
    split at h
    · scalar_tac
    · cases Result.ok_injective h
      rw [List.drop_eq_nil_of_le (by scalar_tac)]; simp
  | succ k ih =>
    intro i out w hk h
    rw [level.guard_dup_loop.eq_def] at h; dsimp only at h
    split at h
    · have hb : i.val < g.val.length := by scalar_tac
      have hmax : i.val + 1 ≤ Std.Usize.max := by have := g.slice.property; scalar_tac
      obtain ⟨i2, hi2, hi2v⟩ := usize_add_ok hmax
      obtain ⟨y, hy, hyv⟩ := WP.spec_imp_exists (alloc.vec.Vec.index_usize_spec g i hb)
      simp only [alloc.vec.Vec.index_slice_index, bind_eq_ok_iff, hy, hi2, name_dup_eq,
        bind_ok] at h
      obtain ⟨o1, ho1, h⟩ := h
      have h2 := ih i2 o1 w (by scalar_tac) h
      rw [h2, vec_push_val ho1, hyv, hi2v, List.drop_eq_getElem_cons hb]
      simp
    · cases Result.ok_injective h
      rw [List.drop_eq_nil_of_le (by scalar_tac)]; simp

theorem guard_dup_val {g w : alloc.vec.Vec name.Name} (h : level.guard_dup g = ok w) :
    w.val = g.val := by
  have := guard_dup_loop_val g.length 0#usize _ w (by scalar_tac) h
  simpa using this

theorem names_all_in_from_val {qs ps : alloc.vec.Vec name.Name}
    (hqs : NamesWF qs) (hps : NamesWF ps) :
    ∀ k (i : Std.Usize), qs.length - i.val ≤ k → ∀ c,
      level.names_all_in_from qs ps i = ok c →
      c = ((absNames qs).drop i.val).all (absNames ps).contains := by
  intro k
  induction k with
  | zero =>
    intro i hk c h
    rw [level.names_all_in_from.eq_def] at h; dsimp only at h
    split at h
    · cases Result.ok_injective h
      rw [absNames, ← List.map_drop, List.drop_eq_nil_of_le (by scalar_tac)]; rfl
    · scalar_tac
  | succ k ih =>
    intro i hk c h
    rw [level.names_all_in_from.eq_def] at h; dsimp only at h
    split at h
    · cases Result.ok_injective h
      rw [absNames, ← List.map_drop, List.drop_eq_nil_of_le (by scalar_tac)]; rfl
    · have hb : i.val < qs.val.length := by scalar_tac
      have hmax : i.val + 1 ≤ Std.Usize.max := by have := qs.slice.property; scalar_tac
      obtain ⟨i2, hi2, hi2v⟩ := usize_add_ok hmax
      obtain ⟨y, hy, hyv⟩ := WP.spec_imp_exists (alloc.vec.Vec.index_usize_spec qs i hb)
      simp only [alloc.vec.Vec.index_slice_index, bind_eq_ok_iff, hy, hi2, bind_ok] at h
      obtain ⟨b, hb', h⟩ := h
      have hyWF : NameWF y := by rw [hyv]; exact hqs _ (List.getElem_mem hb)
      have hc := ConRon.Refine.Name.contains_refines hps hyWF hb'
      rw [absNames, ← List.map_drop, List.drop_eq_getElem_cons hb]
      simp only [List.map_cons, List.all_cons]
      rw [← hyv, ← hc]
      cases b
      · simp only [Bool.false_eq_true, ite_false, Result.ok.injEq] at h
        subst h; rfl
      · simp only [ite_true] at h
        have := ih i2 (by scalar_tac) c h
        rw [this, hi2v, absNames, ← List.map_drop]; rfl

theorem subset_names_refines {a b : alloc.vec.Vec name.Name} (ha : NamesWF a) (hb : NamesWF b)
    {c : Bool} (h : level.subset_names a b = ok c) :
    c = ConLeche.Level.subsetNames (absGuard a) (absGuard b) := by
  rw [level.subset_names] at h
  have := names_all_in_from_val ha hb a.length 0#usize (by scalar_tac) c h
  rw [this, ConLeche.Level.subsetNames, absGuard_contains, absGuard, List.all_reverse]
  rfl

theorem subset_names_cons_from_val {h g : alloc.vec.Vec name.Name} {x : name.Name}
    (hh : NamesWF h) (hg : NamesWF g) (hx : NameWF x) :
    ∀ k (i : Std.Usize), h.length - i.val ≤ k → ∀ c,
      level.subset_names_cons_from h x g i = ok c →
      c = ((absNames h).drop i.val).all (fun n => n == absName x || (absNames g).contains n) := by
  intro k
  induction k with
  | zero =>
    intro i hk c hc
    rw [level.subset_names_cons_from.eq_def] at hc; dsimp only at hc
    split at hc
    · cases Result.ok_injective hc
      rw [absNames, ← List.map_drop, List.drop_eq_nil_of_le (by scalar_tac)]; rfl
    · scalar_tac
  | succ k ih =>
    intro i hk c hc
    rw [level.subset_names_cons_from.eq_def] at hc; dsimp only at hc
    split at hc
    · cases Result.ok_injective hc
      rw [absNames, ← List.map_drop, List.drop_eq_nil_of_le (by scalar_tac)]; rfl
    · have hb : i.val < h.val.length := by scalar_tac
      have hmax : i.val + 1 ≤ Std.Usize.max := by have := h.slice.property; scalar_tac
      obtain ⟨i2, hi2, hi2v⟩ := usize_add_ok hmax
      obtain ⟨y, hy, hyv⟩ := WP.spec_imp_exists (alloc.vec.Vec.index_usize_spec h i hb)
      simp only [alloc.vec.Vec.index_slice_index, bind_eq_ok_iff, hy, bind_ok] at hc
      obtain ⟨b, hb', hc⟩ := hc
      have hyWF : NameWF y := by rw [hyv]; exact hh _ (List.getElem_mem hb)
      have hbeq := ConRon.Refine.Name.name_beq_exact' hyWF hx hb'
      have hdrop : (absNames h).drop i.val = absName y :: (absNames h).drop (i.val + 1) := by
        rw [absNames, ← List.map_drop, List.drop_eq_getElem_cons hb, ← hyv, List.map_cons,
          List.map_drop]
      rw [hdrop, List.all_cons]
      have hb2 : (absName y == absName x) = b := by
        rw [hbeq, Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff]
      rw [hb2]
      cases b
      · simp only [Bool.false_eq_true, ite_false, bind_eq_ok_iff] at hc
        obtain ⟨b1, hb1, hc⟩ := hc
        have hc1 := ConRon.Refine.Name.contains_refines hg hyWF hb1
        rw [Bool.false_or, ← hc1]
        cases b1
        · simp only [Bool.false_eq_true, ite_false, Result.ok.injEq] at hc
          rw [← hc]; rfl
        · simp only [ite_true, hi2, bind_ok] at hc
          have := ih i2 (by scalar_tac) c hc
          rw [this, hi2v, Bool.true_and]
      · simp only [ite_true, hi2, bind_ok] at hc
        have := ih i2 (by scalar_tac) c hc
        rw [this, hi2v, Bool.true_or, Bool.true_and]

theorem u64_add_one_val {m i : Std.U64} (h : m + 1#u64 = ok i) : i.val = m.val + 1 := by
  have he := Std.UScalar.add_equiv m 1#u64
  rw [h] at he
  simp only [Result.match.ok] at he
  simpa using he.2.1

theorem guarded_le_refines {a b : level.Guarded} (ha : GuardedWF a) (hb : GuardedWF b)
    {c : Bool} (h : level.guarded_le a b = ok c) :
    c = (absGuarded a).le (absGuarded b) := by
  cases a with
  | Const g k =>
    cases b with
    | Const h' m =>
      simp only [level.guarded_le] at h
      simp only [absGuarded, ConLeche.Level.Guarded.le]
      split at h
      · rename_i hkm
        rw [subset_names_refines hb ha h]; simp [show k.val ≤ m.val by scalar_tac]
      · rename_i hkm
        cases Result.ok_injective h; simp [show ¬ k.val ≤ m.val by scalar_tac]
    | Var h' y m =>
      simp only [level.guarded_le, bind_eq_ok_iff] at h
      obtain ⟨i, hi, h⟩ := h
      have hiv := u64_add_one_val hi
      simp only [absGuarded, ConLeche.Level.Guarded.le]
      rw [absGuard_contains]
      split at h
      · rename_i hkm
        obtain ⟨b1, hb1, h⟩ := bind_eq_ok_iff.mp h
        have hc1 := ConRon.Refine.Name.contains_refines ha hb.2 hb1
        have hk : k.val ≤ m.val + 1 := by scalar_tac
        rw [← hc1]
        cases b1
        · simp only [Bool.false_eq_true, ite_false, Result.ok.injEq] at h
          subst h; simp
        · simp only [ite_true] at h
          rw [subset_names_refines hb.1 ha h]; simp [hk]
      · cases Result.ok_injective h; simp [show ¬ k.val ≤ m.val + 1 by scalar_tac]
  | Var g x k =>
    cases b with
    | Const h' m =>
      simp only [level.guarded_le, Result.ok.injEq] at h
      subst h; rfl
    | Var h' y m =>
      simp only [level.guarded_le, bind_eq_ok_iff] at h
      obtain ⟨b1, hb1, h⟩ := h
      have hxy := ConRon.Refine.Name.name_beq_exact' ha.2 hb.2 hb1
      have hb2 : (absName x == absName y) = b1 := by
        rw [hxy, Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff]
      simp only [absGuarded, ConLeche.Level.Guarded.le]
      rw [hb2]
      cases b1
      · simp only [Bool.false_eq_true, ite_false, Result.ok.injEq] at h
        subst h; simp
      · simp only [ite_true] at h
        split at h
        · rename_i hkm
          have := subset_names_cons_from_val hb.1 ha.1 ha.2 h'.length 0#usize (by scalar_tac) c h
          rw [this, ConLeche.Level.subsetNames]
          simp only [show k.val ≤ m.val by scalar_tac, decide_true, Bool.true_and]
          rw [absGuard, List.all_reverse]
          congr 1
          funext n
          rw [List.contains_cons, absGuard_contains]
        · cases Result.ok_injective h; simp [show ¬ k.val ≤ m.val by scalar_tac]

theorem any_le_from_val {t : level.Guarded} {b : alloc.vec.Vec level.Guarded}
    (ht : GuardedWF t) (hb : PiecesWF b) :
    ∀ k (j : Std.Usize), b.length - j.val ≤ k → ∀ c,
      level.any_le_from t b j = ok c →
      c = ((b.val.drop j.val).map absGuarded).any (absGuarded t).le := by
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
      have hyWF : GuardedWF y := by rw [hyv]; exact hb _ (List.getElem_mem hj)
      have hle := guarded_le_refines ht hyWF hb1
      rw [List.drop_eq_getElem_cons hj]
      simp only [List.map_cons, List.any_cons]
      rw [← hyv, ← hle]
      cases b1
      · simp only [Bool.false_eq_true, ite_false, hj2, bind_ok] at h
        have := ih j2 (by scalar_tac) c h
        rw [this, hj2v]; rfl
      · simp only [ite_true, Result.ok.injEq] at h
        subst h; rfl

theorem norm_le_from_val {a b : alloc.vec.Vec level.Guarded} (ha : PiecesWF a) (hb : PiecesWF b) :
    ∀ k (i : Std.Usize), a.length - i.val ≤ k → ∀ c,
      level.norm_le_from a b i = ok c →
      c = ((a.val.drop i.val).map absGuarded).all
        (fun t => (b.val.map absGuarded).any t.le) := by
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
      have hyWF : GuardedWF y := by rw [hyv]; exact ha _ (List.getElem_mem hi)
      have hany := any_le_from_val hyWF hb b.length 0#usize (by scalar_tac) b1 hb1
      simp only [List.drop_zero, show (0#usize : Std.Usize).val = 0 from rfl] at hany
      rw [List.drop_eq_getElem_cons hi]
      simp only [List.map_cons, List.all_cons]
      rw [← hyv, ← hany]
      cases b1
      · simp only [Bool.false_eq_true, ite_false, Result.ok.injEq] at h
        subst h; rfl
      · simp only [ite_true, hi2, bind_ok] at h
        have := ih i2 (by scalar_tac) c h
        rw [this, hi2v]; rfl

theorem norm_le_refines {a b : alloc.vec.Vec level.Guarded} (ha : PiecesWF a) (hb : PiecesWF b)
    {c : Bool} (h : level.norm_le a b = ok c) :
    c = ConLeche.Level.normLe (absPieces a) (absPieces b) := by
  rw [level.norm_le] at h
  have := norm_le_from_val ha hb a.length 0#usize (by scalar_tac) c h
  rw [this, ConLeche.Level.normLe, absPieces, absPieces, List.all_reverse]
  simp [List.any_reverse]

theorem add_const_refines {g : alloc.vec.Vec name.Name} {k : Std.U64}
    {acc w : alloc.vec.Vec level.Guarded} (hg : NamesWF g) (hacc : PiecesWF acc)
    (h : level.add_const g k acc = ok w) :
    absPieces w = ConLeche.Level.addConst (absGuard g) k.val (absPieces acc) ∧ PiecesWF w := by
  rw [level.add_const] at h
  rw [ConLeche.Level.addConst]
  split at h
  · rename_i hk
    cases Result.ok_injective h
    exact ⟨by simp [show k.val = 0 by scalar_tac], hacc⟩
  · rename_i hk
    obtain ⟨v, hv, h⟩ := bind_eq_ok_iff.mp h
    have hvv := guard_dup_val hv
    have hgv : absGuard v = absGuard g := by simp [absGuard, absNames, hvv]
    refine ⟨?_, piecesWF_push h hacc (by simpa [GuardedWF, NamesWF, hvv] using hg)⟩
    rw [absPieces_push h]
    simp [absGuarded, hgv, show k.val ≠ 0 by scalar_tac]

theorem add_guard_refines {x : name.Name} {g w : alloc.vec.Vec name.Name}
    (hx : NameWF x) (hg : NamesWF g) (h : level.add_guard x g = ok w) :
    absGuard w = ConLeche.Level.addGuard (absName x) (absGuard g) ∧ NamesWF w := by
  rw [level.add_guard] at h
  obtain ⟨v, hv, h⟩ := bind_eq_ok_iff.mp h
  have hvv := guard_dup_val hv
  obtain ⟨b, hb, h⟩ := bind_eq_ok_iff.mp h
  have hc := ConRon.Refine.Name.contains_refines hg hx hb
  rw [ConLeche.Level.addGuard]
  rw [absGuard_contains, ← hc]
  cases b
  · simp only [Bool.false_eq_true, ite_false, name_dup_eq, bind_ok] at h
    have hw := vec_push_val h
    refine ⟨by simp [absGuard, absNames, hw, hvv], ?_⟩
    intro n hn; rw [hw, hvv] at hn
    rcases List.mem_append.mp hn with hn | hn
    · exact hg n hn
    · simp at hn; subst hn; exact hx
  · simp only [ite_true, Result.ok.injEq] at h
    subst h
    exact ⟨by simp [absGuard, absNames, hvv], by simpa [NamesWF, hvv] using hg⟩

theorem norm_aux_refines : ∀ (n : Nat) (l : level.Level), LevelWF l →
    ConLeche.Level.normWeight (absLevel l) < n →
    ∀ (g : alloc.vec.Vec name.Name) (k : Std.U64) (acc w : alloc.vec.Vec level.Guarded),
      NamesWF g → PiecesWF acc → level.norm_aux l g k acc = ok w →
      absPieces w = ConLeche.Level.normAux (absLevel l) (absGuard g) k.val (absPieces acc)
        ∧ PiecesWF w := by
  intro n
  induction n with
  | zero => intro l _ hn; omega
  | succ n ih =>
    intro l hl hn g k acc w hg hacc h
    obtain ⟨⟨hh, kl⟩⟩ := l
    rw [level.norm_aux.eq_def] at h
    simp only [alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref, bind_ok] at h
    cases kl with
    | Zero =>
      simp only [absLevel_mk, absLevelKind, ConLeche.Level.normAux]
      exact add_const_refines hg hacc h
    | Succ u =>
      have hu := LevelWF.succ_inv hl
      obtain ⟨i, hi, h⟩ := bind_eq_ok_iff.mp h
      have hiv := u64_add_one_val hi
      simp only [absLevel_mk, absLevelKind, ConLeche.Level.normAux] at hn ⊢
      simp only [ConLeche.Level.normWeight] at hn
      have := ih u hu (by omega) g i acc w hg hacc h
      rw [hiv] at this; exact this
    | Max u v =>
      obtain ⟨hu, hv⟩ := LevelWF.max_inv hl
      obtain ⟨a1, ha1, h⟩ := bind_eq_ok_iff.mp h
      simp only [absLevel_mk, absLevelKind, ConLeche.Level.normAux, ConLeche.Level.normWeight]
        at hn ⊢
      obtain ⟨e1, w1⟩ := ih u hu (by omega) g k acc a1 hg hacc ha1
      obtain ⟨e2, w2⟩ := ih v hv (by omega) g k a1 w hg w1 h
      exact ⟨by rw [e2, e1], w2⟩
    | Param x =>
      have hx := LevelWF.param_inv hl
      simp only [absLevel_mk, absLevelKind, ConLeche.Level.normAux]
      obtain ⟨a1, ha1, h⟩ := bind_eq_ok_iff.mp h
      obtain ⟨e1, w1⟩ := add_const_refines hg hacc ha1
      obtain ⟨v, hv, h⟩ := bind_eq_ok_iff.mp h
      have hvv := guard_dup_val hv
      simp only [name_dup_eq, bind_ok] at h
      refine ⟨?_, piecesWF_push h w1 ⟨by simpa [NamesWF, hvv] using hg, hx⟩⟩
      rw [absPieces_push h, e1]
      simp [absGuarded, absGuard, absNames, hvv]
    | Imax u r =>
      obtain ⟨hu, hr⟩ := LevelWF.imax_inv hl
      obtain ⟨⟨hh2, kr⟩⟩ := r
      cases kr with
      | Zero =>
        simp only [absLevel_mk, absLevelKind, ConLeche.Level.normAux]
        exact add_const_refines hg hacc h
      | Succ v =>
        have hv := LevelWF.succ_inv hr
        obtain ⟨a1, ha1, h⟩ := bind_eq_ok_iff.mp h
        obtain ⟨i, hi, h⟩ := bind_eq_ok_iff.mp h
        have hiv := u64_add_one_val hi
        simp only [absLevel_mk, absLevelKind, ConLeche.Level.normAux, ConLeche.Level.normWeight]
          at hn ⊢
        obtain ⟨e1, w1⟩ := ih u hu (by omega) g k acc a1 hg hacc ha1
        obtain ⟨e2, w2⟩ := ih v hv (by omega) g i a1 w hg w1 h
        exact ⟨by rw [e2, e1, hiv], w2⟩
      | Max v w' =>
        obtain ⟨hv, hw'⟩ := LevelWF.max_inv hr
        simp only [level_dup_eq, bind_ok] at h
        obtain ⟨l3, hl3, h⟩ := bind_eq_ok_iff.mp h
        obtain ⟨a1, ha1, h⟩ := bind_eq_ok_iff.mp h
        obtain ⟨l5, hl5, h⟩ := bind_eq_ok_iff.mp h
        have hw3 : LevelWF l3 := LevelWF.imax hu hv hl3
        have hw5 : LevelWF l5 := LevelWF.imax hu hw' hl5
        obtain ⟨_, rfl⟩ := level_imax_inv hl3
        obtain ⟨_, rfl⟩ := level_imax_inv hl5
        simp only [absLevel_mk, absLevelKind, ConLeche.Level.normAux, ConLeche.Level.normWeight]
          at hn ⊢
        obtain ⟨e1, w1⟩ := ih _ hw3 (by simp [ConLeche.Level.normWeight]; omega) g k acc a1 hg
          hacc ha1
        obtain ⟨e2, w2⟩ := ih _ hw5 (by simp [ConLeche.Level.normWeight]; omega) g k a1 w hg w1 h
        simp only [absLevel_mk, absLevelKind] at e1 e2
        exact ⟨by rw [e2, e1], w2⟩
      | Imax v w' =>
        obtain ⟨hv, hw'⟩ := LevelWF.imax_inv hr
        simp only [level_dup_eq, bind_ok] at h
        obtain ⟨l3, hl3, h⟩ := bind_eq_ok_iff.mp h
        obtain ⟨l5, hl5, h⟩ := bind_eq_ok_iff.mp h
        have hw3 : LevelWF l3 := LevelWF.max hu hv hl3
        have hw5 : LevelWF l5 := LevelWF.imax hw3 hw' hl5
        obtain ⟨_, rfl⟩ := level_max_inv hl3
        obtain ⟨_, rfl⟩ := level_imax_inv hl5
        simp only [absLevel_mk, absLevelKind, ConLeche.Level.normAux, ConLeche.Level.normWeight]
          at hn ⊢
        obtain ⟨e1, w1⟩ := ih _ hw5 (by simp [ConLeche.Level.normWeight]; omega) g k acc w hg
          hacc h
        simp only [absLevel_mk, absLevelKind] at e1
        exact ⟨e1, w1⟩
      | Param x =>
        have hx := LevelWF.param_inv hr
        obtain ⟨a1, ha1, h⟩ := bind_eq_ok_iff.mp h
        obtain ⟨e1, w1⟩ := add_const_refines hg hacc ha1
        obtain ⟨v, hv, h⟩ := bind_eq_ok_iff.mp h
        have hvv := guard_dup_val hv
        simp only [name_dup_eq, bind_ok] at h
        obtain ⟨a11, ha11, h⟩ := bind_eq_ok_iff.mp h
        obtain ⟨g1, hg1, h⟩ := bind_eq_ok_iff.mp h
        obtain ⟨eg, wg⟩ := add_guard_refines hx hg hg1
        have w11 := piecesWF_push ha11 w1 ⟨by simpa [NamesWF, hvv] using hg, hx⟩
        simp only [absLevel_mk, absLevelKind, ConLeche.Level.normAux, ConLeche.Level.normWeight]
          at hn ⊢
        obtain ⟨e2, w2⟩ := ih u hu (by omega) g1 k a11 w wg w11 h
        refine ⟨?_, w2⟩
        rw [e2, eg, absPieces_push ha11, e1]
        simp [absGuarded, absGuard, absNames, hvv]

theorem norm_refines {l : level.Level} (hl : LevelWF l) {w : alloc.vec.Vec level.Guarded}
    (h : level.norm l = ok w) :
    absPieces w = ConLeche.Level.norm (absLevel l) ∧ PiecesWF w := by
  rw [level.norm] at h
  have := norm_aux_refines _ l hl (Nat.lt_succ_self _) _ _ _ w (fun _ hn => by simp at hn)
    (fun _ ht => by simp at ht) h
  exact this

theorem leq_refines' {l r : level.Level} (hl : LevelWF l) (hr : LevelWF r) {b : Bool} :
    level.leq l r = ok b → ConLeche.Level.leq (absLevel l) (absLevel r) = b := by
  intro h
  rw [level.leq] at h
  obtain ⟨c, hc, h⟩ := bind_eq_ok_iff.mp h
  have ec := level_beq_exact' hl hr hc
  rw [ConLeche.Level.leq]
  cases c
  · have hne : (absLevel l == absLevel r) = false := by
      simpa [beq_eq_false_iff_ne] using ec
    rw [hne, Bool.false_or]
    simp only [Bool.false_eq_true, ite_false] at h
    obtain ⟨a, ha, h⟩ := bind_eq_ok_iff.mp h
    obtain ⟨b1, hb1, h⟩ := bind_eq_ok_iff.mp h
    obtain ⟨ea, wa⟩ := norm_refines hl ha
    obtain ⟨eb, wb⟩ := norm_refines hr hb1
    rw [← ea, ← eb]; exact (norm_le_refines wa wb h).symm
  · have heq : (absLevel l == absLevel r) = true := by simpa using ec.symm
    simp only [ite_true, Result.ok.injEq] at h
    rw [heq, ← h]; rfl

theorem is_equiv_refines' {l r : level.Level} (hl : LevelWF l) (hr : LevelWF r) {b : Bool} :
    level.is_equiv l r = ok b → ConLeche.Level.isEquiv (absLevel l) (absLevel r) = b := by
  intro h
  rw [level.is_equiv] at h
  obtain ⟨c, hc, h⟩ := bind_eq_ok_iff.mp h
  have ec := level_beq_exact' hl hr hc
  rw [ConLeche.Level.isEquiv]
  cases c
  · have hne : (absLevel l == absLevel r) = false := by
      simpa [beq_eq_false_iff_ne] using ec
    rw [hne, Bool.false_or]
    simp only [Bool.false_eq_true, ite_false] at h
    obtain ⟨a, ha, h⟩ := bind_eq_ok_iff.mp h
    obtain ⟨b1, hb1, h⟩ := bind_eq_ok_iff.mp h
    obtain ⟨b2, hb2, h⟩ := bind_eq_ok_iff.mp h
    obtain ⟨ea, wa⟩ := norm_refines hl ha
    obtain ⟨eb, wb⟩ := norm_refines hr hb1
    have e2 := norm_le_refines wa wb hb2
    dsimp only
    rw [← ea, ← eb, ← e2]
    cases b2
    · simp only [Bool.false_eq_true, ite_false, Result.ok.injEq] at h
      rw [← h]; rfl
    · simp only [ite_true] at h
      rw [norm_le_refines wb wa h]; rfl
  · have heq : (absLevel l == absLevel r) = true := by simpa using ec.symm
    simp only [ite_true, Result.ok.injEq] at h
    rw [heq, ← h]; rfl

/-! ## The task-#5 statements, under the `ConRon/Refine/README.md` names

`ConRon.Generated.level.<fn>` is refined by `ConRon.Refine.Level.<fn>_refines`;
`<fn>_wf` is the well-formedness half, which by the §3.5 convention is
literally a `LevelWF` constructor.  Everything below is a one-liner; the work
is in the sections above. -/

theorem zero_wf {u : level.Level} : level.zero = ok u → LevelWF u := LevelWF.zero

theorem succ_wf {u v : level.Level} (h : LevelWF u) :
    level.succ u = ok v → LevelWF v := LevelWF.succ h

theorem max_wf {u v w : level.Level} (hu : LevelWF u) (hv : LevelWF v) :
    level.max u v = ok w → LevelWF w := LevelWF.max hu hv

theorem imax_wf {u v w : level.Level} (hu : LevelWF u) (hv : LevelWF v) :
    level.imax u v = ok w → LevelWF w := LevelWF.imax hu hv

theorem param_wf {n : name.Name} {u : level.Level} (hn : NameWF n) :
    level.param n = ok u → LevelWF u := LevelWF.param hn

/-! The same five with the **Rust equation first** (task #71), which is what a
`grind [→ …]` lemma needs: `→` takes its patterns from the propositional
hypotheses in order, so `succ_wf`'s `LevelWF u` would make it fire at every
well-formed level. -/

theorem zero_wf' {u : level.Level} (h : level.zero = ok u) : LevelWF u := LevelWF.zero h

theorem param_wf' {n : name.Name} {u : level.Level} (h : level.param n = ok u) (hn : NameWF n) :
    LevelWF u := LevelWF.param hn h

theorem zero_refines {u : level.Level} : level.zero = ok u → absLevel u = .zero := by
  intro h; rw [level_zero_inv h]; simp

theorem succ_refines {u v : level.Level} :
    level.succ u = ok v → absLevel v = .succ (absLevel u) := by
  intro h; obtain ⟨_, rfl⟩ := level_succ_inv h; simp

theorem max_refines {u v w : level.Level} :
    level.max u v = ok w → absLevel w = .max (absLevel u) (absLevel v) := by
  intro h; obtain ⟨_, rfl⟩ := level_max_inv h; simp

theorem imax_refines {u v w : level.Level} :
    level.imax u v = ok w → absLevel w = .imax (absLevel u) (absLevel v) := by
  intro h; obtain ⟨_, rfl⟩ := level_imax_inv h; simp

theorem param_refines {n : name.Name} {u : level.Level} :
    level.param n = ok u → absLevel u = .param (absName n) := by
  intro h; obtain ⟨_, rfl⟩ := level_param_inv h; simp

theorem beq_refines {a b : level.Level} {c : Bool} (ha : LevelWF a) (hb : LevelWF b) :
    level.beq a b = ok c → c = decide (absLevel a = absLevel b) := level_beq_exact' ha hb

/-- `hks` is an addition to Fable's statement: the exactness of the `name.beq`
inside `subst_go` needs the keys well-formed too (task-#5 report). -/
theorem subst_refines {u u' : level.Level} {ks : alloc.vec.Vec name.Name}
    {vs : alloc.vec.Vec level.Level} (hu : LevelWF u)
    (hks : ∀ k ∈ ks.val, NameWF k) (hvs : ∀ v ∈ vs.val, LevelWF v) :
    level.subst ks vs u = ok u' →
      absLevel u' =
        ConLeche.Level.subst (ks.val.map absName) (vs.val.map absLevel) (absLevel u)
      ∧ LevelWF u' :=
  subst_refines' u hu ks vs hks hvs u'

/-- `subst_refines` keyed on the Rust equation (task #71). -/
theorem subst_use {u u' : level.Level} {ks : alloc.vec.Vec name.Name}
    {vs : alloc.vec.Vec level.Level}
    (h : level.subst ks vs u = ok u') (hu : LevelWF u)
    (hks : ∀ k ∈ ks.val, NameWF k) (hvs : ∀ v ∈ vs.val, LevelWF v) :
    absLevel u' = ConLeche.Level.subst (ks.val.map absName) (vs.val.map absLevel) (absLevel u)
      ∧ LevelWF u' :=
  subst_refines' u hu ks vs hks hvs u' h

theorem is_never_zero_refines {u : level.Level} {b : Bool} :
    level.is_never_zero u = ok b → b = ConLeche.Level.isNeverZero (absLevel u) :=
  is_never_zero_refines' u b

theorem leq_refines {l r : level.Level} {o : Bool} (hl : LevelWF l) (hr : LevelWF r) :
    level.leq l r = ok o → ConLeche.Level.leq (absLevel l) (absLevel r) = o :=
  leq_refines' hl hr

theorem is_equiv_refines {l r : level.Level} {o : Bool}
    (hl : LevelWF l) (hr : LevelWF r) :
    level.is_equiv l r = ok o → ConLeche.Level.isEquiv (absLevel l) (absLevel r) = o :=
  is_equiv_refines' hl hr

/-! ## Axiom census (DESIGN.md §5, the P3 gate)

Nothing from Aeneas's library, nothing from the `Arc` models, no `sorry`:
the three standard Lean axioms only. -/

/-- info: 'ConRon.Refine.Level.leq_refines' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms leq_refines


/-- info: 'ConRon.Refine.Level.beq_refines' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms beq_refines

end ConRon.Refine.Level

/-! ## The node-shaped induction on `LevelWF` (task #71)

The `Level` twin of `Refine/Expr.lean`'s `ExprWF.ind_node`, for the tuned idiom
(`Refine/AUTOMATION.md`, `Refine/README.md`): `induction hu` leaves `u` a
variable and `level.succ a = ok u` as a hypothesis, and a generated body's
`match u._0.kind` is stuck until that equation has been inverted.  Stating the
motive on `.mk (.mk h kind)` moves the inversion into the principle, once, so a
walk over levels is one line.  The motive depends on the derivation
(`motive u hu`) because `induction u, hu using …` needs both targets explicit;
the induction hypotheses then come out as `∀ w, motive a w`, which `grind` uses
like any local implication.

The children's well-formedness — the `Level` counterpart of `ExprWF.*_kids` —
already exists above under the older name `Level.LevelWF.succ_inv`/`max_inv`/
`imax_inv`/`param_inv`; those are the forward lemmas to register. -/

namespace ConRon.Refine

theorem LevelWF.ind_node {motive : (u : level.Level) → LevelWF u → Prop}
    (zero : ∀ h (w : LevelWF (.mk (.mk h .Zero))), motive (.mk (.mk h .Zero)) w)
    (succ : ∀ h a (w : LevelWF (.mk (.mk h (.Succ a)))), (∀ w, motive a w) →
      motive (.mk (.mk h (.Succ a))) w)
    (max : ∀ h a b (w : LevelWF (.mk (.mk h (.Max a b)))), (∀ w, motive a w) →
      (∀ w, motive b w) → motive (.mk (.mk h (.Max a b))) w)
    (imax : ∀ h a b (w : LevelWF (.mk (.mk h (.Imax a b)))), (∀ w, motive a w) →
      (∀ w, motive b w) → motive (.mk (.mk h (.Imax a b))) w)
    (param : ∀ h n (w : LevelWF (.mk (.mk h (.Param n)))), motive (.mk (.mk h (.Param n))) w)
    (u : level.Level) (hu : LevelWF u) : motive u hu := by
  induction hu with
  | @zero u h1 => obtain rfl := level_zero_inv h1; exact zero _ (.zero h1)
  | @succ a u ha h1 ih =>
    obtain ⟨_, rfl⟩ := level_succ_inv h1; exact succ _ a (.succ ha h1) (fun _ => ih)
  | @max a b u ha hb h1 iha ihb =>
    obtain ⟨_, rfl⟩ := level_max_inv h1
    exact max _ a b (.max ha hb h1) (fun _ => iha) (fun _ => ihb)
  | @imax a b u ha hb h1 iha ihb =>
    obtain ⟨_, rfl⟩ := level_imax_inv h1
    exact imax _ a b (.imax ha hb h1) (fun _ => iha) (fun _ => ihb)
  | @param n u hn h1 => obtain ⟨_, rfl⟩ := level_param_inv h1; exact param _ n (.param hn h1)

end ConRon.Refine
