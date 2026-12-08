/-
# `ConRon.Refine2.Frontend.Olean.Version` — the version-string functions of `olean/region.rs`

**Task #208, Theorem 2.**  `header_version`, `dec_nat`, `version_triple`, ..., `format_of_version`,
`flags_layout`, `version_string` against upstream's `headerVersion`, `decNat?`, ..., on the
abstraction `absStr`.  The Rust reads positions of a code-point vector; upstream splits
`String`s: `splitOn_one` and the list lemmas of `List.splitOn` connect them.
-/
import ConRon.Refine2.Frontend.Olean.Region
import Batteries.Data.String.Lemmas

open Aeneas Aeneas.Std Result
open ConRon.Generated
open frontend.olean.region

attribute [-grind] U32.bv_eq_imp_eq UScalar.val_eq_imp

namespace ConRon.Refine2.Frontend.Olean

open ConRon.Refine.HashMap (uscalar_add_eq uscalar_sub_eq uscalar_mul_eq uscalar_div_eq)

/-- A code-point list as a `String`. -/
def strOf (l : List Std.U32) : String := String.ofList (l.map fun c => Char.ofNat c.val)

theorem absStr_eq (v : alloc.vec.Vec Std.U32) : ConRon.Refine.absString v = strOf v.val := rfl

/-- The window `[a, b)` of a list. -/
def seg {α : Type} (l : List α) (a b : Nat) : List α := (l.drop a).take (b - a)

/-! ## `String.splitOn` and `toNat?` -/

section Split
/- Copied from `ConRon.MainTheorem.Args` (lane t1's), which sits above this tier: the same lemma. -/
open String

theorem splitOnAux_one (c : Char) : ∀ (r l m : List Char) (acc : List String),
    String.splitOnAux (ofList (l ++ m ++ r)) (String.singleton c) ⟨utf8Len l⟩
      ⟨utf8Len l + utf8Len m⟩ 0 acc
      = acc.reverse ++ (List.splitOnPPrepend (· == c) r m.reverse).map ofList := by
  intro r
  induction r with
  | nil =>
    intro l m acc
    rw [String.splitOnAux]
    simp only [List.append_nil]
    have hend : Pos.Raw.atEnd (ofList (l ++ m)) ⟨utf8Len l + utf8Len m⟩ := by
      rw [String.atEnd_iff, rawEndPos_ofList, Pos.Raw.mk_le_mk, utf8Len_append]
    rw [ite_eq_left hend]
    simpa using extract_of_valid l m []
  | cons c' r ih =>
    intro l m acc
    rw [String.splitOnAux]
    have hne : ¬ (Pos.Raw.atEnd (ofList (l ++ m ++ c' :: r)) ⟨utf8Len l + utf8Len m⟩) := by
      rw [String.atEnd_iff, rawEndPos_ofList, Pos.Raw.mk_le_mk]
      simp only [utf8Len_append, utf8Len_cons]
      have := Char.utf8Size_pos c'
      omega
    rw [ite_eq_right hne]
    have hg : Pos.Raw.get (ofList (l ++ m ++ c' :: r)) ⟨utf8Len l + utf8Len m⟩ = c' := by
      simpa [List.append_assoc] using get_of_valid (l ++ m) (c' :: r)
    have hgs : Pos.Raw.get (String.singleton c) 0 = c := by
      simpa using get_of_valid [] [c]
    have hn : Pos.Raw.next (ofList (l ++ m ++ c' :: r)) ⟨utf8Len l + utf8Len m⟩ =
        ⟨utf8Len l + utf8Len m + c'.utf8Size⟩ := by
      simpa [List.append_assoc] using next_of_valid (l ++ m) c' r
    rw [hg, hgs, List.splitOnPPrepend_cons_eq_ite]
    by_cases hc : c' = c
    · subst hc
      simp only [beq_self_eq_true, ite_true, hn]
      have hns : Pos.Raw.next (String.singleton c') 0 = ⟨c'.utf8Size⟩ := by
        simpa using next_of_valid [] c' []
      have hend : Pos.Raw.atEnd (String.singleton c') ⟨c'.utf8Size⟩ := by
        rw [show String.singleton c' = ofList [c'] by simp, String.atEnd_iff, rawEndPos_ofList]
        simp
      rw [hns, ite_eq_left hend]
      have hu : Pos.Raw.unoffsetBy ⟨utf8Len l + utf8Len m + c'.utf8Size⟩ ⟨c'.utf8Size⟩
          = ⟨utf8Len l + utf8Len m⟩ := by
        simp [Pos.Raw.unoffsetBy]
      rw [hu, extract_of_valid l m (c' :: r)]
      have := ih (l ++ m ++ [c']) [] (ofList m :: acc)
      simp only [List.append_nil, List.append_assoc, List.cons_append, List.nil_append,
        utf8Len_append, utf8Len_cons, utf8Len_nil, Nat.add_zero, Nat.zero_add, List.reverse_nil] at this ⊢
      rw [show utf8Len l + (utf8Len m + c'.utf8Size) = utf8Len l + utf8Len m + c'.utf8Size by omega] at this
      rw [this, List.splitOnPPrepend_nil_right]
      simp
    · have hb : (c' == c) = false := by simpa using hc
      simp only [hb, Bool.false_eq_true, ite_false]
      have hu : Pos.Raw.unoffsetBy ⟨utf8Len l + utf8Len m⟩ 0 = ⟨utf8Len l + utf8Len m⟩ := by
        simp [Pos.Raw.unoffsetBy]
      rw [hu, hn]
      have := ih l (m ++ [c']) acc
      simp only [List.append_assoc, List.cons_append, List.nil_append,
        utf8Len_append, utf8Len_cons, utf8Len_nil, Nat.zero_add, List.reverse_append,
        List.reverse_cons, List.reverse_nil] at this ⊢
      rw [show utf8Len l + (utf8Len m + c'.utf8Size) = utf8Len l + utf8Len m + c'.utf8Size by omega] at this
      rw [this]

/-- **`splitOn` at a one-character separator** is the list split. -/
theorem splitOn_one (s : String) (c : Char) :
    s.splitOn (String.singleton c) = (s.toList.splitOn c).map ofList := by
  rw [String.splitOn, ite_eq_right (by simp)]
  have := splitOnAux_one c s.toList [] [] []
  simp only [List.nil_append, utf8Len_nil, Nat.add_zero, List.reverse_nil, ofList_toList] at this
  refine this.trans ?_
  rw [List.splitOnPPrepend_nil_right]
  rfl
end Split

theorem forIn_digits (l : List Char) (h : ∀ c ∈ l, c.isDigit = true) (b : Bool) :
    (forIn l ((none : Option Bool), b) fun c (__s : Option Bool × Bool) =>
              if c = '_' then
                if __s.2 = false then (pure (ForInStep.done (some false, __s.2)) : Id _)
                else pure (ForInStep.yield (none, false))
              else
                if c.isDigit = true then pure (ForInStep.yield (none, true))
                else pure (ForInStep.done (some false, __s.2))).run = (none, (!l.isEmpty || b)) := by
  induction l generalizing b with
  | nil => simp
  | cons a l ih =>
    have ha := h a (by simp)
    have hn : a ≠ '_' := by rintro rfl; simp at ha
    simp [List.forIn_cons, hn, ha]
    rw [ih (fun c hc => h c (by simp [hc]))]
    simp

theorem isNat_digits (l : List Char) (hl : l ≠ []) (h : ∀ c ∈ l, c.isDigit = true) :
    (String.ofList l).toSlice.isNat = true := by
  unfold String.Slice.isNat
  simp only [String.Slice.forIn_eq_forIn_toList]
  simp
  have := forIn_digits l h false
  rw [this]
  simp [hl]

theorem toNat?_digits (l : List Char) (hl : l ≠ []) (h : ∀ c ∈ l, c.isDigit = true) :
    (String.ofList l).toNat? = some (l.foldl (fun n c => n * 10 + (c.toNat - 48)) 0) := by
  unfold String.toNat? 
  unfold String.Slice.toNat?
  rw [isNat_digits l hl h]
  simp only [ite_true]
  congr 1
  rw [String.Slice.foldl_eq_foldl_toList]
  simp
  have : ∀ n, List.foldl (fun n c => if c = '_' then n else n * 10 + (c.toNat - 48)) n l =
      List.foldl (fun n c => n * 10 + (c.toNat - 48)) n l := by
    clear hl
    intro n
    induction l generalizing n with
    | nil => rfl
    | cons a l ih =>
      have ha := h a (by simp)
      have hn : a ≠ '_' := by rintro rfl; simp at ha
      simp only [List.foldl_cons, hn, ite_false]
      exact ih (fun c hc => h c (by simp [hc])) _
  exact this 0

theorem decNat?_ofList (l : List Char) :
    ConLeche.Frontend.Olean.decNat? (String.ofList l) =
      if l ≠ [] ∧ l.all Char.isDigit = true then
        some (l.foldl (fun n c => n * 10 + (c.toNat - 48)) 0) else none := by
  unfold ConLeche.Frontend.Olean.decNat?
  simp only [String.all_bool_eq, String.toList_ofList]
  by_cases hl : l = []
  · subst hl; simp
  · have he : (String.ofList l).isEmpty = false := by
      rw [Bool.eq_false_iff]; intro hh
      have := String.isEmpty_iff.mp hh
      have := congrArg String.toList this
      simp at this; exact hl this
    by_cases ha : l.all Char.isDigit = true
    · simp only [he, ha, Bool.not_false, Bool.and_true, ite_true, ne_eq, hl, not_false_eq_true, and_self]
      exact toNat?_digits l hl (by simpa using ha)
    · simp [ha, hl]

/-! ## The scans -/

theorem next_sep_loop_spec {s : alloc.vec.Vec Std.U32} {tt : Std.Usize} {c : Std.U32} :
    ∀ (m : Nat) {i r : Std.Usize}, tt.val - i.val = m → next_sep_loop s tt c i = ok r →
      i.val ≤ r.val ∧ (i.val ≤ tt.val → r.val ≤ tt.val) ∧
      (∀ k (hk : k < s.val.length), i.val ≤ k → k < r.val → s.val[k] ≠ c) ∧
      (r.val < tt.val → ∃ hr : r.val < s.val.length, s.val[r.val] = c) := by
  intro m
  induction m with
  | zero =>
    intro i r hm h
    rw [next_sep_loop, ite_eq_right (by scalar_tac)] at h
    cases Result.ok_injective h
    refine ⟨le_refl _, fun _ => by omega, fun k _ h1 h2 => by omega, fun h => by omega⟩
  | succ m ih =>
    intro i r hm h
    have hlt : i < tt := by scalar_tac
    rw [next_sep_loop, ite_eq_left hlt] at h
    peel h as c', hc
    have hi := ConRon.Refine.ExprOps.vec_index_getElem? hc
    obtain ⟨hil, hce⟩ := List.getElem?_eq_some_iff.mp hi
    split at h
    · rename_i hne
      peel h as i2, hi2
      have v2 := uscalar_add_eq hi2
      have l1 : (1#usize : Std.Usize).val = 1 := by decide
      obtain ⟨a1, a2, a3, a4⟩ := ih (i := i2) (by omega) h
      refine ⟨by omega, fun _ => a2 (by omega), fun k hk h1 h2 => ?_, a4⟩
      by_cases hk0 : k = i.val
      · subst hk0
        intro he
        have : c' = c := by rw [← hce]; simpa using he
        rw [this] at hne; simp at hne
      · exact a3 k hk (by omega) h2
    · rename_i hne
      cases Result.ok_injective h
      have hc' : c' = c := UScalar.eq_of_val_eq (by simpa using hne)
      refine ⟨le_refl _, fun _ => by omega, fun k _ h1 h2 => by omega, fun _ => ⟨hil, by rw [hce, hc']⟩⟩


theorem seg_nil {α : Type} (l : List α) {a b : Nat} (h : b ≤ a) : seg l a b = [] := by
  simp [seg, Nat.sub_eq_zero_of_le h]

theorem seg_cons {α : Type} (l : List α) {a b : Nat} (h : a < b) (hb : b ≤ l.length) :
    seg l a b = l[a]'(by omega) :: seg l (a + 1) b := by
  unfold seg
  rw [List.drop_eq_getElem_cons (by omega), show b - a = (b - (a + 1)) + 1 by omega,
    List.take_succ_cons]

theorem count_sep_loop_spec {s : alloc.vec.Vec Std.U32} {tt : Std.Usize} {c : Std.U32}
    (htt : tt.val ≤ s.val.length) :
    ∀ (m : Nat) {i k r : Std.Usize}, tt.val - i.val = m → count_sep_loop s tt c k i = ok r →
      r.val = k.val + (seg s.val i.val tt.val).countP (fun x => decide (x = c)) := by
  intro m
  induction m with
  | zero =>
    intro i k r hm h
    rw [count_sep_loop, ite_eq_right (by scalar_tac)] at h
    cases Result.ok_injective h
    rw [seg_nil _ (by omega)]; simp
  | succ m ih =>
    intro i k r hm h
    have hlt : i < tt := by scalar_tac
    rw [count_sep_loop, ite_eq_left hlt] at h
    peel h as c', hc
    have hi := ConRon.Refine.ExprOps.vec_index_getElem? hc
    obtain ⟨hil, hce⟩ := List.getElem?_eq_some_iff.mp hi
    peel h as k1, hk1
    peel h as i2, hi2
    have v2 := uscalar_add_eq hi2
    have l1 : (1#usize : Std.Usize).val = 1 := by decide
    have := ih (i := i2) (k := k1) (by omega) h
    rw [this, seg_cons s.val (a := i.val) (b := tt.val) (by scalar_tac) htt]
    simp only [List.countP_cons, hce, v2, l1]
    split at hk1
    · rename_i he
      have := uscalar_add_eq hk1
      simp [he] at *
      omega
    · rename_i he
      cases Result.ok_injective hk1
      simp [he]

/-- The value of a digit string, as `decNat?` and `dec_nat` fold it. -/
def foldN (n : Nat) (l : List Std.U32) : Nat := l.foldl (fun n c => n * 10 + (c.val - 48)) n

def AllDig (l : List Std.U32) : Prop := ∀ c ∈ l, 48 ≤ c.val ∧ c.val ≤ 57

theorem dec_nat_loop_spec {s : alloc.vec.Vec Std.U32} {tt : Std.Usize}
    (htt : tt.val ≤ s.val.length) :
    ∀ (m : Nat) {i : Std.Usize} {acc : Std.U64} {o} (N : Nat), SatRel acc N → tt.val - i.val = m →
      dec_nat_loop s tt acc i = ok o →
      (AllDig (seg s.val i.val tt.val) → ∃ r, o = some r ∧ SatRel r (foldN N (seg s.val i.val tt.val))) ∧
      (¬ AllDig (seg s.val i.val tt.val) → o = none) := by
  intro m
  induction m with
  | zero =>
    intro i acc o N hN hm h
    rw [dec_nat_loop, ite_eq_right (by scalar_tac)] at h
    cases Result.ok_injective h
    rw [seg_nil _ (by omega)]
    exact ⟨fun _ => ⟨acc, rfl, hN⟩, fun hn => absurd (fun c hc => by simp at hc) hn⟩
  | succ m ih =>
    intro i acc o N hN hm h
    have hlt : i < tt := by scalar_tac
    rw [dec_nat_loop, ite_eq_left hlt] at h
    peel h as c, hc
    have hi := ConRon.Refine.ExprOps.vec_index_getElem? hc
    obtain ⟨hil, hce⟩ := List.getElem?_eq_some_iff.mp hi
    rw [seg_cons s.val (a := i.val) (b := tt.val) (by scalar_tac) htt]
    simp only [hce]
    have hAll : AllDig (c :: seg s.val (i.val + 1) tt.val) ↔
        (48 ≤ c.val ∧ c.val ≤ 57) ∧ AllDig (seg s.val (i.val + 1) tt.val) := by
      unfold AllDig; simp
    rw [hAll]
    split at h
    · rename_i hc48
      cases Result.ok_injective h
      have : c.val < 48 := hc48
      exact ⟨fun hh => absurd hh.1.1 (by omega), fun _ => rfl⟩
    · rename_i hc48
      split at h
      · rename_i hc57
        cases Result.ok_injective h
        have : 57 < c.val := hc57
        exact ⟨fun hh => absurd hh.1.2 (by omega), fun _ => rfl⟩
      · rename_i hc57
        have h48 : 48 ≤ c.val := by have : ¬ c.val < 48 := hc48; omega
        have h57 : c.val ≤ 57 := by have : ¬ c.val > 57 := hc57; omega
        peel h as i1, hi1
        peel h as d, hd
        peel h as i2, hi2
        peel h as i3, hi3
        peel h as acc1, hacc1
        peel h as i4, hi4
        have v1 := uscalar_sub_eq hi1
        have l48' : (48#u32 : Std.U32).val = 48 := by decide
        rw [l48'] at v1
        have hd' := Result.ok_injective (show ok _ = ok d from hd)
        have l48 : (48#u32 : Std.U32).val = 48 := by decide
        have vd : d.val = c.val - 48 := by
          rw [← hd', cast_u64_u32]; omega
        have vi2 := uscalar_sub_eq hi2
        have vi3 := uscalar_div_eq hi3
        have l10 : (10#u64 : Std.U64).val = 10 := by decide
        have l1 : (1#usize : Std.Usize).val = 1 := by decide
        have v4 := uscalar_add_eq hi4
        rw [u64_max_val] at vi2
        rw [l10] at vi3
        have hacc : SatRel acc1 (N * 10 + d.val) := by
          unfold SatRel at hN ⊢
          have hab := u64_lt acc
          split at hacc1
          · rename_i hgt
            have : acc.val > i3.val := hgt
            cases Result.ok_injective hacc1
            rw [u64_max_val]
            omega
          · rename_i hle
            have : acc.val ≤ i3.val := by have : ¬ acc > i3 := hle; scalar_tac
            peel hacc1 as i5, hi5
            have v5 := uscalar_mul_eq hi5
            have v6 := uscalar_add_eq hacc1
            rw [l10] at v5
            omega
        have hrec := ih (i := i4) (acc := acc1) (N * 10 + d.val) hacc (by omega) h
        have e4 : i4.val = i.val + 1 := by omega
        rw [e4] at hrec
        refine ⟨fun hh => ?_, fun hh => ?_⟩
        · obtain ⟨r, hr, hsr⟩ := hrec.1 hh.2
          refine ⟨r, hr, ?_⟩
          rw [vd] at hsr
          exact hsr
        · exact hrec.2 (fun hh' => hh ⟨⟨h48, h57⟩, hh'⟩)


theorem usub_le {ty} {x y z : UScalar ty} (h : x - y = ok z) : y.val ≤ x.val := by
  have := UScalar.sub_equiv x y
  rw [h] at this; simp at this; omega

/-- A code point as a character. -/
def ch (u : Std.U32) : Char := Char.ofNat u.val

theorem toNat_ofNat_valid {d : Nat} (h : d.isValidChar) : (Char.ofNat d).toNat = d := by
  unfold Char.ofNat
  rw [dite_eq_left h]
  simp [Char.ofNatAux, Char.toNat]

theorem toNat_ofNat_invalid {d : Nat} (h : ¬ d.isValidChar) : (Char.ofNat d).toNat = 0 := by
  unfold Char.ofNat
  rw [dite_eq_right h]
  rfl

theorem ch_toNat {u : Std.U32} (h : u.val < 0xD800) : (ch u).toNat = u.val :=
  toNat_ofNat_valid (Or.inl h)

theorem ch_eq_iff {u : Std.U32} {d : Nat} (hd : 0 < d) (hd2 : d < 0xD800) :
    ch u = Char.ofNat d ↔ u.val = d := by
  have hdv : (Char.ofNat d).toNat = d := toNat_ofNat_valid (Or.inl hd2)
  constructor
  · intro h
    have := congrArg Char.toNat h
    rw [hdv] at this
    by_cases hv : u.val.isValidChar
    · rw [ch, toNat_ofNat_valid hv] at this
      exact this
    · rw [ch, toNat_ofNat_invalid hv] at this
      omega
  · intro h; rw [ch, h]

theorem ch_isDigit (u : Std.U32) : (ch u).isDigit = true ↔ 48 ≤ u.val ∧ u.val ≤ 57 := by
  have key : (ch u).isDigit = true ↔ 48 ≤ (ch u).toNat ∧ (ch u).toNat ≤ 57 := by
    unfold Char.isDigit
    simp only [Bool.and_eq_true, decide_eq_true_eq, ge_iff_le, UInt32.le_iff_toNat_le]
    exact Iff.rfl
  rw [key]
  by_cases hv : u.val.isValidChar
  · rw [ch, toNat_ofNat_valid hv]
  · rw [ch, toNat_ofNat_invalid hv]
    constructor
    · intro h; omega
    · intro h
      exfalso; apply hv; exact Or.inl (by omega)

theorem seg_length {α : Type} (l : List α) (a b : Nat) :
    (seg l a b).length = min b l.length - a := by
  simp [seg]; omega

theorem foldChar_eq {l : List Std.U32} (h : AllDig l) (N : Nat) :
    (l.map ch).foldl (fun n c => n * 10 + (c.toNat - 48)) N = foldN N l := by
  induction l generalizing N with
  | nil => rfl
  | cons a l ih =>
    have ha := h a (by simp)
    simp only [List.map_cons, List.foldl_cons, foldN]
    rw [ch_toNat (by omega)]
    exact ih (fun c hc => h c (by simp [hc])) _

theorem allDig_iff (l : List Std.U32) : (l.map ch).all Char.isDigit = true ↔ AllDig l := by
  simp only [List.all_eq_true, List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂,
    ch_isDigit, AllDig]

/-- **`dec_nat` is `decNat?`** on the window, saturated. -/
theorem dec_nat_eq {s : alloc.vec.Vec Std.U32} {f tt : Std.Usize} {o}
    (htt : tt.val ≤ s.val.length) (h : dec_nat s f tt = ok o) :
    Option.Rel SatRel o (ConLeche.Frontend.Olean.decNat? (strOf (seg s.val f.val tt.val))) := by
  rw [dec_nat] at h
  have hs : strOf (seg s.val f.val tt.val) = String.ofList ((seg s.val f.val tt.val).map ch) := rfl
  rw [hs, decNat?_ofList]
  split at h
  · rename_i hge
    cases Result.ok_injective h
    rw [seg_nil _ (by scalar_tac)]
    simp only [List.map_nil, ne_eq, not_true_eq_false, false_and, ite_false]
    exact Option.Rel.none
  · rename_i hlt
    have hne : seg s.val f.val tt.val ≠ [] := by
      intro he
      have := seg_length s.val f.val tt.val
      rw [he] at this
      simp at this
      scalar_tac
    obtain ⟨a1, a2⟩ := dec_nat_loop_spec htt (tt.val - f.val) 0 (by unfold SatRel; simp) rfl h
    by_cases hd : AllDig (seg s.val f.val tt.val)
    · obtain ⟨r, hr, hsr⟩ := a1 hd
      have hc : (seg s.val f.val tt.val).map ch ≠ [] ∧ ((seg s.val f.val tt.val).map ch).all Char.isDigit = true :=
        ⟨by simpa using hne, (allDig_iff _).mpr hd⟩
      rw [hr, ite_eq_left hc, foldChar_eq hd]
      exact Option.Rel.some hsr
    · rw [a2 hd, ite_eq_right (fun hh => hd ((allDig_iff _).mp hh.2))]
      exact Option.Rel.none


/-! ## Splitting at a separator -/

/-- The characters of a code-point window. -/
def chs (l : List Std.U32) : List Char := l.map ch

theorem seg_split {α : Type} (l : List α) {a d b : Nat} (h1 : a ≤ d) (h2 : d < b) (hb : b ≤ l.length) :
    seg l a b = seg l a d ++ l[d]'(by omega) :: seg l (d + 1) b := by
  obtain ⟨k, hk⟩ : ∃ k, d - a = k := ⟨_, rfl⟩
  induction k generalizing a with
  | zero =>
    have : a = d := by omega
    subst this
    rw [seg_nil l (le_refl _), seg_cons l h2 hb]; rfl
  | succ k ih =>
    rw [seg_cons l (by omega) hb, seg_cons l (by omega) (by omega : d ≤ l.length)]
    rw [ih (a := a + 1) (by omega) (by omega)]
    rfl

theorem length_splitOn_char (L : List Char) (c : Char) : (L.splitOn c).length = L.count c + 1 := by
  induction L with
  | nil => simp
  | cons a L ih =>
    rw [List.splitOn_cons_eq_ite_modifyHead]
    by_cases hac : a = c
    · subst hac; simp [ih]
    · have : (a == c) = false := by simpa using hac
      simp only [this, Bool.false_eq_true, ite_false]
      rw [List.length_modifyHead, ih]
      simp [hac]

theorem splitOn_len1 (L : List Char) (c : Char) {x : List Char} (h : L.splitOn c = [x]) :
    x = L := by
  have := List.intercalate_splitOn (xs := L) c
  rw [h] at this
  simpa using this

/-- A separator's code point. -/
theorem ch_sep (cu : Std.U32) (h0 : 0 < cu.val) (h1 : cu.val < 0xD800) (u : Std.U32) :
    ch u = Char.ofNat cu.val ↔ u = cu := by
  rw [ch_eq_iff h0 h1]
  exact ⟨fun h => UScalar.eq_of_val_eq h, fun h => by rw [h]⟩

theorem count_chs (cu : Std.U32) (h0 : 0 < cu.val) (h1 : cu.val < 0xD800) (W : List Std.U32) :
    (chs W).count (Char.ofNat cu.val) = W.countP (fun x => decide (x = cu)) := by
  rw [List.count_eq_countP, chs, List.countP_map]
  apply List.countP_congr
  intro u _
  simp [ch_sep cu h0 h1]

theorem sep_split {s : List Std.U32} {f d t : Nat} (cu : Std.U32) (h0 : 0 < cu.val) (h1 : cu.val < 0xD800)
    (hf : f ≤ d) (hd : d < t) (ht : t ≤ s.length) (hno : ∀ k (hk : k < s.length), f ≤ k → k < d → s[k] ≠ cu)
    (hc : ∃ hr : d < s.length, s[d] = cu) :
    (chs (seg s f t)).splitOn (Char.ofNat cu.val) =
      chs (seg s f d) :: (chs (seg s (d + 1) t)).splitOn (Char.ofNat cu.val) := by
  rw [seg_split s hf hd ht]
  obtain ⟨hr, he⟩ := hc
  simp only [chs, List.map_append, List.map_cons]
  have : (ch (s[d]'(by omega))) = Char.ofNat cu.val := by rw [he]; rfl
  rw [this, List.splitOn_append_cons_self_of_not_mem]
  intro hm
  obtain ⟨u, hu, hue⟩ := List.mem_map.mp hm
  rw [ch_sep cu h0 h1] at hue
  subst hue
  have hmem := List.mem_iff_getElem.mp (by simpa [seg] using hu : u ∈ (s.drop f).take (d - f))
  obtain ⟨i, hi, hie⟩ := hmem
  simp only [List.getElem_take, List.getElem_drop, List.length_take, List.length_drop] at hie hi
  exact hno (f + i) (by omega) (by omega) (by omega) (by rw [← hie])

/-- A window with no separator splits into itself. -/
theorem splitOn_none {s : List Std.U32} {f t : Nat} (cu : Std.U32) (h0 : 0 < cu.val) (h1 : cu.val < 0xD800)
    (ht : t ≤ s.length) (hno : ∀ k (hk : k < s.length), f ≤ k → k < t → s[k] ≠ cu) :
    (chs (seg s f t)).splitOn (Char.ofNat cu.val) = [chs (seg s f t)] := by
  apply List.splitOn_eq_singleton
  intro hm
  obtain ⟨u, hu, hue⟩ := List.mem_map.mp hm
  rw [ch_sep cu h0 h1] at hue
  subst hue
  have hmem := List.mem_iff_getElem.mp (by simpa [seg] using hu : u ∈ (s.drop f).take (t - f))
  obtain ⟨i, hi, hie⟩ := hmem
  simp only [List.getElem_take, List.getElem_drop, List.length_take, List.length_drop] at hie hi
  exact hno (f + i) (by omega) (by omega) (by omega) (by rw [← hie])


/-- What `next_sep` answers. -/
def SepAt (s : List Std.U32) (f tt : Nat) (c : Std.U32) (r : Nat) : Prop :=
  f ≤ r ∧ (f ≤ tt → r ≤ tt) ∧ (∀ k (hk : k < s.length), f ≤ k → k < r → s[k] ≠ c) ∧
    (r < tt → ∃ hr : r < s.length, s[r] = c)

theorem next_sep_eq {s : alloc.vec.Vec Std.U32} {f tt : Std.Usize} {c : Std.U32} {r : Std.Usize}
    (h : next_sep s f tt c = ok r) : SepAt s.val f.val tt.val c r.val :=
  next_sep_loop_spec (tt := tt) (tt.val - f.val) rfl h

theorem count_sep_eq {s : alloc.vec.Vec Std.U32} {f tt : Std.Usize} {c : Std.U32} {r : Std.Usize}
    (htt : tt.val ≤ s.val.length) (h : count_sep s f tt c = ok r) :
    r.val = (seg s.val f.val tt.val).countP (fun x => decide (x = c)) := by
  have := count_sep_loop_spec htt (tt.val - f.val) rfl h
  simpa using this

theorem getElem_mem_seg {s : List Std.U32} {f t k : Nat} (hk : k < s.length) (h1 : f ≤ k) (h2 : k < t)
    (ht : t ≤ s.length) : s[k] ∈ seg s f t := by
  rw [seg_split s h1 h2 ht]
  simp

theorem mem_seg_idx {s : List Std.U32} {f t : Nat} {u : Std.U32} (hu : u ∈ seg s f t) :
    ∃ k, ∃ hk : k < s.length, f ≤ k ∧ k < t ∧ s[k] = u := by
  have hmem := List.mem_iff_getElem.mp (by simpa [seg] using hu : u ∈ (s.drop f).take (t - f))
  obtain ⟨i, hi, hie⟩ := hmem
  simp only [List.getElem_take, List.getElem_drop, List.length_take, List.length_drop] at hie hi
  exact ⟨f + i, by omega, by omega, by omega, hie⟩

theorem count_zero_iff {s : List Std.U32} {f t : Nat} {c : Std.U32} (ht : t ≤ s.length) :
    (seg s f t).countP (fun x => decide (x = c)) = 0 ↔
      ∀ k (hk : k < s.length), f ≤ k → k < t → s[k] ≠ c := by
  rw [List.countP_eq_zero]
  constructor
  · intro h k hk h1 h2 he
    exact h _ (getElem_mem_seg hk h1 h2 ht) (by simp [he])
  · intro h u hu
    obtain ⟨k, hk, h1, h2, he⟩ := mem_seg_idx hu
    simp only [decide_eq_true_eq]
    rw [← he]; exact h k hk h1 h2

theorem count_split {s : List Std.U32} {f d t : Nat} {c : Std.U32} (hd : d < t) (hf : f ≤ d)
    (ht : t ≤ s.length) :
    (seg s f t).countP (fun x => decide (x = c)) =
      (seg s f d).countP (fun x => decide (x = c)) + (if s[d]'(by omega) = c then 1 else 0) +
        (seg s (d + 1) t).countP (fun x => decide (x = c)) := by
  rw [seg_split s hf hd ht]
  simp [List.countP_append, List.countP_cons]
  omega

theorem toList_strOf (W : List Std.U32) : (strOf W).toList = chs W := by
  simp [strOf, chs, ch]

/-- `"."` and `'.'`. -/
theorem dot_char : (Char.ofNat 46 : Char) = '.' := rfl
theorem dash_char : (Char.ofNat 45 : Char) = '-' := rfl

/-- The pieces of a `.`-separated string, as strings. -/
theorem splitOn_dot (W : List Std.U32) :
    (strOf W).splitOn "." = ((chs W).splitOn '.').map String.ofList := by
  rw [show "." = String.singleton '.' from rfl, splitOn_one, toList_strOf]

theorem splitOn_dash (W : List Std.U32) :
    (strOf W).splitOn "-" = ((chs W).splitOn '-').map String.ofList := by
  rw [show "-" = String.singleton '-' from rfl, splitOn_one, toList_strOf]

def TriRel (r : Std.U64 × Std.U64 × Std.U64) (q : Nat × Nat × Nat) : Prop :=
  SatRel r.1 q.1 ∧ SatRel r.2.1 q.2.1 ∧ SatRel r.2.2 q.2.2


theorem usize_one : (1#usize : Std.Usize).val = 1 := by decide

/-- **`version_triple` is `versionTriple?`** on the window, saturated. -/
theorem version_triple_eq {s : alloc.vec.Vec Std.U32} {f tt : Std.Usize} {o}
    (htt : tt.val ≤ s.val.length) (hf : f.val ≤ tt.val) (h : version_triple s f tt = ok o) :
    Option.Rel TriRel o
      (ConLeche.Frontend.Olean.versionTriple? (strOf (seg s.val f.val tt.val))) := by
  rw [version_triple] at h
  peel h as k, hk
  have ck := count_sep_eq htt hk
  have hu0 : 0 < (46#u32 : Std.U32).val := by decide
  have hu1 : (46#u32 : Std.U32).val < 0xD800 := by decide
  have hlen : ((chs (seg s.val f.val tt.val)).splitOn '.').length = k.val + 1 := by
    have := count_chs 46#u32 hu0 hu1 (seg s.val f.val tt.val)
    rw [show (46#u32 : Std.U32).val = 46 from by decide] at this
    rw [length_splitOn_char, ← dot_char, this, ck]
  unfold ConLeche.Frontend.Olean.versionTriple?
  rw [splitOn_dot]
  split at h
  · rename_i hne
    cases Result.ok_injective h
    have hk2 : k.val ≠ 2 := fun he => by
      have : k = 2#usize := UScalar.eq_of_val_eq (by rw [he]; rfl)
      rw [this] at hne; simp at hne
    generalize ((chs (seg s.val f.val tt.val)).splitOn '.') = P at hlen ⊢
    rcases P with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, e⟩⟩⟩⟩
    · exact Option.Rel.none
    · exact Option.Rel.none
    · exact Option.Rel.none
    · simp at hlen; omega
    · exact Option.Rel.none
  · rename_i heq
    have hk2 : k.val = 2 := by simpa using heq
    peel h as d1, hd1
    peel h as i1, hi1
    peel h as d2, hd2
    have s1 := next_sep_eq hd1
    have s2 := next_sep_eq hd2
    have v1 := uscalar_add_eq hi1
    rw [usize_one] at v1
    obtain ⟨a1, a2, a3, a4⟩ := s1
    have hd1le := a2 hf
    obtain ⟨b1, b2, b3, b4⟩ := s2
    -- the first separator is inside the window
    have hd1t : d1.val < tt.val := by
      by_contra hcon
      have hno : ∀ k (hk : k < s.val.length), f.val ≤ k → k < tt.val → s.val[k] ≠ 46#u32 :=
        fun k hk h1 h2 => a3 k hk h1 (by omega)
      have := (count_zero_iff htt).mpr hno
      omega
    obtain ⟨hr1, he1⟩ := a4 hd1t
    have cs1 := count_split (c := 46#u32) hd1t a1 htt
    have z1 : (seg s.val f.val d1.val).countP (fun x => decide (x = 46#u32)) = 0 :=
      (count_zero_iff (by omega)).mpr (fun k hk h1 h2 => a3 k hk h1 h2)
    simp only [he1, ite_true, z1] at cs1
    have hd2t : d2.val < tt.val := by
      by_contra hcon
      have hno : ∀ k (hk : k < s.val.length), i1.val ≤ k → k < tt.val → s.val[k] ≠ 46#u32 :=
        fun k hk h1 h2 => b3 k hk h1 (by omega)
      have := (count_zero_iff htt).mpr hno
      rw [v1] at this
      omega
    have hd2le := b2 (by omega)
    obtain ⟨hr2, he2⟩ := b4 hd2t
    have cs2 := count_split (c := 46#u32) hd2t (by omega : i1.val ≤ d2.val) htt
    have z2 : (seg s.val i1.val d2.val).countP (fun x => decide (x = 46#u32)) = 0 :=
      (count_zero_iff (by omega)).mpr (fun k hk h1 h2 => b3 k hk h1 h2)
    simp only [he2, ite_true, z2] at cs2
    have z3 : (seg s.val (d2.val + 1) tt.val).countP (fun x => decide (x = 46#u32)) = 0 := by
      rw [v1] at cs2
      rw [hk2, cs1] at ck
      rw [cs2] at ck
      have key : ∀ Z : Nat, 2 = 0 + 1 + (0 + 1 + Z) → Z = 0 := by intro Z hZ; omega
      exact key _ ck
    have hP1 := sep_split (s := s.val) (f := f.val) (d := d1.val) (t := tt.val) 46#u32 hu0 hu1 a1 hd1t htt
      (fun k hk h1 h2 => a3 k hk h1 h2) ⟨hr1, he1⟩
    have hP2 := sep_split (s := s.val) (f := i1.val) (d := d2.val) (t := tt.val) 46#u32 hu0 hu1
      (by omega) hd2t htt (fun k hk h1 h2 => b3 k hk h1 h2) ⟨hr2, he2⟩
    have hP3 := splitOn_none (s := s.val) (f := d2.val + 1) (t := tt.val) 46#u32 hu0 hu1 htt
      ((count_zero_iff htt).mp z3)
    rw [v1] at hP2
    have hsp : ((chs (seg s.val f.val tt.val)).splitOn '.') =
        [chs (seg s.val f.val d1.val), chs (seg s.val (d1.val + 1) d2.val),
          chs (seg s.val (d2.val + 1) tt.val)] := by
      rw [← dot_char]
      simp only [show (46#u32 : Std.U32).val = 46 from by decide] at hP1 hP2 hP3
      rw [hP1, hP2, hP3]
    rw [hsp]
    simp only [List.map_cons, List.map_nil]
    peel h as oa, hoa
    have ea : Option.Rel SatRel oa (ConLeche.Frontend.Olean.decNat?
        (String.ofList (chs (seg s.val f.val d1.val)))) := dec_nat_eq (by omega) hoa
    generalize ConLeche.Frontend.Olean.decNat? (String.ofList (chs (seg s.val f.val d1.val))) = qa at ea ⊢
    cases ea with
    | none =>
      dsimp only at h
      cases Result.ok_injective h
      exact Option.Rel.none
    | @some a q hq =>
      dsimp only at h
      peel h as ob, hob
      have eb : Option.Rel SatRel ob (ConLeche.Frontend.Olean.decNat?
          (String.ofList (chs (seg s.val (d1.val + 1) d2.val)))) := by
        have := dec_nat_eq (f := i1) (by omega) hob
        rw [v1] at this
        exact this
      generalize ConLeche.Frontend.Olean.decNat? (String.ofList (chs (seg s.val (d1.val + 1) d2.val))) = qb at eb ⊢
      cases eb with
      | none =>
        dsimp only at h
        cases Result.ok_injective h
        exact Option.Rel.none
      | @some b q2 hq2 =>
        dsimp only at h
        peel h as i2, hi2
        peel h as oc, hoc
        have v2 := uscalar_add_eq hi2
        rw [usize_one] at v2
        have ec : Option.Rel SatRel oc (ConLeche.Frontend.Olean.decNat?
            (String.ofList (chs (seg s.val (d2.val + 1) tt.val)))) := by
          have := dec_nat_eq (f := i2) htt hoc
          rw [v2] at this
          exact this
        generalize ConLeche.Frontend.Olean.decNat? (String.ofList (chs (seg s.val (d2.val + 1) tt.val))) = qc at ec ⊢
        cases ec with
        | none =>
          dsimp only at h
          cases Result.ok_injective h
          exact Option.Rel.none
        | @some c q3 hq3 =>
          dsimp only at h
          cases Result.ok_injective h
          exact Option.Rel.some ⟨hq, hq2, hq3⟩

theorem utf8Encode_ascii (L : List Char) (h : ∀ c ∈ L, c.toNat < 128) :
    (L.utf8Encode).data.toList = L.map (fun c => c.val.toUInt8) := by
  induction L with
  | nil => simp [List.utf8Encode]
  | cons a L ih =>
    have ha := h a (by simp)
    have hs : a.utf8Size = 1 := by
      rw [Char.utf8Size_eq_one_iff, UInt32.le_iff_toNat_le]
      show a.val.toNat ≤ 127
      have : a.val.toNat < 128 := ha
      omega
    rw [List.utf8Encode_cons, List.utf8Encode_singleton, String.utf8EncodeChar_eq_singleton hs]
    simp
    rw [ih (fun c hc => h c (by simp [hc]))]
    rfl

theorem toUInt8_toNat (c : Char) (h : c.toNat < 128) : (c.val.toUInt8).toNat = c.toNat := by
  rw [UInt32.toNat_toUInt8]
  have : c.val.toNat < 128 := h
  show c.val.toNat % 256 = c.val.toNat
  omega

theorem lt_map_ascii (L M : List Char) (hL : ∀ c ∈ L, c.toNat < 128) (hM : ∀ c ∈ M, c.toNat < 128) :
    List.map (fun c => c.val.toUInt8) L < List.map (fun c => c.val.toUInt8) M ↔
      List.map (fun x => x.toNat) L < List.map (fun x => x.toNat) M := by
  induction L generalizing M with
  | nil =>
    cases M with
    | nil => simp
    | cons b M => simp [List.nil_lt_cons]
  | cons a L ih =>
    cases M with
    | nil => simp
    | cons b M =>
      have ha := hL a (by simp)
      have hb := hM b (by simp)
      simp only [List.map_cons, List.cons_lt_cons_iff]
      rw [ih M (fun c hc => hL c (by simp [hc])) (fun c hc => hM c (by simp [hc]))]
      have e1 : (a.val.toUInt8 < b.val.toUInt8) ↔ a.toNat < b.toNat := by
        rw [UInt8.lt_iff_toNat_lt, toUInt8_toNat a ha, toUInt8_toNat b hb]
      have e2 : (a.val.toUInt8 = b.val.toUInt8) ↔ a.toNat = b.toNat := by
        rw [← UInt8.toNat_inj, toUInt8_toNat a ha, toUInt8_toNat b hb]
      rw [e1, e2]

theorem lt_ascii (L M : List Char) (hL : ∀ c ∈ L, c.toNat < 128) (hM : ∀ c ∈ M, c.toNat < 128) :
    String.ofList L < String.ofList M ↔ L.map (·.toNat) < M.map (·.toNat) := by
  rw [← String.toByteArray_lt_toByteArray_iff]
  simp only [String.toByteArray_ofList, ← ByteArray.data_lt_data]
  rw [← Array.lt_toList]
  rw [utf8Encode_ascii L hL, utf8Encode_ascii M hM]
  exact lt_map_ascii L M hL hM

theorem str_lt_loop_spec {a b : alloc.vec.Vec Std.U32} :
    ∀ (m : Nat) {i : Std.Usize} {r : Bool}, b.val.length - i.val = m → str_lt_loop a b i = ok r →
      (r = true ↔ (a.val.map (·.val)).drop i.val < (b.val.map (·.val)).drop i.val) := by
  intro m
  induction m with
  | zero =>
    intro i r hm h
    rw [str_lt_loop, ite_eq_left (by scalar_tac)] at h
    cases Result.ok_injective h
    rw [List.drop_of_length_le (l := b.val.map (·.val)) (by simp; omega)]
    simp
  | succ m ih =>
    intro i r hm h
    have hib : i.val < b.val.length := by omega
    have hibm : i.val < (b.val.map (·.val)).length := by simpa using hib
    rw [str_lt_loop, ite_eq_right (by scalar_tac)] at h
    by_cases hia : i.val < a.val.length
    · have hiam : i.val < (a.val.map (·.val)).length := by simpa using hia
      rw [ite_eq_right (by scalar_tac)] at h
      peel h as x, hx
      peel h as y, hy
      have ex := ConRon.Refine.ExprOps.vec_index_getElem? hx
      have ey := ConRon.Refine.ExprOps.vec_index_getElem? hy
      obtain ⟨_, hx'⟩ := List.getElem?_eq_some_iff.mp ex
      obtain ⟨_, hy'⟩ := List.getElem?_eq_some_iff.mp ey
      rw [List.drop_eq_getElem_cons hiam, List.drop_eq_getElem_cons hibm]
      simp only [List.getElem_map, hx', hy', List.cons_lt_cons_iff]
      have hxy : (x < y) ↔ x.val < y.val := Iff.rfl
      split at h
      · rename_i hne
        cases Result.ok_injective h
        have : x.val ≠ y.val := fun he => by
          have : x = y := UScalar.eq_of_val_eq he
          subst this; simp at hne
        simp only [decide_eq_true_eq, hxy]
        constructor
        · intro hh; exact Or.inl hh
        · rintro (hh | ⟨hh, -⟩)
          · exact hh
          · exact absurd hh this
      · rename_i heq
        have : x = y := UScalar.eq_of_val_eq (by simpa using heq)
        subst this
        peel h as i5, hi5
        have v5 := uscalar_add_eq hi5
        rw [usize_one] at v5
        have := ih (i := i5) (by omega) h
        rw [v5] at this
        rw [this]
        simp
    · rw [ite_eq_left (by scalar_tac)] at h
      cases Result.ok_injective h
      rw [List.drop_of_length_le (l := a.val.map (·.val)) (by simp; omega),
        List.drop_eq_getElem_cons hibm]
      simp

theorem map_val_chs {l : List Std.U32} (h : AllDig l) : (chs l).map Char.toNat = l.map (·.val) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have ha := h a (by simp)
    simp only [chs, List.map_cons] at ih ⊢
    rw [ch_toNat (by omega), ih (fun c hc => h c (by simp [hc]))]

theorem str_lt_eq {a b : alloc.vec.Vec Std.U32} {r : Bool} (ha : AllDig a.val) (hb : AllDig b.val)
    (h : str_lt a b = ok r) : r = true ↔ strOf a.val < strOf b.val := by
  rw [str_lt] at h
  have := str_lt_loop_spec (a := a) (b := b) _ rfl h
  have h0 : (0#usize : Std.Usize).val = 0 := rfl
  rw [h0] at this
  simp only [List.drop_zero] at this
  rw [this]
  have e : strOf a.val < strOf b.val ↔ (chs a.val).map Char.toNat < (chs b.val).map Char.toNat :=
    lt_ascii (chs a.val) (chs b.val)
      (fun c hc => by
        obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hc
        have := ha u hu
        rw [ch_toNat (by omega)]; omega)
      (fun c hc => by
        obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hc
        have := hb u hu
        rw [ch_toNat (by omega)]; omega)
  rw [e, map_val_chs ha, map_val_chs hb]


theorem SatRel.lt_iff {r : Std.U64} {q M : Nat} (h : SatRel r q) (hM : M < 2 ^ 64 - 1) :
    r.val < M ↔ q < M := by
  unfold SatRel at h; omega

theorem SatRel.eq_iff {r : Std.U64} {q M : Nat} (h : SatRel r q) (hM : M < 2 ^ 64 - 1) :
    r.val = M ↔ q = M := by
  unfold SatRel at h; omega

theorem Rel_isSome {α β : Type} {R : α → β → Prop} {o : Option α} {q : Option β}
    (h : Option.Rel R o q) : o.isSome = q.isSome := by
  cases h <;> rfl

theorem Rel_none_left {α β : Type} {R : α → β → Prop} {q : Option β}
    (h : Option.Rel R none q) : q = none := by
  cases h; rfl

/-- **`version_below` is `versionBelow`** on the window. -/
theorem version_below_eq {s : alloc.vec.Vec Std.U32} {f tt : Std.Usize} {major minor : Std.U64} {b : Bool}
    (htt : tt.val ≤ s.val.length) (hf : f.val ≤ tt.val) (hMj : major.val < 2 ^ 64 - 1)
    (h : version_below s f tt major minor = ok b) :
    b = ConLeche.Frontend.Olean.versionBelow (strOf (seg s.val f.val tt.val)) major.val minor.val := by
  rw [version_below] at h
  peel h as o, ho
  have e := version_triple_eq htt hf ho
  unfold ConLeche.Frontend.Olean.versionBelow
  generalize ConLeche.Frontend.Olean.versionTriple? (strOf (seg s.val f.val tt.val)) = q at e
  cases e with
  | none => cases Result.ok_injective h; rfl
  | @some r q hr =>
    obtain ⟨ra, rb, rc⟩ := r
    obtain ⟨qa, qb, qc⟩ := q
    obtain ⟨hr1, hr2, -⟩ := hr
    dsimp only at hr1 hr2 ⊢
    change (if ra < major then ok true else if ra = major then ok (decide (rb < minor)) else ok false) = ok b at h
    split at h
    · rename_i hlt
      cases Result.ok_injective h
      have : ra.val < major.val := hlt
      have := (hr1.lt_iff hMj).mp this
      simp [this]
    · rename_i hge
      split at h
      · rename_i heq
        have : ra.val = major.val := by rw [heq]
        have hq := (hr1.eq_iff hMj).mp this
        cases Result.ok_injective h
        have : rb.val < minor.val ↔ qb < minor.val := by
          have := hr2; unfold SatRel at this; have := u64_lt rb; have := u64_lt minor; omega
        have hb : (rb < minor) ↔ rb.val < minor.val := Iff.rfl
        simp only [hq, beq_self_eq_true, Bool.true_and, hb, this]
        simp
      · rename_i hne
        cases Result.ok_injective h
        have : ¬ ra.val < major.val := fun hh => hge hh
        have hnl : ¬ qa < major.val := fun hh => this ((hr1.lt_iff hMj).mpr hh)
        have hne' : qa ≠ major.val := fun hh => hne (UScalar.eq_of_val_eq ((hr1.eq_iff hMj).mpr hh))
        simp [hnl, hne']

theorem date_before_loop0_spec {s : alloc.vec.Vec Std.U32} {y1 : Std.Usize}
    (hy : y1.val ≤ s.val.length) :
    ∀ (m : Nat) {i : Std.Usize} {v v' : alloc.vec.Vec Std.U32}, y1.val - i.val = m →
      date_before_loop0 s y1 v i = ok v' → v'.val = v.val ++ seg s.val i.val y1.val := by
  intro m
  induction m with
  | zero =>
    intro i v v' hm h
    rw [date_before_loop0, ite_eq_right (by scalar_tac)] at h
    cases Result.ok_injective h
    rw [seg_nil _ (by omega)]; simp
  | succ m ih =>
    intro i v v' hm h
    have hlt : i < y1 := by scalar_tac
    rw [date_before_loop0, ite_eq_left hlt] at h
    peel h as x, hx
    peel h as v1, hv1
    peel h as i2, hi2
    have ex := ConRon.Refine.ExprOps.vec_index_getElem? hx
    obtain ⟨_, hx'⟩ := List.getElem?_eq_some_iff.mp ex
    have e1 := ConRon.Refine.vec_push_val hv1
    have v2 := uscalar_add_eq hi2
    rw [usize_one] at v2
    have := ih (i := i2) (by omega) h
    rw [this, e1, v2, seg_cons s.val (a := i.val) (b := y1.val) (by scalar_tac) hy, hx']
    simp

theorem date_before_loop1_spec {s : alloc.vec.Vec Std.U32} {y1 : Std.Usize}
    (hy : y1.val ≤ s.val.length) :
    ∀ (m : Nat) {i : Std.Usize} {v v' : alloc.vec.Vec Std.U32}, y1.val - i.val = m →
      date_before_loop1 s y1 v i = ok v' → v'.val = v.val ++ seg s.val i.val y1.val := by
  intro m
  induction m with
  | zero =>
    intro i v v' hm h
    rw [date_before_loop1, ite_eq_right (by scalar_tac)] at h
    cases Result.ok_injective h
    rw [seg_nil _ (by omega)]; simp
  | succ m ih =>
    intro i v v' hm h
    have hlt : i < y1 := by scalar_tac
    rw [date_before_loop1, ite_eq_left hlt] at h
    peel h as x, hx
    peel h as v1, hv1
    peel h as i2, hi2
    have ex := ConRon.Refine.ExprOps.vec_index_getElem? hx
    obtain ⟨_, hx'⟩ := List.getElem?_eq_some_iff.mp ex
    have e1 := ConRon.Refine.vec_push_val hv1
    have v2 := uscalar_add_eq hi2
    rw [usize_one] at v2
    have := ih (i := i2) (by omega) h
    rw [this, e1, v2, seg_cons s.val (a := i.val) (b := y1.val) (by scalar_tac) hy, hx']
    simp

theorem date_before_loop2_spec {s : alloc.vec.Vec Std.U32} {y1 : Std.Usize}
    (hy : y1.val ≤ s.val.length) :
    ∀ (m : Nat) {i : Std.Usize} {v v' : alloc.vec.Vec Std.U32}, y1.val - i.val = m →
      date_before_loop2 s y1 v i = ok v' → v'.val = v.val ++ seg s.val i.val y1.val := by
  intro m
  induction m with
  | zero =>
    intro i v v' hm h
    rw [date_before_loop2, ite_eq_right (by scalar_tac)] at h
    cases Result.ok_injective h
    rw [seg_nil _ (by omega)]; simp
  | succ m ih =>
    intro i v v' hm h
    have hlt : i < y1 := by scalar_tac
    rw [date_before_loop2, ite_eq_left hlt] at h
    peel h as x, hx
    peel h as v1, hv1
    peel h as i2, hi2
    have ex := ConRon.Refine.ExprOps.vec_index_getElem? hx
    obtain ⟨_, hx'⟩ := List.getElem?_eq_some_iff.mp ex
    have e1 := ConRon.Refine.vec_push_val hv1
    have v2 := uscalar_add_eq hi2
    rw [usize_one] at v2
    have := ih (i := i2) (by omega) h
    rw [this, e1, v2, seg_cons s.val (a := i.val) (b := y1.val) (by scalar_tac) hy, hx']
    simp


theorem strOf_length (W : List Std.U32) : (strOf W).length = W.length := by
  simp [strOf]

theorem strOf_seg_length (s : List Std.U32) {f t : Nat} (ht : t ≤ s.length) (hf : f ≤ t) :
    (strOf (seg s f t)).length = t - f := by
  rw [strOf_length, seg_length]; omega

theorem strOf_append (A B : List Std.U32) : strOf A ++ strOf B = strOf (A ++ B) := by
  simp [strOf, String.ofList_append]

theorem allDig_of_dec {s : alloc.vec.Vec Std.U32} {f tt : Std.Usize} {o}
    (htt : tt.val ≤ s.val.length) (h : dec_nat s f tt = ok o) (hs : o.isSome = true) :
    AllDig (seg s.val f.val tt.val) := by
  by_contra hn
  rw [dec_nat] at h
  split at h
  · cases Result.ok_injective h; simp at hs
  · obtain ⟨-, a2⟩ := dec_nat_loop_spec htt (tt.val - f.val) 0 (by unfold SatRel; simp) rfl h
    rw [a2 hn] at hs; simp at hs

/-- **`date_before` is `dateBefore`** on the windows. -/
theorem date_before_eq {s : alloc.vec.Vec Std.U32} {y0 y1 m0 m1 d0 d1 : Std.Usize}
    {limit : alloc.vec.Vec Std.U32} {b : Bool}
    (hy : y1.val ≤ s.val.length) (hm : m1.val ≤ s.val.length) (hd : d1.val ≤ s.val.length)
    (hl : AllDig limit.val)
    (h : date_before s y0 y1 m0 m1 d0 d1 limit = ok b) :
    b = ConLeche.Frontend.Olean.dateBefore (strOf (seg s.val y0.val y1.val))
      (strOf (seg s.val m0.val m1.val)) (strOf (seg s.val d0.val d1.val)) (strOf limit.val) := by
  rw [date_before] at h
  unfold ConLeche.Frontend.Olean.dateBefore
  peel h as i, hi
  have hle := usub_le hi
  have vi := uscalar_sub_eq hi
  rw [strOf_seg_length s.val hy hle]
  split at h
  · rename_i h4
    have e4 : y1.val - y0.val = 4 := by
      have : i.val = 4 := by rw [h4]; rfl
      omega
    peel h as i1, hi1
    have hle1 := usub_le hi1
    have vi1 := uscalar_sub_eq hi1
    rw [strOf_seg_length s.val hm hle1]
    split at h
    · rename_i h2
      have e2 : m1.val - m0.val = 2 := by
        have : i1.val = 2 := by rw [h2]; rfl
        omega
      peel h as i2, hi2
      have hle2 := usub_le hi2
      have vi2 := uscalar_sub_eq hi2
      rw [strOf_seg_length s.val hd hle2]
      split at h
      · rename_i h2'
        have e2' : d1.val - d0.val = 2 := by
          have : i2.val = 2 := by rw [h2']; rfl
          omega
        peel h as oy, hoy
        have ry := dec_nat_eq hy hoy
        have ryS := Rel_isSome ry
        simp only [core.option.Option.is_none] at h
        by_cases hn : oy.isNone = true
        · simp only [hn] at h
          cases Result.ok_injective h
          have this : oy.isNone = true := hn
          rw [Option.isNone_iff_eq_none] at this
          subst this
          have := Rel_none_left ry
          simp [this, e4, e2, e2']
        · simp only [hn] at h
          peel h as om, hom
          have rm := dec_nat_eq hm hom
          have rmS := Rel_isSome rm
          by_cases hn2 : om.isNone = true
          · simp only [hn2] at h
            cases Result.ok_injective h
            have this : om.isNone = true := hn2
            rw [Option.isNone_iff_eq_none] at this
            subst this
            have := Rel_none_left rm
            simp [this, e4, e2, e2']
          · simp only [hn2] at h
            peel h as od, hod
            have rd := dec_nat_eq hd hod
            have rdS := Rel_isSome rd
            by_cases hn3 : od.isNone = true
            · simp only [hn3] at h
              cases Result.ok_injective h
              have this : od.isNone = true := hn3
              rw [Option.isNone_iff_eq_none] at this
              subst this
              have := Rel_none_left rd
              simp [this, e4, e2, e2']
            · simp only [hn3] at h
              have hy' : oy.isSome = true := Option.isSome_iff_ne_none.mpr (by simpa using hn)
              have hm' : om.isSome = true := Option.isSome_iff_ne_none.mpr (by simpa using hn2)
              have hd' : od.isSome = true := Option.isSome_iff_ne_none.mpr (by simpa using hn3)
              have dy := allDig_of_dec hy hoy hy'
              have dm := allDig_of_dec hm hom hm'
              have dd := allDig_of_dec hd hod hd'
              simp only [alloc.vec.Vec.with_capacity] at h
              peel h as v1, hv1
              peel h as v2, hv2
              peel h as v3, hv3
              have l1 := date_before_loop0_spec hy (y1.val - y0.val) (i := y0) (v := _) rfl hv1
              have l2 := date_before_loop1_spec hm (m1.val - m0.val) (i := m0) rfl hv2
              have l3 := date_before_loop2_spec hd (d1.val - d0.val) (i := d0) rfl hv3
              have hv : v3.val = seg s.val y0.val y1.val ++ seg s.val m0.val m1.val ++ seg s.val d0.val d1.val := by
                rw [l3, l2, l1]; simp
              have hAll : AllDig v3.val := by
                rw [hv]
                intro c hc
                simp only [List.mem_append] at hc
                rcases hc with (hc | hc) | hc
                · exact dy c hc
                · exact dm c hc
                · exact dd c hc
              have es := str_lt_eq hAll hl h
              rw [hv, ← strOf_append, ← strOf_append] at es
              have ryy : (ConLeche.Frontend.Olean.decNat? (strOf (seg s.val y0.val y1.val))).isSome = true := by
                rw [← ryS]; exact hy'
              have rmm : (ConLeche.Frontend.Olean.decNat? (strOf (seg s.val m0.val m1.val))).isSome = true := by
                rw [← rmS]; exact hm'
              have rdd : (ConLeche.Frontend.Olean.decNat? (strOf (seg s.val d0.val d1.val))).isSome = true := by
                rw [← rdS]; exact hd'
              simp only [e4, e2, e2', beq_self_eq_true, ryy, rmm, rdd, Bool.and_self, Bool.true_and]
              cases hb : b <;> simp_all
      · rename_i h2'
        cases Result.ok_injective h
        have : i2.val ≠ 2 := fun he => h2' (UScalar.eq_of_val_eq he)
        have e : d1.val - d0.val ≠ 2 := by omega
        simp [e]
    · rename_i h2
      cases Result.ok_injective h
      have : i1.val ≠ 2 := fun he => h2 (UScalar.eq_of_val_eq he)
      have e : m1.val - m0.val ≠ 2 := by omega
      simp [e]
  · rename_i h4
    cases Result.ok_injective h
    have : i.val ≠ 4 := fun he => h4 (UScalar.eq_of_val_eq he)
    have e : y1.val - y0.val ≠ 4 := by omega
    simp [e]

theorem rc_cond (R : List Std.U32) :
    ((strOf R).startsWith "rc" && (ConLeche.Frontend.Olean.decNat? ((strOf R).drop 2).toString).isSome) = true ↔
      ∃ a b T, R = a :: b :: T ∧ a.val = 114 ∧ b.val = 99 ∧
        (ConLeche.Frontend.Olean.decNat? (strOf T)).isSome = true := by
  rw [Bool.and_eq_true]
  have hdrop : ((strOf R).drop 2).toString = strOf (R.drop 2) := by
    apply String.toList_injective
    rw [toList_strOf]
    show ((strOf R).drop 2).copy.toList = _
    rw [String.toList_copy_drop, toList_strOf]
    simp [chs, List.map_drop]
  rw [hdrop, String.startsWith_string_iff, toList_strOf]
  have hr : ∀ u : Std.U32, 'r' = ch u ↔ u.val = 114 := fun u => eq_comm.trans (ch_eq_iff (d := 114) (by decide) (by decide))
  have hc : ∀ u : Std.U32, 'c' = ch u ↔ u.val = 99 := fun u => eq_comm.trans (ch_eq_iff (d := 99) (by decide) (by decide))
  have hrc : "rc".toList = ['r', 'c'] := by decide
  rw [hrc]
  rcases R with _ | ⟨a, _ | ⟨b, T⟩⟩
  · simp [chs]
  · simp [chs]
  · simp only [chs, List.map_cons, List.cons_prefix_cons, hr, hc, List.drop_succ_cons,
      List.drop_zero]
    constructor
    · rintro ⟨⟨h1, h2, -⟩, h3⟩; exact ⟨a, b, T, rfl, h1, h2, h3⟩
    · rintro ⟨a', b', T', he, h1, h2, h3⟩
      cases he
      exact ⟨⟨h1, h2, List.nil_prefix⟩, h3⟩

theorem seg_full {α : Type} (l : List α) : seg l 0 l.length = l := by simp [seg]

theorem seg_getElem {α : Type} (l : List α) {a b j : Nat} (hb : b ≤ l.length) (hj : j < b - a) :
    (seg l a b)[j]'(by rw [seg_length]; omega) = l[a + j]'(by omega) := by
  simp [seg]

/-- The code points of `nightly`. -/
def W7 : List Nat := [110, 105, 103, 104, 116, 108, 121]

theorem strOf_nightly (B : List Std.U32) : strOf B = "nightly" ↔ B.map (·.val) = W7 := by
  have hs : "nightly" = String.ofList ['n', 'i', 'g', 'h', 't', 'l', 'y'] := by decide
  have key : ∀ (c : Char) (d : Nat), c = Char.ofNat d → 0 < d → d < 0xD800 → ∀ u : Std.U32, ch u = c ↔ u.val = d := by
    intro c d hc h0 h1 u; subst hc; exact ch_eq_iff h0 h1
  rw [hs]
  constructor
  · intro he
    have := congrArg String.toList he
    simp only [strOf, String.toList_ofList] at this
    rcases B with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, _ | ⟨f, _ | ⟨g, _ | ⟨h, T⟩⟩⟩⟩⟩⟩⟩⟩ <;>
      simp only [List.map_cons, List.map_nil, List.cons.injEq, List.nil_eq, reduceCtorEq, and_false,
        and_true] at this
    obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := this
    have := (key 'n' 110 rfl (by decide) (by decide) a).mp h1
    have := (key 'i' 105 rfl (by decide) (by decide) b).mp h2
    have := (key 'g' 103 rfl (by decide) (by decide) c).mp h3
    have := (key 'h' 104 rfl (by decide) (by decide) d).mp h4
    have := (key 't' 116 rfl (by decide) (by decide) e).mp h5
    have := (key 'l' 108 rfl (by decide) (by decide) f).mp h6
    have := (key 'y' 121 rfl (by decide) (by decide) g).mp h7
    simp [W7, *]
  · intro he
    apply String.toList_injective
    simp only [strOf, String.toList_ofList]
    rcases B with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, _ | ⟨f, _ | ⟨g, _ | ⟨h, T⟩⟩⟩⟩⟩⟩⟩⟩ <;>
      simp only [W7, List.map_cons, List.map_nil, List.cons.injEq, reduceCtorEq, and_false] at he
    obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := he
    simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true]
    exact ⟨(key 'n' 110 rfl (by decide) (by decide) a).mpr h1, (key 'i' 105 rfl (by decide) (by decide) b).mpr h2,
      (key 'g' 103 rfl (by decide) (by decide) c).mpr h3, (key 'h' 104 rfl (by decide) (by decide) d).mpr h4,
      (key 't' 116 rfl (by decide) (by decide) e).mpr h5, (key 'l' 108 rfl (by decide) (by decide) f).mpr h6,
      (key 'y' 121 rfl (by decide) (by decide) g).mpr h7.1⟩


theorem array_index_val {n : Std.Usize} {w : Array Std.U32 n} {i : Std.Usize} {x : Std.U32}
    (h : Array.index_usize w i = ok x) : ∃ hi : i.val < w.val.length, w.val[i.val] = x := by
  unfold Array.index_usize at h
  rcases hq : w.val[i.val]? with _ | y
  · rw [show w[i]? = w.val[i.val]? from rfl, hq] at h; simp at h
  · rw [show w[i]? = w.val[i.val]? from rfl, hq] at h
    have := Result.ok_injective h
    subst this
    exact List.getElem?_eq_some_iff.mp hq

theorem built_before_loop_spec {v : alloc.vec.Vec Std.U32} {s1 : Std.Usize} {w : Array Std.U32 7#usize}
    (hw : w.val.map (·.val) = W7) :
    ∀ (m : Nat) {i : Std.Usize} {nightly r : Bool}, 7 - i.val = m →
      built_before_loop v s1 w nightly i = ok r →
      (r = true ↔ nightly = true ∧ ∀ j, j < 7 → i.val ≤ j →
        ∃ hlen : s1.val + 1 + j < v.val.length, (v.val[s1.val + 1 + j]).val = W7.getD j 0) := by
  intro m
  induction m with
  | zero =>
    intro i nightly r hm h
    rw [built_before_loop] at h
    split at h
    · rw [ite_eq_right (by scalar_tac)] at h
      cases Result.ok_injective h
      constructor
      · intro h; exact ⟨h, fun j hj hij => by omega⟩
      · intro h; exact h.1
    · cases Result.ok_injective h
      simp_all
  | succ m ih =>
    intro i nightly r hm h
    rw [built_before_loop] at h
    split at h
    · rename_i hn
      rw [ite_eq_left (by scalar_tac)] at h
      peel h as i1, hi1
      peel h as i2, hi2
      peel h as i3, hi3
      peel h as i4, hi4
      have ex := ConRon.Refine.ExprOps.vec_index_getElem? hi3
      obtain ⟨hlen, hx⟩ := List.getElem?_eq_some_iff.mp ex
      obtain ⟨hwl, hwx⟩ := array_index_val hi4
      have v1 := uscalar_add_eq hi1
      have v2 := uscalar_add_eq hi2
      rw [usize_one] at v1
      have hW : (W7.getD i.val 0) = i4.val := by
        have := congrArg (fun l => l.getD i.val 0) hw
        simp only [List.getD_eq_getElem?_getD, List.getElem?_map] at this
        rw [← hwx]
        simpa [List.getElem?_eq_getElem hwl] using this.symm
      peel h as nightly1, hn1
      peel h as i5, hi5
      have v5 := uscalar_add_eq hi5
      rw [usize_one] at v5
      have := ih (i := i5) (nightly := nightly1) (r := r) (by omega) h
      rw [this, v5]
      have hi2v : i2.val = s1.val + 1 + i.val := by omega
      have hi7 : i.val < 7 := by scalar_tac
      have hn' : nightly = true := hn
      have hx2 : v.val[s1.val + 1 + i.val]'(by omega) = i3 := by
        have : (s1.val + 1 + i.val) = i2.val := hi2v.symm
        simp only [this]; exact hx
      split at hn1
      · rename_i hne
        cases Result.ok_injective hn1
        constructor
        · intro hh; exact absurd hh.1 (by simp)
        · rintro ⟨-, hall⟩
          obtain ⟨hl, he⟩ := hall i.val hi7 le_rfl
          exfalso
          have h34 : i3 = i4 := by
            apply UScalar.eq_of_val_eq
            rw [← hW, ← he]; simp only [hx2]
          rw [h34] at hne; simp at hne
      · rename_i hne
        cases Result.ok_injective hn1
        constructor
        · rintro ⟨-, hall⟩
          refine ⟨hn', fun j hj hij => ?_⟩
          by_cases hji : j = i.val
          · subst hji
            have h34 : i3 = i4 := UScalar.eq_of_val_eq (by simpa using hne)
            refine ⟨by omega, ?_⟩
            rw [hx2, h34, hW]
          · exact hall j hj (by omega)
        · rintro ⟨-, hall⟩
          exact ⟨hn', fun j hj hij => hall j hj (by omega)⟩
    · rename_i hn
      cases Result.ok_injective h
      simp_all

/-- **The first separator of a window**, found by `next_sep`, when the window has one. -/
theorem first_sep {W : List Std.U32} {f t d : Nat} (cu : Std.U32) (h0 : 0 < cu.val) (h1 : cu.val < 0xD800)
    (ht : t ≤ W.length) (hf : f ≤ t) (hsep : SepAt W f t cu d)
    (hc : (seg W f t).countP (fun x => decide (x = cu)) ≠ 0) :
    d < t ∧ f ≤ d ∧
      (chs (seg W f t)).splitOn (Char.ofNat cu.val) =
        chs (seg W f d) :: (chs (seg W (d + 1) t)).splitOn (Char.ofNat cu.val) ∧
      (seg W f t).countP (fun x => decide (x = cu)) =
        1 + (seg W (d + 1) t).countP (fun x => decide (x = cu)) := by
  obtain ⟨a1, a2, a3, a4⟩ := hsep
  have hdt : d < t := by
    by_contra hcon
    exact hc ((count_zero_iff ht).mpr (fun k hk h1 h2 => a3 k hk h1 (by have := a2 hf; omega)))
  obtain ⟨hr, he⟩ := a4 hdt
  refine ⟨hdt, a1, sep_split cu h0 h1 a1 hdt ht a3 ⟨hr, he⟩, ?_⟩
  have cs := count_split (c := cu) hdt a1 ht
  have z : (seg W f d).countP (fun x => decide (x = cu)) = 0 :=
    (count_zero_iff (by omega)).mpr (fun k hk h1 h2 => a3 k hk h1 h2)
  simp only [he, ite_true, z] at cs
  omega

/-- A window of a single piece, from its count. -/
theorem splitOn_one_piece {W : List Std.U32} {f t : Nat} (cu : Std.U32) (h0 : 0 < cu.val)
    (h1 : cu.val < 0xD800) (ht : t ≤ W.length)
    (hz : (seg W f t).countP (fun x => decide (x = cu)) = 0) :
    (chs (seg W f t)).splitOn (Char.ofNat cu.val) = [chs (seg W f t)] :=
  splitOn_none cu h0 h1 ht ((count_zero_iff ht).mp hz)

theorem u45_val : (45#u32 : Std.U32).val = 45 := by decide
theorem u46_val : (46#u32 : Std.U32).val = 46 := by decide


theorem usize_zero_val : (0#usize : Std.Usize).val = 0 := by decide

theorem rc_big (W : List Std.U32) {s N : Nat} (hN : N ≤ W.length) (hle : s + 3 ≤ N) :
    ((String.ofList (chs (seg W (s + 1) N))).startsWith "rc" &&
      (ConLeche.Frontend.Olean.decNat? ((String.ofList (chs (seg W (s + 1) N))).drop 2).toString).isSome) = true ↔
      ((W[s + 1]'(by omega)).val = 114 ∧ (W[s + 2]'(by omega)).val = 99 ∧
        (ConLeche.Frontend.Olean.decNat? (strOf (seg W (s + 3) N))).isSome = true) := by
  change ((strOf (seg W (s + 1) N)).startsWith "rc" &&
      (ConLeche.Frontend.Olean.decNat? ((strOf (seg W (s + 1) N)).drop 2).toString).isSome) = true ↔ _
  rw [rc_cond, seg_cons W (a := s + 1) (b := N) (by omega) hN,
    seg_cons W (a := s + 1 + 1) (b := N) (by omega) hN]
  constructor
  · rintro ⟨a, b, T, he, h1, h2, h3⟩
    simp only [List.cons.injEq] at he
    obtain ⟨rfl, rfl, rfl⟩ := he
    exact ⟨h1, h2, h3⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨_, _, _, rfl, h1, h2, h3⟩

theorem rc_small (W : List Std.U32) {s N : Nat} (hN : N ≤ W.length) (hle : ¬ s + 3 ≤ N) :
    ((String.ofList (chs (seg W (s + 1) N))).startsWith "rc" &&
      (ConLeche.Frontend.Olean.decNat? ((String.ofList (chs (seg W (s + 1) N))).drop 2).toString).isSome) = false := by
  change ((strOf (seg W (s + 1) N)).startsWith "rc" &&
      (ConLeche.Frontend.Olean.decNat? ((strOf (seg W (s + 1) N)).drop 2).toString).isSome) = false
  rw [Bool.eq_false_iff]
  intro hh
  rw [rc_cond] at hh
  obtain ⟨a, b, T, he, -⟩ := hh
  have := congrArg List.length he
  rw [seg_length] at this
  simp at this
  omega

theorem nat_sub_one {K n X : Nat} (e : K = 1 + X) (hK : K = n + 1) : X = n := by omega

theorem nightly_iff (W : List Std.U32) {a b : Nat} (hb : b ≤ W.length) (hab : a ≤ b) :
    (seg W a b).map (·.val) = W7 ↔ b - a = 7 ∧
      ∀ j, j < 7 → ∃ hl : a + j < W.length, (W[a + j]).val = W7.getD j 0 := by
  constructor
  · intro h
    have hl := congrArg List.length h
    simp only [List.length_map, seg_length, W7, List.length_cons, List.length_nil] at hl
    refine ⟨by omega, fun j hj => ⟨by omega, ?_⟩⟩
    have := congrArg (fun l => l.getD j 0) h
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map] at this
    rw [List.getElem?_eq_getElem (by rw [seg_length]; omega)] at this
    simp only [Option.map_some, Option.getD_some, seg_getElem W hb (by omega : j < b - a)] at this
    rw [this]
    simp [List.getD_eq_getElem?_getD]
  · rintro ⟨h7, hj⟩
    apply List.ext_getElem
    · simp only [List.length_map, seg_length, W7, List.length_cons, List.length_nil]; omega
    · intro j h1 h2
      have h3 : j < 7 := by simp only [W7, List.length_cons, List.length_nil] at h2; omega
      obtain ⟨hl, he⟩ := hj j h3
      have hsg := seg_getElem W hb (a := a) (j := j) (by omega)
      simp only [List.getElem_map]
      rw [hsg, he]
      simp [W7, List.getD_eq_getElem?_getD, h3]

/-- **`built_before` is `builtBefore`.** -/
theorem built_before_eq {v date : alloc.vec.Vec Std.U32} {major minor : Std.U64} {b : Bool}
    (hMj : major.val < 2 ^ 64 - 1) (hd : AllDig date.val)
    (h : built_before v major minor date = ok b) :
    b = ConLeche.Frontend.Olean.builtBefore (strOf v.val) major.val minor.val (strOf date.val) := by
  rw [built_before] at h
  have hnv : (alloc.vec.Vec.len v).val = v.val.length := by simp
  have hu0 : 0 < (45#u32 : Std.U32).val := by decide
  have hu1 : (45#u32 : Std.U32).val < 0xD800 := by decide
  peel h as k, hk
  peel h as s1, hs1
  have ck := count_sep_eq (by omega) hk
  rw [hnv, usize_zero_val, seg_full] at ck
  have sp1 := next_sep_eq hs1
  rw [hnv, usize_zero_val] at sp1
  have hlen : ((chs v.val).splitOn '-').length = k.val + 1 := by
    have := count_chs 45#u32 hu0 hu1 v.val
    rw [u45_val] at this
    rw [length_splitOn_char, ← dash_char, this, ck]
  have hseg : strOf v.val = strOf (seg v.val 0 v.val.length) := by rw [seg_full]
  unfold ConLeche.Frontend.Olean.builtBefore
  rw [splitOn_dash]
  split at h
  · rename_i hk0
    have hk0' : k.val = 0 := by have : k = 0#usize := by simpa using hk0
                                rw [this]; rfl
    obtain ⟨x, hx⟩ := List.length_eq_one_iff.mp (by omega : ((chs v.val).splitOn '-').length = 1)
    have := splitOn_len1 _ _ hx
    rw [hx]
    simp only [List.map_cons, List.map_nil]
    have e := version_below_eq (s := v) (f := 0#usize) (tt := alloc.vec.Vec.len v) (major := major)
      (minor := minor) (by omega) (by rw [hnv, usize_zero_val]; omega) hMj h
    rw [hnv, usize_zero_val, seg_full] at e
    rw [e, this]
    rfl
  · rename_i hk0
    split at h
    · rename_i hk1
      have hk1' : k.val = 1 := by
        have : k = 1#usize := by simpa using hk1
        rw [this]; rfl
      have hc0 : v.val.countP (fun x => decide (x = 45#u32)) ≠ 0 := fun h0 => by
        have := ck.trans h0; omega
      obtain ⟨hs1t, hfs, hP, hc⟩ := first_sep (W := v.val) (f := 0) (t := v.val.length) (d := s1.val)
        45#u32 hu0 hu1 (le_refl _) (by omega) sp1 (by rw [seg_full]; exact hc0)
      rw [seg_full] at hc
      have hz : (seg v.val (s1.val + 1) v.val.length).countP (fun x => decide (x = 45#u32)) = 0 := by
        have e := ck.trans hc
        rw [hk1'] at e
        exact Nat.add_eq_left.mp e.symm
      have hP2 := splitOn_one_piece (W := v.val) (f := s1.val + 1) (t := v.val.length) 45#u32 hu0 hu1
        (le_refl _) hz
      simp only [u45_val, dash_char, seg_full] at hP hP2
      rw [hP, hP2]
      simp only [List.map_cons, List.map_nil]
      peel h as i, hi
      have v3 := uscalar_add_eq hi
      have l3 : (3#usize : Std.Usize).val = 3 := by decide
      rw [l3] at v3
      have hAB := rc_big v.val (s := s1.val) (N := v.val.length) (le_refl _)
      have hABs := rc_small v.val (s := s1.val) (N := v.val.length) (le_refl _)
      generalize hA : (String.ofList (chs (seg (v.val) (s1.val + 1) v.val.length))).startsWith "rc" = A at hAB hABs ⊢
      split at h
      · rename_i hle
        have hle' : s1.val + 3 ≤ v.val.length := by
          have : i.val ≤ (alloc.vec.Vec.len v).val := hle
          omega
        peel h as i1, hi1
        peel h as i2, hi2
        have v1 := uscalar_add_eq hi1
        rw [usize_one] at v1
        have ex2 := ConRon.Refine.ExprOps.vec_index_getElem? hi2
        obtain ⟨hl2, hx2⟩ := List.getElem?_eq_some_iff.mp ex2
        have hAB' := hAB hle'
        split at h
        · rename_i h114
          peel h as i3, hi3
          peel h as i4, hi4
          have v2 := uscalar_add_eq hi3
          have l2 : (2#usize : Std.Usize).val = 2 := by decide
          rw [l2] at v2
          have ex4 := ConRon.Refine.ExprOps.vec_index_getElem? hi4
          obtain ⟨hl4, hx4⟩ := List.getElem?_eq_some_iff.mp ex4
          have e114 : (v.val[s1.val + 1]'(by omega)).val = 114 := by
            have : (v.val[s1.val + 1]'(by omega)) = i2 := by simp only [← hx2, v1]
            rw [this]; have : i2.val = (114#u32 : Std.U32).val := by rw [h114]
            simpa using this
          split at h
          · rename_i h99
            have e99 : (v.val[s1.val + 2]'(by omega)).val = 99 := by
              have : (v.val[s1.val + 2]'(by omega)) = i4 := by simp only [← hx4, v2]
              rw [this]; have : i4.val = (99#u32 : Std.U32).val := by rw [h99]
              simpa using this
            peel h as od, hod
            have rd := dec_nat_eq (f := i) (tt := alloc.vec.Vec.len v) (by omega) hod
            rw [v3] at rd
            have rdS := Rel_isSome rd
            have hnv' : (alloc.vec.Vec.len v).val = v.val.length := hnv
            simp only [hnv', core.option.Option.is_some] at h rdS
            by_cases hsome : od.isSome = true
            · simp only [hsome, ite_true] at h
              have e := version_below_eq (s := v) (f := 0#usize) (tt := s1) (major := major)
                (minor := minor) (by omega) (by rw [usize_zero_val]; omega) hMj h
              rw [usize_zero_val] at e
              have hAB2 : (A && (ConLeche.Frontend.Olean.decNat?
                  ((String.ofList (chs (seg v.val (s1.val + 1) v.val.length))).drop 2).toString).isSome) = true :=
                hAB'.mpr ⟨e114, e99, by rw [← rdS]; exact hsome⟩
              rw [hAB2, e]
              rfl
            · simp only [hsome] at h
              cases Result.ok_injective h
              have hno : (A && (ConLeche.Frontend.Olean.decNat?
                  ((String.ofList (chs (seg v.val (s1.val + 1) v.val.length))).drop 2).toString).isSome) = false := by
                rw [Bool.eq_false_iff]
                intro hh
                obtain ⟨-, -, h3⟩ := hAB'.mp hh
                exact hsome (by rw [rdS]; exact h3)
              rw [hno]; rfl
          · rename_i h99
            cases Result.ok_injective h
            have hno : (A && (ConLeche.Frontend.Olean.decNat?
                ((String.ofList (chs (seg v.val (s1.val + 1) v.val.length))).drop 2).toString).isSome) = false := by
              rw [Bool.eq_false_iff]
              intro hh
              obtain ⟨-, h2, -⟩ := hAB'.mp hh
              apply h99
              apply UScalar.eq_of_val_eq
              have : i4.val = (v.val[s1.val + 2]'(by omega)).val := by simp only [← hx4, v2]
              rw [this, h2]; rfl
            rw [hno]; rfl
        · rename_i h114
          cases Result.ok_injective h
          have hno : (A && (ConLeche.Frontend.Olean.decNat?
              ((String.ofList (chs (seg v.val (s1.val + 1) v.val.length))).drop 2).toString).isSome) = false := by
            rw [Bool.eq_false_iff]
            intro hh
            obtain ⟨h1, -, -⟩ := hAB'.mp hh
            apply h114
            apply UScalar.eq_of_val_eq
            have : i2.val = (v.val[s1.val + 1]'(by omega)).val := by simp only [← hx2, v1]
            rw [this, h1]; rfl
          rw [hno]; rfl
      · rename_i hle
        cases Result.ok_injective h
        have hle' : ¬ s1.val + 3 ≤ v.val.length := by
          intro hh; apply hle
          show i.val ≤ (alloc.vec.Vec.len v).val
          omega
        rw [hABs hle']; rfl
    · rename_i hk1
      split at h
      · rename_i hk4
        have hk4' : k.val = 4 := by
          have : k = 4#usize := by simpa using hk4
          rw [this]; rfl
        have hc0 : v.val.countP (fun x => decide (x = 45#u32)) ≠ 0 := fun h0 => by
          have := ck.trans h0; omega
        obtain ⟨hs1t, hfs, hP, hc⟩ := first_sep (W := v.val) (f := 0) (t := v.val.length) (d := s1.val)
          45#u32 hu0 hu1 (le_refl _) (by omega) sp1 (by rw [seg_full]; exact hc0)
        rw [seg_full] at hc
        peel h as i, hi
        peel h as s2, hs2
        peel h as i1, hi1
        peel h as s3, hs3
        peel h as i2, hi2
        peel h as s4, hs4
        have vi := uscalar_add_eq hi
        have vi1 := uscalar_add_eq hi1
        have vi2 := uscalar_add_eq hi2
        rw [usize_one] at vi vi1 vi2
        have sp2 := next_sep_eq hs2
        have sp3 := next_sep_eq hs3
        have sp4 := next_sep_eq hs4
        rw [hnv] at sp2 sp3 sp4
        have c1 : (seg v.val (s1.val + 1) v.val.length).countP (fun x => decide (x = 45#u32)) = 3 :=
          nat_sub_one (ck.trans hc) hk4'
        rw [vi] at sp2
        obtain ⟨hs2t, hfs2, hP2, hc2⟩ := first_sep (W := v.val) (f := s1.val + 1) (t := v.val.length)
          (d := s2.val) 45#u32 hu0 hu1 (le_refl _) (by omega) sp2 (by rw [c1]; decide)
        have c2 : (seg v.val (s2.val + 1) v.val.length).countP (fun x => decide (x = 45#u32)) = 2 :=
          nat_sub_one (c1.symm.trans hc2) rfl
        rw [vi1] at sp3
        obtain ⟨hs3t, hfs3, hP3, hc3⟩ := first_sep (W := v.val) (f := s2.val + 1) (t := v.val.length)
          (d := s3.val) 45#u32 hu0 hu1 (le_refl _) (by omega) sp3 (by rw [c2]; decide)
        have c3 : (seg v.val (s3.val + 1) v.val.length).countP (fun x => decide (x = 45#u32)) = 1 :=
          nat_sub_one (c2.symm.trans hc3) rfl
        rw [vi2] at sp4
        obtain ⟨hs4t, hfs4, hP4, hc4⟩ := first_sep (W := v.val) (f := s3.val + 1) (t := v.val.length)
          (d := s4.val) 45#u32 hu0 hu1 (le_refl _) (by omega) sp4 (by rw [c3]; decide)
        have c4 : (seg v.val (s4.val + 1) v.val.length).countP (fun x => decide (x = 45#u32)) = 0 :=
          nat_sub_one (c3.symm.trans hc4) rfl
        have hP5 := splitOn_one_piece (W := v.val) (f := s4.val + 1) (t := v.val.length) 45#u32 hu0 hu1
          (le_refl _) c4
        simp only [u45_val, dash_char, seg_full] at hP hP2 hP3 hP4 hP5
        rw [hP, hP2, hP3, hP4, hP5]
        simp only [List.map_cons, List.map_nil]
        split
        · rename_i x heq; simp at heq
        · rename_i x rc heq; simp at heq
        · rename_i x y m d heq
          simp only [List.cons.injEq] at heq
          obtain ⟨rfl, hB, rfl, rfl, rfl, -⟩ := heq
          peel h as i3, hi3
          peel h as nl, hnl
          have vi3 := uscalar_sub_eq hi3
          have hw : (Array.make 7#usize [110#u32, 105#u32, 103#u32, 104#u32, 116#u32, 108#u32, 121#u32]).val.map
              (·.val) = W7 := by simp [Array.make_val, W7]
          have spec := built_before_loop_spec (v := v) (s1 := s1) hw 7 (i := 0#usize) (by simp) hnl
          rw [usize_zero_val] at spec
          have hBn : (seg v.val (s1.val + 1) s2.val).map (·.val) = W7 ↔ s2.val - (s1.val + 1) = 7 ∧
              ∀ j, j < 7 → ∃ hl : s1.val + 1 + j < v.val.length, (v.val[s1.val + 1 + j]).val = W7.getD j 0 :=
            nightly_iff v.val (by omega) (by omega)
          have hBs := (strOf_nightly (seg v.val (s1.val + 1) s2.val))
          have hnl' : nl = true := by
            apply spec.mpr
            obtain ⟨h7, hj⟩ := hBn.mp (hBs.mp hB)
            refine ⟨?_, fun j hj7 _ => hj j hj7⟩
            have l7 : (7#usize : Std.Usize).val = 7 := by decide
            have : i3 = 7#usize := UScalar.eq_of_val_eq (by rw [vi3, l7]; simp only [vi]; omega)
            simpa using this
          simp only [hnl', ite_true] at h
          peel h as ot, hot
          have rt := version_triple_eq (f := 0#usize) (tt := s1) (by omega) (by rw [usize_zero_val]; omega) hot
          rw [usize_zero_val] at rt
          have rtS := Rel_isSome rt
          by_cases hso : ot.isSome = true
          · simp only [core.option.Option.is_some, hso, ite_true] at h
            peel h as i4, hi4
            peel h as i5, hi5
            peel h as i6, hi6
            have w4 := uscalar_add_eq hi4
            have w5 := uscalar_add_eq hi5
            have w6 := uscalar_add_eq hi6
            rw [usize_one] at w4 w5 w6
            have e := date_before_eq (s := v) (y0 := i4) (y1 := s3) (m0 := i5) (m1 := s4) (d0 := i6)
              (d1 := alloc.vec.Vec.len v) (limit := date) (by omega) (by omega) (by omega) hd h
            rw [w4, w5, w6, hnv] at e
            have hsome : (ConLeche.Frontend.Olean.versionTriple? (strOf (seg v.val 0 s1.val))).isSome = true := by
              rw [← rtS]; exact hso
            rw [e]
            show _ = ((ConLeche.Frontend.Olean.versionTriple? (strOf (seg v.val 0 s1.val))).isSome && _)
            rw [hsome]; rfl
          · simp only [core.option.Option.is_some, hso] at h
            cases Result.ok_injective h
            have hsome : (ConLeche.Frontend.Olean.versionTriple? (strOf (seg v.val 0 s1.val))).isSome = false := by
              rw [← rtS]; simpa using hso
            show _ = ((ConLeche.Frontend.Olean.versionTriple? (strOf (seg v.val 0 s1.val))).isSome && _)
            rw [hsome]; rfl
        · rename_i hnn
          peel h as i3, hi3
          peel h as nl, hnl
          have vi3 := uscalar_sub_eq hi3
          have hw : (Array.make 7#usize [110#u32, 105#u32, 103#u32, 104#u32, 116#u32, 108#u32, 121#u32]).val.map
              (·.val) = W7 := by simp [Array.make_val, W7]
          have spec := built_before_loop_spec (v := v) (s1 := s1) hw 7 (i := 0#usize) (by simp) hnl
          rw [usize_zero_val] at spec
          have hBn : (seg v.val (s1.val + 1) s2.val).map (·.val) = W7 ↔ s2.val - (s1.val + 1) = 7 ∧
              ∀ j, j < 7 → ∃ hl : s1.val + 1 + j < v.val.length, (v.val[s1.val + 1 + j]).val = W7.getD j 0 :=
            nightly_iff v.val (by omega) (by omega)
          have hBs := (strOf_nightly (seg v.val (s1.val + 1) s2.val))
          have hnl' : nl = false := by
            by_contra hcon
            have hnt : nl = true := by simpa using hcon
            obtain ⟨h3, hj⟩ := spec.mp hnt
            have h7 : s2.val - (s1.val + 1) = 7 := by
              have : i3 = 7#usize := by simpa using h3
              have := congrArg UScalar.val this
              have l7 : (7#usize : Std.Usize).val = 7 := by decide
              rw [vi3, l7] at this
              simp only [vi] at this
              exact this
            have := hBs.mpr (hBn.mpr ⟨h7, fun j hj7 => hj j hj7 (Nat.zero_le _)⟩)
            exact hnn _ _ _ _ (by rw [show String.ofList (chs (seg v.val (s1.val + 1) s2.val)) = "nightly" from this])
          simp only [hnl'] at h
          cases Result.ok_injective h
          rfl
      · rename_i hk4
        cases Result.ok_injective h
        have hk4' : k.val ≠ 4 := fun he => hk4 (UScalar.eq_of_val_eq (by rw [he]; rfl))
        have hk0' : k.val ≠ 0 := fun he => hk0 (UScalar.eq_of_val_eq (by rw [he]; rfl))
        have hk1' : k.val ≠ 1 := fun he => hk1 (UScalar.eq_of_val_eq (by rw [he]; rfl))
        generalize ((chs v.val).splitOn '-') = P at hlen ⊢
        rcases P with _ | ⟨a, _ | ⟨b', _ | ⟨c, _ | ⟨d', _ | ⟨e, _ | ⟨f, T⟩⟩⟩⟩⟩⟩
        all_goals first
          | (exfalso; simp at hlen; omega)
          | rfl


theorem fov_M : (Array.to_slice format_of_version.M).val =
    [50#u32, 48#u32, 50#u32, 54#u32, 49#u32, 49#u32, 49#u32, 56#u32] := by
  unfold format_of_version.M
  simp [Array.to_slice, Array.make_val]

theorem fov_str : strOf [50#u32, 48#u32, 50#u32, 54#u32, 49#u32, 49#u32, 49#u32, 56#u32] = "20261118" := by
  decide

theorem fov_dig : AllDig [50#u32, 48#u32, 50#u32, 54#u32, 49#u32, 49#u32, 49#u32, 56#u32] := by
  unfold AllDig; decide

theorem oil_M : (Array.to_slice old_ind_layout_v4.M).val =
    [50#u32, 48#u32, 50#u32, 54#u32, 49#u32, 50#u32, 48#u32, 51#u32] := by
  unfold old_ind_layout_v4.M
  simp [Array.to_slice, Array.make_val]

theorem oil_str : strOf [50#u32, 48#u32, 50#u32, 54#u32, 49#u32, 50#u32, 48#u32, 51#u32] = "20261203" := by
  decide

theorem oil_dig : AllDig [50#u32, 48#u32, 50#u32, 54#u32, 49#u32, 50#u32, 48#u32, 51#u32] := by
  unfold AllDig; decide

theorem absByte_eq_lit {c : Std.U8} {k : UInt8} : absByte c = k ↔ c.val = k.toNat := by
  constructor
  · intro h; rw [← h, absByte_toNat]
  · intro h; apply UInt8.toNat_inj.mp; rw [absByte_toNat, h]

/-- **`format_of_version` is `formatOfVersion`.** -/
theorem format_of_version_eq {v : alloc.vec.Vec Std.U32} {x : Std.U8}
    (h : format_of_version v = ok x) :
    absByte x = ConLeche.Frontend.Olean.formatOfVersion (strOf v.val) := by
  rw [format_of_version] at h
  simp only [lift, bind_ok] at h
  peel h as v1, hv1
  have e1 := ConRon.Refine.code_points_val hv1
  rw [fov_M] at e1
  peel h as bb, hbb
  have e := built_before_eq (major := 4#u64) (minor := 37#u64) (by decide) (by rw [e1]; exact fov_dig) hbb
  rw [e1, fov_str, show (4#u64 : Std.U64).val = 4 from by decide,
    show (37#u64 : Std.U64).val = 37 from by decide] at e
  unfold ConLeche.Frontend.Olean.formatOfVersion
  rw [← e]
  split at h
  · cases Result.ok_injective h
    rename_i hb
    simp [hb]
  · cases Result.ok_injective h
    rename_i hb
    simp [hb]

/-- **`old_ind_layout_v4` is `oldIndLayoutV4`.** -/
theorem old_ind_layout_v4_eq {v : alloc.vec.Vec Std.U32} {x : Bool}
    (h : old_ind_layout_v4 v = ok x) :
    x = ConLeche.Frontend.Olean.oldIndLayoutV4 (strOf v.val) := by
  rw [old_ind_layout_v4] at h
  simp only [lift, bind_ok] at h
  peel h as v1, hv1
  have e1 := ConRon.Refine.code_points_val hv1
  rw [oil_M] at e1
  have e := built_before_eq (major := 4#u64) (minor := 38#u64) (by decide) (by rw [e1]; exact oil_dig) h
  rw [e1, oil_str, show (4#u64 : Std.U64).val = 4 from by decide,
    show (38#u64 : Std.U64).val = 38 from by decide] at e
  exact e

/-- **`flags_layout` is `flagsLayout`.** -/
theorem flags_layout_eq {ver : Std.U8} {v : alloc.vec.Vec Std.U32} {x : Bool}
    (h : flags_layout ver v = ok x) :
    x = ConLeche.Frontend.Olean.flagsLayout (absByte ver) (strOf v.val) := by
  rw [flags_layout] at h
  unfold ConLeche.Frontend.Olean.flagsLayout
  split at h
  · rename_i h4
    peel h as b, hb
    cases Result.ok_injective h
    have := old_ind_layout_v4_eq hb
    have h4' : (absByte ver == 4) = true := by
      rw [beq_iff_eq, absByte_eq_lit]
      have : ver.val = (4#u8 : Std.U8).val := by rw [h4]
      simpa using this
    simp [h4', ← this]
  · rename_i h4
    cases Result.ok_injective h
    have h4' : (absByte ver == 4) = false := by
      rw [beq_eq_false_iff_ne]
      intro he
      apply h4
      apply UScalar.eq_of_val_eq
      have := absByte_eq_lit.mp he
      simpa using this
    simp [h4']


theorem slice_index_ok' {t : Slice Std.U8} {i : Std.Usize}
    (hi : i.val < t.val.length) : Slice.index_usize t i = ok t.val[i.val] := by
  obtain ⟨y, hy, hyv⟩ := WP.spec_imp_exists (Slice.index_usize_spec t i hi)
  rw [hy, hyv]

theorem hv_arith {len hi e : Nat} (h : hi = min len 40) (a1 : 7 ≤ e) (a2 : 7 ≤ hi → e ≤ hi)
    (a5 : hi ≤ 7 → e = 7) : e - 7 ≤ min 33 (len - 7) := by omega

theorem hv_arith2 {len hi e : Nat} (h : hi = min len 40) (a1 : 7 ≤ e) (hlt : e - 7 < min 33 (len - 7)) :
    e < hi := by omega

theorem hv_arith3 {len k : Nat} (hk : k < min 33 (len - 7)) : 7 + k < len := by omega

theorem header_version_loop_spec {b : Slice Std.U8} {hi : Std.U64} (hb : hi.val ≤ b.val.length) :
    ∀ (m : Nat) {e0 e : Std.U64}, hi.val - e0.val = m → header_version_loop b hi e0 = ok e →
      e0.val ≤ e.val ∧ (e0.val ≤ hi.val → e.val ≤ hi.val) ∧
      (∀ k (hk : k < b.val.length), e0.val ≤ k → k < e.val → (b.val[k]).val ≠ 0) ∧
      (e.val < hi.val → ∃ hl : e.val < b.val.length, (b.val[e.val]).val = 0) ∧
      (hi.val ≤ e0.val → e.val = e0.val) := by
  intro m
  induction m with
  | zero =>
    intro e0 e hm h
    rw [header_version_loop, ite_eq_right (by scalar_tac)] at h
    cases Result.ok_injective h
    exact ⟨le_refl _, fun _ => by omega, fun k _ h1 h2 => by omega, fun h => by omega, fun _ => rfl⟩
  | succ m ih =>
    intro e0 e hm h
    have hlt : e0 < hi := by scalar_tac
    rw [header_version_loop, ite_eq_left hlt] at h
    peel h as i, hi1
    peel h as c, hc
    have hi1' := Result.ok_injective (show ok _ = ok i from hi1)
    have hiv : i.val = e0.val := by
      rw [← hi1']
      exact ConRon.Refine.ExprOps.u64_cast_usize_val (by scalar_tac)
    have hbd : i.val < b.val.length := by omega
    rw [slice_index_ok' hbd] at hc
    have hc' := Result.ok_injective hc
    split at h
    · rename_i hne
      peel h as e1, he1
      have v1 := uscalar_add_eq he1
      have l1 : (1#u64 : Std.U64).val = 1 := by decide
      rw [l1] at v1
      obtain ⟨a1, a2, a3, a4, -⟩ := ih (e0 := e1) (by omega) h
      refine ⟨by omega, fun _ => a2 (by omega), fun k hk h1 h2 => ?_, a4, fun hh => by omega⟩
      by_cases hk0 : k = e0.val
      · subst hk0
        have : (b.val[i.val]).val ≠ 0 := by
          rw [hc']
          intro he
          have : c = 0#u8 := UScalar.eq_of_val_eq (by simpa using he)
          rw [this] at hne; simp at hne
        simpa [hiv] using this
      · exact a3 k hk (by omega) h2
    · rename_i hne
      cases Result.ok_injective h
      refine ⟨le_refl _, fun _ => by omega, fun k _ h1 h2 => by omega, fun _ => ⟨by omega, ?_⟩,
        fun _ => rfl⟩
      have : c.val = 0 := by
        have : ¬ (c != 0#u8) = true := hne
        simpa using this
      have e : b.val[e0.val]'(by omega) = b.val[i.val]'hbd := by simp only [hiv]
      rw [e, hc']
      exact this


theorem takeWhile_nz (W : List UInt8) : ∀ (m : Nat), m ≤ W.length →
    (∀ k (hk : k < W.length), k < m → W[k] ≠ 0) → (m < W.length → ∀ h : m < W.length, W[m] = 0) →
    W.takeWhile (· != 0) = W.take m := by
  induction W with
  | nil => intro m hm _ _; simp at hm; subst hm; rfl
  | cons a W ih =>
    intro m hm h1 h2
    cases m with
    | zero =>
      have := h2 (by simp) (by simp)
      simp only [List.getElem_cons_zero] at this
      subst this
      simp
    | succ m =>
      have ha : a ≠ 0 := h1 0 (by simp) (by omega)
      simp only [List.takeWhile_cons, List.take_succ_cons]
      have : (a != 0) = true := by simpa using ha
      rw [this]
      simp only [ite_true, List.cons.injEq, true_and]
      exact ih m (by simpa using hm) (fun k hk hkm => h1 (k + 1) (by simpa using hk) (by omega))
        (fun hlt h => h2 (by simpa using hlt) (by simpa using h))

/-- **`header_version` is `headerVersion`.** -/
theorem header_version_eq {b : Slice Std.U8} {s : alloc.vec.Vec Std.U32}
    (h : header_version b = ok s) :
    ConRon.Refine.absString s = ConLeche.Frontend.Olean.headerVersion (absBytes b) := by
  rw [header_version] at h
  simp only [lift, bind_ok] at h
  peel h as hi, hhi
  have hcast : (UScalar.cast UScalarTy.U64 (Slice.len b)).val = b.val.length := by
    rw [cast_u64_usize]; simp
  have hhiv : hi.val = min b.val.length 40 := by
    split at hhi
    · rename_i hlt
      cases Result.ok_injective hhi
      have : (UScalar.cast UScalarTy.U64 (Slice.len b)).val < (40#u64 : Std.U64).val := hlt
      have l40 : (40#u64 : Std.U64).val = 40 := by decide
      omega
    · rename_i hge
      cases Result.ok_injective hhi
      have : ¬ (UScalar.cast UScalarTy.U64 (Slice.len b)).val < (40#u64 : Std.U64).val := hge
      have l40 : (40#u64 : Std.U64).val = 40 := by decide
      show (40#u64 : Std.U64).val = _
      omega
  peel h as e, he
  have l7 : (7#u64 : Std.U64).val = 7 := by decide
  obtain ⟨a1, a2, a3, a4, a5⟩ := header_version_loop_spec (b := b) (hi := hi) (by omega) (hi.val - (7#u64 : Std.U64).val) rfl he
  rw [l7] at a1 a2 a3 a5
  have hem := hv_arith hhiv a1 a2 a5
  -- the bytes upstream decodes
  have hbytes : (⟨((((absBytes b).extract 7 40).data.toList.takeWhile (· != 0)).toArray)⟩ : ByteArray) =
      (absBytes b).extract 7 e.val := by
    apply ByteArray.ext
    apply Array.toList_inj.mp
    simp only [List.toList_toArray, ByteArray.data_extract, Array.toList_extract, absBytes,
      List.toList_toArray]
    rw [List.extract_eq_take_drop, List.extract_eq_take_drop]
    simp only [Nat.reduceSub]
    have hWl : (((List.map absByte b.val).drop 7).take 33).length = min 33 (b.val.length - 7) := by
      simp
    rw [takeWhile_nz _ (e.val - 7) (by rw [hWl]; exact hem)]
    · rw [List.take_take, Nat.min_eq_left (le_trans hem (Nat.min_le_left _ _))]
    · intro k hk hkm
      simp only [List.getElem_take, List.getElem_drop, List.getElem_map]
      intro hz
      have := absByte_eq_lit.mp hz
      simp only [UInt8.toNat_zero] at this
      exact a3 (7 + k) (hv_arith3 (by simpa using hk)) (Nat.le_add_right _ _) (by omega) this
    · intro hlt hh
      simp only [List.getElem_take, List.getElem_drop, List.getElem_map]
      rw [hWl] at hlt
      have hlt' : e.val < hi.val := hv_arith2 hhiv a1 hlt
      obtain ⟨hl, hz⟩ := a4 hlt'
      have : (7 + (e.val - 7)) = e.val := Nat.add_sub_cancel' a1
      simp only [this]
      rw [absByte_eq_lit]; simpa using hz
  unfold ConLeche.Frontend.Olean.headerVersion
  rw [hbytes]
  split at h
  · rename_i hle
    cases Result.ok_injective h
    have hle' : e.val ≤ 7 := by
      have : e.val ≤ (7#u64 : Std.U64).val := hle
      rwa [l7] at this
    have hemp : (absBytes b).extract 7 e.val = ByteArray.empty := by
      apply ByteArray.ext
      simp only [ByteArray.data_extract]
      simp [hle']
    rw [hemp]
    have : String.fromUTF8? ByteArray.empty = some "" := by decide
    rw [this]
    rfl
  · rename_i hgt
    peel h as o, ho
    have hdec := utf8_decode_spec _ _ _ _ ho
    have he40 : e.val ≤ 40 := by
      have : ¬ e.val ≤ 7 := fun hh => hgt (by rw [← l7] at hh; exact hh)
      omega
    have hc : (UScalar.cast UScalarTy.Usize e).val = e.val :=
      ConRon.Refine.ExprOps.u64_cast_usize_val (by scalar_tac)
    have h7 : (7#usize : Std.Usize).val = 7 := by decide
    rw [hc, h7] at hdec
    cases o with
    | none =>
      cases Result.ok_injective h
      simp only [Option.map_none] at hdec
      rw [← hdec]
      rfl
    | some s2 =>
      cases Result.ok_injective h
      simp only [Option.map_some] at hdec
      rw [← hdec]
      rfl


/-- Every part of the `-`-split of a window is nonempty. -/
def Gs (W : List Std.U32) : Prop := ∀ q ∈ (chs W).splitOn '-', q ≠ []

theorem count_ne_zero_of_sep {W : List Std.U32} {f t d : Nat} {c : Std.U32} (ht : t ≤ W.length)
    (hd : f ≤ d) (hdt : d < t) (hr : d < W.length) (he : W[d] = c) :
    (seg W f t).countP (fun x => decide (x = c)) ≠ 0 := by
  intro h0
  exact ((count_zero_iff ht).mp h0) d hr hd hdt he

theorem tpn_false {v : alloc.vec.Vec Std.U32} {N j : Std.Usize} :
    tail_parts_nonempty_loop v N false j = ok false := by
  rw [tail_parts_nonempty_loop]; simp

theorem tail_parts_nonempty_loop_spec {v : alloc.vec.Vec Std.U32} {N : Std.Usize}
    (hN : N.val = v.val.length) :
    ∀ (m : Nat) {j : Std.Usize} {r : Bool}, N.val - j.val ≤ m →
      tail_parts_nonempty_loop v N true j = ok r →
      (r = true ↔ (N.val ≤ j.val ∨ Gs (seg v.val (j.val + 1) N.val))) := by
  have hu0 : 0 < (45#u32 : Std.U32).val := by decide
  have hu1 : (45#u32 : Std.U32).val < 0xD800 := by decide
  intro m
  induction m with
  | zero =>
    intro j r hm h
    rw [tail_parts_nonempty_loop, ite_eq_left rfl, ite_eq_right (by scalar_tac)] at h
    cases Result.ok_injective h
    simp only [true_iff]; exact Or.inl (by omega)
  | succ m ih =>
    intro j r hm h
    by_cases hlt : j < N
    swap
    · rw [tail_parts_nonempty_loop, ite_eq_left rfl, ite_eq_right hlt] at h
      cases Result.ok_injective h
      simp only [true_iff]; exact Or.inl (by scalar_tac)
    have hltv : j.val < N.val := hlt
    rw [tail_parts_nonempty_loop, ite_eq_left rfl, ite_eq_left hlt] at h
    peel h as i, hi
    have vi := uscalar_add_eq hi
    rw [usize_one] at vi
    split at h
    · rename_i hge
      rw [tpn_false] at h
      cases Result.ok_injective h
      have hge' : N.val ≤ j.val + 1 := by have : i.val ≥ N.val := hge; omega
      rw [seg_nil _ hge']
      simp only [Bool.false_eq_true, false_iff, not_or]
      refine ⟨by omega, fun hG => ?_⟩
      exact hG [] (by simp [chs, List.splitOn_nil]) rfl
    · rename_i hge
      have hiN : i.val < N.val := by have : ¬ i ≥ N := hge; scalar_tac
      peel h as c, hc
      have ex := ConRon.Refine.ExprOps.vec_index_getElem? hc
      obtain ⟨hil, hx⟩ := List.getElem?_eq_some_iff.mp ex
      split at h
      · rename_i h45
        rw [tpn_false] at h
        cases Result.ok_injective h
        simp only [Bool.false_eq_true, false_iff, not_or]
        refine ⟨by omega, fun hG => ?_⟩
        have hseg := seg_cons v.val (a := j.val + 1) (b := N.val) (by omega) (by omega)
        have hch : ch (v.val[j.val + 1]'(by omega)) = '-' := by
          have : (v.val[j.val + 1]'(by omega)) = c := by simp only [← hx, vi]
          rw [this, h45]
          show Char.ofNat 45 = '-'
          rfl
        have hgg := hG []
        rw [hseg] at hgg
        simp only [chs, List.map_cons] at hgg
        have := hgg (by
          rw [show ch (v.val[j.val + 1]'(by omega)) = '-' from hch, List.splitOn_cons_eq_ite_modifyHead]
          simp) rfl
        exact this
      · rename_i h45
        peel h as j1, hj1
        have sp := next_sep_eq hj1
        have v1 : (v.val[i.val]'hil) = c := hx
        have hne : c ≠ 45#u32 := h45
        obtain ⟨a1, a2, a3, a4⟩ := sp
        have hjN := a2 (by omega)
        have ihr := ih (j := j1) (r := r) (by omega) h
        rw [ihr]
        have hseg : seg v.val (j.val + 1) N.val = seg v.val i.val N.val := by simp only [vi]
        rw [hseg]
        by_cases hd : j1.val < N.val
        · obtain ⟨hr, he⟩ := a4 hd
          have hcnt := count_ne_zero_of_sep (W := v.val) (f := i.val) (t := N.val) (d := j1.val) (c := 45#u32)
            (by omega) a1 hd hr he
          obtain ⟨-, -, hP, -⟩ := first_sep (W := v.val) (f := i.val) (t := N.val) (d := j1.val) 45#u32 hu0 hu1
            (by omega) (by omega) ⟨a1, a2, a3, a4⟩ hcnt
          simp only [u45_val, dash_char] at hP
          have hij : i.val < j1.val := by
            rcases Nat.lt_or_ge i.val j1.val with hh | hh
            · exact hh
            · exfalso
              have : j1.val = i.val := by omega
              have e := he
              simp only [this] at e
              exact hne (by rw [← v1]; exact e)
          have hnil : chs (seg v.val i.val j1.val) ≠ [] := by
            intro hh
            have := congrArg List.length hh
            simp only [chs, List.length_map, seg_length, List.length_nil] at this
            omega
          unfold Gs
          rw [hP]
          simp only [List.mem_cons, forall_eq_or_imp]
          constructor
          · intro hh
            rcases hh with hh | hh
            · omega
            · exact Or.inr ⟨hnil, hh⟩
          · rintro (hh | ⟨-, hh⟩)
            · omega
            · exact Or.inr hh
        · have hj1N : j1.val = N.val := by omega
          have hno : ∀ k (hk : k < v.val.length), i.val ≤ k → k < N.val → v.val[k] ≠ 45#u32 :=
            fun k hk h1 h2 => a3 k hk h1 (by omega)
          have hP := splitOn_none (s := v.val) (f := i.val) (t := N.val) 45#u32 hu0 hu1 (by omega) hno
          simp only [u45_val, dash_char] at hP
          have hnil : chs (seg v.val i.val N.val) ≠ [] := by
            intro hh
            have := congrArg List.length hh
            simp only [chs, List.length_map, seg_length, List.length_nil] at this
            omega
          constructor
          · intro _
            right
            unfold Gs
            rw [hP]
            simp only [List.mem_singleton, forall_eq]
            exact hnil
          · intro _; left; omega


theorem all_printable_loop_spec {v : alloc.vec.Vec Std.U32} :
    ∀ (m : Nat) {i : Std.Usize} {ok1 r : Bool}, v.val.length - i.val ≤ m →
      all_printable_loop v ok1 i = ok r →
      (r = true ↔ ok1 = true ∧ ∀ k (hk : k < v.val.length), i.val ≤ k →
        32 < (v.val[k]).val ∧ (v.val[k]).val < 127) := by
  intro m
  induction m with
  | zero =>
    intro i ok1 r hm h
    rw [all_printable_loop] at h
    by_cases hok : ok1 = true
    · simp only [hok, ite_true] at h
      rw [ite_eq_right (by simp [alloc.vec.Vec.len]; scalar_tac)] at h
      cases Result.ok_injective h
      simp only [hok, true_and, true_iff]
      intro k hk hik; omega
    · simp only [hok] at h
      cases Result.ok_injective h
      simp [hok]
  | succ m ih =>
    intro i ok1 r hm h
    rw [all_printable_loop] at h
    by_cases hok : ok1 = true
    · simp only [hok, ite_true] at h
      by_cases hlt : i.val < v.val.length
      · have hlt' : i < alloc.vec.Vec.len v := by simp [alloc.vec.Vec.len]; scalar_tac
        rw [ite_eq_left hlt'] at h
        peel h as c, hc
        peel h as ok2, hok2
        peel h as i3, hi3
        have ex := ConRon.Refine.ExprOps.vec_index_getElem? hc
        obtain ⟨hil, hx⟩ := List.getElem?_eq_some_iff.mp ex
        have v3 := uscalar_add_eq hi3
        rw [usize_one] at v3
        have := ih (i := i3) (by omega) h
        rw [this]
        have hok2' : ok2 = true ↔ (32 < c.val ∧ c.val < 127) := by
          split at hok2
          · rename_i h32
            cases Result.ok_injective hok2
            have : 32 < c.val := h32
            simp [this, show (c < 127#u32) ↔ c.val < 127 from Iff.rfl]
          · rename_i h32
            cases Result.ok_injective hok2
            have : ¬ 32 < c.val := h32
            simp [this]
        rw [hok2']
        constructor
        · rintro ⟨hc1, hall⟩
          refine ⟨hok, fun k hk hik => ?_⟩
          by_cases hki : k = i.val
          · subst hki; rw [hx]; exact hc1
          · exact hall k hk (by omega)
        · rintro ⟨-, hall⟩
          refine ⟨?_, fun k hk hik => hall k hk (by omega)⟩
          have := hall i.val hil le_rfl
          rw [hx] at this; exact this
      · have hlt' : ¬ i < alloc.vec.Vec.len v := by simp [alloc.vec.Vec.len]; scalar_tac
        rw [ite_eq_right hlt'] at h
        cases Result.ok_injective h
        simp only [hok, true_and, true_iff]
        intro k hk hik; omega
    · simp only [hok] at h
      cases Result.ok_injective h
      simp [hok]

def AllP (W : List Std.U32) : Prop := ∀ u ∈ W, 32 < u.val ∧ u.val < 127

theorem ch_printable (u : Std.U32) :
    (32 < (ch u).val ∧ (ch u).val < 127) ↔ (32 < u.val ∧ u.val < 127) := by
  have key : (32 < (ch u).val ∧ (ch u).val < 127) ↔ (32 < (ch u).toNat ∧ (ch u).toNat < 127) := by
    simp only [UInt32.lt_iff_toNat_lt]
    exact Iff.rfl
  rw [key]
  by_cases hv : u.val.isValidChar
  · rw [ch, toNat_ofNat_valid hv]
  · rw [ch, toNat_ofNat_invalid hv]
    constructor
    · intro h; omega
    · intro h
      exfalso; apply hv; exact Or.inl (by omega)

theorem strAll_printable (W : List Std.U32) :
    (strOf W).all (fun c => decide (32 < c.val ∧ c.val < 127)) = true ↔ AllP W := by
  rw [String.all_bool_eq, toList_strOf, List.all_eq_true]
  unfold AllP chs
  simp only [List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂, decide_eq_true_eq]
  exact forall_congr' fun u => imp_congr_right fun _ => ch_printable u

theorem strOf_utf8ByteSize (W : List Std.U32) (h : AllP W) : (strOf W).utf8ByteSize = W.length := by
  have hb : (strOf W).toByteArray.size = (strOf W).utf8ByteSize := rfl
  rw [← hb]
  have hasc : ∀ c ∈ chs W, c.toNat < 128 := by
    intro c hc
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hc
    have := h u hu
    rw [ch_toNat (by omega)]; omega
  have := utf8Encode_ascii (chs W) hasc
  have e : (strOf W).toByteArray = (chs W).utf8Encode := String.toByteArray_ofList
  have hs : (strOf W).toByteArray.size = ((strOf W).toByteArray.data.toList).length := by simp
  rw [hs, e, this]
  simp [chs]

theorem tailAll_iff (P : List (List Char)) :
    (P.map String.ofList).tail.all (fun p => !p.isEmpty) = true ↔ ∀ q ∈ P.tail, q ≠ [] := by
  rw [List.all_eq_true]
  cases P with
  | nil => simp
  | cons a P =>
    simp only [List.tail_cons, List.map_cons, List.mem_map, forall_exists_index, and_imp,
      forall_apply_eq_imp_iff₂, Bool.not_eq_true', ]
    refine forall_congr' fun q => imp_congr_right fun _ => ?_
    rw [Bool.eq_false_iff, ne_eq, String.isEmpty_iff]
    constructor
    · intro h hq; subst hq; exact h rfl
    · intro h hq
      apply h
      have := congrArg String.toList hq
      simpa using this

/-- **`version_string` is `versionString?`.** -/
theorem version_string_eq {v : alloc.vec.Vec Std.U32} {b : Bool} (h : version_string v = ok b) :
    b = ConLeche.Frontend.Olean.versionString? (strOf v.val) := by
  rw [version_string] at h
  have hu0 : 0 < (45#u32 : Std.U32).val := by decide
  have hu1 : (45#u32 : Std.U32).val < 0xD800 := by decide
  have hnv : (alloc.vec.Vec.len v).val = v.val.length := by simp
  unfold ConLeche.Frontend.Olean.versionString?
  split at h
  · rename_i hgt
    cases Result.ok_injective h
    have hgt' : 32 < v.val.length := by have : (alloc.vec.Vec.len v).val > (32#usize : Std.Usize).val := hgt; simpa [hnv] using this
    by_cases hp : AllP v.val
    · rw [strOf_utf8ByteSize _ hp]
      simp [hgt']
    · have : (strOf v.val).all (fun c => decide (32 < c.val ∧ c.val < 127)) = false := by
        rw [Bool.eq_false_iff]; intro hh; exact hp ((strAll_printable _).mp hh)
      simp [this]
  · rename_i hle
    have hle' : v.val.length ≤ 32 := by
      have : ¬ (alloc.vec.Vec.len v).val > (32#usize : Std.Usize).val := hle
      simpa [hnv] using this
    peel h as bp, hbp
    have sp := all_printable_loop_spec (v := v) v.val.length (i := 0#usize) (ok1 := true) (r := bp)
      (by simp) hbp
    rw [usize_zero_val] at sp
    by_cases hp : AllP v.val
    · have hbpt : bp = true := sp.mpr ⟨rfl, fun k hk _ => hp _ (List.getElem_mem hk)⟩
      simp only [hbpt, ite_true] at h
      rw [strOf_utf8ByteSize _ hp]
      have hall : (strOf v.val).all (fun c => decide (32 < c.val ∧ c.val < 127)) = true :=
        (strAll_printable _).mpr hp
      simp only [hle', hall, decide_true, Bool.and_self, Bool.true_and]
      peel h as s1, hs1
      peel h as ot, hot
      have sp1 := next_sep_eq hs1
      rw [usize_zero_val, hnv] at sp1
      obtain ⟨a1, a2, a3, a4⟩ := sp1
      have hs1N : s1.val ≤ v.val.length := a2 (by omega)
      have rt := version_triple_eq (f := 0#usize) (tt := s1) hs1N (by rw [usize_zero_val]; omega) hot
      rw [usize_zero_val] at rt
      have rtS := Rel_isSome rt
      -- the pieces of the split
      have hsplit : ((strOf v.val).splitOn "-") = ((chs v.val).splitOn '-').map String.ofList := splitOn_dash _
      rw [hsplit]
      simp only [core.option.Option.is_some] at h
      have hP : ((chs v.val).splitOn '-') = (chs (seg v.val 0 s1.val)) ::
          (if s1.val < v.val.length then ((chs (seg v.val (s1.val + 1) v.val.length)).splitOn '-') else []) := by
        by_cases hd : s1.val < v.val.length
        · obtain ⟨hr, he⟩ := a4 hd
          have hcnt := count_ne_zero_of_sep (W := v.val) (f := 0) (t := v.val.length) (d := s1.val) (c := 45#u32)
            (le_refl _) (Nat.zero_le _) hd hr he
          obtain ⟨-, -, hP, -⟩ := first_sep (W := v.val) (f := 0) (t := v.val.length) (d := s1.val) 45#u32 hu0 hu1
            (le_refl _) (Nat.zero_le _) ⟨a1, a2, a3, a4⟩ hcnt
          simp only [u45_val, dash_char, seg_full] at hP
          rw [ite_eq_left hd]; exact hP
        · have hs1N' : s1.val = v.val.length := by omega
          have hno : ∀ k (hk : k < v.val.length), 0 ≤ k → k < v.val.length → v.val[k] ≠ 45#u32 :=
            fun k hk h1 h2 => a3 k hk h1 (by omega)
          have hP := splitOn_none (s := v.val) (f := 0) (t := v.val.length) 45#u32 hu0 hu1 (le_refl _) hno
          simp only [u45_val, dash_char, seg_full] at hP
          rw [ite_eq_right hd, hs1N', seg_full]
          exact hP
      rw [hP]
      have htail : (((chs (seg v.val 0 s1.val)) :: (if s1.val < v.val.length then
          ((chs (seg v.val (s1.val + 1) v.val.length)).splitOn '-') else [])).map String.ofList).tail.all
          (fun p => !p.isEmpty) = true ↔ (v.val.length ≤ s1.val ∨ Gs (seg v.val (s1.val + 1) v.val.length)) := by
        rw [tailAll_iff]
        by_cases hd : s1.val < v.val.length
        · simp only [hd, ite_true, List.tail_cons, Gs, not_le.mpr hd, false_or]
        · simp only [hd, ite_false, List.tail_cons, List.not_mem_nil, false_imp_iff, implies_true, true_iff]
          left; omega
      rw [Bool.eq_iff_iff, Bool.and_eq_true, htail]
      simp only [List.map_cons, List.headD_cons]
      by_cases hso : ot.isSome = true
      · simp only [hso, ite_true] at h
        unfold tail_parts_nonempty at h
        have tp := tail_parts_nonempty_loop_spec (v := v) (N := alloc.vec.Vec.len v) hnv
          ((alloc.vec.Vec.len v).val - s1.val) (j := s1) (r := b) le_rfl h
        rw [tp, hnv]
        have hsome : (ConLeche.Frontend.Olean.versionTriple? (String.ofList (chs (seg v.val 0 s1.val)))).isSome = true :=
          rtS.symm.trans hso
        constructor
        · intro hh; exact ⟨hsome, hh⟩
        · rintro ⟨-, hh⟩; exact hh
      · simp only [hso] at h
        cases Result.ok_injective h
        have hsome : (ConLeche.Frontend.Olean.versionTriple? (String.ofList (chs (seg v.val 0 s1.val)))).isSome = false :=
          rtS.symm.trans (by simpa using hso)
        constructor
        · intro hh; exact absurd hh (by simp)
        · rintro ⟨hh, -⟩; rw [hsome] at hh; exact absurd hh (by simp)
    · have hbpf : bp = false := by
        by_contra hcon
        have : bp = true := by simpa using hcon
        exact hp (fun u hu => by
          obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hu
          exact (sp.mp this).2 k hk (Nat.zero_le _))
      simp only [hbpf, Bool.false_eq_true, ite_false] at h
      cases Result.ok_injective h
      have : (strOf v.val).all (fun c => decide (32 < c.val ∧ c.val < 127)) = false := by
        rw [Bool.eq_false_iff]; intro hh; exact hp ((strAll_printable _).mp hh)
      simp [this]
end ConRon.Refine2.Frontend.Olean
