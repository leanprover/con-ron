import ConRon.Generated
import ConRon.Refine.Abs
import ConLeche.Frontend.Olean.Header

/-!
# `ConRon.Refine2.Frontend.Paths` — the safe module names

`frontend::paths` (`name_char`, `to_upper`, `device_name`, `all_name_chars`, `safe_name`,
`safe_comp`) and `frontend::olean::header::{safe_mod_pre, safe_mod_name}` against upstream's
`ConLeche/Frontend/Paths.lean` (`nameChar`, `deviceName`, `safeName`, `safeComp`) and
`safeModPre`/`safeModName` (`ConLeche/Frontend/Olean/Header.lean`).

No well-formedness hypothesis: an invalid code point is `Char.ofNat c = '\0'` on the Lean side,
which is no `nameChar`, no `.` and upper-cases to itself, and on the Rust side lies outside every
ASCII range tested.  The two loops (`all_name_chars_loop`, `device_name_loop`) are proved by
induction on the remaining length; `device_name`'s count of the part before the first `.` is
`takeWhile`'s length, and its 3- and 4-character comparisons are `deviceName`'s patterns
(`dev3`, `dev4`, `devN`).

## `sorry` count in this file: 0
-/

open Aeneas Aeneas.Std Result
open ConRon.Generated

namespace ConRon.Refine2.Frontend.Paths

theorem toNat_ofNat (n : Nat) :
    (Char.ofNat n).toNat = if n.isValidChar then n else 0 := by
  unfold Char.ofNat
  split <;> simp [Char.ofNatAux, *]

theorem char_le_iff {c d : Char} : c ≤ d ↔ c.toNat ≤ d.toNat := Char.le_def

theorem char_eq_iff {c d : Char} : c = d ↔ c.toNat = d.toNat := Char.toNat_inj.symm

theorem char_beq (c d : Char) : (c == d) = decide (c.toNat = d.toNat) := by
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff, char_eq_iff]

/-- The code-point test both sides make. -/
def NC (n : Nat) : Prop :=
  97 ≤ n ∧ n ≤ 122 ∨ 65 ≤ n ∧ n ≤ 90 ∨ 48 ≤ n ∧ n ≤ 57 ∨ n = 95 ∨ n = 39 ∨ n = 33 ∨ n = 46

theorem nameChar_ofNat (n : Nat) : ConLeche.nameChar (Char.ofNat n) = true ↔ NC n := by
  have h := toNat_ofNat n
  unfold NC
  by_cases hv : n.isValidChar
  · rw [ite_eq_left hv] at h
    simp [ConLeche.nameChar, char_beq, char_le_iff, h]
    omega
  · rw [ite_eq_right hv] at h
    simp only [Nat.isValidChar] at hv
    simp [ConLeche.nameChar, char_beq, char_le_iff, h]
    omega

theorem name_char_ok {c : Std.U32} {b : Bool} (h : frontend.paths.name_char c = ok b) :
    b = true ↔ NC c.val := by
  unfold NC
  unfold frontend.paths.name_char at h
  split_ifs at h <;> (have := Result.ok_injective h; subst this) <;> simp_all <;> scalar_tac

/-! ## Plumbing -/

theorem add_eq {ty} {x y z : UScalar ty} (h : x + y = ok z) : z.val = x.val + y.val := by
  have := UScalar.add_equiv x y
  rw [h] at this; simpa using this.2.1

theorem sub_eq {ty} {x y z : UScalar ty} (h : x - y = ok z) : z.val = x.val - y.val := by
  have := UScalar.sub_equiv x y
  rw [h] at this; simp at this; omega

theorem index_iff {α : Type} {v : alloc.vec.Vec α} {i : Std.Usize} {x : α} :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) v i = ok x ↔
      v.val[i.val]? = some x := by
  rw [alloc.vec.Vec.index_slice_index, alloc.vec.Vec.index_usize]
  rcases v.val[i.val]? with _ | y <;> simp

/-! ## `all_name_chars` -/

theorem all_loop (cs : alloc.vec.Vec Std.U32) (N : Nat) :
    ∀ (i : Std.Usize) (b : Bool), cs.val.length - i.val = N →
      frontend.paths.all_name_chars_loop cs i = ok b →
      (b = true ↔ ∀ c ∈ cs.val.drop i.val, NC c.val) := by
  induction N with
  | zero =>
    intro i b hN h
    rw [frontend.paths.all_name_chars_loop.eq_def] at h
    have hl := alloc.vec.Vec.len_val cs
    rw [ite_eq_right (by scalar_tac)] at h
    have := Result.ok_injective h; subst this
    simp [List.drop_eq_nil_of_le (show cs.val.length ≤ i.val by omega)]
  | succ N ih =>
    intro i b hN h
    rw [frontend.paths.all_name_chars_loop.eq_def] at h
    have hl := alloc.vec.Vec.len_val cs
    rw [ite_eq_left (by scalar_tac)] at h
    simp only [ConRon.Refine.bind_eq_ok_iff] at h
    obtain ⟨x, hx, c, hc, h⟩ := h
    rw [index_iff] at hx
    have hlt : i.val < cs.val.length := by omega
    rw [List.drop_eq_getElem_cons hlt, List.getElem?_eq_getElem hlt] at *
    cases hx
    have hc' := name_char_ok hc
    cases c
    · have := Result.ok_injective h; subst this
      simp only [Bool.false_eq_true, false_iff, List.mem_cons, forall_eq_or_imp, not_and]
      intro h1; exact absurd (hc'.2 h1) (by simp)
    · simp only [↓reduceIte, ConRon.Refine.bind_eq_ok_iff] at h
      obtain ⟨i3, hi3, h⟩ := h
      have hi3v := add_eq hi3
      rw [ih i3 b (by simp at hi3v; omega) h]
      simp at hi3v
      simp only [List.mem_cons, forall_eq_or_imp, hi3v]
      simp at hc'
      simp [hc']

/-! ## `to_upper` and `device_name` -/

/-- `Char.toUpper` on code points. -/
def up (n : Nat) : Nat := if 97 ≤ n ∧ n ≤ 122 then n - 32 else n

theorem toUpper_toNat (c : Char) : c.toUpper.toNat = up c.toNat := by
  unfold Char.toUpper up
  have ha : 'a'.val.toNat = 97 := rfl
  have hz : 'z'.val.toNat = 122 := rfl
  have hc : c.toNat = c.val.toNat := rfl
  rw [hc]
  split <;> rename_i h <;> simp only [UInt32.le_iff_toNat_le, ha, hz] at h
  · rw [ite_eq_left h]
    show (c.val + ('A'.val - 'a'.val)).toNat = _
    rw [UInt32.toNat_add]
    have : ('A'.val - 'a'.val).toNat = 4294967264 := rfl
    rw [this]
    have := c.val.toNat_lt
    omega
  · rw [ite_eq_right h]; rfl

theorem to_upper_ok {c a : Std.U32} (h : frontend.paths.to_upper c = ok a) : a.val = up c.val := by
  unfold frontend.paths.to_upper at h
  unfold up
  split_ifs at h with h1 h2
  · have := sub_eq h; rw [ite_eq_left (by scalar_tac)]; scalar_tac
  · have := Result.ok_injective h; subst this; rw [ite_eq_right (by scalar_tac)]
  · have := Result.ok_injective h; subst this; rw [ite_eq_right (by scalar_tac)]

/-- `up` of an invalid code point is the code point, far from every ASCII letter. -/
theorem up_ofNat (m : Nat) :
    up (Char.ofNat m).toNat = up m ∨ (up (Char.ofNat m).toNat = 0 ∧ 55296 ≤ up m) := by
  rw [toNat_ofNat]
  unfold up
  by_cases hv : m.isValidChar
  · left; rw [ite_eq_left hv]
  · rw [ite_eq_right hv]; right
    simp only [Nat.isValidChar] at hv
    split_ifs <;> omega

theorem upc_eq (m k : Nat) (hk0 : k ≠ 0) (hk : k < 55296) :
    up (Char.ofNat m).toNat = k ↔ up m = k := by
  rcases up_ofNat m with h | h <;> omega

theorem upc_rng (m j k : Nat) (hj : j ≠ 0) (hk : k < 55296) :
    (j ≤ up (Char.ofNat m).toNat ∧ up (Char.ofNat m).toNat ≤ k) ↔ (j ≤ up m ∧ up m ≤ k) := by
  rcases up_ofNat m with h | h <;> omega

theorem ofNat_ne_dot (n : Nat) : (Char.ofNat n != '.') = (n != 46) := by
  have h := toNat_ofNat n
  rw [Bool.eq_iff_iff]
  simp only [bne_iff_ne, ne_eq, char_eq_iff, h]
  by_cases hv : n.isValidChar
  · rw [ite_eq_left hv]; simp
  · rw [ite_eq_right hv]; simp only [Nat.isValidChar] at hv; simp; omega

theorem dev_loop (cs : alloc.vec.Vec Std.U32) (N : Nat) :
    ∀ (i n : Std.Usize), cs.val.length - i.val = N →
      frontend.paths.device_name_loop cs i = ok n →
      n.val = i.val + ((cs.val.drop i.val).takeWhile (fun c => c.val != 46)).length := by
  induction N with
  | zero =>
    intro i n hN h
    rw [frontend.paths.device_name_loop.eq_def] at h
    have hl := alloc.vec.Vec.len_val cs
    rw [ite_eq_right (by scalar_tac)] at h
    have := Result.ok_injective h; subst this
    simp [List.drop_eq_nil_of_le (show cs.val.length ≤ i.val by omega)]
  | succ N ih =>
    intro i n hN h
    rw [frontend.paths.device_name_loop.eq_def] at h
    have hl := alloc.vec.Vec.len_val cs
    rw [ite_eq_left (by scalar_tac)] at h
    simp only [ConRon.Refine.bind_eq_ok_iff] at h
    obtain ⟨x, hx, h⟩ := h
    rw [index_iff] at hx
    have hlt : i.val < cs.val.length := by omega
    rw [List.drop_eq_getElem_cons hlt, List.getElem?_eq_getElem hlt] at *
    cases hx
    split_ifs at h with hd
    · simp only [ConRon.Refine.bind_eq_ok_iff] at h
      obtain ⟨i3, hi3, h⟩ := h
      have hi3v := add_eq hi3
      rw [ih i3 n (by simp at hi3v; omega) h]
      simp at hi3v
      have hd' : cs.val[i.val].val ≠ 46 := by
        simp only [bne_iff_ne, ne_eq] at hd; intro h; apply hd; scalar_tac
      rw [List.takeWhile_cons, hi3v]
      simp [hd']
      omega
    · have := Result.ok_injective h; subst this
      have hd' : cs.val[i.val].val = 46 := by simp at hd; scalar_tac
      rw [List.takeWhile_cons]
      simp [hd']

theorem dev3 (cs : List Char) (x y z : Char)
    (h : (cs.takeWhile (· != '.')).map Char.toUpper = [x, y, z]) :
    ConLeche.deviceName cs = true ↔ (x = 'C' ∧ y = 'O' ∧ z = 'N' ∨ x = 'P' ∧ y = 'R' ∧ z = 'N' ∨
      x = 'A' ∧ y = 'U' ∧ z = 'X' ∨ x = 'N' ∧ y = 'U' ∧ z = 'L') := by
  unfold ConLeche.deviceName
  rw [h]
  split <;> simp_all

theorem dev4 (cs : List Char) (x y z w : Char)
    (h : (cs.takeWhile (· != '.')).map Char.toUpper = [x, y, z, w]) :
    ConLeche.deviceName cs = true ↔
      ((x = 'C' ∧ y = 'O' ∧ z = 'M' ∨ x = 'L' ∧ y = 'P' ∧ z = 'T') ∧ '1' ≤ w ∧ w ≤ '9') := by
  unfold ConLeche.deviceName
  rw [h]
  split <;> simp_all
  next hA hB =>
    rintro (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩) _
    · exact absurd rfl (hA w h1 h2 h3)
    · exact absurd rfl (hB w h1 h2 h3)

theorem devN (cs : List Char) (h3 : (cs.takeWhile (· != '.')).length ≠ 3)
    (h4 : (cs.takeWhile (· != '.')).length ≠ 4) : ConLeche.deviceName cs = false := by
  unfold ConLeche.deviceName
  rw [← List.length_map (f := Char.toUpper)] at h3 h4
  generalize (cs.takeWhile (· != '.')).map Char.toUpper = l at *
  split <;> simp_all

/-- The code points as characters. -/
abbrev chars (cs : alloc.vec.Vec Std.U32) : List Char := cs.val.map fun c => Char.ofNat c.val

theorem chars_takeWhile (cs : alloc.vec.Vec Std.U32) :
    (chars cs).takeWhile (· != '.') =
      (cs.val.takeWhile (fun c => c.val != 46)).map fun c => Char.ofNat c.val := by
  rw [List.takeWhile_map]
  congr 2
  funext c
  exact ofNat_ne_dot c.val

theorem device_name_eq {cs : alloc.vec.Vec Std.U32} {b : Bool}
    (h : frontend.paths.device_name cs = ok b) : b = ConLeche.deviceName (chars cs) := by
  unfold frontend.paths.device_name at h
  simp only [ConRon.Refine.bind_eq_ok_iff] at h
  obtain ⟨n, hn, h⟩ := h
  have hnv := dev_loop cs _ 0#usize n rfl hn
  have htw := chars_takeWhile cs
  obtain ⟨rest, hrest⟩ := List.takeWhile_prefix (fun c : Std.U32 => c.val != 46) (l := cs.val)
  simp at hnv
  generalize cs.val.takeWhile (fun c => c.val != 46) = L at *
  by_cases h3 : n = 3#usize
  · rw [ite_eq_left h3] at h
    have hL : L.length = 3 := by scalar_tac
    rcases L with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | ⟨_, _⟩⟩⟩⟩ <;> simp at hL
    simp only [ConRon.Refine.bind_eq_ok_iff, index_iff] at h
    obtain ⟨i0, hi0, a, hua, i1, hi1, b', hub, i2, hi2, c, huc, h⟩ := h
    rw [← hrest] at hi0 hi1 hi2
    simp at hi0 hi1 hi2
    subst hi0 hi1 hi2
    have hr : b = true ↔ (a.val = 67 ∧ b'.val = 79 ∧ c.val = 78 ∨ a.val = 80 ∧ b'.val = 82 ∧ c.val = 78 ∨
        a.val = 65 ∧ b'.val = 85 ∧ c.val = 88 ∨ a.val = 78 ∧ b'.val = 85 ∧ c.val = 76) := by
      rcases (show a.val = 67 ∨ a.val = 80 ∨ a.val = 65 ∨ a.val = 78 ∨
          (a.val ≠ 67 ∧ a.val ≠ 80 ∧ a.val ≠ 65 ∧ a.val ≠ 78) by omega) with ha | ha | ha | ha | ha
      all_goals
        first
        | (have ha' : a = 67#u32 := by scalar_tac)
        | (have ha' : a = 80#u32 := by scalar_tac)
        | (have ha' : a = 65#u32 := by scalar_tac)
        | (have ha' : a = 78#u32 := by scalar_tac)
        | (have ha' : a ≠ 67#u32 ∧ a ≠ 80#u32 ∧ a ≠ 65#u32 ∧ a ≠ 78#u32 := by
             refine ⟨?_, ?_, ?_, ?_⟩ <;> scalar_tac)
      · simp [ha'] at h
        split_ifs at h <;> (have := Result.ok_injective h; subst this) <;> simp_all
      · simp [ha'] at h
        split_ifs at h <;> (have := Result.ok_injective h; subst this) <;> simp_all
      · simp [ha'] at h
        split_ifs at h <;> (have := Result.ok_injective h; subst this) <;> simp_all
      · simp [ha'] at h
        split_ifs at h <;> (have := Result.ok_injective h; subst this) <;> simp_all
        scalar_tac
      · simp [ha'] at h
        subst h; simp only [Bool.false_eq_true, false_iff]; omega
    have hd := dev3 (chars cs) _ _ _ (by rw [htw]; rfl)
    apply Bool.eq_iff_iff.mpr
    rw [hd]
    have e0 := to_upper_ok hua; have e1 := to_upper_ok hub; have e2 := to_upper_ok huc
    simp only [char_eq_iff, toUpper_toNat]
    simp
    simp (disch := omega) only [upc_eq]
    rw [hr, e0, e1, e2]
  rw [ite_eq_right h3] at h
  by_cases h4 : n = 4#usize
  · rw [ite_eq_left h4] at h
    have hL : L.length = 4 := by scalar_tac
    rcases L with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, _ | ⟨_, _⟩⟩⟩⟩⟩ <;> simp at hL
    simp only [ConRon.Refine.bind_eq_ok_iff, index_iff] at h
    obtain ⟨i0, hi0, a, hua, i1, hi1, b', hub, i2, hi2, c, huc, i3, hi3, d, hud, h⟩ := h
    rw [← hrest] at hi0 hi1 hi2 hi3
    simp at hi0 hi1 hi2 hi3
    subst hi0 hi1 hi2 hi3
    have hr : b = true ↔ ((a.val = 67 ∧ b'.val = 79 ∧ c.val = 77 ∨ a.val = 76 ∧ b'.val = 80 ∧
        c.val = 84) ∧ 49 ≤ d.val ∧ d.val ≤ 57) := by
      rcases (show a.val = 67 ∨ a.val = 76 ∨ (a.val ≠ 67 ∧ a.val ≠ 76) by omega) with ha | ha | ha
      all_goals
        first
        | (have ha' : a = 67#u32 := by scalar_tac)
        | (have ha' : a = 76#u32 := by scalar_tac)
        | (have ha' : a ≠ 67#u32 ∧ a ≠ 76#u32 := by
             refine ⟨?_, ?_⟩ <;> scalar_tac)
      · simp [ha'] at h
        split_ifs at h <;> (have := Result.ok_injective h; subst this) <;> simp_all
      · simp [ha'] at h
        split_ifs at h <;> (have := Result.ok_injective h; subst this) <;> simp_all
      · simp [ha'] at h
        subst h; simp only [Bool.false_eq_true, false_iff]; omega
    have hd := dev4 (chars cs) _ _ _ _ (by rw [htw]; rfl)
    apply Bool.eq_iff_iff.mpr
    rw [hd]
    have e0 := to_upper_ok hua; have e1 := to_upper_ok hub; have e2 := to_upper_ok huc
    have e3 := to_upper_ok hud
    simp only [char_eq_iff, char_le_iff, toUpper_toNat]
    simp
    simp (disch := omega) only [upc_eq, upc_rng]
    rw [hr, e0, e1, e2, e3]
  · rw [ite_eq_right h4] at h
    have := Result.ok_injective h; subst this
    rw [devN _ (by rw [htw]; simp; scalar_tac) (by rw [htw]; simp; scalar_tac)]

/-! ## `safe_name` and `safe_comp` -/

theorem all_name_chars_eq {cs : alloc.vec.Vec Std.U32} {b : Bool}
    (h : frontend.paths.all_name_chars cs = ok b) : b = (chars cs).all ConLeche.nameChar := by
  have := all_loop cs _ 0#usize b rfl h
  rw [Bool.eq_iff_iff, this]
  simp [List.all_map, nameChar_ofNat]

theorem ofNat_eq_dot (n : Nat) : Char.ofNat n = '.' ↔ n = 46 := by
  have h := toNat_ofNat n
  rw [char_eq_iff, h, show ('.').toNat = 46 from rfl]
  by_cases hv : n.isValidChar
  · rw [ite_eq_left hv]
  · rw [ite_eq_right hv]; simp only [Nat.isValidChar] at hv; omega

theorem safe_name_eq {v : alloc.vec.Vec Std.U32} {b : Bool}
    (h : frontend.paths.safe_name v = ok b) : b = ConLeche.safeName (ConRon.Refine.absString v) := by
  unfold frontend.paths.safe_name at h
  have hl := alloc.vec.Vec.len_val v
  simp only [ConLeche.safeName, ConRon.Refine.absString, String.toList_ofList]
  rw [show List.map (fun c => Char.ofNat c.val) v.val = chars v from rfl]
  simp only at h
  by_cases h1 : 1 ≤ v.val.length
  swap
  · rw [ite_eq_right (by scalar_tac)] at h
    have := Result.ok_injective h; subst this
    simp [h1]
  rw [ite_eq_left (by scalar_tac)] at h
  by_cases h2 : v.val.length ≤ 255
  swap
  · rw [ite_eq_right (by scalar_tac)] at h
    have := Result.ok_injective h; subst this
    simp [h2]
  rw [ite_eq_left (by scalar_tac)] at h
  simp only [ConRon.Refine.bind_eq_ok_iff] at h
  obtain ⟨ab, hab, h⟩ := h
  rw [← all_name_chars_eq hab]
  cases ab
  · simp only [Bool.false_eq_true, ↓reduceIte] at h
    have := Result.ok_injective h; subst this
    simp
  simp only [↓reduceIte, ConRon.Refine.bind_eq_ok_iff, index_iff] at h
  obtain ⟨i2, hi2, h⟩ := h
  have hhead : (chars v).head? = some (Char.ofNat i2.val) := by
    rw [List.head?_map, List.head?_eq_getElem?]
    simp only [Option.map_eq_some_iff]
    exact ⟨i2, by simpa using hi2, rfl⟩
  by_cases h3 : i2.val = 46
  · rw [ite_eq_right (by simp; scalar_tac)] at h
    have := Result.ok_injective h; subst this
    simp [hhead, h3]
  rw [ite_eq_left (by simp; scalar_tac)] at h
  simp only [ConRon.Refine.bind_eq_ok_iff, index_iff] at h
  obtain ⟨i4, hi4, i5, hi5, h⟩ := h
  have hi4v := sub_eq hi4
  have hlast : (chars v).getLast? = some (Char.ofNat i5.val) := by
    rw [List.getLast?_map, List.getLast?_eq_getElem?]
    rw [hi4v, hl] at hi5
    simp only [Option.map_eq_some_iff]
    exact ⟨i5, by simpa using hi5, rfl⟩
  by_cases h5 : i5.val = 46
  · rw [ite_eq_right (by simp; scalar_tac)] at h
    have := Result.ok_injective h; subst this
    simp [hhead, hlast, h5]
  rw [ite_eq_left (by simp; scalar_tac)] at h
  simp only [ConRon.Refine.bind_eq_ok_iff] at h
  obtain ⟨b1, hb1, h⟩ := h
  have := Result.ok_injective h; subst this
  rw [← device_name_eq hb1]
  simp [hhead, hlast, ofNat_eq_dot, h3, h5, h1, h2]

theorem safe_comp_eq' {v : alloc.vec.Vec Std.U32} {b : Bool}
    (h : frontend.paths.safe_comp v = ok b) : b = ConLeche.safeComp (ConRon.Refine.absString v) := by
  unfold frontend.paths.safe_comp at h
  simp only [ConRon.Refine.bind_eq_ok_iff] at h
  obtain ⟨b0, hb0, h⟩ := h
  have hl := alloc.vec.Vec.len_val v
  rw [ConLeche.safeComp, ← safe_name_eq hb0]
  simp only [ConRon.Refine.absString, String.toList_ofList, List.length_map]
  cases b0
  · simp only [Bool.false_eq_true, ↓reduceIte] at h
    have := Result.ok_injective h; subst this
    simp
  · simp only [↓reduceIte] at h
    have := Result.ok_injective h; subst this
    simp only [Bool.true_and, decide_eq_decide]
    scalar_tac

theorem safe_mod_pre_eq' : ∀ {n : kernel.name.Name} {b : Bool},
    frontend.olean.header.safe_mod_pre n = ok b →
      b = ConLeche.Frontend.Olean.safeModPre (ConRon.Refine.absName n)
  | .mk (.mk _ .Anonymous), b, h => by
    rw [frontend.olean.header.safe_mod_pre.eq_def] at h
    simp [alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref, kernel.name.NameNode.kind] at h
    subst h
    simp [ConLeche.Frontend.Olean.safeModPre]
  | .mk (.mk _ (.Str p s)), b, h => by
    rw [frontend.olean.header.safe_mod_pre.eq_def] at h
    simp only [alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref, kernel.name.NameNode.kind,
      ConRon.Refine.bind_eq_ok_iff] at h
    obtain ⟨y, hy, h⟩ := h
    have := Result.ok_injective hy; subst this
    change (do
      let b ← frontend.olean.header.safe_mod_pre p
      if b = true then frontend.paths.safe_comp s else ok false) = ok b at h
    simp only [ConRon.Refine.bind_eq_ok_iff] at h
    obtain ⟨b0, hb0, h⟩ := h
    simp only [ConRon.Refine.absName_mk, ConRon.Refine.absNameKind,
      ConLeche.Frontend.Olean.safeModPre, ← safe_mod_pre_eq' hb0]
    cases b0
    · simp only [Bool.false_eq_true, ↓reduceIte] at h
      have := Result.ok_injective h; subst this
      simp
    · simp only [↓reduceIte] at h
      rw [← safe_comp_eq' h, Bool.true_and]
  | .mk (.mk _ (.Num p m)), b, h => by
    rw [frontend.olean.header.safe_mod_pre.eq_def] at h
    simp [alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref, kernel.name.NameNode.kind] at h
    subst h
    simp [ConLeche.Frontend.Olean.safeModPre]

end ConRon.Refine2.Frontend.Paths

namespace ConRon.Refine2.Frontend

/-- `paths::safe_comp` is `ConLeche.safeComp` on the code points' string (any code points: an
invalid one is `'\0'` on the Lean side and outside every ASCII range on the Rust side). -/
theorem safe_comp_eq {v : alloc.vec.Vec Std.U32} {b : Bool}
    (h : frontend.paths.safe_comp v = ok b) : b = ConLeche.safeComp (ConRon.Refine.absString v) :=
  Paths.safe_comp_eq' h

/-- `header::safe_mod_pre` is `Olean.safeModPre` on the abstracted name. -/
theorem safe_mod_pre_eq {n : kernel.name.Name} {b : Bool}
    (h : frontend.olean.header.safe_mod_pre n = ok b) :
    b = ConLeche.Frontend.Olean.safeModPre (ConRon.Refine.absName n) :=
  Paths.safe_mod_pre_eq' h

/-- `header::safe_mod_name` is `Olean.safeModName` on the abstracted name. -/
theorem safe_mod_name_eq {n : kernel.name.Name} {b : Bool}
    (h : frontend.olean.header.safe_mod_name n = ok b) :
    b = ConLeche.Frontend.Olean.safeModName (ConRon.Refine.absName n) := by
  obtain ⟨⟨_, k⟩⟩ := n
  unfold frontend.olean.header.safe_mod_name at h
  simp only [alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref, kernel.name.NameNode.kind,
    ConRon.Refine.bind_eq_ok_iff] at h
  obtain ⟨y, hy, h⟩ := h
  have := Result.ok_injective hy; subst this
  cases k with
  | Anonymous =>
    change ok false = ok b at h
    have := Result.ok_injective h; subst this
    simp [ConLeche.Frontend.Olean.safeModName]
  | Num p m =>
    change ok false = ok b at h
    have := Result.ok_injective h; subst this
    simp [ConLeche.Frontend.Olean.safeModName]
  | Str p s =>
    change (do
      let b ← frontend.olean.header.safe_mod_pre p
      if b = true then frontend.paths.safe_comp s else ok false) = ok b at h
    simp only [ConRon.Refine.bind_eq_ok_iff] at h
    obtain ⟨b0, hb0, h⟩ := h
    simp only [ConRon.Refine.absName_mk, ConRon.Refine.absNameKind,
      ConLeche.Frontend.Olean.safeModName, ← safe_mod_pre_eq hb0]
    cases b0
    · simp only [Bool.false_eq_true, ↓reduceIte] at h
      have := Result.ok_injective h; subst this
      simp
    · simp only [↓reduceIte] at h
      rw [← safe_comp_eq h, Bool.true_and]

end ConRon.Refine2.Frontend
