import ConRon.Refine2.Frontend.Scan.Kit

open Aeneas Aeneas.Std Result
open ConRon.Generated

namespace ConRon.Refine2.Frontend.Total

open frontend.scan_scanner

/-- The finishing step after `step*`: arithmetic over the posts. -/
macro "tfin" : tactic => `(tactic| first
  | omega
  | scalar_tac
  | (simp_all; done)
  | (simp_all; omega)
  | (simp_all; scalar_tac))

/-- The decimal digits of `b` on `[i, e)` (inside the slice). -/
def Digits (b : Slice Std.U8) (i e : Nat) : Prop :=
  ∀ k, i ≤ k → k < e → 48 ≤ (b.val[k]!).val ∧ (b.val[k]!).val ≤ 57

@[step] theorem byte_at_spec (b : Slice Std.U8) (i : Std.Usize) :
    byte_at b i ⦃ c => (i.val < b.val.length → c = b.val[i.val]!) ∧
      (b.val.length ≤ i.val → c = 0#u8) ⦄ := by
  unfold byte_at
  step*
  all_goals (refine ⟨fun _ => ?_, fun _ => ?_⟩) <;> first | (simp_all [getElem!_pos]; done) | scalar_tac

@[step] theorem is_ws_spec (c : Std.U8) : is_ws c ⦃ _ => True ⦄ := by
  unfold is_ws; step*

@[step] theorem is_digit_spec (c : Std.U8) :
    is_digit c ⦃ r => r = true → 48 ≤ c.val ∧ c.val ≤ 57 ⦄ := by
  unfold is_digit; step*

@[step] theorem skip_ws_loop_spec (b : Slice Std.U8) (i : Std.Usize) :
    skip_ws_loop b i ⦃ r => i.val ≤ r.val ∧ r.val ≤ max i.val b.val.length ⦄ := by
  unfold skip_ws_loop
  step* <;> tfin
termination_by b.val.length - i.val
decreasing_by scalar_decr_tac

@[step] theorem skip_ws_spec (b : Slice Std.U8) (i : Std.Usize) :
    skip_ws b i ⦃ r => i.val ≤ r.val ∧ r.val ≤ max i.val b.val.length ⦄ :=
  skip_ws_loop_spec b i

theorem Digits.nil (b : Slice Std.U8) (i : Nat) : Digits b i i := by
  intro k h1 h2; omega

theorem Digits.cons {b : Slice Std.U8} {i e : Nat} (hi : i < b.val.length)
    (hd : 48 ≤ (b.val[i]).val ∧ (b.val[i]).val ≤ 57) (h : Digits b (i + 1) e) : Digits b i e := by
  intro k h1 h2
  by_cases hk : k = i
  · subst hk; rw [getElem!_pos b.val k hi]; exact hd
  · exact h k (by omega) h2

theorem Digits.mono {b : Slice Std.U8} {k k' e : Nat} (h : Digits b k e) (hk : k ≤ k') :
    Digits b k' e :=
  fun j h1 h2 => h j (by omega) h2

theorem Digits.get {b : Slice Std.U8} {k e : Nat} (h : Digits b k e) (hk : k < e)
    (hl : k < b.val.length) : 48 ≤ (b.val[k]).val ∧ (b.val[k]).val ≤ 57 := by
  have := h k (le_refl _) hk
  rwa [getElem!_pos b.val k hl] at this

/-- The discharger for a digit run's facts. -/
macro "dtac" : tactic => `(tactic| first
  | exact Digits.mono ‹_› (by scalar_tac)
  | (subst_vars
     have := (Digits.get ‹Digits _ _ _› (by scalar_tac) (by scalar_tac)).1
     scalar_tac))

@[step] theorem skip_digits_loop_spec (b : Slice Std.U8) (i : Std.Usize) :
    skip_digits_loop b i ⦃ r => i.val ≤ r.val ∧ r.val ≤ max i.val b.val.length ∧
      Digits b i.val r.val ⦄ := by
  unfold skip_digits_loop
  step*
  · refine ⟨by tfin, by tfin, Digits.cons (by scalar_tac) ?_ (by rw [← i3_post]; exact r_post2)⟩
    rw [← i2_post]; exact b1_post (by assumption)
  all_goals exact ⟨by tfin, by tfin, Digits.nil _ _⟩
termination_by b.val.length - i.val
decreasing_by scalar_decr_tac

@[step] theorem skip_digits_spec (b : Slice Std.U8) (i : Std.Usize) :
    skip_digits b i ⦃ r => i.val ≤ r.val ∧ r.val ≤ max i.val b.val.length ∧
      Digits b i.val r.val ⦄ :=
  skip_digits_loop_spec b i

@[step] theorem str_close_loop_spec (b : Slice Std.U8) (j : Std.Usize) :
    str_close_loop b j ⦃ r => r.val = 0 ∨ (j.val ≤ r.val ∧ r.val < b.val.length) ⦄ := by
  unfold str_close_loop
  step*
termination_by b.val.length - j.val
decreasing_by all_goals scalar_decr_tac

@[step] theorem str_close_spec (b : Slice Std.U8) (j : Std.Usize) :
    str_close b j ⦃ r => r.val = 0 ∨ (j.val ≤ r.val ∧ r.val < b.val.length) ⦄ :=
  str_close_loop_spec b j

@[step] theorem key_end_loop_spec (b : Slice Std.U8) (j : Std.Usize) :
    key_end_loop b j ⦃ r => r.val = 0 ∨ (j.val ≤ r.val ∧ r.val < b.val.length) ⦄ := by
  unfold key_end_loop
  step*
termination_by b.val.length - j.val
decreasing_by all_goals scalar_decr_tac

@[step] theorem key_end_spec (b : Slice Std.U8) (j : Std.Usize) :
    key_end b j ⦃ r => r.val = 0 ∨ (j.val ≤ r.val ∧ r.val < b.val.length) ⦄ :=
  key_end_loop_spec b j

@[step] theorem err_spec {T : Type} (o : Std.Usize) (w : frontend.scan_records.ErrTag) :
    err T o w ⦃ r => r = .Err { offset := o, what := w } ⦄ := by
  unfold err; step*

/-- No byte of a literal is `0`: what keeps a compare from running off the line. -/
def NZ (lit : Slice Std.U8) : Prop := ∀ x ∈ lit.val, x ≠ 0#u8

@[step] theorem match_lit_loop_spec (b : Slice Std.U8) (i : Std.Usize) (lit : Slice Std.U8)
    (n k : Std.Usize) (hn : n.val = lit.val.length) (hk : k.val ≤ n.val)
    (hik : i.val + k.val ≤ b.val.length) (hnz : NZ lit) :
    match_lit_loop b i lit n k ⦃ r => r = true → i.val + n.val ≤ b.val.length ⦄ := by
  unfold match_lit_loop
  step*
  case hik =>
    have h3 := hnz i3 (by rw [i3_post]; exact List.getElem_mem _)
    have heq : i2 = i3 := by have := ‹¬(i2 != i3) = true›; simp at this; scalar_tac
    by_contra hc
    exact h3 (by rw [← heq]; exact i2_post1 (by omega))
termination_by n.val - k.val
decreasing_by all_goals scalar_decr_tac

@[step] theorem match_lit_spec (b : Slice Std.U8) (i : Std.Usize) (lit : Slice Std.U8)
    (hi : i.val ≤ b.val.length) (hnz : NZ lit) :
    match_lit b i lit ⦃ r => r = true → i.val + lit.val.length ≤ b.val.length ⦄ := by
  unfold match_lit
  step*

/-- A literal's bytes, as `NZ` reads them. -/
theorem nz_of {n : Std.Usize} {S : Std.Array Std.U8 n} (h : S.val.all (· != 0#u8) = true) :
    NZ (Array.to_slice S) := by
  intro x hx
  have hx' : x ∈ S.val := by simpa using hx
  have := List.all_eq_true.mp h x hx'
  simpa using this

/-- The discharger for a literal's `NZ`. -/
macro "nzt" : tactic => `(tactic| (subst_vars; apply nz_of; simp [global_simps]))

@[step] theorem scan_bool_spec (b : Slice Std.U8) (i : Std.Usize) (hi : i.val ≤ b.val.length) :
    scan_bool b i ⦃ r => ∀ x e, r = .Ok (x, e) → i.val < e.val ∧ e.val ≤ b.val.length ⦄ := by
  unfold scan_bool
  step* by nzt

@[step] theorem int_end_spec (b : Slice Std.U8) (i : Std.Usize) :
    int_end b i ⦃ r => r = i ∨ (i.val < r.val ∧ r.val ≤ b.val.length ∧ Digits b i.val r.val) ⦄ := by
  unfold int_end
  step*
  right; refine ⟨by scalar_tac, by scalar_tac, by assumption⟩

@[step] theorem number_end_spec (b : Slice Std.U8) (i : Std.Usize) :
    number_end b i ⦃ r => r = i ∨ (i.val < r.val ∧ r.val ≤ b.val.length) ⦄ := by
  unfold number_end
  step*

@[step] theorem num_end_spec (b : Slice Std.U8) (i : Std.Usize) :
    num_end b i ⦃ r => r = i ∨ (i.val < r.val ∧ r.val ≤ b.val.length ∧
      (Digits b i.val r.val ∨ (r.val = i.val + 2 ∧ b.val[i.val]! = 45#u8))) ⦄ := by
  unfold num_end
  step*

@[step] theorem read_nat_at_loop1_spec (b : Slice Std.U8) (i e : Std.Usize) (acc : Std.U64)
    (k : Std.Usize) (hd : Digits b k.val e.val) :
    read_nat_at_loop1 b i e acc k ⦃ _ => True ⦄ := by
  unfold read_nat_at_loop1
  step* by dtac
termination_by b.val.length - k.val
decreasing_by all_goals scalar_decr_tac

@[step] theorem read_nat_at_loop0_spec (b : Slice Std.U8) (i e : Std.Usize) (acc : Std.U64)
    (k : Std.Usize) (hd : Digits b k.val e.val) :
    read_nat_at_loop0 b i e acc k ⦃ _ => True ⦄ := by
  unfold read_nat_at_loop0
  step* by dtac
termination_by b.val.length - k.val
decreasing_by all_goals scalar_decr_tac

@[step] theorem read_nat_at_spec (b : Slice Std.U8) (i e : Std.Usize)
    (hL : b.val.length + 2 ≤ Usize.max) (hi : i.val < b.val.length)
    (hd : Digits b i.val e.val ∨ (e.val = i.val + 2 ∧ b.val[i.val]! = 45#u8)) :
    read_nat_at b i e ⦃ _ => True ⦄ := by
  unfold read_nat_at
  step*

@[step] theorem prog_spec (ks e : Std.Usize) : prog ks e ⦃ r => r = true → ks.val < e.val ⦄ := by
  unfold prog; step*

@[step] theorem dup_spec (seen bit : Std.U32) : dup seen bit ⦃ _ => True ⦄ := by
  unfold dup; step*

@[step] theorem slot_nat_spec (b : Slice Std.U8) (ks v : Std.Usize)
    (hL : b.val.length + 2 ≤ Usize.max) :
    slot_nat b ks v ⦃ r => ∀ x e, r = .Ok (x, e) → ks.val < e.val ∧ e.val ≤ b.val.length ⦄ := by
  unfold slot_nat
  step*

end ConRon.Refine2.Frontend.Total
