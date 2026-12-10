/-
# `ConRon.Refine2.Frontend.Scan.Total` — the line scanner is total

**Task #197.**  `Scan/Line.lean`'s `scan_line_fwd_refines` is partial
correctness: *if* the extracted `scan_line_fwd` returns `ok o`, then `o` is
con-leche's `scanLineFwd` on the same bytes.  This file proves that it always
returns `ok` — no index out of bounds, no arithmetic overflow, no `unwrap`, no
divergence — on any bytes from any position, so the port agrees with
con-leche on every line:

    theorem scan_line_fwd_total (b : Slice Std.U8) (i : Std.Usize)
        (hL : b.val.length + 2 ≤ Usize.max) :
        ∃ o, frontend.scan_scanner.scan_line_fwd b i = ok o
    theorem scan_line_fwd_agrees (b : Slice Std.U8) (i : Std.Usize)
        (hL : b.val.length + 2 ≤ Usize.max) :
        ∃ o, frontend.scan_scanner.scan_line_fwd b i = ok o ∧
          ScanSim absLineRec o (ConLeche.Frontend.scanLineFwd (absBytes b) (absPos i))

**The side condition** is the one place the model can fail on a crafted
buffer: the UTF-8 decoder tests `n <= k + 3` at a four-byte lead byte, with
`k < n ≤ b.len()`, so a lead byte in the last position of a slice of
`Usize.max - 1` or `Usize.max` bytes overflows.  A Rust slice holds at most
`isize::MAX` bytes, so no real buffer reaches it.  Nothing else needs it
beyond what follows from it: every other addition is behind a byte test that
put its operand inside the slice.

**How.**  One Aeneas total-correctness triple per extracted function, in the
order of `scan_scanner.rs`, registered `@[step]` and proved by `step*`:
`f args ⦃ r => post ⦄`, where `post` is what a caller's arithmetic needs —
positions stay inside the slice and move forward (`ResOk`), an accumulator is
no longer than the bytes it was read from (so a `push` cannot reach
`Usize.max`), a literal compare that matched lies inside the slice (`NZ`: no
literal holds a `0`, `byte_at`'s answer past the end), a number delimiter's
run is digits (`Digits`, for `read_nat_at`'s `b[k] - 48`).  A loop's triple is
recursive, with the measure `b.len() - i` (the header's skipper:
`b.len() + 1 - i`) — the same as `skip_ws_loop_refines`'s fuel — and the
measure drops because every recursive call is at a later position: the
`prog` guards of the slot loops, the byte a list loop consumed.  The six JSON
skippers are one loop since this task (`Scan/Str.lean`'s
`skip_value_refines`), so their triple is one too.

## `sorry` count in this file: 0
-/
import ConRon.Refine2.Frontend.Scan.Kit
import ConRon.Refine2.Frontend.Scan.Line

open Aeneas Aeneas.Std Result
open ConRon.Generated

namespace ConRon.Refine2.Frontend.Total

open frontend.scan_scanner

/-- The finishing step after `step*`: arithmetic over the posts. -/
local macro "tfin" : tactic => `(tactic| first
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
  (refine ⟨fun _ => ?_, fun _ => ?_⟩) <;> first | (simp_all [getElem!_pos]; done) | scalar_tac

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
local macro "dtac" : tactic => `(tactic| first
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
decreasing_by scalar_decr_tac

@[step] theorem key_end_spec (b : Slice Std.U8) (j : Std.Usize) :
    key_end b j ⦃ r => r.val = 0 ∨ (j.val ≤ r.val ∧ r.val < b.val.length) ⦄ :=
  key_end_loop_spec b j

@[step] theorem err_spec {T : Type} (o : Std.Usize) (w : frontend.scan_records.ErrTag) :
    err T o w ⦃ r => r = .Err { offset := o, what := w } ⦄ := by
  unfold err; step*

theorem vec_deref_val {T : Type} (v : alloc.vec.Vec T) :
    (alloc.vec.Vec.deref v).val = v.val := Slice.from_val _ _

attribute [local scalar_tac_simps] vec_deref_val

/-- The finishing step for an accumulator's length after a `push`. -/
local macro "ltac" : tactic => `(tactic| first
  | (simp_all only [List.length_append, List.length_cons, List.length_nil]; done)
  | (simp_all only [List.length_append, List.length_cons, List.length_nil]; scalar_tac))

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
decreasing_by scalar_decr_tac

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
local macro "nzt" : tactic => `(tactic| (subst_vars; apply nz_of; simp [global_simps]))

/-- A loop's measure drops: the posts of what it called, instantiated. -/
local macro "decr" : tactic => `(tactic| first | scalar_decr_tac | grind)

open Lean Elab Tactic Meta in
/-- Case on the first pair-typed local (`let (x, e) := p` waits on `p`). -/
local elab "split_pair" : tactic => do
  let g ← getMainGoal
  g.withContext do
    for d in ← getLCtx do
      if d.isImplementationDetail then continue
      let ty ← instantiateMVars d.type
      if ty.isAppOfArity ``Prod 2 then
        let gs ← g.cases d.fvarId
        replaceMainGoal (gs.map (·.mvarId)).toList
        return
    throwError "split_pair: no pair-typed local"

/-- `step*`, then into the pairs a callee returned (`let (x, e) := p`), and on. -/
local macro "sstep" : tactic =>
  `(tactic| ((step* by nzt); all_goals (repeat' (first | (split_pair; (step* by nzt)) | (split; (try simp only [bind_ok]); (step* by nzt)) | (simp only [bind_ok]; (step* by nzt))))))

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
decreasing_by scalar_decr_tac

@[step] theorem read_nat_at_loop0_spec (b : Slice Std.U8) (i e : Std.Usize) (acc : Std.U64)
    (k : Std.Usize) (hd : Digits b k.val e.val) :
    read_nat_at_loop0 b i e acc k ⦃ _ => True ⦄ := by
  unfold read_nat_at_loop0
  step* by dtac
termination_by b.val.length - k.val
decreasing_by scalar_decr_tac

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

@[step] theorem has_escape_loop_spec (b : Slice Std.U8) (e j : Std.Usize) :
    has_escape_loop b e j ⦃ _ => True ⦄ := by
  unfold has_escape_loop
  step*
termination_by b.val.length - j.val
decreasing_by scalar_decr_tac

@[step] theorem has_escape_spec (b : Slice Std.U8) (j e : Std.Usize) :
    has_escape b j e ⦃ _ => True ⦄ :=
  has_escape_loop_spec b e j

@[step] theorem run_end_loop_spec (b : Slice Std.U8) (j : Std.Usize) :
    run_end_loop b j ⦃ r => j.val ≤ r.val ∧ r.val ≤ max j.val b.val.length ⦄ := by
  unfold run_end_loop
  step* <;> tfin
termination_by b.val.length - j.val
decreasing_by scalar_decr_tac

@[step] theorem run_end_spec (b : Slice Std.U8) (j : Std.Usize) :
    run_end b j ⦃ r => j.val ≤ r.val ∧ r.val ≤ max j.val b.val.length ⦄ :=
  run_end_loop_spec b j

@[step] theorem hex_val_spec (c : Std.U8) :
    hex_val c ⦃ r => ∀ x, r = some x → x.val < 16 ∧ c ≠ 0#u8 ⦄ := by
  unfold hex_val
  step*

@[step] theorem esc_char_spec (c : Std.U8) :
    esc_char c ⦃ r => ∀ x, r = some x → c ≠ 0#u8 ⦄ := by
  unfold esc_char
  step*

@[step] theorem hex4_spec (b : Slice Std.U8) (j : Std.Usize) :
    hex4 b j ⦃ r => ∀ u, r = some u → u.val < 65536 ∧ j.val + 4 ≤ b.val.length ⦄ := by
  unfold hex4
  step*

-- the four UTF-8 widths are four long arms of bit arithmetic, each with its
-- own pushes and bounds: `step*` walks them all in one go
set_option maxHeartbeats 2000000 in
@[step] theorem utf8_decode_onto_loop_spec (b : Slice Std.U8) (n : Std.Usize)
    (out : alloc.vec.Vec Std.U32) (k : Std.Usize)
    (hL : b.val.length + 2 ≤ Usize.max) (hn : n.val ≤ b.val.length) (hk : k.val ≤ n.val)
    (ho : out.val.length ≤ k.val) :
    utf8_decode_onto_loop b n out k ⦃ r => ∀ s, r = some s → s.val.length ≤ n.val ⦄ := by
  unfold utf8_decode_onto_loop
  step* <;> ltac
termination_by n.val - k.val
decreasing_by all_goals scalar_decr_tac

@[step] theorem utf8_decode_onto_spec (b : Slice Std.U8) (j e : Std.Usize)
    (out : alloc.vec.Vec Std.U32)
    (hL : b.val.length + 2 ≤ Usize.max) (hj : j.val ≤ e.val) (hjl : j.val ≤ b.val.length)
    (ho : out.val.length ≤ j.val) :
    utf8_decode_onto b j e out ⦃ r => ∀ s, r = some s →
      s.val.length ≤ e.val ∧ s.val.length ≤ b.val.length ⦄ := by
  unfold utf8_decode_onto
  by_cases h : e < Slice.len b <;> simp only [h, ↓reduceIte, bind_ok] <;> step*

@[step] theorem utf8_decode_spec (b : Slice Std.U8) (j e : Std.Usize)
    (hL : b.val.length + 2 ≤ Usize.max) (hj : j.val ≤ e.val) (hjl : j.val ≤ b.val.length) :
    utf8_decode b j e ⦃ r => ∀ s, r = some s →
      s.val.length ≤ e.val ∧ s.val.length ≤ b.val.length ⦄ := by
  unfold utf8_decode
  step*

@[step] theorem unescape_go_loop_spec (b : Slice Std.U8) (acc : alloc.vec.Vec Std.U32)
    (j : Std.Usize) (hL : b.val.length + 2 ≤ Usize.max) (hj : j.val ≤ b.val.length)
    (ha : acc.val.length ≤ j.val) :
    unescape_go_loop b acc j ⦃ r => ∀ s, r = .Ok s → s.val.length ≤ b.val.length ⦄ := by
  unfold unescape_go_loop
  step* <;> ltac
termination_by b.val.length - j.val
decreasing_by all_goals scalar_decr_tac

@[step] theorem unescape_go_spec (b : Slice Std.U8) (j : Std.Usize) (acc : alloc.vec.Vec Std.U32)
    (hL : b.val.length + 2 ≤ Usize.max) (hj : j.val ≤ b.val.length)
    (ha : acc.val.length ≤ j.val) :
    unescape_go b j acc ⦃ r => ∀ s, r = .Ok s → s.val.length ≤ b.val.length ⦄ :=
  unescape_go_loop_spec b acc j hL hj ha

@[step] theorem scan_string_spec (b : Slice Std.U8) (i : Std.Usize)
    (hL : b.val.length + 2 ≤ Usize.max) :
    scan_string b i ⦃ r => ∀ s e, r = .Ok (s, e) →
      i.val < e.val ∧ e.val ≤ b.val.length ∧ s.val.length ≤ b.val.length ⦄ := by
  unfold scan_string
  step* <;> tfin

@[step] theorem decimal_digits_loop_spec (s : Slice Std.U32) (n : Std.Usize)
    (out : alloc.vec.Vec Std.U8) (k : Std.Usize) (hn : n.val = s.val.length)
    (ho : out.val.length ≤ k.val) :
    decimal_digits_loop s n out k ⦃ _ => True ⦄ := by
  unfold decimal_digits_loop
  step*
  ltac
termination_by n.val - k.val
decreasing_by scalar_decr_tac

@[step] theorem decimal_digits_spec (s : Slice Std.U32) : decimal_digits s ⦃ _ => True ⦄ := by
  unfold decimal_digits
  step*

@[step] theorem code_points_eq_loop_spec (s : Slice Std.U32) (lit : Slice Std.U8)
    (n k : Std.Usize) (hn : n.val = lit.val.length) (hs : s.val.length = lit.val.length) :
    code_points_eq_loop s lit n k ⦃ _ => True ⦄ := by
  unfold code_points_eq_loop
  step*
termination_by n.val - k.val
decreasing_by scalar_decr_tac

@[step] theorem code_points_eq_spec (s : Slice Std.U32) (lit : Slice Std.U8) :
    code_points_eq s lit ⦃ _ => True ⦄ := by
  unfold code_points_eq
  step*

@[step] theorem binder_info_of_string_spec (s : Slice Std.U32) :
    binder_info_of_string s ⦃ _ => True ⦄ := by
  unfold binder_info_of_string
  step*

@[step] theorem hints_of_string_spec (s : Slice Std.U32) :
    hints_of_string s ⦃ _ => True ⦄ := by
  unfold hints_of_string
  step*

@[step] theorem scan_quoted_nat_spec (b : Slice Std.U8) (i : Std.Usize)
    (hL : b.val.length + 2 ≤ Usize.max) :
    scan_quoted_nat b i ⦃ r => ∀ x e, r = .Ok (x, e) →
      i.val < e.val ∧ e.val ≤ b.val.length ⦄ := by
  unfold scan_quoted_nat
  sstep

@[step] theorem hex_digit_value_spec (c : Std.U32) :
    hex_digit_value c ⦃ r => ∀ v, r = some v → v.val < 16 ⦄ := by
  unfold hex_digit_value
  step*

@[step] theorem hex_pairs_loop_spec (cs : Slice Std.U32) (i : Std.Usize)
    (r : alloc.vec.Vec Std.U8) (hc : cs.val.length + 1 ≤ Usize.max)
    (hi : i.val ≤ cs.val.length) (hr : r.val.length ≤ i.val) :
    hex_pairs_loop cs i r ⦃ _ => True ⦄ := by
  unfold hex_pairs_loop
  step*
  tfin
termination_by cs.val.length - i.val
decreasing_by scalar_decr_tac

@[step] theorem hex_value_spec (s : Slice Std.U32) (hs : s.val.length + 1 ≤ Usize.max) :
    hex_value s ⦃ _ => True ⦄ := by
  unfold hex_value hex_pairs
  step*

@[step] theorem scan_quoted_hex_spec (b : Slice Std.U8) (i : Std.Usize)
    (hL : b.val.length + 2 ≤ Usize.max) :
    scan_quoted_hex b i ⦃ r => ∀ x e, r = .Ok (x, e) →
      i.val < e.val ∧ e.val ≤ b.val.length ⦄ := by
  unfold scan_quoted_hex
  sstep

@[step] theorem scan_binder_info_spec (b : Slice Std.U8) (i : Std.Usize)
    (hL : b.val.length + 2 ≤ Usize.max) :
    scan_binder_info b i ⦃ r => ∀ x e, r = .Ok (x, e) →
      i.val < e.val ∧ e.val ≤ b.val.length ⦄ := by
  unfold scan_binder_info
  sstep

@[step] theorem key_at_spec (b : Slice Std.U8) (i kl : Std.Usize)
    (hi : i.val < b.val.length) :
    key_at b i kl ⦃ _ => True ⦄ := by
  unfold key_at
  step
  step
  -- the switch on the first byte is split by hand: `step*`'s own split of a
  -- `match` on `U8` literals does not finish
  split <;> (step* by nzt)

@[step] theorem key_code_spec (k : frontend.scan_scanner.Key) :
    frontend.scan_scanner.key_code k ⦃ _ => True ⦄ := by
  unfold frontend.scan_scanner.key_code
  cases k <;> step*

@[step] theorem key_beq_spec (a c : frontend.scan_scanner.Key) :
    frontend.scan_scanner.key_beq a c ⦃ _ => True ⦄ := by
  unfold frontend.scan_scanner.key_beq
  step*

@[step] theorem key_of_string_loop_spec (s : Slice Std.U32) (n : Std.Usize)
    (v : alloc.vec.Vec Std.U8) (k : Std.Usize) (hn : n.val = s.val.length)
    (hs : s.val.length + 2 ≤ Usize.max) (hv : v.val.length = k.val + 1) :
    frontend.scan_scanner.key_of_string_loop s n v k ⦃ _ => True ⦄ := by
  unfold frontend.scan_scanner.key_of_string_loop
  step*
  ltac
termination_by n.val - k.val
decreasing_by scalar_decr_tac

@[step] theorem key_of_string_spec (s : Slice Std.U32) (hs : s.val.length + 2 ≤ Usize.max) :
    frontend.scan_scanner.key_of_string s ⦃ _ => True ⦄ := by
  unfold frontend.scan_scanner.key_of_string
  step*

@[step] theorem key_of_member_spec (b : Slice Std.U8) (i ke : Std.Usize)
    (hL : b.val.length + 2 ≤ Usize.max) (hi : i.val < ke.val) (hke : ke.val < b.val.length) :
    key_of_member b i ke ⦃ _ => True ⦄ := by
  unfold key_of_member
  step*

@[step] theorem value_at_spec (b : Slice Std.U8) (i ke : Std.Usize)
    (hke : ke.val < b.val.length) :
    value_at b i ke ⦃ r => r = i ∨ (ke.val < r.val ∧ r.val ≤ b.val.length) ⦄ := by
  unfold value_at
  step*
  tfin

/-- A scanner's success ends after where it started, inside the slice. -/
abbrev ResOk {α : Type} (L : Nat) (i : Std.Usize)
    (r : core.result.Result (α × Std.Usize) frontend.scan_records.ScanErr) : Prop :=
  ∀ x e, r = .Ok (x, e) → i.val < e.val ∧ e.val ≤ L

@[step] theorem scan_nat_list_loop_loop_spec (b : Slice Std.U8) (i : Std.Usize)
    (acc : alloc.vec.Vec Std.U64) (w : Bool)
    (hL : b.val.length + 2 ≤ Usize.max) (ha : acc.val.length ≤ i.val) :
    scan_nat_list_loop_loop b i acc w ⦃ r => ResOk b.val.length i r ⦄ := by
  unfold scan_nat_list_loop_loop
  step* <;> ltac
termination_by b.val.length - i.val
decreasing_by all_goals scalar_decr_tac

@[step] theorem scan_nat_list_spec (b : Slice Std.U8) (i : Std.Usize)
    (hL : b.val.length + 2 ≤ Usize.max) :
    scan_nat_list b i ⦃ r => ResOk b.val.length i r ⦄ := by
  unfold scan_nat_list scan_nat_list_loop
  step*

@[step] theorem scan_hints_spec (b : Slice Std.U8) (i : Std.Usize)
    (hL : b.val.length + 2 ≤ Usize.max) :
    scan_hints b i ⦃ r => ResOk b.val.length i r ⦄ := by
  unfold scan_hints
  sstep

@[step] theorem skip_value_loop_spec (b : Slice Std.U8) (op : alloc.vec.Vec Bool)
    (i : Std.Usize) (mode : Std.U8)
    (hL : b.val.length + 2 ≤ Usize.max) (ho : op.val.length ≤ i.val) :
    skip_value_loop b op i mode ⦃ _ => True ⦄ := by
  unfold skip_value_loop
  sstep
  all_goals ltac
termination_by b.val.length + 1 - i.val
decreasing_by all_goals decr

@[step] theorem skip_value_spec (b : Slice Std.U8) (i : Std.Usize)
    (hL : b.val.length + 2 ≤ Usize.max) :
    skip_value b i ⦃ _ => True ⦄ := by
  unfold skip_value
  step*

@[step] theorem next_member_loop_spec (b : Slice Std.U8) (i : Std.Usize) (w : Bool)
    (hL : b.val.length + 2 ≤ Usize.max) :
    next_member_loop b i w ⦃ r =>
      (∀ ni nw, r = .Ok (.Close, ni, nw) → i.val ≤ ni.val ∧ ni.val < b.val.length) ∧
      (∀ k ks v ni nw, r = .Ok (.Key k ks v, ni, nw) →
        i.val ≤ ks.val ∧ ks.val < b.val.length ∧ v.val ≤ b.val.length) ⦄ := by
  unfold next_member_loop
  step* <;> grind
termination_by b.val.length - i.val
decreasing_by all_goals scalar_decr_tac

@[step] theorem next_member_spec (b : Slice Std.U8) (i : Std.Usize) (w : Bool)
    (hL : b.val.length + 2 ≤ Usize.max) :
    next_member b i w ⦃ r =>
      (∀ ni nw, r = .Ok (.Close, ni, nw) → i.val ≤ ni.val ∧ ni.val < b.val.length) ∧
      (∀ k ks v ni nw, r = .Ok (.Key k ks v, ni, nw) →
        i.val ≤ ks.val ∧ ks.val < b.val.length ∧ v.val ≤ b.val.length) ⦄ :=
  next_member_loop_spec b i w hL

-- a slot loop: one arm per key of the dialect (71), each closed by `grind`
set_option maxHeartbeats 1000000 in
@[step] theorem scan_str_name_loop_loop_spec (w : Bool) (b : Slice Std.U8) (i : Std.Usize)
    (seen : Std.U32) (pre : Std.U64) (st : alloc.vec.Vec Std.U32)
    (hL : b.val.length + 2 ≤ Usize.max) :
    scan_str_name_loop_loop w b i seen pre st ⦃ r => ResOk b.val.length i r ⦄ := by
  unfold scan_str_name_loop_loop
  sstep
termination_by b.val.length - i.val
decreasing_by all_goals decr

@[step] theorem scan_str_name_loop_spec (b : Slice Std.U8) (i : Std.Usize)
    (hL : b.val.length + 2 ≤ Usize.max) :
    scan_str_name_loop b i ⦃ r => ResOk b.val.length i r ⦄ := by
  unfold scan_str_name_loop
  sstep

@[step] theorem scan_str_name_spec (b : Slice Std.U8) (i : Std.Usize)
    (hL : b.val.length + 2 ≤ Usize.max) :
    scan_str_name b i ⦃ r => ResOk b.val.length i r ⦄ := by
  unfold scan_str_name
  sstep

-- a slot loop: one arm per key of the dialect (71), each closed by `grind`
set_option maxHeartbeats 1000000 in
@[step] theorem scan_num_name_loop_loop_spec (want_member : Bool) (b : Slice Std.U8) (i : Std.Usize)
    (seen : Std.U32) (n : Std.U64) (pre : Std.U64)
    (hL : b.val.length + 2 ≤ Usize.max) :
    scan_num_name_loop_loop want_member b i seen n pre ⦃ r => ResOk b.val.length i r ⦄ := by
  unfold scan_num_name_loop_loop
  sstep
termination_by b.val.length - i.val
decreasing_by all_goals decr

@[step] theorem scan_num_name_loop_spec (b : Slice Std.U8) (i : Std.Usize)
    (hL : b.val.length + 2 ≤ Usize.max) :
    scan_num_name_loop b i ⦃ r => ResOk b.val.length i r ⦄ := by
  unfold scan_num_name_loop
  sstep

@[step] theorem scan_num_name_spec (b : Slice Std.U8) (i : Std.Usize)
    (hL : b.val.length + 2 ≤ Usize.max) :
    scan_num_name b i ⦃ r => ResOk b.val.length i r ⦄ := by
  unfold scan_num_name
  sstep

-- a slot loop: one arm per key of the dialect (71), each closed by `grind`
set_option maxHeartbeats 1000000 in
@[step] theorem scan_app_expr_loop_loop_spec (want_member : Bool) (b : Slice Std.U8) (i : Std.Usize)
    (seen : Std.U32) (arg : Std.U64) (fnx : Std.U64)
    (hL : b.val.length + 2 ≤ Usize.max) :
    scan_app_expr_loop_loop want_member b i seen arg fnx ⦃ r => ResOk b.val.length i r ⦄ := by
  unfold scan_app_expr_loop_loop
  sstep
termination_by b.val.length - i.val
decreasing_by all_goals decr

@[step] theorem scan_app_expr_loop_spec (b : Slice Std.U8) (i : Std.Usize)
    (hL : b.val.length + 2 ≤ Usize.max) :
    scan_app_expr_loop b i ⦃ r => ResOk b.val.length i r ⦄ := by
  unfold scan_app_expr_loop
  sstep

@[step] theorem scan_app_expr_spec (b : Slice Std.U8) (i : Std.Usize)
    (hL : b.val.length + 2 ≤ Usize.max) :
    scan_app_expr b i ⦃ r => ResOk b.val.length i r ⦄ := by
  unfold scan_app_expr
  sstep

-- a slot loop: one arm per key of the dialect (71), each closed by `grind`
set_option maxHeartbeats 1000000 in
@[step] theorem scan_binder_expr_loop_loop_spec (want_member : Bool) (b : Slice Std.U8) (lam : Bool)
    (i : Std.Usize) (seen : Std.U32) (bi : frontend.scan_records.BinderInfoRec) (bd : Std.U64)
    (nm : Std.U64) (ty : Std.U64)
    (hL : b.val.length + 2 ≤ Usize.max) :
    scan_binder_expr_loop_loop want_member b lam i seen bi bd nm ty
      ⦃ r => ResOk b.val.length i r ⦄ := by
  unfold scan_binder_expr_loop_loop
  sstep
termination_by b.val.length - i.val
decreasing_by all_goals decr

@[step] theorem scan_binder_expr_loop_spec (b : Slice Std.U8) (i : Std.Usize) (lam : Bool)
    (hL : b.val.length + 2 ≤ Usize.max) :
    scan_binder_expr_loop b i lam ⦃ r => ResOk b.val.length i r ⦄ := by
  unfold scan_binder_expr_loop
  sstep

@[step] theorem scan_lam_expr_spec (b : Slice Std.U8) (i : Std.Usize)
    (hL : b.val.length + 2 ≤ Usize.max) :
    scan_lam_expr b i ⦃ r => ResOk b.val.length i r ⦄ := by
  unfold scan_lam_expr
  sstep

@[step] theorem scan_forall_expr_spec (b : Slice Std.U8) (i : Std.Usize)
    (hL : b.val.length + 2 ≤ Usize.max) :
    scan_forall_expr b i ⦃ r => ResOk b.val.length i r ⦄ := by
  unfold scan_forall_expr
  sstep

-- a slot loop: one arm per key of the dialect (71), each closed by `grind`
set_option maxHeartbeats 1000000 in
@[step] theorem scan_let_expr_loop_loop_spec (want_member : Bool) (b : Slice Std.U8) (i : Std.Usize)
    (seen : Std.U32) (bd : Std.U64) (nm : Std.U64) (nd : Bool) (ty : Std.U64) (vl : Std.U64)
    (hL : b.val.length + 2 ≤ Usize.max) :
    scan_let_expr_loop_loop want_member b i seen bd nm nd ty vl
      ⦃ r => ResOk b.val.length i r ⦄ := by
  unfold scan_let_expr_loop_loop
  sstep
termination_by b.val.length - i.val
decreasing_by all_goals decr

@[step] theorem scan_let_expr_loop_spec (b : Slice Std.U8) (i : Std.Usize)
    (hL : b.val.length + 2 ≤ Usize.max) :
    scan_let_expr_loop b i ⦃ r => ResOk b.val.length i r ⦄ := by
  unfold scan_let_expr_loop
  sstep

@[step] theorem scan_let_expr_spec (b : Slice Std.U8) (i : Std.Usize)
    (hL : b.val.length + 2 ≤ Usize.max) :
    scan_let_expr b i ⦃ r => ResOk b.val.length i r ⦄ := by
  unfold scan_let_expr
  sstep

-- a slot loop: one arm per key of the dialect (71), each closed by `grind`
set_option maxHeartbeats 1000000 in
@[step] theorem scan_const_expr_loop_loop_spec (want_member : Bool) (b : Slice Std.U8)
    (i : Std.Usize) (seen : Std.U32) (nm : Std.U64) (us : alloc.vec.Vec Std.U64)
    (hL : b.val.length + 2 ≤ Usize.max) :
    scan_const_expr_loop_loop want_member b i seen nm us ⦃ r => ResOk b.val.length i r ⦄ := by
  unfold scan_const_expr_loop_loop
  sstep
termination_by b.val.length - i.val
decreasing_by all_goals decr

@[step] theorem scan_const_expr_loop_spec (b : Slice Std.U8) (i : Std.Usize)
    (hL : b.val.length + 2 ≤ Usize.max) :
    scan_const_expr_loop b i ⦃ r => ResOk b.val.length i r ⦄ := by
  unfold scan_const_expr_loop
  sstep

@[step] theorem scan_const_expr_spec (b : Slice Std.U8) (i : Std.Usize)
    (hL : b.val.length + 2 ≤ Usize.max) :
    scan_const_expr b i ⦃ r => ResOk b.val.length i r ⦄ := by
  unfold scan_const_expr
  sstep

-- a slot loop: one arm per key of the dialect (71), each closed by `grind`
set_option maxHeartbeats 1000000 in
@[step] theorem scan_proj_expr_loop_loop_spec (want_member : Bool) (b : Slice Std.U8)
    (i : Std.Usize) (seen : Std.U32) (ix : Std.U64) (st : Std.U64) (tn : Std.U64)
    (hL : b.val.length + 2 ≤ Usize.max) :
    scan_proj_expr_loop_loop want_member b i seen ix st tn ⦃ r => ResOk b.val.length i r ⦄ := by
  unfold scan_proj_expr_loop_loop
  sstep
termination_by b.val.length - i.val
decreasing_by all_goals decr

@[step] theorem scan_proj_expr_loop_spec (b : Slice Std.U8) (i : Std.Usize)
    (hL : b.val.length + 2 ≤ Usize.max) :
    scan_proj_expr_loop b i ⦃ r => ResOk b.val.length i r ⦄ := by
  unfold scan_proj_expr_loop
  sstep

@[step] theorem scan_proj_expr_spec (b : Slice Std.U8) (i : Std.Usize)
    (hL : b.val.length + 2 ≤ Usize.max) :
    scan_proj_expr b i ⦃ r => ResOk b.val.length i r ⦄ := by
  unfold scan_proj_expr
  sstep


-- a slot loop: one arm per key of the dialect (71), each closed by `grind`
set_option maxHeartbeats 1000000 in
@[step] theorem scan_rule_loop_loop_spec (want_member : Bool) (b : Slice Std.U8) (i : Std.Usize)
    (seen : Std.U32) (ct : Std.U64) (nf : Std.U64) (rhs : Std.U64)
    (hL : b.val.length + 2 ≤ Usize.max) :
    scan_rule_loop_loop want_member b i seen ct nf rhs ⦃ r => ResOk b.val.length i r ⦄ := by
  unfold scan_rule_loop_loop
  sstep
termination_by b.val.length - i.val
decreasing_by all_goals decr

@[step] theorem scan_rule_loop_spec (b : Slice Std.U8) (i : Std.Usize)
    (hL : b.val.length + 2 ≤ Usize.max) :
    scan_rule_loop b i ⦃ r => ResOk b.val.length i r ⦄ := by
  unfold scan_rule_loop
  sstep

@[step] theorem scan_rule_spec (b : Slice Std.U8) (i : Std.Usize)
    (hL : b.val.length + 2 ≤ Usize.max) :
    scan_rule b i ⦃ r => ResOk b.val.length i r ⦄ := by
  unfold scan_rule
  sstep

@[step] theorem scan_rule_list_loop_loop_spec (b : Slice Std.U8) (i : Std.Usize)
    (acc : alloc.vec.Vec frontend.scan_records.RuleRec) (want_item : Bool)
    (hL : b.val.length + 2 ≤ Usize.max) (ha : acc.val.length ≤ i.val) :
    scan_rule_list_loop_loop b i acc want_item ⦃ r => ResOk b.val.length i r ⦄ := by
  unfold scan_rule_list_loop_loop
  sstep
  ltac
termination_by b.val.length - i.val
decreasing_by all_goals decr

@[step] theorem scan_rule_list_loop_spec (b : Slice Std.U8) (i : Std.Usize)
    (hL : b.val.length + 2 ≤ Usize.max) :
    scan_rule_list_loop b i ⦃ r => ResOk b.val.length i r ⦄ := by
  unfold scan_rule_list_loop
  sstep

@[step] theorem scan_rules_spec (b : Slice Std.U8) (i : Std.Usize)
    (hL : b.val.length + 2 ≤ Usize.max) :
    scan_rules b i ⦃ r => ResOk b.val.length i r ⦄ := by
  unfold scan_rules
  sstep

-- a slot loop: one arm per key of the dialect (71), each closed by `grind`
set_option maxHeartbeats 1000000 in
@[step] theorem scan_ind_rec_loop_loop_spec (want_member : Bool) (b : Slice Std.U8) (i : Std.Usize)
    (seen : Std.U32) (is_uns : Bool) (kf : Bool) (lps : alloc.vec.Vec Std.U64) (nm : Std.U64)
    (n_idx : Std.U64) (n_min : Std.U64) (n_mot : Std.U64) (n_p : Std.U64)
    (rules : alloc.vec.Vec frontend.scan_records.RuleRec) (ty : Std.U64)
    (al : alloc.vec.Vec Std.U64)
    (hL : b.val.length + 2 ≤ Usize.max) :
    scan_ind_rec_loop_loop want_member b i seen is_uns kf lps nm n_idx n_min n_mot n_p rules ty al
      ⦃ r => ResOk b.val.length i r ⦄ := by
  unfold scan_ind_rec_loop_loop
  sstep
termination_by b.val.length - i.val
decreasing_by all_goals decr

@[step] theorem scan_ind_rec_loop_spec (b : Slice Std.U8) (i : Std.Usize)
    (hL : b.val.length + 2 ≤ Usize.max) :
    scan_ind_rec_loop b i ⦃ r => ResOk b.val.length i r ⦄ := by
  unfold scan_ind_rec_loop
  sstep

@[step] theorem scan_ind_rec_spec (b : Slice Std.U8) (i : Std.Usize)
    (hL : b.val.length + 2 ≤ Usize.max) :
    scan_ind_rec b i ⦃ r => ResOk b.val.length i r ⦄ := by
  unfold scan_ind_rec
  sstep

@[step] theorem scan_ind_rec_list_loop_loop_spec (b : Slice Std.U8) (i : Std.Usize)
    (acc : alloc.vec.Vec frontend.scan_records.IndRecRec) (want_item : Bool)
    (hL : b.val.length + 2 ≤ Usize.max) (ha : acc.val.length ≤ i.val) :
    scan_ind_rec_list_loop_loop b i acc want_item ⦃ r => ResOk b.val.length i r ⦄ := by
  unfold scan_ind_rec_list_loop_loop
  sstep
  ltac
termination_by b.val.length - i.val
decreasing_by all_goals decr

@[step] theorem scan_ind_rec_list_loop_spec (b : Slice Std.U8) (i : Std.Usize)
    (hL : b.val.length + 2 ≤ Usize.max) :
    scan_ind_rec_list_loop b i ⦃ r => ResOk b.val.length i r ⦄ := by
  unfold scan_ind_rec_list_loop
  sstep

@[step] theorem scan_ind_recs_spec (b : Slice Std.U8) (i : Std.Usize)
    (hL : b.val.length + 2 ≤ Usize.max) :
    scan_ind_recs b i ⦃ r => ResOk b.val.length i r ⦄ := by
  unfold scan_ind_recs
  sstep

-- a slot loop: one arm per key of the dialect (71), each closed by `grind`; the
-- type record's loop has 18 slots (the five flags, #630), and each recursive
-- call's `decreasing_by` `grind` (16 of them, ~3 s each) works in a context holding
-- the packed arguments and the induction hypothesis per slot: twice the other
-- loops' budget
set_option maxHeartbeats 4000000 in
@[step] theorem scan_ind_type_loop_loop_spec (want_member : Bool) (b : Slice Std.U8) (i : Std.Usize)
    (seen : Std.U32) (ctors : alloc.vec.Vec Std.U64) (is_rec : Bool)
    (is_uns : Bool) (lps : alloc.vec.Vec Std.U64) (nm : Std.U64) (n_idx : Std.U64)
    (n_nest : Std.U64) (n_p : Std.U64) (ty : Std.U64) (al : alloc.vec.Vec Std.U64)
    (f_i f_k f_p f_e f_l : Option Bool)
    (hL : b.val.length + 2 ≤ Usize.max) :
    scan_ind_type_loop_loop want_member b i seen ctors is_rec is_uns lps nm n_idx n_nest n_p ty al
        f_i f_k f_p f_e f_l
      ⦃ r => ResOk b.val.length i r ⦄ := by
  unfold scan_ind_type_loop_loop
  sstep
termination_by b.val.length - i.val
decreasing_by all_goals decr

@[step] theorem scan_ind_type_loop_spec (b : Slice Std.U8) (i : Std.Usize)
    (hL : b.val.length + 2 ≤ Usize.max) :
    scan_ind_type_loop b i ⦃ r => ResOk b.val.length i r ⦄ := by
  unfold scan_ind_type_loop
  sstep

@[step] theorem scan_ind_type_spec (b : Slice Std.U8) (i : Std.Usize)
    (hL : b.val.length + 2 ≤ Usize.max) :
    scan_ind_type b i ⦃ r => ResOk b.val.length i r ⦄ := by
  unfold scan_ind_type
  sstep

@[step] theorem scan_ind_type_list_loop_loop_spec (b : Slice Std.U8) (i : Std.Usize)
    (acc : alloc.vec.Vec frontend.scan_records.IndTypeRec) (want_item : Bool)
    (hL : b.val.length + 2 ≤ Usize.max) (ha : acc.val.length ≤ i.val) :
    scan_ind_type_list_loop_loop b i acc want_item ⦃ r => ResOk b.val.length i r ⦄ := by
  unfold scan_ind_type_list_loop_loop
  sstep
  ltac
termination_by b.val.length - i.val
decreasing_by all_goals decr

@[step] theorem scan_ind_type_list_loop_spec (b : Slice Std.U8) (i : Std.Usize)
    (hL : b.val.length + 2 ≤ Usize.max) :
    scan_ind_type_list_loop b i ⦃ r => ResOk b.val.length i r ⦄ := by
  unfold scan_ind_type_list_loop
  sstep

@[step] theorem scan_ind_types_spec (b : Slice Std.U8) (i : Std.Usize)
    (hL : b.val.length + 2 ≤ Usize.max) :
    scan_ind_types b i ⦃ r => ResOk b.val.length i r ⦄ := by
  unfold scan_ind_types
  sstep

-- a slot loop: one arm per key of the dialect (71), each closed by `grind`
set_option maxHeartbeats 1000000 in
@[step] theorem scan_ind_ctor_loop_loop_spec (want_member : Bool) (b : Slice Std.U8) (i : Std.Usize)
    (seen : Std.U32) (is_uns : Bool) (lps : alloc.vec.Vec Std.U64) (nm : Std.U64) (n_f : Std.U64)
    (n_p : Std.U64) (ty : Std.U64) (ci : Option Std.U64) (ind : Option Std.U64)
    (hL : b.val.length + 2 ≤ Usize.max) :
    scan_ind_ctor_loop_loop want_member b i seen is_uns lps nm n_f n_p ty ci ind
      ⦃ r => ResOk b.val.length i r ⦄ := by
  unfold scan_ind_ctor_loop_loop
  sstep
termination_by b.val.length - i.val
decreasing_by all_goals decr

@[step] theorem scan_ind_ctor_loop_spec (b : Slice Std.U8) (i : Std.Usize)
    (hL : b.val.length + 2 ≤ Usize.max) :
    scan_ind_ctor_loop b i ⦃ r => ResOk b.val.length i r ⦄ := by
  unfold scan_ind_ctor_loop
  sstep

@[step] theorem scan_ind_ctor_spec (b : Slice Std.U8) (i : Std.Usize)
    (hL : b.val.length + 2 ≤ Usize.max) :
    scan_ind_ctor b i ⦃ r => ResOk b.val.length i r ⦄ := by
  unfold scan_ind_ctor
  sstep

@[step] theorem scan_ind_ctor_list_loop_loop_spec (b : Slice Std.U8) (i : Std.Usize)
    (acc : alloc.vec.Vec frontend.scan_records.IndCtorRec) (want_item : Bool)
    (hL : b.val.length + 2 ≤ Usize.max) (ha : acc.val.length ≤ i.val) :
    scan_ind_ctor_list_loop_loop b i acc want_item ⦃ r => ResOk b.val.length i r ⦄ := by
  unfold scan_ind_ctor_list_loop_loop
  sstep
  ltac
termination_by b.val.length - i.val
decreasing_by all_goals decr

@[step] theorem scan_ind_ctor_list_loop_spec (b : Slice Std.U8) (i : Std.Usize)
    (hL : b.val.length + 2 ≤ Usize.max) :
    scan_ind_ctor_list_loop b i ⦃ r => ResOk b.val.length i r ⦄ := by
  unfold scan_ind_ctor_list_loop
  sstep

@[step] theorem scan_ind_ctors_spec (b : Slice Std.U8) (i : Std.Usize)
    (hL : b.val.length + 2 ≤ Usize.max) :
    scan_ind_ctors b i ⦃ r => ResOk b.val.length i r ⦄ := by
  unfold scan_ind_ctors
  sstep

-- a slot loop: one arm per key of the dialect (71), each closed by `grind`
set_option maxHeartbeats 1000000 in
@[step] theorem scan_axiom_decl_loop_loop_spec (want_member : Bool) (b : Slice Std.U8)
    (i : Std.Usize) (seen : Std.U32) (is_uns : Bool) (lps : alloc.vec.Vec Std.U64) (nm : Std.U64)
    (ty : Std.U64)
    (hL : b.val.length + 2 ≤ Usize.max) :
    scan_axiom_decl_loop_loop want_member b i seen is_uns lps nm ty
      ⦃ r => ResOk b.val.length i r ⦄ := by
  unfold scan_axiom_decl_loop_loop
  sstep
termination_by b.val.length - i.val
decreasing_by all_goals decr

@[step] theorem scan_axiom_decl_loop_spec (b : Slice Std.U8) (i : Std.Usize)
    (hL : b.val.length + 2 ≤ Usize.max) :
    scan_axiom_decl_loop b i ⦃ r => ResOk b.val.length i r ⦄ := by
  unfold scan_axiom_decl_loop
  sstep

@[step] theorem scan_axiom_decl_spec (b : Slice Std.U8) (i : Std.Usize)
    (hL : b.val.length + 2 ≤ Usize.max) :
    scan_axiom_decl b i ⦃ r => ResOk b.val.length i r ⦄ := by
  unfold scan_axiom_decl
  sstep

-- a slot loop: one arm per key of the dialect (71), each closed by `grind`
set_option maxHeartbeats 1000000 in
@[step] theorem scan_def_decl_loop_loop_spec (want_member : Bool) (b : Slice Std.U8) (i : Std.Usize)
    (seen : Std.U32) (hints : frontend.scan_records.HintsRec) (lps : alloc.vec.Vec Std.U64)
    (nm : Std.U64) (safety : alloc.vec.Vec Std.U32) (ty : Std.U64) (vl : Std.U64)
    (hL : b.val.length + 2 ≤ Usize.max) :
    scan_def_decl_loop_loop want_member b i seen hints lps nm safety ty vl
      ⦃ r => ResOk b.val.length i r ⦄ := by
  unfold scan_def_decl_loop_loop
  sstep
termination_by b.val.length - i.val
decreasing_by all_goals decr

@[step] theorem scan_def_decl_loop_spec (b : Slice Std.U8) (i : Std.Usize)
    (hL : b.val.length + 2 ≤ Usize.max) :
    scan_def_decl_loop b i ⦃ r => ResOk b.val.length i r ⦄ := by
  unfold scan_def_decl_loop
  sstep

@[step] theorem scan_def_decl_spec (b : Slice Std.U8) (i : Std.Usize)
    (hL : b.val.length + 2 ≤ Usize.max) :
    scan_def_decl b i ⦃ r => ResOk b.val.length i r ⦄ := by
  unfold scan_def_decl
  sstep

-- a slot loop: one arm per key of the dialect (71), each closed by `grind`
set_option maxHeartbeats 1000000 in
@[step] theorem scan_thm_decl_loop_loop_spec (want_member : Bool) (b : Slice Std.U8) (i : Std.Usize)
    (seen : Std.U32) (lps : alloc.vec.Vec Std.U64) (nm : Std.U64) (ty : Std.U64) (vl : Std.U64)
    (hL : b.val.length + 2 ≤ Usize.max) :
    scan_thm_decl_loop_loop want_member b i seen lps nm ty vl ⦃ r => ResOk b.val.length i r ⦄ := by
  unfold scan_thm_decl_loop_loop
  sstep
termination_by b.val.length - i.val
decreasing_by all_goals decr

@[step] theorem scan_thm_decl_loop_spec (b : Slice Std.U8) (i : Std.Usize)
    (hL : b.val.length + 2 ≤ Usize.max) :
    scan_thm_decl_loop b i ⦃ r => ResOk b.val.length i r ⦄ := by
  unfold scan_thm_decl_loop
  sstep

@[step] theorem scan_thm_decl_spec (b : Slice Std.U8) (i : Std.Usize)
    (hL : b.val.length + 2 ≤ Usize.max) :
    scan_thm_decl b i ⦃ r => ResOk b.val.length i r ⦄ := by
  unfold scan_thm_decl
  sstep

-- a slot loop: one arm per key of the dialect (71), each closed by `grind`
set_option maxHeartbeats 1000000 in
@[step] theorem scan_opaque_decl_loop_loop_spec (want_member : Bool) (b : Slice Std.U8)
    (i : Std.Usize) (seen : Std.U32) (is_uns : Bool) (lps : alloc.vec.Vec Std.U64) (nm : Std.U64)
    (ty : Std.U64) (vl : Std.U64)
    (hL : b.val.length + 2 ≤ Usize.max) :
    scan_opaque_decl_loop_loop want_member b i seen is_uns lps nm ty vl
      ⦃ r => ResOk b.val.length i r ⦄ := by
  unfold scan_opaque_decl_loop_loop
  sstep
termination_by b.val.length - i.val
decreasing_by all_goals decr

@[step] theorem scan_opaque_decl_loop_spec (b : Slice Std.U8) (i : Std.Usize)
    (hL : b.val.length + 2 ≤ Usize.max) :
    scan_opaque_decl_loop b i ⦃ r => ResOk b.val.length i r ⦄ := by
  unfold scan_opaque_decl_loop
  sstep

@[step] theorem scan_opaque_decl_spec (b : Slice Std.U8) (i : Std.Usize)
    (hL : b.val.length + 2 ≤ Usize.max) :
    scan_opaque_decl b i ⦃ r => ResOk b.val.length i r ⦄ := by
  unfold scan_opaque_decl
  sstep

-- a slot loop: one arm per key of the dialect (71), each closed by `grind`
set_option maxHeartbeats 1000000 in
@[step] theorem scan_quot_decl_loop_loop_spec (want_member : Bool) (b : Slice Std.U8)
    (i : Std.Usize) (seen : Std.U32) (kind : alloc.vec.Vec Std.U32) (lps : alloc.vec.Vec Std.U64)
    (nm : Std.U64) (ty : Std.U64)
    (hL : b.val.length + 2 ≤ Usize.max) :
    scan_quot_decl_loop_loop want_member b i seen kind lps nm ty
      ⦃ r => ResOk b.val.length i r ⦄ := by
  unfold scan_quot_decl_loop_loop
  sstep
termination_by b.val.length - i.val
decreasing_by all_goals decr

@[step] theorem scan_quot_decl_loop_spec (b : Slice Std.U8) (i : Std.Usize)
    (hL : b.val.length + 2 ≤ Usize.max) :
    scan_quot_decl_loop b i ⦃ r => ResOk b.val.length i r ⦄ := by
  unfold scan_quot_decl_loop
  sstep

@[step] theorem scan_quot_decl_spec (b : Slice Std.U8) (i : Std.Usize)
    (hL : b.val.length + 2 ≤ Usize.max) :
    scan_quot_decl b i ⦃ r => ResOk b.val.length i r ⦄ := by
  unfold scan_quot_decl
  sstep

-- a slot loop: one arm per key of the dialect (71), each closed by `grind`
set_option maxHeartbeats 1000000 in
@[step] theorem scan_ind_decl_loop_loop_spec (want_member : Bool) (b : Slice Std.U8) (i : Std.Usize)
    (seen : Std.U32) (ctors : alloc.vec.Vec frontend.scan_records.IndCtorRec)
    (recs : alloc.vec.Vec frontend.scan_records.IndRecRec)
    (types : alloc.vec.Vec frontend.scan_records.IndTypeRec)
    (hL : b.val.length + 2 ≤ Usize.max) :
    scan_ind_decl_loop_loop want_member b i seen ctors recs types
      ⦃ r => ResOk b.val.length i r ⦄ := by
  unfold scan_ind_decl_loop_loop
  sstep
termination_by b.val.length - i.val
decreasing_by all_goals decr

@[step] theorem scan_ind_decl_loop_spec (b : Slice Std.U8) (i : Std.Usize)
    (hL : b.val.length + 2 ≤ Usize.max) :
    scan_ind_decl_loop b i ⦃ r => ResOk b.val.length i r ⦄ := by
  unfold scan_ind_decl_loop
  sstep

@[step] theorem scan_ind_decl_spec (b : Slice Std.U8) (i : Std.Usize)
    (hL : b.val.length + 2 ≤ Usize.max) :
    scan_ind_decl b i ⦃ r => ResOk b.val.length i r ⦄ := by
  unfold scan_ind_decl
  sstep


@[step] theorem line_payload_is_absent_spec (p : frontend.scan_scanner.LinePayload) :
    line_payload_is_absent p ⦃ _ => True ⦄ := by
  unfold line_payload_is_absent
  cases p <;> step*

-- the line's slot loop: one arm per key of the dialect (71), each closed by `grind`
set_option maxHeartbeats 1000000 in
@[step] theorem scan_line_loop_loop_spec (want_member : Bool) (b : Slice Std.U8) (i : Std.Usize)
    (idx_kind : Std.U8) (idx : Std.U64) (pl : frontend.scan_scanner.LinePayload)
    (hL : b.val.length + 2 ≤ Usize.max) :
    scan_line_loop_loop want_member b i idx_kind idx pl ⦃ r => ResOk b.val.length i r ⦄ := by
  unfold scan_line_loop_loop
  sstep
termination_by b.val.length - i.val
decreasing_by all_goals decr

@[step] theorem scan_line_loop_spec (b : Slice Std.U8) (i : Std.Usize)
    (hL : b.val.length + 2 ≤ Usize.max) :
    scan_line_loop b i ⦃ r => ResOk b.val.length i r ⦄ := by
  unfold scan_line_loop
  sstep


@[step] theorem scan_line_fwd_spec (b : Slice Std.U8) (i : Std.Usize)
    (hL : b.val.length + 2 ≤ Usize.max) :
    scan_line_fwd b i ⦃ _ => True ⦄ := by
  unfold scan_line_fwd
  sstep

unseal Result in
/-- A total-correctness triple about a `Result` program: it returns `ok`
(a `Result` is `ok`, a `fail` effect, or divergence, and the triple rules
the last two out). -/
theorem ok_of_spec {α : Type} {m : Result α} {p : α → Prop} (h : m ⦃ x => p x ⦄) :
    ∃ v, m = ok v ∧ p v := by
  unfold Aeneas.Std.WP.spec at h
  exact Aeneas.Data.Coinductive.DWP.induction (θ := Aeneas.Std.WP.effectWP)
    (P := fun t _ => ∃ v, t = ok v ∧ p v) (fun v _ hp => ⟨v, rfl, hp⟩)
    (fun effect _ _ hWp => by
      cases effect
      exact absurd hWp (by simp)) h

/-- **The line scanner is total**: on any bytes, from any position, the
extracted `scan_line_fwd` returns — no panic (index, overflow, `unwrap`), no
divergence.  The one side condition is that the slice is two bytes short of
the address space, which a Rust slice always is (`isize::MAX` bytes at most):
the UTF-8 decoder's `k + 3` at a four-byte lead in the last byte of the
buffer is the one addition that needs it. -/
theorem scan_line_fwd_total (b : Slice Std.U8) (i : Std.Usize)
    (hL : b.val.length + 2 ≤ Usize.max) :
    ∃ o, frontend.scan_scanner.scan_line_fwd b i = ok o := by
  obtain ⟨o, h, -⟩ := ok_of_spec (scan_line_fwd_spec b i hL)
  exact ⟨o, h⟩

/-- **The port agrees with con-leche on every line**: `scan_line_fwd_total`
with `scan_line_fwd_refines`, its two decoder hypotheses discharged as
`Scan/Spec.lean`'s `scanSpec` does. -/
theorem scan_line_fwd_agrees (b : Slice Std.U8) (i : Std.Usize)
    (hL : b.val.length + 2 ≤ Usize.max) :
    ∃ o, frontend.scan_scanner.scan_line_fwd b i = ok o ∧
      ScanSim absLineRec o (ConLeche.Frontend.scanLineFwd (absBytes b) (absPos i)) := by
  obtain ⟨o, h⟩ := scan_line_fwd_total b i hL
  exact ⟨o, h, scan_line_fwd_refines ConRon.Refine2.Frontend.utf8_decode_spec
    ConRon.Refine2.Frontend.unescape_spec h⟩

/-- info: 'ConRon.Refine2.Frontend.Total.scan_line_fwd_agrees' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms scan_line_fwd_agrees

end ConRon.Refine2.Frontend.Total
