/-
**The string scanners, exact against con-leche** (task #87, phase 3).

`crates/con-ron-core/src/frontend/scan_scanner.rs`'s string decoder against
`ConLeche/Frontend/Scan/Scanner.lean`'s — the two tables (`hex_val`, `esc_char`),
`hex4`, `run_end`, the UTF-8 decoder, `unescape_go`, the scanners the record
readers call (`scan_string`, `scan_quoted_nat`), and the slow paths con-leche
task #641 gave every in-place compare: a key or a fixed spelling written with
escapes is decoded first (`key_of_member`, `binder_info_of_string`,
`hints_of_string`, `decimal_digits`), and the `meta` header's value is checked
by the six JSON skippers (`skip_value` …).

`Scan/WF.lean` proves the same functions *well formed*
(`utf8_decode_onto_wf` → `unescape_go_wf` → `scan_string_wf`); this file is
the tier above it.

## What this file gives the record scanners

    scan_string_refines :
      frontend.scan_scanner.scan_string b i = ok o →
      ScanSim absString o (scanString (absBytes b) (absPos i))

    scan_quoted_nat_refines :
      frontend.scan_scanner.scan_quoted_nat b i = ok o →
      ScanSim natOfDigitsS o (scanQuotedNat (absBytes b) (absPos i))

    key_of_member_refines :
      frontend.scan_scanner.key_of_member b i ke = ok k →
      absKey k = keyOfMember (absBytes b) (absPos i) (absPos ke)

    binder_info_of_string_refines / hints_of_string_refines :
      … (alloc.vec.Vec.deref s) = ok o →
      o.map absBinderInfoRec = BinderInfoRec.ofString? (absString s)   -- resp. `HintsRec`

    skip_value_refines :
      frontend.scan_scanner.skip_value b i = ok e →
      absPos e = skipValue (absBytes b) (absPos i)

`scan_string_sim` is `scan_string_refines` with both `Prop`s below discharged,
and `scan_string_err` says a failing `scan_string` fails with one of
con-leche's tags, so a slow path's error is never a claim about nothing.
`key_of_string_refines` (`scan_scanner::key_of_string` against `Key.ofString`)
stands on con-leche's own `keyAt_eq` (`ConLeche/Verify/Scan/Proof/KeyTable.lean`):
`keyAt_local` moves the port's key buffer to one with the closing quote
`keyAt_eq` asks for, and a non-ASCII text is no key because no spelling of the
table has a byte outside `1 … 127`.  `scan_binder_info` itself is
`Scan/Expr.lean`'s.

`natOfDigitsS` is `Abs.lean`'s `natOfDigits` on a `Vec<u8>` of decimal digits
(deviation 2 of `scan_records.rs`'s module note: the port's `scan_quoted_nat`
returns the literal's *bytes* where con-leche returns the `Nat`).

## The two `Prop`s are theorems

`scan_string_refines` still *takes* `Utf8DecodeSpec` and `UnescapeSpec` as
hypotheses, because the whole tier above it (`ScanLine`, `ChunksR`,
`IndSpecR`, `Refine/Main`) is stated that way.  Both are now **proved** here:

    utf8_decode_spec : Utf8DecodeSpec
    unescape_spec    : UnescapeSpec

so every lemma above may be instantiated with them and loses both hypotheses.

`utf8_decode_spec` is an agreement with a *primitive*, `String.fromUTF8?`,
whose own definition is `∃ l : List Char, b = l.utf8Encode`; the proof never
touches the toolchain's decoder (`parseFirstByte`/`assemble₁..₄`) and argues
only about the *encoder* `String.utf8EncodeChar`, whose four branches are
`Nat` division and remainder — `enc_cases` (reject) and `enc_mk1..enc_mk4`
(accept) are the whole bridge, and everything else is `omega`.

`unescape_spec` is a step-for-step refinement of con-leche's runtime
decoder `unescapeGo` (task #639 upstream: a raw run is validated by
`String.fromUTF8?` when the walk reaches it, a `\u` surrogate must be the
first half of a pair): its runs go through `utf8_decode_onto_spec`, the
decoder's statement at any accumulator.

## `sorry` count in this file: 0

**Moved back from `RefineOld/Frontend/ScanStr.lean` by task #97-P5-Front** (namespace
`ConRon.Refine2.Frontend`, the `#guard_msgs` strings re-spelled, nothing else).
-/
import ConRon.Refine2.Frontend.Scan.Kit
import ConRon.Refine.ExprOps
import ConLeche.Verify.Scan.Proof.KeyTable
import ConLeche.Verify.Scan.Proof.LineLoop

open Aeneas Aeneas.Std Result
open ConRon.Generated ConRon.Generated.kernel

namespace ConRon.Refine2.Frontend
open ConRon.Refine

open ConRon.Refine ConLeche.Frontend

/-! ## Bit plumbing

The port writes the UTF-8 widths out by hand (deviation 5 of the module note:
`char` and `encode_utf8` are outside the Aeneas subset), so this file is the
one place where the two sides meet at the bit level.  `Nat.two_pow_add_eq_or_of_lt`
is the whole content: an `or` whose right operand fits under the left's low
zeros is an `add`, which is what turns every lead/continuation byte into
arithmetic `omega` can see. -/

/-- An `or` whose right operand fits under the left's low zeros is an `add`. -/
private theorem or_add (i a : Nat) {b : Nat} (hb : b < 2 ^ i) :
    2 ^ i * a ||| b = 2 ^ i * a + b := (Nat.two_pow_add_eq_or_of_lt hb a).symm

private theorem and63 (x : Nat) : x &&& 63 = x % 64 := by
  simpa using Nat.and_two_pow_sub_one_eq_mod x 6

/-- Aeneas's `<<<` by an `i32` literal. -/
private theorem ushl_val {ty : Std.UScalarTy} {tys : Std.IScalarTy}
    {x z : Std.UScalar ty} {s : Std.IScalar tys} (h : x <<< s = ok z) :
    z.val = (x.val <<< s.toNat) % 2 ^ ty.numBits := by
  simp only [HShiftLeft.hShiftLeft, Std.UScalar.shiftLeft_IScalar,
    Std.UScalar.shiftLeft] at h
  split at h
  · split at h
    · simp only [Result.ok.injEq] at h
      rw [← h]; simp only [Std.UScalar.val, BitVec.shiftLeft_eq, BitVec.toNat_shiftLeft]
    · simp at h
  · simp at h

/-- A `lift`ed pure step is an equation on its value. -/
private theorem lift_val {α : Type} {x y : α} (h : lift x = ok y) : x = y := by
  simpa only [lift, Result.ok.injEq] using h

/-- Aeneas's `-` returned `ok`, so nothing wrapped. -/
private theorem uscalar_sub_add {ty : Std.UScalarTy} {x y z : Std.UScalar ty}
    (h : x - y = ok z) : x.val = z.val + y.val := by
  have := Std.UScalar.sub_equiv x y
  rw [h] at this; simp at this; omega

/-- `Char.ofNat` keeps a scalar value. -/
theorem char_ofNat_toNat {n : Nat} (h : Nat.isValidChar n) :
    (Char.ofNat n).val.toNat = n := by
  rw [Char.ofNat, dite_eq_left h]
  simp [Char.ofNatAux]

/-! ## `hex_val`, `esc_char` (`Scan/Scanner.lean:567-586`): the two tables -/

/-- **`scan_scanner::hex_val` refines `hexVal`** (`ConLeche/Frontend/Scan/Scanner.lean:567-573
hexVal`): the value of a hexadecimal digit, `none` for anything else. -/
theorem hex_val_refines {c : Std.U8} {o : Option Std.U32}
    (h : frontend.scan_scanner.hex_val c = ok o) :
    o.map (·.val) = hexVal (absByte c) := by
  rw [frontend.scan_scanner.hex_val] at h
  rw [hexVal]
  simp only [scalar_tac_simps] at h
  simp only [UInt8.le_iff_toNat_le, absByte_toNat, UInt8.reduceToNat, Bool.and_eq_true,
    decide_eq_true_eq]
  split_ifs at h ⊢ <;>
    (try (exfalso; omega)) <;>
    (try (rust_bind_guard h; obtain ⟨i, hi, h⟩ := bind_eq_ok_iff.mp h
          obtain ⟨v, hv, h⟩ := bind_eq_ok_iff.mp h
          simp only [Result.ok.injEq] at h
          subst h
          simp only [Option.map_some, Option.some.injEq]
          have hvi : v.val = i.val := by rw [← lift_val hv]; exact Std.U8.cast_U32_val_eq i
          have := uscalar_sub_add hi
          rw [hvi]
          scalar_tac)) <;>
    (simp only [Result.ok.injEq] at h; subst h; rfl)

/-- A hexadecimal digit's value is below sixteen. -/
private theorem hex_val_lt {c : Std.U8} {v : Std.U32}
    (h : frontend.scan_scanner.hex_val c = ok (some v)) : v.val < 16 := by
  have := hex_val_refines h
  rw [Option.map_some, hexVal] at this
  split_ifs at this with h1 h2 h3
  all_goals first
    | (simp at this; done)
    | (simp only [Option.some.injEq] at this
       simp only [Bool.and_eq_true, decide_eq_true_eq, UInt8.le_iff_toNat_le,
         UInt8.reduceToNat] at *
       omega)

/-- **`scan_scanner::esc_char` refines `escChar`** (`ConLeche/Frontend/Scan/Scanner.lean:575-586
escChar`): the code point of a short escape. -/
theorem esc_char_refines {c : Std.U8} {o : Option Std.U32}
    (h : frontend.scan_scanner.esc_char c = ok o) :
    o.map (·.val) = escChar (absByte c) := by
  have hb : ∀ n : UInt8, (absByte c == n) = decide (c.val = n.toNat) := by
    intro n
    by_cases hc : c.val = n.toNat
    · simp only [hc, decide_true, beq_iff_eq]
      apply UInt8.toNat_inj.mp; rw [absByte_toNat, hc]
    · simp only [hc, decide_false, beq_eq_false_iff_ne, ne_eq]
      intro he; exact hc (by rw [← absByte_toNat, he])
  unfold frontend.scan_scanner.esc_char at h
  unfold escChar
  simp only [hb]
  by_cases e0 : c.val = 34
  · rw [ite_eq_left (by scalar_tac)] at h; cases Result.ok_injective h
    rw [ite_eq_left (by simpa using e0)]; rfl
  rw [ite_eq_right (by scalar_tac)] at h
  rw [ite_eq_right (by simpa using e0)]
  by_cases e1 : c.val = 92
  · rw [ite_eq_left (by scalar_tac)] at h; cases Result.ok_injective h
    rw [ite_eq_left (by simpa using e1)]; rfl
  rw [ite_eq_right (by scalar_tac)] at h
  rw [ite_eq_right (by simpa using e1)]
  by_cases e2 : c.val = 47
  · rw [ite_eq_left (by scalar_tac)] at h; cases Result.ok_injective h
    rw [ite_eq_left (by simpa using e2)]; rfl
  rw [ite_eq_right (by scalar_tac)] at h
  rw [ite_eq_right (by simpa using e2)]
  by_cases e3 : c.val = 98
  · rw [ite_eq_left (by scalar_tac)] at h; cases Result.ok_injective h
    rw [ite_eq_left (by simpa using e3)]; rfl
  rw [ite_eq_right (by scalar_tac)] at h
  rw [ite_eq_right (by simpa using e3)]
  by_cases e4 : c.val = 102
  · rw [ite_eq_left (by scalar_tac)] at h; cases Result.ok_injective h
    rw [ite_eq_left (by simpa using e4)]; rfl
  rw [ite_eq_right (by scalar_tac)] at h
  rw [ite_eq_right (by simpa using e4)]
  by_cases e5 : c.val = 110
  · rw [ite_eq_left (by scalar_tac)] at h; cases Result.ok_injective h
    rw [ite_eq_left (by simpa using e5)]; rfl
  rw [ite_eq_right (by scalar_tac)] at h
  rw [ite_eq_right (by simpa using e5)]
  by_cases e6 : c.val = 114
  · rw [ite_eq_left (by scalar_tac)] at h; cases Result.ok_injective h
    rw [ite_eq_left (by simpa using e6)]; rfl
  rw [ite_eq_right (by scalar_tac)] at h
  rw [ite_eq_right (by simpa using e6)]
  by_cases e7 : c.val = 116
  · rw [ite_eq_left (by scalar_tac)] at h; cases Result.ok_injective h
    rw [ite_eq_left (by simpa using e7)]; rfl
  rw [ite_eq_right (by scalar_tac)] at h
  rw [ite_eq_right (by simpa using e7)]
  cases Result.ok_injective h
  rfl

/-! ## The lift helpers -/

/-- `lift`ed `|||`, as a `Nat` disjunction. -/
private theorem or_lift_val {ty : Std.UScalarTy} {x y z : Std.UScalar ty}
    (h : lift (x ||| y) = ok z) : z.val = x.val ||| y.val := by
  rw [← lift_val h]; exact Std.UScalar.val_or x y

/-- `lift`ed `&&&`, as a `Nat` conjunction. -/
private theorem and_lift_val {ty : Std.UScalarTy} {x y z : Std.UScalar ty}
    (h : lift (x &&& y) = ok z) : z.val = x.val &&& y.val := by
  rw [← lift_val h]; exact Std.UScalar.val_and x y

/-- The port's byte and con-leche's agree when their values do mod 256. -/
private theorem byte_ofNat {i : Std.U8} {n : Nat} (h : i.val = n % 256) :
    absByte i = UInt8.ofNat n := by
  apply UInt8.toNat_inj.mp
  rw [absByte_toNat, h]
  simp

/-! ## `hex4`, `run_end` (`Scan/Scanner.lean:588-604`)

The port steps the cursor with `j + 1`, `j + 2`, `j + 3` where the Lean writes
`j + 1`, `j + 1 + 1`, `j + 1 + 1 + 1`; a step the port returned `ok` for did
not overflow, so the two agree (`Abs.lean`'s `absPos_add_one`, and its two
iterates below).  Since con-leche's task #639 `hex4` is arithmetic on `Nat`
(`((a * 16 + c) * 16 + d) * 16 + e`), which the port computes in `u32`
without overflow: every digit is below sixteen. -/

/-- One machine-word step inside the array. -/
private theorem usize_succ (p : USize) (h : p.toNat + 1 < USize.size) :
    (p + 1).toNat = p.toNat + 1 := by
  have h1 : ((1 : USize)).toNat = 1 := by simp
  rw [USize.toNat_add, h1]
  exact Nat.mod_eq_of_lt h

/-- The port's `+ 2` as con-leche's two steps. -/
private theorem absPos_add_two {i j : Std.Usize} (h : i + 2#usize = ok j) :
    absPos j = absPos i + 1 + 1 := by
  have hv : j.val = i.val + 2 := by have := HashMap.uscalar_add_eq h; scalar_tac
  have hb : j.val < USize.size := usize_val_lt_size j
  have s1 : (absPos i + 1).toNat = i.val + 1 := by
    rw [usize_succ _ (by rw [absPos_toNat]; omega), absPos_toNat]
  apply USize.toNat_inj.mp
  rw [usize_succ _ (by rw [s1]; omega), s1, absPos_toNat, hv]

/-- The port's `+ 3` as con-leche's three steps. -/
private theorem absPos_add_three {i j : Std.Usize} (h : i + 3#usize = ok j) :
    absPos j = absPos i + 1 + 1 + 1 := by
  have hv : j.val = i.val + 3 := by have := HashMap.uscalar_add_eq h; scalar_tac
  have hb : j.val < USize.size := usize_val_lt_size j
  have s1 : (absPos i + 1).toNat = i.val + 1 := by
    rw [usize_succ _ (by rw [absPos_toNat]; omega), absPos_toNat]
  have s2 : (absPos i + 1 + 1).toNat = i.val + 2 := by
    rw [usize_succ _ (by rw [s1]; omega), s1]
  apply USize.toNat_inj.mp
  rw [usize_succ _ (by rw [s2]; omega), s2, absPos_toNat, hv]

/-- Aeneas's `*` returned `ok`, so nothing wrapped. -/
private theorem uscalar_mul_val {ty : Std.UScalarTy} {x y z : Std.UScalar ty}
    (h : x * y = ok z) : z.val = x.val * y.val := HashMap.uscalar_mul_eq h

/-- Aeneas's `+` returned `ok`, so nothing wrapped. -/
private theorem uscalar_add_val' {ty : Std.UScalarTy} {x y z : Std.UScalar ty}
    (h : x + y = ok z) : z.val = x.val + y.val := HashMap.uscalar_add_eq h

/-- **`scan_scanner::hex4` refines `hex4`** (`Scan/Scanner.lean:588-594 hex4`). -/
theorem hex4_refines {b : Slice Std.U8} {j : Std.Usize} {o : Option Std.U32}
    (h : frontend.scan_scanner.hex4 b j = ok o) :
    o.map (·.val) = hex4 (absBytes b) (absPos j) := by
  rw [frontend.scan_scanner.hex4] at h
  rw [hex4]
  obtain ⟨c0, hc0, h⟩ := bind_eq_ok_iff.mp h
  obtain ⟨q0, hq0, h⟩ := bind_eq_ok_iff.mp h
  rw [show byteAt (absBytes b) (absPos j) = absByte c0 from (byte_at_refines hc0).symm,
    ← hex_val_refines hq0]
  cases q0 with
  | none => simp only [Option.map_none]; simpa using h.symm
  | some x =>
  simp only [Option.map_some]
  obtain ⟨p1, hp1, h⟩ := bind_eq_ok_iff.mp h
  obtain ⟨c1, hc1, h⟩ := bind_eq_ok_iff.mp h
  obtain ⟨q1, hq1, h⟩ := bind_eq_ok_iff.mp h
  rw [show byteAt (absBytes b) (absPos j + 1) = absByte c1 from by
        rw [← absPos_add_one hp1]; exact (byte_at_refines hc1).symm,
    ← hex_val_refines hq1]
  cases q1 with
  | none => simp only [Option.map_none]; simpa using h.symm
  | some x1 =>
  simp only [Option.map_some]
  obtain ⟨p2, hp2, h⟩ := bind_eq_ok_iff.mp h
  obtain ⟨c2, hc2, h⟩ := bind_eq_ok_iff.mp h
  obtain ⟨q2, hq2, h⟩ := bind_eq_ok_iff.mp h
  rw [show byteAt (absBytes b) (absPos j + 1 + 1) = absByte c2 from by
        rw [← absPos_add_two hp2]; exact (byte_at_refines hc2).symm,
    ← hex_val_refines hq2]
  cases q2 with
  | none => simp only [Option.map_none]; simpa using h.symm
  | some x2 =>
  simp only [Option.map_some]
  obtain ⟨p3, hp3, h⟩ := bind_eq_ok_iff.mp h
  obtain ⟨c3, hc3, h⟩ := bind_eq_ok_iff.mp h
  obtain ⟨q3, hq3, h⟩ := bind_eq_ok_iff.mp h
  rw [show byteAt (absBytes b) (absPos j + 1 + 1 + 1) = absByte c3 from by
        rw [← absPos_add_three hp3]; exact (byte_at_refines hc3).symm,
    ← hex_val_refines hq3]
  cases q3 with
  | none => simp only [Option.map_none]; simpa using h.symm
  | some x3 =>
  simp only [Option.map_some]
  obtain ⟨i7, hi7, h⟩ := bind_eq_ok_iff.mp h
  obtain ⟨i8, hi8, h⟩ := bind_eq_ok_iff.mp h
  obtain ⟨i9, hi9, h⟩ := bind_eq_ok_iff.mp h
  obtain ⟨i10, hi10, h⟩ := bind_eq_ok_iff.mp h
  obtain ⟨i11, hi11, h⟩ := bind_eq_ok_iff.mp h
  obtain ⟨i12, hi12, h⟩ := bind_eq_ok_iff.mp h
  simp only [Result.ok.injEq] at h
  subst h
  simp only [Option.map_some, Option.bind_eq_bind, Option.bind_some, Option.some.injEq]
  rw [uscalar_add_val' hi12, uscalar_mul_val hi11, uscalar_add_val' hi10,
    uscalar_mul_val hi9, uscalar_add_val' hi8, uscalar_mul_val hi7]
  rfl

/-- **`hex4`'s value is a `u16`** — four hexadecimal digits, so below
`0x10000`. -/
theorem hex4_lt {b : Slice Std.U8} {j : Std.Usize} {v : Std.U32}
    (h : frontend.scan_scanner.hex4 b j = ok (some v)) : v.val < 65536 := by
  rw [frontend.scan_scanner.hex4] at h
  obtain ⟨d0, -, h⟩ := bind_eq_ok_iff.mp h
  obtain ⟨o0, ho0, h⟩ := bind_eq_ok_iff.mp h
  cases o0 with
  | none => exact absurd h (by simp)
  | some x0 =>
  obtain ⟨p1, -, h⟩ := bind_eq_ok_iff.mp h
  obtain ⟨d1, -, h⟩ := bind_eq_ok_iff.mp h
  obtain ⟨o1, ho1, h⟩ := bind_eq_ok_iff.mp h
  cases o1 with
  | none => exact absurd h (by simp)
  | some x1 =>
  obtain ⟨p2, -, h⟩ := bind_eq_ok_iff.mp h
  obtain ⟨d2, -, h⟩ := bind_eq_ok_iff.mp h
  obtain ⟨o2, ho2, h⟩ := bind_eq_ok_iff.mp h
  cases o2 with
  | none => exact absurd h (by simp)
  | some x2 =>
  obtain ⟨p3, -, h⟩ := bind_eq_ok_iff.mp h
  obtain ⟨d3, -, h⟩ := bind_eq_ok_iff.mp h
  obtain ⟨o3, ho3, h⟩ := bind_eq_ok_iff.mp h
  cases o3 with
  | none => exact absurd h (by simp)
  | some x3 =>
  obtain ⟨i7, hi7, h⟩ := bind_eq_ok_iff.mp h
  obtain ⟨i8, hi8, h⟩ := bind_eq_ok_iff.mp h
  obtain ⟨i9, hi9, h⟩ := bind_eq_ok_iff.mp h
  obtain ⟨i10, hi10, h⟩ := bind_eq_ok_iff.mp h
  obtain ⟨i11, hi11, h⟩ := bind_eq_ok_iff.mp h
  obtain ⟨i12, hi12, h⟩ := bind_eq_ok_iff.mp h
  have b0 := hex_val_lt ho0
  have b1 := hex_val_lt ho1
  have b2 := hex_val_lt ho2
  have b3 := hex_val_lt ho3
  simp only [Result.ok.injEq, Option.some.injEq] at h
  rw [← h, uscalar_add_val' hi12, uscalar_mul_val hi11, uscalar_add_val' hi10,
    uscalar_mul_val hi9, uscalar_add_val' hi8, uscalar_mul_val hi7]
  have e16 : (16#u32 : Std.U32).val = 16 := rfl
  rw [e16]
  omega

/-- **`scan_scanner::run_end`'s loop refines `runEnd`** (`Scan/Scanner.lean:596-604
runEnd`): the next backslash, or the end; never before the cursor. -/
private theorem run_end_loop_refines {b : Slice Std.U8} (f : Nat) :
    ∀ (j k : Std.Usize), b.val.length - j.val ≤ f →
      frontend.scan_scanner.run_end_loop b j = ok k →
      absPos k = runEnd (absBytes b) (absPos j) ∧ j.val ≤ k.val := by
  induction f with
  | zero =>
    intro j k hf h
    rw [frontend.scan_scanner.run_end_loop.eq_def] at h
    rw [ite_eq_right (show ¬ (j < Slice.len b) by scalar_tac)] at h
    cases Result.ok_injective h
    rw [runEnd, dite_eq_right (show ¬ (absPos j < (absBytes b).usize) by
      rw [absPos_lt_usize]; scalar_tac)]
    exact ⟨rfl, le_refl _⟩
  | succ f ih =>
    intro j k hf h
    rw [frontend.scan_scanner.run_end_loop.eq_def] at h
    rw [runEnd]
    by_cases hlen : j < Slice.len b
    case neg =>
      rw [ite_eq_right hlen] at h
      cases Result.ok_injective h
      rw [dite_eq_right (show ¬ (absPos j < (absBytes b).usize) by
        rw [absPos_lt_usize]; scalar_tac)]
      exact ⟨rfl, le_refl _⟩
    rw [ite_eq_left hlen] at h
    have hjb : j.val < b.val.length := by scalar_tac
    rw [dite_eq_left (show absPos j < (absBytes b).usize by rw [absPos_lt_usize]; exact hjb)]
    obtain ⟨c, hc, h⟩ := bind_eq_ok_iff.mp h
    rw [uget_absPos, show pByteAt b j.val = c by
      rw [pByteAt, dite_eq_left hjb]
      exact Result.ok_injective ((slice_index_ok hjb).symm.trans hc)]
    by_cases h92 : c = 92#u8
    · rw [ite_eq_right (by simp [h92])] at h
      cases Result.ok_injective h
      rw [ite_eq_left (by rw [h92]; rfl)]
      exact ⟨rfl, le_refl _⟩
    · rw [ite_eq_left (by simpa using h92)] at h
      rw [ite_eq_right (by
        simp only [beq_iff_eq]
        intro he; exact h92 (absByte_inj_iff.mp (he.trans (by rfl))))]
      obtain ⟨j1, hj1, h⟩ := bind_eq_ok_iff.mp h
      have hj1v : j1.val = j.val + 1 := by simpa using uscalar_add_val' hj1
      obtain ⟨e1, e2⟩ := ih j1 k (by omega) h
      rw [← absPos_add_one hj1]
      exact ⟨e1, by omega⟩

theorem run_end_refines {b : Slice Std.U8} {j k : Std.Usize}
    (h : frontend.scan_scanner.run_end b j = ok k) :
    absPos k = runEnd (absBytes b) (absPos j) ∧ j.val ≤ k.val :=
  run_end_loop_refines (b.val.length - j.val) j k (le_refl _) h

/-! ## `scan_quoted_nat`: the digit run (`Scan/Scanner.lean:686-699`)

Deviation 2 of `scan_records.rs`'s module note: the port's `scan_quoted_nat`
returns the literal's decimal **bytes** where con-leche's returns the `Nat`.
`export_c` turns them into a `ron::Nat` with `nat_decimal::from_decimal`,
which accepts only a run of decimal digits — so the scanner owes the run's
shape, and it is `skip_digits`' own invariant. -/

/-- A slice read, as a `getElem?` equation. -/
private theorem index_getElem? {t : Slice Std.U8} {i : Std.Usize} {x : Std.U8}
    (h : Slice.index_usize t i = ok x) : t.val[i.val]? = some x := by
  rw [Slice.index_usize] at h
  rcases hi : t.val[i.val]? with _ | y
  · rw [show t[i]? = t.val[i.val]? from rfl, hi] at h; simp at h
  · rw [show t[i]? = t.val[i.val]? from rfl, hi] at h
    exact congrArg some (Result.ok_injective h)

/-- A slice read at an in-range index, in the forward `= ok` form. -/
private theorem index_ok {t : Slice Std.U8} {i : Std.Usize} {x : Std.U8}
    (hi : i.val < t.val.length) (h : Slice.index_usize t i = ok x) :
    x = t.val[i.val] := by
  obtain ⟨y, hy, hyv⟩ := WP.spec_imp_exists (Slice.index_usize_spec t i hi)
  rw [hy] at h
  simp only [Result.ok.injEq] at h
  rw [← h, hyv]

/-- `is_digit`, as the `Nat` range. -/
private theorem is_digit_val {c : Std.U8} {w : Bool}
    (h : frontend.scan_scanner.is_digit c = ok w) :
    w = true ↔ (48 ≤ c.val ∧ c.val ≤ 57) := by
  rw [is_digit_refines h, isDigit]
  simp

/-- The digit run `skip_digits` walked over. -/
private theorem skip_digits_loop_digits {b : Slice Std.U8} (f : Nat) :
    ∀ (i j : Std.Usize), b.val.length - i.val ≤ f →
      frontend.scan_scanner.skip_digits_loop b i = ok j →
      i.val ≤ j.val ∧ ∀ (m : Nat) (hm : m < b.val.length), i.val ≤ m → m < j.val →
        48 ≤ (b.val[m]).val ∧ (b.val[m]).val ≤ 57 := by
  induction f with
  | zero =>
    intro i j hf h
    rw [frontend.scan_scanner.skip_digits_loop.eq_def] at h
    rw [ite_eq_right (show ¬ (i < Slice.len b) by scalar_tac)] at h
    have hij : i = j := by simpa using h
    subst hij
    exact ⟨le_refl _, fun m hm h1 h2 => absurd h2 (by omega)⟩
  | succ f ih =>
    intro i j hf h
    rw [frontend.scan_scanner.skip_digits_loop.eq_def] at h
    by_cases hlt : i < Slice.len b
    · rw [ite_eq_left hlt] at h
      have hi : i.val < b.val.length := by scalar_tac
      obtain ⟨c, hc, h⟩ := bind_eq_ok_iff.mp h
      obtain ⟨w, hw, h⟩ := bind_eq_ok_iff.mp h
      have hc' : c = b.val[i.val] := index_ok hi hc
      by_cases hwt : w = true
      · rw [ite_eq_left hwt] at h
        obtain ⟨i3, hi3, h⟩ := bind_eq_ok_iff.mp h
        have hv := usize_add_one_inv hi3
        obtain ⟨hle, hall⟩ := ih i3 j (by omega) h
        refine ⟨by omega, ?_⟩
        intro m hm h1 h2
        by_cases hmi : m = i.val
        · subst hmi; rw [← hc']; exact (is_digit_val hw).mp hwt
        · exact hall m hm (by omega) h2
      · rw [ite_eq_right hwt] at h
        have hij : i = j := by simpa using h
        subst hij
        exact ⟨le_refl _, fun m hm h1 h2 => absurd h2 (by omega)⟩
    · rw [ite_eq_right hlt] at h
      have hij : i = j := by simpa using h
      subst hij
      exact ⟨le_refl _, fun m hm h1 h2 => absurd h2 (by omega)⟩

/-- **`skip_digits` walks over decimal digits only.** -/
theorem skip_digits_digits {b : Slice Std.U8} {i j : Std.Usize}
    (h : frontend.scan_scanner.skip_digits b i = ok j) :
    i.val ≤ j.val ∧ ∀ (m : Nat) (hm : m < b.val.length), i.val ≤ m → m < j.val →
      48 ≤ (b.val[m]).val ∧ (b.val[m]).val ≤ 57 :=
  skip_digits_loop_digits (b.val.length - i.val) i j (le_refl _) h

/-- The port's `&b[st..en]`, inverted. -/
private theorem range_index_val {b s : Slice Std.U8} {st en : Std.Usize}
    (h : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) b
          { start := st, «end» := en } = ok s) :
    st.val ≤ en.val ∧ en.val ≤ b.val.length ∧ s.val = List.slice st.val en.val b.val := by
  rw [Slice.index_SliceIndexRangeUsizeSliceInst,
    core.slice.index.SliceIndexRangeUsizeSlice.index] at h
  split at h
  · rename_i hc
    refine ⟨by scalar_tac, by scalar_tac, ?_⟩
    simp only [Result.ok.injEq] at h
    rw [← h]; simp
  · exact absurd h fail_not_ok

/-- `to_vec` of a byte slice copies it. -/
private theorem to_vec_val {s : Slice Std.U8} {v : alloc.vec.Vec Std.U8}
    (h : alloc.slice.Slice.to_vec core.clone.CloneU8 s = ok v) : v.val = s.val := by
  have hc : ∀ x ∈ s.val, core.clone.CloneU8.clone x = ok x := by intro x _; rfl
  obtain ⟨y, hy, hyv⟩ :=
    WP.spec_imp_exists (alloc.slice.Slice.to_vec_spec core.clone.CloneU8 s hc)
  rw [h] at hy
  have hvy : v = y := by simpa using hy
  rw [hvy, hyv]
  rfl

/-! ## `decimal_digits` (`Scan/Scanner.lean:679-684 decimalValue?`)

The slow path of `scan_quoted_nat`: a quoted decimal written with escapes is
decoded first and then read as digits.  The port keeps the digits (deviation 4
of `scan_scanner.rs`'s module note), so its `decimal_digits` returns the code
points as bytes where `decimalValue?` folds them. -/

/-- A slice read at an in-range index, in the forward `= ok` form, at any
element type. -/
private theorem sindex_ok {α : Type} {t : Slice α} {i : Std.Usize} {x : α}
    (hi : i.val < t.val.length) (h : Slice.index_usize t i = ok x) :
    x = t.val[i.val] := by
  obtain ⟨y, hy, hyv⟩ := WP.spec_imp_exists (Slice.index_usize_spec t i hi)
  rw [hy] at h
  simp only [Result.ok.injEq] at h
  rw [← h, hyv]

/-- `as u8` on a code point that fits. -/
private theorem cast8_lift_val {x : Std.U32} {z : Std.U8} (hx : x.val < 256)
    (h : lift (Std.UScalar.cast .U8 x) = ok z) : z.val = x.val := by
  rw [← lift_val h, Std.UScalar.cast_val_eq]
  exact Nat.mod_eq_of_lt (by simpa using hx)

/-- A digit string: non-empty, every code point a decimal digit. -/
def DigitsU32 (l : List Std.U32) : Prop := l ≠ [] ∧ ∀ c ∈ l, 48 ≤ c.val ∧ c.val ≤ 57

/-- What `decimal_digits` returns. -/
def DecimalDigitsSpec (s : List Std.U32) : Option (alloc.vec.Vec Std.U8) → Prop
  | some ds => DigitsU32 s ∧ ds.val.map (·.val) = s.map (·.val)
  | none => ¬ DigitsU32 s

private theorem decimal_digits_loop_stop (s : Slice Std.U32) {k : Std.Usize}
    {out : alloc.vec.Vec Std.U8} {o : Option (alloc.vec.Vec Std.U8)}
    (hk : k.val ≤ s.val.length) (hlt : ¬ k < Slice.len s)
    (hout : out.val.map (·.val) = (s.val.take k.val).map (·.val))
    (hdig : ∀ m (_ : m < k.val) (hm' : m < s.val.length), 48 ≤ (s.val[m]).val ∧ (s.val[m]).val ≤ 57)
    (h : (if Slice.len s = 0#usize then ok none else ok (some out)) = ok o) :
    DecimalDigitsSpec s.val o := by
    have hke : k.val = s.val.length := by scalar_tac
    by_cases hn : Slice.len s = 0#usize
    · rw [ite_eq_left hn] at h
      have : o = none := by simpa using h.symm
      subst this
      have : s.val = [] := by
        have : s.val.length = 0 := by scalar_tac
        exact List.eq_nil_of_length_eq_zero this
      simp [DecimalDigitsSpec, DigitsU32, this]
    · rw [ite_eq_right hn] at h
      have : o = some out := by simpa using h.symm
      subst this
      rw [hke, List.take_length] at hout
      refine ⟨⟨?_, ?_⟩, hout⟩
      · intro hc; apply hn; rw [hc] at hke; scalar_tac
      · intro c hc
        obtain ⟨m, hm, hme⟩ := List.getElem_of_mem hc
        rw [← hme]; exact hdig m (by omega) hm

private theorem decimal_digits_loop_spec (s : Slice Std.U32) (f : Nat) :
    ∀ (k : Std.Usize) (out : alloc.vec.Vec Std.U8) (o : Option (alloc.vec.Vec Std.U8)),
      s.val.length - k.val ≤ f → k.val ≤ s.val.length →
      out.val.map (·.val) = (s.val.take k.val).map (·.val) →
      (∀ m (_ : m < k.val) (hm' : m < s.val.length), 48 ≤ (s.val[m]).val ∧ (s.val[m]).val ≤ 57) →
      frontend.scan_scanner.decimal_digits_loop s (Slice.len s) out k = ok o →
      DecimalDigitsSpec s.val o := by
  induction f with
  | zero =>
    intro k out o hf hk hout hdig h
    rw [frontend.scan_scanner.decimal_digits_loop.eq_def] at h
    rw [ite_eq_right (show ¬ (k < Slice.len s) by scalar_tac)] at h
    exact decimal_digits_loop_stop s hk (by scalar_tac) hout hdig h
  | succ f ih =>
    intro k out o hf hk hout hdig h
    rw [frontend.scan_scanner.decimal_digits_loop.eq_def] at h
    by_cases hlt : k < Slice.len s
    · rw [ite_eq_left hlt] at h
      have hkl : k.val < s.val.length := by scalar_tac
      obtain ⟨c, hc, h⟩ := bind_eq_ok_iff.mp h
      have hcv : c = s.val[k.val] := sindex_ok hkl hc
      have hnot : ¬ DigitsU32 s.val → DecimalDigitsSpec s.val none := id
      by_cases h48 : c < 48#u32
      · rw [ite_eq_left h48] at h
        have : o = none := by simpa using h.symm
        subst this
        apply hnot; rintro ⟨-, hall⟩
        have := hall c (by rw [hcv]; exact List.getElem_mem hkl)
        scalar_tac
      · rw [ite_eq_right h48] at h
        by_cases h57 : 57#u32 < c
        · rw [ite_eq_left h57] at h
          have : o = none := by simpa using h.symm
          subst this
          apply hnot; rintro ⟨-, hall⟩
          have := hall c (by rw [hcv]; exact List.getElem_mem hkl)
          scalar_tac
        · rw [ite_eq_right h57] at h
          obtain ⟨y, hy, h⟩ := bind_eq_ok_iff.mp h
          have hyv : y.val = c.val := cast8_lift_val (by scalar_tac) hy
          obtain ⟨out1, hpush, h⟩ := bind_eq_ok_iff.mp h
          obtain ⟨k1, hk1, h⟩ := bind_eq_ok_iff.mp h
          have hk1v := usize_add_one_inv hk1
          refine ih k1 out1 o (by omega) (by omega) ?_ ?_ h
          · rw [vec_push_val hpush, hk1v, List.map_append, hout, List.take_add_one,
              List.getElem?_eq_getElem hkl, List.map_append]
            simp only [List.map_cons, List.map_nil, Option.toList_some, hyv, hcv]
          · intro m hm hm'
            by_cases hmk : m < k.val
            · exact hdig m hmk hm'
            · have : m = k.val := by omega
              subst this
              rw [← hcv]; constructor <;> scalar_tac
    · rw [ite_eq_right hlt] at h
      exact decimal_digits_loop_stop s hk hlt hout hdig h

/-- **`decimal_digits` is `decimalValue?`'s test, keeping the digits.** -/
theorem decimal_digits_spec {s : Slice Std.U32} {o : Option (alloc.vec.Vec Std.U8)}
    (h : frontend.scan_scanner.decimal_digits s = ok o) : DecimalDigitsSpec s.val o := by
  rw [frontend.scan_scanner.decimal_digits] at h
  exact decimal_digits_loop_spec s (s.val.length) 0#usize _ o (by omega) (by simp)
    (by simp [alloc.vec.Vec.new]) (fun m hm => absurd hm (by simp)) h

/-- The slow path's digits are digits. -/
private theorem decimal_digits_digits {s : alloc.vec.Vec Std.U32} {ds : alloc.vec.Vec Std.U8}
    (h : frontend.scan_scanner.decimal_digits (alloc.vec.Vec.deref s) = ok (some ds)) :
    ds.val ≠ [] ∧ ∀ c ∈ ds.val, 48 ≤ c.val ∧ c.val ≤ 57 := by
  obtain ⟨⟨hne, hall⟩, hmap⟩ := decimal_digits_spec h
  refine ⟨fun hc => hne (by
    have := congrArg List.length hmap; rw [hc] at this; simp at this
    exact this), ?_⟩
  intro c hc
  have hm : c.val ∈ (alloc.vec.Vec.deref s).val.map (·.val) := by
    rw [← hmap]; exact List.mem_map_of_mem hc
  obtain ⟨d, hd, hdv⟩ := List.mem_map.mp hm
  rw [← hdv]; exact hall d hd

/-- **Every byte `scan_quoted_nat` returns is a decimal digit**, and there is
at least one — `skip_digits`' own invariant on the fast path, `decimal_digits`'
on the slow one.  This is what makes `nat_decimal::from_decimal` succeed on a
`natVal` literal the scanner accepted. -/
theorem scan_quoted_nat_digits {b : Slice Std.U8} {i : Std.Usize}
    {ds : alloc.vec.Vec Std.U8} {e : Std.Usize}
    (h : frontend.scan_scanner.scan_quoted_nat b i = ok (.Ok (ds, e))) :
    ds.val ≠ [] ∧ ∀ c ∈ ds.val, 48 ≤ c.val ∧ c.val ≤ 57 := by
  rw [frontend.scan_scanner.scan_quoted_nat] at h
  obtain ⟨c0, hc0, h⟩ := bind_eq_ok_iff.mp h
  split at h
  · simp [frontend.scan_scanner.err] at h
  obtain ⟨i2, hi2, h⟩ := bind_eq_ok_iff.mp h
  obtain ⟨e1, he1, h⟩ := bind_eq_ok_iff.mp h
  split at h
  · rename_i hne
    obtain ⟨c1, hc1, h⟩ := bind_eq_ok_iff.mp h
    split at h
    · obtain ⟨s, hs, h⟩ := bind_eq_ok_iff.mp h
      obtain ⟨v, hv, h⟩ := bind_eq_ok_iff.mp h
      obtain ⟨i4, hi4, h⟩ := bind_eq_ok_iff.mp h
      simp only [Result.ok.injEq, core.result.Result.Ok.injEq, Prod.mk.injEq] at h
      obtain ⟨hds, -⟩ := h
      obtain ⟨hle, hall⟩ := skip_digits_digits he1
      obtain ⟨h1, h2, h3⟩ := range_index_val hs
      have hval : ds.val = List.slice i2.val e1.val b.val := by
        rw [← hds, to_vec_val hv, h3]
      have hlen : ds.val.length = e1.val - i2.val := by
        rw [hval, List.slice_length]; omega
      have hne' : i2.val ≠ e1.val := fun hc => by simp at hne; exact hne (by scalar_tac)
      refine ⟨by intro hc; rw [hc] at hlen; simp at hlen; omega, ?_⟩
      intro c hcm
      obtain ⟨m, hm, hme⟩ := List.getElem_of_mem hcm
      have hm2 : i2.val + m < e1.val := by rw [hlen] at hm; omega
      have hmb : i2.val + m < b.val.length := by omega
      have hq : (List.slice i2.val e1.val b.val)[m]? = b.val[i2.val + m]? :=
        List.getElem?_slice i2.val e1.val m b.val ⟨by omega, by omega⟩
      rw [← hval, List.getElem?_eq_getElem hm, List.getElem?_eq_getElem hmb] at hq
      have heq : ds.val[m]'hm = b.val[i2.val + m]'hmb := Option.some.inj hq
      rw [← hme, heq]
      exact hall (i2.val + m) hmb (by omega) hm2
    · obtain ⟨r, -, h⟩ := bind_eq_ok_iff.mp h
      rcases r with ⟨s, e2⟩ | er
      · simp only [] at h
        obtain ⟨o, ho, h⟩ := bind_eq_ok_iff.mp h
        rcases o with _ | ds'
        · simp [frontend.scan_scanner.err] at h
        · simp only [Result.ok.injEq, core.result.Result.Ok.injEq, Prod.mk.injEq] at h
          rw [← h.1]; exact decimal_digits_digits ho
      · simp at h
  · obtain ⟨r, -, h⟩ := bind_eq_ok_iff.mp h
    rcases r with ⟨s, e2⟩ | er
    · simp only [] at h
      obtain ⟨o, ho, h⟩ := bind_eq_ok_iff.mp h
      rcases o with _ | ds'
      · simp [frontend.scan_scanner.err] at h
      · simp only [Result.ok.injEq, core.result.Result.Ok.injEq, Prod.mk.injEq] at h
        rw [← h.1]; exact decimal_digits_digits ho
    · simp at h

/-! ## `nat_decimal`: the `natVal` literal's value

`crates/con-ron-core/src/frontend/nat_decimal.rs` — no con-leche counterpart:
con-leche's `readNatAt` produces a Lean `Nat` straight from the digits, and the
port has to read them into its own bignum (`ron::nat`).  This section is what
`export_c::parse_expr_rec_d` needs to close the `natVal` deviation:

    from_decimal_refines :
      frontend.nat_decimal.from_decimal ds = ok (some n) →
      Nat.toNat n = digitsVal ds.val ∧ Nat.NatWF n

and `digitsVal ds.val` is `Abs.lean`'s `natOfDigits ⟨ds⟩` (`natOfDigits_eq`).
The value identity needs **no** side condition: the port's `digits[i] - 48` is
a `u8` subtraction, so a run that returned `ok` had every byte at `48` or
above, and `digitsVal`'s `c.val - 48` is the same `Nat` subtraction.  What the
digits *are* matters only for `from_decimal` not returning `none`, which is
`scan_quoted_nat_digits` above. -/

section NatDecimal

open ConRon.Refine.Nat (limbsToNat toNat NatWF limbsToNat_nil limbsToNat_cons)

/-- The decimal value of a list of digit bytes — `Abs.lean`'s `natOfDigits`,
on the list. -/
def digitsVal (l : List Std.U8) : Nat := l.foldl (fun a c => a * 10 + (c.val - 48)) 0

theorem natOfDigits_eq (ds : alloc.vec.Vec Std.U8) : natOfDigits ds = digitsVal ds.val := rfl

/-- Reading `l` into an accumulator shifts the accumulator by `10 ^ |l|`. -/
theorem foldl_digits (l : List Std.U8) : ∀ a : Nat,
    l.foldl (fun a c => a * 10 + (c.val - 48)) a = a * 10 ^ l.length + digitsVal l := by
  induction l with
  | nil => intro a; simp [digitsVal]
  | cons c l ih =>
    intro a
    simp only [List.foldl_cons, List.length_cons, digitsVal] at *
    rw [ih (a * 10 + (c.val - 48)), ih (0 * 10 + (c.val - 48))]
    ring

theorem digitsVal_cons (c : Std.U8) (l : List Std.U8) :
    digitsVal (c :: l) = (c.val - 48) * 10 ^ l.length + digitsVal l := by
  conv_lhs => rw [digitsVal, List.foldl_cons, foldl_digits]
  simp

theorem digitsVal_append (l₁ l₂ : List Std.U8) :
    digitsVal (l₁ ++ l₂) = digitsVal l₁ * 10 ^ l₂.length + digitsVal l₂ := by
  conv_lhs => rw [digitsVal, List.foldl_append]
  rw [← digitsVal, foldl_digits l₂ (digitsVal l₁)]

/-! ### `mul_add_small`: `limbs := limbs * m + a`

`nat_decimal.rs:40-56`, which is `ron::nat::mul_u64_from`'s loop with the
initial carry set to `a` and the carry returned rather than pushed.  The
invariant is `Refine/Nat.lean`'s `mul_u64_from_val`, with the pending carry
carried in the statement. -/

private theorem mul_add_small_loop_val (limbs : alloc.vec.Vec Std.U64) (m : Std.U64)
    (n : Std.Usize) (hn : n.val = limbs.val.length) :
    ∀ (d : Nat) (i : Std.Usize) (carry : Std.U64) (out o : alloc.vec.Vec Std.U64)
      (c' : Std.U64), limbs.val.length - i.val ≤ d →
      frontend.nat_decimal.mul_add_small_loop limbs m n out carry i = ok (o, c') →
      limbsToNat o.val + 2 ^ (64 * o.val.length) * c'.val
        = limbsToNat out.val + 2 ^ (64 * out.val.length) *
            (m.val * limbsToNat (limbs.val.drop i.val) + carry.val) := by
  have base : ∀ (i : Std.Usize) (carry : Std.U64) (out o : alloc.vec.Vec Std.U64)
      (c' : Std.U64), limbs.val.length ≤ i.val →
      frontend.nat_decimal.mul_add_small_loop limbs m n out carry i = ok (o, c') →
      limbsToNat o.val + 2 ^ (64 * o.val.length) * c'.val
        = limbsToNat out.val + 2 ^ (64 * out.val.length) *
            (m.val * limbsToNat (limbs.val.drop i.val) + carry.val) := by
    intro i carry out o c' hni h
    rw [frontend.nat_decimal.mul_add_small_loop.eq_def,
      ite_eq_right (show ¬ (i < n) by scalar_tac)] at h
    simp only [Result.ok.injEq, Prod.mk.injEq] at h
    rw [List.drop_eq_nil_of_le hni, ← h.1, ← h.2]
    simp [limbsToNat_nil]
  intro d
  induction d with
  | zero => intro i carry out o c' hd h; exact base i carry out o c' (by omega) h
  | succ d ih =>
    intro i carry out o c' hd h
    rcases Nat.lt_or_ge i.val limbs.val.length with hin | hin
    · rw [frontend.nat_decimal.mul_add_small_loop.eq_def,
        ite_eq_left (show i < n by scalar_tac)] at h
      obtain ⟨x, hx, h⟩ := bind_eq_ok_iff.mp h
      obtain ⟨x1, hx1, h⟩ := bind_eq_ok_iff.mp h
      obtain ⟨x2, hx2, h⟩ := bind_eq_ok_iff.mp h
      obtain ⟨p, hp, h⟩ := bind_eq_ok_iff.mp h
      obtain ⟨x3, hx3, h⟩ := bind_eq_ok_iff.mp h
      obtain ⟨t, ht, h⟩ := bind_eq_ok_iff.mp h
      obtain ⟨lo, hlo, h⟩ := bind_eq_ok_iff.mp h
      obtain ⟨out1, hout1, h⟩ := bind_eq_ok_iff.mp h
      obtain ⟨s, hs, h⟩ := bind_eq_ok_iff.mp h
      obtain ⟨hi64, hhi, h⟩ := bind_eq_ok_iff.mp h
      obtain ⟨i7, hi7, h⟩ := bind_eq_ok_iff.mp h
      have hx' : x = limbs.val[i.val] := by
        have hg := ExprOps.vec_index_getElem? hx
        rw [List.getElem?_eq_getElem hin, Option.some.injEq] at hg
        exact hg.symm
      have hxv : x1.val = x.val := by
        rw [← lift_val hx1, Std.UScalar.cast_val_eq]
        exact Nat.mod_eq_of_lt (by scalar_tac)
      have hmv : x2.val = m.val := by
        rw [← lift_val hx2, Std.UScalar.cast_val_eq]
        exact Nat.mod_eq_of_lt (by scalar_tac)
      have hcv : x3.val = carry.val := by
        rw [← lift_val hx3, Std.UScalar.cast_val_eq]
        exact Nat.mod_eq_of_lt (by scalar_tac)
      have hpv : p.val = x.val * m.val := by
        have := (Nat.umul_val hp).2; rw [hxv, hmv] at this; exact this
      have htv : t.val = x.val * m.val + carry.val := by
        have := Nat.uadd_val ht; rw [hpv, hcv] at this; exact this
      have hsv : s.val = t.val / 2 ^ 64 := by
        have := (Nat.ushiftRightI_val hs).2; simpa using this
      have hlov : lo.val = t.val % 2 ^ 64 := by
        rw [← lift_val hlo]; exact Std.UScalar.cast_val_eq _ _
      have hhiv : hi64.val = s.val := by
        rw [← lift_val hhi, Std.UScalar.cast_val_eq]
        refine Nat.mod_eq_of_lt ?_
        rw [hsv, htv]
        have hx64 : x.val < 2 ^ 64 := by scalar_tac
        have hm64 : m.val < 2 ^ 64 := by scalar_tac
        have hc64 : carry.val < 2 ^ 64 := by scalar_tac
        refine Nat.div_lt_of_lt_mul ?_
        calc x.val * m.val + carry.val
            < (2 ^ 64 - 1) * (2 ^ 64 - 1) + 2 ^ 64 := by
              exact Nat.add_lt_add_of_le_of_lt (Nat.mul_le_mul (by omega) (by omega)) hc64
          _ ≤ 2 ^ 64 * 2 ^ 64 := by
              have h64 : (2 : Nat) ^ 64 = 18446744073709551616 := Nat.pow_two_64
              rw [h64]; omega
      have hword : lo.val + 2 ^ 64 * hi64.val = m.val * x.val + carry.val := by
        rw [hlov, hhiv, hsv, htv]
        have := Nat.mod_add_div (x.val * m.val + carry.val) (2 ^ 64)
        rw [Nat.mul_comm m.val]
        omega
      have hi7v : i7.val = i.val + 1 := by have := Nat.uadd_val hi7; simpa using this
      have hIH := ih i7 hi64 out1 o c' (by omega) h
      rw [vec_push_val hout1, hi7v] at hIH
      simp only [List.length_append, List.length_cons, List.length_nil,
        Nat.limbsToNat_append, limbsToNat_cons, limbsToNat_nil,
        Nat.mul_zero, Nat.add_zero] at hIH
      rw [show 64 * (out.val.length + (0 + 1)) = 64 * out.val.length + 64 by omega,
        Nat.pow_add] at hIH
      rw [List.drop_eq_getElem_cons hin, limbsToNat_cons, ← hx']
      exact Nat.shl_step_arith _ _ _ _ _ _ _ _ _ _ hIH hword
    · exact base i carry out o c' hin h

/-- **`nat_decimal::mul_add_small` is `limbs * m + a`** (`nat_decimal.rs:40-56`). -/
theorem mul_add_small_val {limbs out : alloc.vec.Vec Std.U64} {m a : Std.U64}
    (h : frontend.nat_decimal.mul_add_small limbs m a = ok out) :
    limbsToNat out.val = m.val * limbsToNat limbs.val + a.val := by
  rw [frontend.nat_decimal.mul_add_small] at h
  obtain ⟨i, -, h⟩ := bind_eq_ok_iff.mp h
  obtain ⟨⟨o, c'⟩, hloop, h⟩ := bind_eq_ok_iff.mp h
  have hkey := mul_add_small_loop_val limbs m (alloc.vec.Vec.len limbs) (by scalar_tac)
    limbs.val.length 0#usize a (alloc.vec.Vec.with_capacity Std.U64 i) o c'
    (by omega) hloop
  have h0 : (0#usize : Std.Usize).val = 0 := by scalar_tac
  rw [h0] at hkey
  simp only [alloc.vec.Vec.with_capacity, alloc.vec.Vec.new, alloc.vec.Vec.from_val,
    limbsToNat_nil, List.length_nil, Nat.mul_zero, pow_zero, Nat.one_mul,
    Nat.zero_add, List.drop_zero] at hkey
  replace h : (if (c' != 0#u64) = true then alloc.vec.Vec.push o c' else ok o) = ok out := h
  split at h
  · rw [vec_push_val h, Nat.limbsToNat_append]
    simp only [limbsToNat_cons, limbsToNat_nil, Nat.mul_zero, Nat.add_zero]
    exact hkey
  · rename_i hz
    have hzv : c'.val = 0 := by scalar_tac
    simp only [Result.ok.injEq] at h
    rw [← h]
    rw [hzv, Nat.mul_zero, Nat.add_zero] at hkey
    exact hkey

/-! ### The chunk loops -/

/-- The inner loop: nineteen digits at a time into a machine word.  The `u8`
subtraction is what makes `digitsVal`'s `c.val - 48` the same `Nat`. -/
private theorem chunk_loop_val (digits : Slice Std.U8) (i k : Std.Usize) :
    ∀ (d : Nat) (j : Std.Usize) (chunk pow c' p' : Std.U64), k.val - j.val ≤ d →
      j.val ≤ k.val → i.val + k.val ≤ digits.val.length →
      frontend.nat_decimal.from_decimal_go_loop0_loop0 digits i k chunk pow j
        = ok (c', p') →
      c'.val = chunk.val * 10 ^ (k.val - j.val)
          + digitsVal (((digits.val.drop (i.val + j.val)).take (k.val - j.val)))
        ∧ p'.val = pow.val * 10 ^ (k.val - j.val) := by
  intro d
  induction d with
  | zero =>
    intro j chunk pow c' p' hd hjk hik h
    rw [frontend.nat_decimal.from_decimal_go_loop0_loop0.eq_def,
      ite_eq_right (show ¬ (j < k) by scalar_tac)] at h
    simp only [Result.ok.injEq, Prod.mk.injEq] at h
    rw [show k.val - j.val = 0 by omega]
    simp [← h.1, ← h.2, digitsVal]
  | succ d ih =>
    intro j chunk pow c' p' hd hjk hik h
    rcases Nat.lt_or_ge j.val k.val with hjk' | hjk'
    · rw [frontend.nat_decimal.from_decimal_go_loop0_loop0.eq_def,
        ite_eq_left (show j < k by scalar_tac)] at h
      obtain ⟨a1, ha1, h⟩ := bind_eq_ok_iff.mp h
      obtain ⟨a2, ha2, h⟩ := bind_eq_ok_iff.mp h
      obtain ⟨a3, ha3, h⟩ := bind_eq_ok_iff.mp h
      obtain ⟨a4, ha4, h⟩ := bind_eq_ok_iff.mp h
      obtain ⟨a5, ha5, h⟩ := bind_eq_ok_iff.mp h
      obtain ⟨chunk1, hchunk1, h⟩ := bind_eq_ok_iff.mp h
      obtain ⟨pow1, hpow1, h⟩ := bind_eq_ok_iff.mp h
      obtain ⟨j1, hj1, h⟩ := bind_eq_ok_iff.mp h
      have ha1v : a1.val = chunk.val * 10 := by
        have := (Nat.umul_val ha1).2; simpa using this
      have ha2v : a2.val = i.val + j.val := by have := Nat.uadd_val ha2; simpa using this
      have hidx : i.val + j.val < digits.val.length := by omega
      have ha3' : a3 = digits.val[i.val + j.val]'hidx := by
        have hg := index_getElem? ha3
        rw [ha2v, List.getElem?_eq_getElem hidx, Option.some.injEq] at hg
        exact hg.symm
      have ha4v : a3.val = a4.val + 48 := by
        have := uscalar_sub_add ha4; simpa using this
      have ha5v : a5.val = a4.val := by
        rw [← lift_val ha5]; exact Std.U8.cast_U64_val_eq a4
      have hchunkv : chunk1.val = chunk.val * 10 + (a3.val - 48) := by
        have := Nat.uadd_val hchunk1; rw [ha1v, ha5v] at this; omega
      have hpowv : pow1.val = pow.val * 10 := by
        have := (Nat.umul_val hpow1).2; simpa using this
      have hj1v : j1.val = j.val + 1 := by have := Nat.uadd_val hj1; simpa using this
      obtain ⟨hc, hp⟩ := ih j1 chunk1 pow1 c' p' (by omega) (by omega) hik h
      rw [hj1v] at hc hp
      have hdrop : (digits.val.drop (i.val + j.val)).take (k.val - j.val)
          = digits.val[i.val + j.val]'hidx ::
            (digits.val.drop (i.val + (j.val + 1))).take (k.val - (j.val + 1)) := by
        rw [show i.val + (j.val + 1) = (i.val + j.val) + 1 by omega,
          List.drop_eq_getElem_cons hidx,
          show k.val - j.val = (k.val - (j.val + 1)) + 1 by omega, List.take_succ_cons]
      have hlen : ((digits.val.drop (i.val + (j.val + 1))).take (k.val - (j.val + 1))).length
          = k.val - (j.val + 1) := by
        rw [List.length_take, List.length_drop]; omega
      constructor
      · rw [hc, hchunkv, hdrop, digitsVal_cons, hlen, ← ha3',
          show k.val - j.val = (k.val - (j.val + 1)) + 1 by omega, pow_succ]
        ring
      · rw [hp, hpowv, show k.val - j.val = (k.val - (j.val + 1)) + 1 by omega, pow_succ]
        ring
    · rw [frontend.nat_decimal.from_decimal_go_loop0_loop0.eq_def,
        ite_eq_right (show ¬ (j < k) by scalar_tac)] at h
      simp only [Result.ok.injEq, Prod.mk.injEq] at h
      rw [show k.val - j.val = 0 by omega]
      simp [← h.1, ← h.2, digitsVal]

/-- The outer loop: one `mul_add_small` per chunk. -/
private theorem from_decimal_go_loop_val (digits : Slice Std.U8) (n : Std.Usize)
    (hn : n.val = digits.val.length) :
    ∀ (d : Nat) (i : Std.Usize) (acc out : alloc.vec.Vec Std.U64), n.val - i.val ≤ d →
      i.val ≤ n.val →
      frontend.nat_decimal.from_decimal_go_loop0 digits n acc i = ok out →
      limbsToNat out.val
        = limbsToNat acc.val * 10 ^ (n.val - i.val) + digitsVal (digits.val.drop i.val) := by
  intro d
  induction d with
  | zero =>
    intro i acc out hd hin h
    rw [frontend.nat_decimal.from_decimal_go_loop0.eq_def,
      ite_eq_right (show ¬ (i < n) by scalar_tac)] at h
    simp only [Result.ok.injEq] at h
    rw [← h, show n.val - i.val = 0 by omega,
      List.drop_eq_nil_of_le (by omega)]
    simp [digitsVal]
  | succ d ih =>
    intro i acc out hd hin h
    rcases Nat.lt_or_ge i.val n.val with hlt | hge
    · rw [frontend.nat_decimal.from_decimal_go_loop0.eq_def,
        ite_eq_left (show i < n by scalar_tac)] at h
      obtain ⟨k, hk, h⟩ := bind_eq_ok_iff.mp h
      obtain ⟨k1, hk1, h⟩ := bind_eq_ok_iff.mp h
      obtain ⟨⟨chunk, pow⟩, hcl, h⟩ := bind_eq_ok_iff.mp h
      obtain ⟨limbs1, hml, h⟩ := bind_eq_ok_iff.mp h
      obtain ⟨i1, hi1, h⟩ := bind_eq_ok_iff.mp h
      have hkv : k.val = n.val - i.val := by have := uscalar_sub_add hk; omega
      have hk1v : k1.val ≤ k.val ∧ 1 ≤ k1.val := by
        rw [frontend.nat_decimal.CHUNK_DIGITS] at hk1
        split at hk1 <;> rename_i hgt <;>
          simp only [Result.ok.injEq] at hk1 <;> rw [← hk1] <;> constructor <;> scalar_tac
      have hi1v : i1.val = i.val + k1.val := by have := Nat.uadd_val hi1; simpa using this
      obtain ⟨hc, hp⟩ := chunk_loop_val digits i k1 k1.val 0#usize 0#u64 1#u64 chunk pow
        (by scalar_tac) (by scalar_tac) (by omega) hcl
      have h0 : (0#usize : Std.Usize).val = 0 := by scalar_tac
      rw [h0] at hc hp
      simp only [Nat.sub_zero, Nat.add_zero] at hc hp
      have hcv : chunk.val = digitsVal ((digits.val.drop i.val).take k1.val) := by
        rw [hc]
        simp only [show (0#u64 : Std.U64).val = 0 from by scalar_tac, Nat.zero_mul,
          Nat.zero_add]
      have hpv : pow.val = 10 ^ k1.val := by
        rw [hp]
        simp only [show (1#u64 : Std.U64).val = 1 from by scalar_tac, Nat.one_mul]
      have hmlv := mul_add_small_val hml
      have hIH := ih i1 limbs1 out (by omega) (by omega) h
      rw [hi1v, hmlv, hcv] at hIH
      rw [hIH]
      have hsplit : digits.val.drop i.val
          = (digits.val.drop i.val).take k1.val ++ (digits.val.drop (i.val + k1.val)) := by
        rw [← List.drop_drop]
        exact (List.take_append_drop k1.val (digits.val.drop i.val)).symm
      have hlen : (digits.val.drop (i.val + k1.val)).length = n.val - (i.val + k1.val) := by
        rw [List.length_drop]; omega
      rw [hpv]
      conv_rhs => rw [hsplit]
      rw [digitsVal_append, hlen,
        show n.val - i.val = k1.val + (n.val - (i.val + k1.val)) by omega, pow_add]
      ring
    · rw [frontend.nat_decimal.from_decimal_go_loop0.eq_def,
        ite_eq_right (show ¬ (i < n) by scalar_tac)] at h
      simp only [Result.ok.injEq] at h
      rw [← h, show n.val - i.val = 0 by omega, List.drop_eq_nil_of_le (by omega)]
      simp [digitsVal]

/-- **`read_chunks` is the chunk loop's value**, normalised — the base case of
the split, and the whole of a literal of at most `BASE_DIGITS` digits. -/
private theorem read_chunks_val {ds : Slice Std.U8} {n : ron.nat.Nat}
    (h : frontend.nat_decimal.read_chunks ds = ok n) :
    toNat n = digitsVal ds.val ∧ NatWF n := by
  rw [frontend.nat_decimal.read_chunks] at h
  obtain ⟨v, hv, h⟩ := bind_eq_ok_iff.mp h
  rw [frontend.nat_decimal.from_decimal_go] at hv
  have hkey := from_decimal_go_loop_val ds (Slice.len ds) (by scalar_tac)
    ds.val.length 0#usize (alloc.vec.Vec.new Std.U64) v (by scalar_tac) (by scalar_tac) hv
  have h0 : (0#usize : Std.Usize).val = 0 := by scalar_tac
  rw [h0] at hkey
  simp only [alloc.vec.Vec.new, alloc.vec.Vec.from_val, limbsToNat_nil, Nat.zero_mul,
    Nat.zero_add, List.drop_zero] at hkey
  obtain ⟨hnv, hwf⟩ := Nat.norm_refines h
  exact ⟨by rw [hnv, hkey], hwf⟩

/-! ### The split: `power_table`, `split_level`, `read_split`

`nat_decimal.rs`'s divide and conquer.  Every lemma is partial correctness by
the function's `fixpoint_induct` (`partial_induct`): no index bound and no
length relation between the table and the literal is needed, because an
out-of-range `pows[t]` is a `fail`, about which an `= ok` lemma says nothing.
What the value needs is that entry `t` of the table is `10 ^ (19 · 2 ^ t)`
(`PowTable`), that `split_level` returns `d = 19 · 2 ^ t`, and
`digitsVal_append`. -/

/-- The power table's invariant: every entry `t` is `10 ^ (19 · 2 ^ t)`. -/
def PowTable (pows : alloc.vec.Vec ron.nat.Nat) : Prop :=
  ∀ (t : Nat) (x : ron.nat.Nat), pows.val[t]? = some x → toNat x = 10 ^ (19 * 2 ^ t)

private theorem power_table_loop_val (n : Std.Usize) :
    ∀ (pows : alloc.vec.Vec ron.nat.Nat) (d t : Std.Usize) (out : alloc.vec.Vec ron.nat.Nat),
      PowTable pows → pows.val.length = t.val + 1 →
      frontend.nat_decimal.power_table_loop n pows d t = ok out → PowTable out := by
  partial_induct frontend.nat_decimal.power_table_loop
  intro g ih pows d t out hP hlen h
  beta_reduce at h
  obtain ⟨i, hi, h⟩ := bind_eq_ok_iff.mp h
  obtain ⟨i1, -, h⟩ := bind_eq_ok_iff.mp h
  obtain ⟨i2, -, h⟩ := bind_eq_ok_iff.mp h
  split at h
  · obtain ⟨x, hx, h⟩ := bind_eq_ok_iff.mp h
    obtain ⟨sq, hsq, h⟩ := bind_eq_ok_iff.mp h
    obtain ⟨pows1, hp1, h⟩ := bind_eq_ok_iff.mp h
    obtain ⟨t1, ht1, h⟩ := bind_eq_ok_iff.mp h
    have hxv : toNat x = 10 ^ (19 * 2 ^ t.val) := hP _ _ (ExprOps.vec_index_getElem? hx)
    have hsqv : toNat sq = 10 ^ (19 * 2 ^ (t.val + 1)) := by
      rw [(Nat.mul_refines hsq).1, hxv, ← pow_add, pow_succ]; ring_nf
    have hp1v := vec_push_val hp1
    have ht1v : t1.val = t.val + 1 := by have := Nat.uadd_val ht1; simpa using this
    refine ih pows1 i t1 out ?_ (by rw [hp1v, ht1v]; simp [hlen]) h
    intro k y hk
    rw [hp1v] at hk
    rcases Nat.lt_or_ge k pows.val.length with hkl | hkl
    · rw [List.getElem?_append_left hkl] at hk
      exact hP k y hk
    · rw [List.getElem?_append_right hkl] at hk
      have hk0 : k - pows.val.length = 0 := by
        by_contra hc
        rw [List.getElem?_eq_none (by simp; omega)] at hk
        simp at hk
      rw [hk0] at hk
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hk
      rw [← hk, hsqv, show k = t.val + 1 by omega]
  · simp only [Result.ok.injEq] at h
    rw [← h]
    exact hP

/-- **`power_table` is the table of powers** `10 ^ (19 · 2 ^ t)`. -/
private theorem power_table_val {n : Std.Usize} {pows : alloc.vec.Vec ron.nat.Nat}
    (h : frontend.nat_decimal.power_table n = ok pows) : PowTable pows := by
  rw [frontend.nat_decimal.power_table] at h
  obtain ⟨p0, hp0, h⟩ := bind_eq_ok_iff.mp h
  obtain ⟨pows0, hpows0, h⟩ := bind_eq_ok_iff.mp h
  have hv := vec_push_val hpows0
  simp only [alloc.vec.Vec.new, alloc.vec.Vec.from_val, List.nil_append] at hv
  have h0 : (0#usize : Std.Usize).val = 0 := by scalar_tac
  refine power_table_loop_val n pows0 _ _ pows ?_ (by rw [hv, h0]; rfl) h
  intro k y hk
  rw [hv] at hk
  rcases k with _ | k
  · simp only [List.getElem?_cons_zero, Option.some.injEq] at hk
    rw [← hk, (Nat.from_u64_refines hp0).1]
    norm_num
  · simp at hk

private theorem split_level_loop_val (len : Std.Usize) :
    ∀ (d t : Std.Usize) (r : Std.Usize × Std.Usize), d.val = 19 * 2 ^ t.val →
      frontend.nat_decimal.split_level_loop len d t = ok r → r.2.val = 19 * 2 ^ r.1.val := by
  partial_induct frontend.nat_decimal.split_level_loop
  intro g ih d t r hd h
  beta_reduce at h
  obtain ⟨i, hi, h⟩ := bind_eq_ok_iff.mp h
  obtain ⟨i1, -, h⟩ := bind_eq_ok_iff.mp h
  obtain ⟨i2, -, h⟩ := bind_eq_ok_iff.mp h
  split at h
  · obtain ⟨t1, ht1, h⟩ := bind_eq_ok_iff.mp h
    have hiv : i.val = d.val + d.val := Nat.uadd_val hi
    have ht1v : t1.val = t.val + 1 := by have := Nat.uadd_val ht1; simpa using this
    exact ih i t1 r (by rw [hiv, ht1v, hd, pow_succ]; ring) h
  · simp only [Result.ok.injEq] at h
    rw [← h]
    exact hd

/-- **`read_split` reads the run's value**: the high part times the table's
`10 ^ d`, plus the low part of `d` digits. -/
private theorem read_split_val (pows : alloc.vec.Vec ron.nat.Nat) (hP : PowTable pows) :
    ∀ (ds : Slice Std.U8) (n : ron.nat.Nat),
      frontend.nat_decimal.read_split ds pows = ok n →
      toNat n = digitsVal ds.val ∧ NatWF n := by
  partial_induct frontend.nat_decimal.read_split
  intro g ih ds n h
  beta_reduce at h
  dsimp only at h
  split at h
  · exact read_chunks_val h
  obtain ⟨⟨t, d⟩, htd, h⟩ := bind_eq_ok_iff.mp h
  obtain ⟨m, hm, h⟩ := bind_eq_ok_iff.mp h
  obtain ⟨s, hs, h⟩ := bind_eq_ok_iff.mp h
  obtain ⟨hi, hhi, h⟩ := bind_eq_ok_iff.mp h
  obtain ⟨s1, hs1, h⟩ := bind_eq_ok_iff.mp h
  obtain ⟨lo, hlo, h⟩ := bind_eq_ok_iff.mp h
  obtain ⟨p, hp, h⟩ := bind_eq_ok_iff.mp h
  obtain ⟨sh, hsh, h⟩ := bind_eq_ok_iff.mp h
  have hdv : d.val = 19 * 2 ^ t.val :=
    split_level_loop_val _ _ _ (t, d) (by rw [frontend.nat_decimal.CHUNK_DIGITS]; simp) htd
  have hlen : (Slice.len ds).val = ds.val.length := by scalar_tac
  have hmv : (Slice.len ds).val = m.val + d.val := uscalar_sub_add hm
  obtain ⟨-, -, hsv⟩ := range_index_val hs
  obtain ⟨-, -, hs1v⟩ := range_index_val hs1
  have hpv : toNat p = 10 ^ d.val := by
    rw [hP t.val p (ExprOps.vec_index_getElem? hp), hdv]
  obtain ⟨hhiv, -⟩ := ih s hi hhi
  obtain ⟨hlov, -⟩ := ih s1 lo hlo
  obtain ⟨hshv, -⟩ := Nat.mul_refines hsh
  obtain ⟨hnv, hwf⟩ := Nat.add_refines h
  refine ⟨?_, hwf⟩
  have h0 : (0#usize : Std.Usize).val = 0 := by scalar_tac
  rw [h0, List.slice_zero_j] at hsv
  have hdrop : List.slice m.val (Slice.len ds).val ds.val = ds.val.drop m.val := by
    rw [List.slice, List.take_of_length_le]
    rw [List.length_drop]; omega
  rw [hdrop] at hs1v
  have hdl : (ds.val.drop m.val).length = d.val := by rw [List.length_drop]; omega
  rw [hnv, hshv, hpv, hhiv, hlov, hsv, hs1v, ← hdl, ← digitsVal_append,
    List.take_append_drop]

/-- **`nat_decimal::from_decimal` reads the literal's value** — the accept
direction, which needs no side condition: the port's `digits[i] - 48` is a
`u8` subtraction, so a run that returned `ok` had every byte at `48` or above,
and `digitsVal`'s `c.val - 48` is the same `Nat` subtraction. -/
theorem from_decimal_refines {ds : Slice Std.U8} {n : ron.nat.Nat}
    (h : frontend.nat_decimal.from_decimal ds = ok (some n)) :
    toNat n = digitsVal ds.val ∧ NatWF n := by
  rw [frontend.nat_decimal.from_decimal] at h
  dsimp only at h
  split at h
  · simp at h
  obtain ⟨bb, -, h⟩ := bind_eq_ok_iff.mp h
  split at h
  · split at h
    · obtain ⟨v, hv, h⟩ := bind_eq_ok_iff.mp h
      simp only [Result.ok.injEq, Option.some.injEq] at h
      subst h
      exact read_chunks_val hv
    · obtain ⟨pows, hpows, h⟩ := bind_eq_ok_iff.mp h
      obtain ⟨v, hv, h⟩ := bind_eq_ok_iff.mp h
      simp only [Result.ok.injEq, Option.some.injEq] at h
      subst h
      exact read_split_val pows (power_table_val hpows) ds v hv
  · simp at h

/-! ### No `none` for a literal the scanner produced

`export_c::parse_expr_rec_d` turns a `from_decimal` `none` into a `LineErr`,
and con-leche's `parseExprRecD` on a `.natVal` **cannot fail** — so a `none`
the proof could not rule out would be the port claiming con-leche rejects a
literal it accepts, which is the shape of a port bug.  It cannot happen:
`scan_quoted_nat` hands over a non-empty run of decimal digits, `all_digits`
accepts it, and every other arm of `from_decimal` returns `some`.  Like every
lemma above, this is partial correctness (`= ok o →`): that the reads
themselves terminate without a `fail` is what `NatValSpec` does not ask, and
would need the totality of `ron::nat::mul` and `add`. -/

/-! #### `all_digits` -/

private theorem all_digits_loop_ok (digits : Slice Std.U8) (n : Std.Usize)
    (hn : n.val = digits.val.length)
    (hd : ∀ (m : Nat) (hm : m < digits.val.length),
      48 ≤ (digits.val[m]).val ∧ (digits.val[m]).val ≤ 57) :
    ∀ (d : Nat) (i : Std.Usize), n.val - i.val ≤ d →
      frontend.nat_decimal.all_digits_loop digits n i = ok true := by
  intro d
  induction d with
  | zero =>
    intro i hd'
    rw [frontend.nat_decimal.all_digits_loop.eq_def,
      ite_eq_right (show ¬ (i < n) by scalar_tac)]
  | succ d ih =>
    intro i hd'
    rcases Nat.lt_or_ge i.val n.val with hlt | hge
    · have hi : i.val < digits.val.length := by omega
      obtain ⟨hlo, hhi⟩ := hd i.val hi
      have hmax : i.val + 1 ≤ Std.Usize.max := by
        have := Slice.length_ineq digits; omega
      obtain ⟨w, hw, hwv⟩ := usize_add_ok hmax
      rw [frontend.nat_decimal.all_digits_loop.eq_def,
        ite_eq_left (show i < n by scalar_tac)]
      simp only [slice_index_ok hi, bind_ok,
        ite_eq_right (show ¬ (digits.val[i.val] < 48#u8) by scalar_tac),
        ite_eq_right (show ¬ (digits.val[i.val] > 57#u8) by scalar_tac), hw]
      exact ih w (by omega)
    · rw [frontend.nat_decimal.all_digits_loop.eq_def,
        ite_eq_right (show ¬ (i < n) by scalar_tac)]

private theorem all_digits_ok (digits : Slice Std.U8)
    (hd : ∀ (m : Nat) (hm : m < digits.val.length),
      48 ≤ (digits.val[m]).val ∧ (digits.val[m]).val ≤ 57) :
    frontend.nat_decimal.all_digits digits = ok true := by
  rw [frontend.nat_decimal.all_digits]
  exact all_digits_loop_ok digits (Slice.len digits) (by scalar_tac) hd
    digits.val.length 0#usize (by scalar_tac)

/-- **`nat_decimal::from_decimal` never declines a non-empty run of decimal
digits.**  With `scan_quoted_nat_digits` this rules out the `none` arm at the
one call site, so `export_c` never reports `BadNatVal` for a literal the
scanner accepted — which is what keeps the port from claiming con-leche
rejects a `natVal` con-leche in fact reads. -/
theorem from_decimal_some {ds : Slice Std.U8} {o : Option ron.nat.Nat} (hne : ds.val ≠ [])
    (hd : ∀ c ∈ ds.val, 48 ≤ c.val ∧ c.val ≤ 57)
    (h : frontend.nat_decimal.from_decimal ds = ok o) : ∃ n, o = some n := by
  have hd' : ∀ (m : Nat) (hm : m < ds.val.length),
      48 ≤ (ds.val[m]).val ∧ (ds.val[m]).val ≤ 57 :=
    fun m hm => hd _ (List.getElem_mem hm)
  have hlen : 0 < ds.val.length := by
    rcases hv : ds.val with _ | ⟨c, l⟩
    · exact absurd hv hne
    · simp
  rw [frontend.nat_decimal.from_decimal,
    ite_eq_right (show ¬ (Slice.len ds = 0#usize) by scalar_tac)] at h
  simp only [all_digits_ok ds hd', bind_ok, ite_true] at h
  split at h
  · obtain ⟨v, -, h⟩ := bind_eq_ok_iff.mp h
    exact ⟨v, (Result.ok_injective h).symm⟩
  · obtain ⟨pows, -, h⟩ := bind_eq_ok_iff.mp h
    obtain ⟨v, -, h⟩ := bind_eq_ok_iff.mp h
    exact ⟨v, (Result.ok_injective h).symm⟩

end NatDecimal


/-! ## `scan_string` (`Scan/Scanner.lean:657-677`)

`scanString` slices the body out and hands it to `unescapeGo`, or validates it
with `String.fromUTF8?`; the port does exactly the same, with `utf8_decode`
standing for `String.fromUTF8?`.  The two decoders are stated as `Prop`s
here and proved below (`utf8_decode_spec`, `unescape_spec`). -/

/-- **What the port's UTF-8 decoder owes con-leche.**  `scan_scanner::utf8_decode`
has no con-leche counterpart: it stands for Lean's own `String.fromUTF8?`,
which `scanString` calls on an escape-free body.  So the agreement is a
statement about a *primitive*, not a loop-for-loop refinement of a ported
function. -/
def Utf8DecodeSpec : Prop :=
  ∀ (b : Slice Std.U8) (j e : Std.Usize) (o : Option (alloc.vec.Vec Std.U32)),
    frontend.scan_scanner.utf8_decode b j e = ok o →
    o.map absString = String.fromUTF8? ((absBytes b).extract j.val e.val)

/-- The escape decoder's outcome against con-leche's: the same string, or a
failure whose tag is con-leche's. -/
def UnescRel (o : core.result.Result (alloc.vec.Vec Std.U32) frontend.scan_records.ErrTag)
    (x : Except ConLeche.Frontend.ErrTag String) : Prop :=
  match o with
  | .Ok s => x = .ok (absString s)
  | .Err t => ∃ t', absErrTag t = some t' ∧ x = .error t'

/-- **What the port's escape decoder owes con-leche's**: `unescape_go` from
the start of the body, onto the empty string, is `unescapeGo` there. -/
def UnescapeSpec : Prop :=
  ∀ (b : Slice Std.U8)
    (o : core.result.Result (alloc.vec.Vec Std.U32) frontend.scan_records.ErrTag),
    frontend.scan_scanner.unescape_go b 0#usize (alloc.vec.Vec.new Std.U32) = ok o →
    UnescRel o (unescapeGo (absBytes b) 0 "")

/-- The port's `&b[st..en]` as con-leche's `ByteArray.extract`. -/
theorem absBytes_range {b body : Slice Std.U8} {st en : Std.Usize}
    (h : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) b
          { start := st, «end» := en } = ok body) :
    absBytes body = (absBytes b).extract st.val en.val := by
  obtain ⟨h1, h2, h3⟩ := range_index_val h
  ext1
  simp [absBytes, h3, List.slice, List.map_take, List.map_drop,
    List.extract_eq_take_drop]

/-- The port's `0` position is con-leche's. -/
theorem absPos_zero : absPos (0#usize) = (0 : USize) := by
  apply USize.toNat_inj.mp
  rw [absPos_toNat]
  simp

/-- **`scan_scanner::scan_string` refines `scanString`** (`Scan/Scanner.lean:657-677
scanString`), under the two `Prop`s above. -/
theorem scan_string_refines (hu : Utf8DecodeSpec) (hun : UnescapeSpec)
    {b : Slice Std.U8} {i : Std.Usize}
    {o : core.result.Result ((alloc.vec.Vec Std.U32) × Std.Usize)
      frontend.scan_records.ScanErr}
    (h : frontend.scan_scanner.scan_string b i = ok o) :
    ScanSim absString o (scanString (absBytes b) (absPos i)) := by
  rw [frontend.scan_scanner.scan_string] at h
  rw [scanString]
  obtain ⟨c, hc, h⟩ := bind_eq_ok_iff.mp h
  rw [show byteAt (absBytes b) (absPos i) = absByte c from (byte_at_refines hc).symm]
  split at h
  · -- not a quote
    rename_i hne
    rw [ite_eq_left (show (absByte c != 34) = true by
      simp only [bne_iff_ne, ne_eq, absByte_eq_iff, UInt8.reduceToNat]
      scalar_tac)]
    rw [frontend.scan_scanner.err] at h
    simp only [Result.ok.injEq] at h
    rw [← h]
    exact ScanSim.err (ScanErrSim.mk rfl (by rw [absPos_toNat]))
  · rename_i heq
    rw [ite_eq_right (show ¬ ((absByte c != 34) = true) by
      simp only [bne_iff_ne, ne_eq, absByte_eq_iff, UInt8.reduceToNat, not_not]
      scalar_tac)]
    obtain ⟨i2, hi2, h⟩ := bind_eq_ok_iff.mp h
    obtain ⟨e, he, h⟩ := bind_eq_ok_iff.mp h
    rw [← absPos_add_one hi2, ← str_close_refines he]
    split at h
    · -- unterminated
      rename_i hz
      rw [ite_eq_left (show (absPos e == 0) = true by
        simp only [beq_iff_eq]
        apply USize.toNat_inj.mp
        rw [absPos_toNat]
        simp only [USize.toNat_ofNat, Nat.zero_mod]
        scalar_tac)]
      rw [frontend.scan_scanner.err] at h
      simp only [Result.ok.injEq] at h
      rw [← h]
      exact ScanSim.err (ScanErrSim.mk rfl (by rw [absPos_toNat]))
    · rename_i hnz
      rw [ite_eq_right (show ¬ ((absPos e == 0) = true) by
        simp only [beq_iff_eq]
        intro hcon
        exact hnz (by
          have hz := congrArg USize.toNat hcon
          rw [absPos_toNat] at hz
          simp only [USize.toNat_ofNat, Nat.zero_mod] at hz
          scalar_tac))]
      obtain ⟨esc, hesc, h⟩ := bind_eq_ok_iff.mp h
      rw [← has_escape_refines hesc]
      split at h
      · -- the escaped path
        rename_i hesct
        rw [ite_eq_left hesct]
        obtain ⟨body, hbody, h⟩ := bind_eq_ok_iff.mp h
        obtain ⟨q, hq, h⟩ := bind_eq_ok_iff.mp h
        have hqa := hun body q hq
        rw [absBytes_range hbody] at hqa
        simp only [absPos_toNat]
        cases q with
        | Err t =>
          obtain ⟨t', ht, hx⟩ := hqa
          rw [hx]
          simp only [frontend.scan_scanner.err, Result.ok.injEq] at h
          rw [← h]
          exact ScanSim.err (ScanErrSim.mk ht (by rfl))
        | Ok s =>
          rw [show (0 : USize) = 0 from rfl] at hqa
          simp only [UnescRel] at hqa
          rw [hqa]
          obtain ⟨i4, hi4, h⟩ := bind_eq_ok_iff.mp h
          simp only [Result.ok.injEq] at h
          rw [← h]
          exact ScanSim.ok (by rw [absPos_add_one hi4])
      · -- the plain path
        rename_i hescf
        rw [ite_eq_right hescf]
        obtain ⟨q, hq, h⟩ := bind_eq_ok_iff.mp h
        have hqa := hu b i2 e q hq
        simp only [absPos_toNat]
        cases q with
        | none =>
          rw [← hqa]
          simp only [Option.map_none]
          rw [frontend.scan_scanner.err] at h
          simp only [Result.ok.injEq] at h
          rw [← h]
          exact ScanSim.err (ScanErrSim.mk rfl (by rfl))
        | some s =>
          rw [← hqa]
          simp only [Option.map_some]
          obtain ⟨i3, hi3, h⟩ := bind_eq_ok_iff.mp h
          simp only [Result.ok.injEq] at h
          rw [← h]
          exact ScanSim.ok (by rw [absPos_add_one hi3])


/-! ## `utf8_decode_onto`, the decoder

`scan_scanner::utf8_decode_onto` has no con-leche counterpart: it stands for
Lean's own `String.fromUTF8?`, which `scanString` calls on an escape-free body
and `unescapeGo` on each raw run, appended to the accumulator.  So this is the one piece of the tier that is not a
recursion-for-recursion refinement but an agreement with a *primitive*.

The primitive's own definition is `ByteArray.IsValidUTF8 b`, i.e.
`∃ l : List Char, b = l.utf8Encode` (`Init/Prelude.lean`), and `utf8Encode`
is `List.flatMap String.utf8EncodeChar`, whose four branches are plain `Nat`
division and remainder.  That is the whole strategy: **never** reason about
the toolchain's `parseFirstByte`/`assemble` decoder, only about the
*encoder*, which is arithmetic `omega` can see.  The port's loop then owes,
at every position:

* an accept step: the bytes it consumed are `utf8EncodeChar` of the code
  point it pushed (`win_enc_*` below), so the window splits as
  `[c].utf8Encode ++ <the rest>`;
* a reject step: **no** character encodes to a prefix of the window
  (`enc_cases` below is the case analysis that rules them all out), so the
  window is not valid UTF-8.

`ByteArray.isValidUTF8_utf8Encode_singleton_append_iff` is what carries a
reject past the accepted prefix, and `List.utf8Encode_cons` what carries an
accept. -/

/-- The window `[k, n)` of the port's slice, as con-leche sees it. -/
private def win (b : Slice Std.U8) (k n : Nat) : List UInt8 :=
  ((b.val.map absByte).drop k).take (n - k)

/-- The window, as a `ByteArray` — the shape `IsValidUTF8` wants. -/
private def winB (b : Slice Std.U8) (k n : Nat) : ByteArray := (win b k n).toByteArray

/-- A `Vec<u32>` of code points, as the character list behind `absString`. -/
private def chars (o : alloc.vec.Vec Std.U32) : List Char :=
  o.val.map fun c => Char.ofNat c.val

private theorem absString_chars (o : alloc.vec.Vec Std.U32) :
    absString o = String.ofList (chars o) := rfl

/-- The window is empty once the cursor has reached the end. -/
private theorem win_nil {b : Slice Std.U8} {k n : Nat} (h : n ≤ k) : win b k n = [] := by
  simp [win, Nat.sub_eq_zero_of_le h]

/-- The port's total byte accessor, inside the slice. -/
private theorem pByteAt_val {b : Slice Std.U8} {m : Nat} (h : m < b.val.length) :
    pByteAt b m = b.val[m] := by rw [pByteAt, dite_eq_left h]

/-- One byte off the front of the window. -/
private theorem win_cons {b : Slice Std.U8} {k n : Nat} (hk : k < n) (hn : n ≤ b.val.length) :
    win b k n = absByte (pByteAt b k) :: win b (k + 1) n := by
  have hkl : k < (b.val.map absByte).length := by simpa using by omega
  rw [win, win, List.drop_eq_getElem_cons hkl,
    show n - k = (n - (k + 1)) + 1 by omega, List.take_succ_cons,
    pByteAt_val (show k < b.val.length by omega)]
  simp

/-- The window's length. -/
private theorem win_length {b : Slice Std.U8} {k n : Nat} (hn : n ≤ b.val.length) :
    (win b k n).length = n - k := by
  simp only [win, List.length_take, List.length_drop, List.length_map]
  omega

/-- `m`-th byte of the window, for the first four `m` the decoder looks at. -/
private theorem win_getElem {b : Slice Std.U8} {k n m : Nat} (hn : n ≤ b.val.length)
    (hm : k + m < n) :
    (win b k n)[m]'(by rw [win_length hn]; omega) = absByte (pByteAt b (k + m)) := by
  rw [pByteAt_val (show k + m < b.val.length by omega)]
  simp only [win, List.getElem_take, List.getElem_drop, List.getElem_map]

/-- The port clamps `e` to the slice's length; the window does not care. -/
private theorem win_clamp {b : Slice Std.U8} {j e n : Nat} (hn : n = min e b.val.length) :
    win b j e = win b j n := by
  rcases Nat.le_total e b.val.length with he | he
  · rw [hn, Nat.min_eq_left he]
  · rw [win, win, List.take_of_length_le, List.take_of_length_le] <;>
      simp only [List.length_drop, List.length_map] <;> omega

/-! ### The three facts about `String.fromUTF8?` this proof needs -/

/-- `List.utf8Encode`, at the level of the byte list. -/
private theorem utf8Encode_toByteArray (l : List Char) :
    l.utf8Encode = (l.flatMap String.utf8EncodeChar).toByteArray :=
  List.utf8Encode_eq_toByteArray

/-- A window a character list encodes is decoded to that list. -/
private theorem fromUTF8_win {b : Slice Std.U8} {k n : Nat} {l : List Char}
    (h : l.flatMap String.utf8EncodeChar = win b k n) :
    String.fromUTF8? (winB b k n) = some (String.ofList l) := by
  have hb : winB b k n = l.utf8Encode := by rw [winB, utf8Encode_toByteArray, h]
  rw [String.fromUTF8?, dite_eq_left (hb ▸ ByteArray.isValidUTF8_utf8Encode)]
  apply congrArg
  rw [← String.toByteArray_inj]
  rw [String.toByteArray_ofList]
  exact hb

/-- A window nothing encodes is not valid UTF-8. -/
private theorem fromUTF8_win_none {b : Slice Std.U8} {k n : Nat}
    (h : ¬ (winB b k n).IsValidUTF8) : String.fromUTF8? (winB b k n) = none := by
  rw [String.fromUTF8?, dite_eq_right h]

/-- The window, as a `ByteArray`, is valid exactly when some list encodes it. -/
private theorem winB_valid_iff {b : Slice Std.U8} {k n : Nat} :
    (winB b k n).IsValidUTF8 ↔ ∃ l : List Char, l.flatMap String.utf8EncodeChar = win b k n := by
  constructor
  · rintro ⟨l, hl⟩
    refine ⟨l, ?_⟩
    rw [winB, utf8Encode_toByteArray] at hl
    have := congrArg (fun a => a.data.toList) hl
    simpa [List.data_toByteArray] using this.symm
  · rintro ⟨l, hl⟩
    exact ⟨l, by rw [winB, utf8Encode_toByteArray, hl]⟩

/-! ### `String.utf8EncodeChar`, as arithmetic

The four branches of `Init/Prelude.lean`'s `String.utf8EncodeChar`, with the
`%` on each lead byte discharged from the branch's own bound — the form the
port's byte tests can be compared against by `omega` alone.  `enc_cases` is
the *reject* direction (no character encodes to a window starting like this),
`enc_mk1`..`enc_mk4` the *accept* one. -/

/-- Every character's value is a Unicode scalar value. -/
private theorem char_valid (c : Char) : Nat.isValidChar c.val.toNat := c.valid

/-- **The four shapes of a UTF-8 encoded character.**  Each carries the range
that forces it, so the lead byte's range follows by `omega`: `≤ 0x7f`,
`0xc2..0xdf`, `0xe0..0xef`, `0xf0..0xf4` — and nothing else is a lead byte. -/
private theorem enc_cases (c : Char) :
    (String.utf8EncodeChar c = [UInt8.ofNat c.val.toNat] ∧ c.val.toNat ≤ 0x7f) ∨
    (String.utf8EncodeChar c =
        [UInt8.ofNat (c.val.toNat / 64 + 0xc0), UInt8.ofNat (c.val.toNat % 64 + 0x80)] ∧
      0x80 ≤ c.val.toNat ∧ c.val.toNat ≤ 0x7ff) ∨
    (String.utf8EncodeChar c =
        [UInt8.ofNat (c.val.toNat / 4096 + 0xe0), UInt8.ofNat (c.val.toNat / 64 % 64 + 0x80),
         UInt8.ofNat (c.val.toNat % 64 + 0x80)] ∧
      0x800 ≤ c.val.toNat ∧ c.val.toNat ≤ 0xffff ∧
      (c.val.toNat < 0xd800 ∨ 0xdfff < c.val.toNat)) ∨
    (String.utf8EncodeChar c =
        [UInt8.ofNat (c.val.toNat / 262144 + 0xf0), UInt8.ofNat (c.val.toNat / 4096 % 64 + 0x80),
         UInt8.ofNat (c.val.toNat / 64 % 64 + 0x80), UInt8.ofNat (c.val.toNat % 64 + 0x80)] ∧
      0x10000 ≤ c.val.toNat ∧ c.val.toNat ≤ 0x10ffff) := by
  have hv := char_valid c
  simp only [String.utf8EncodeChar]
  split_ifs with h1 h2 h3
  · exact Or.inl ⟨rfl, h1⟩
  · refine Or.inr (Or.inl ⟨?_, by omega, h2⟩)
    rw [Nat.mod_eq_of_lt (show c.val.toNat / 64 < 0x20 by omega)]
  · refine Or.inr (Or.inr (Or.inl ⟨?_, by omega, h3, by rcases hv with hv | hv <;> omega⟩))
    rw [Nat.mod_eq_of_lt (show c.val.toNat / 4096 < 0x10 by omega)]
  · refine Or.inr (Or.inr (Or.inr ⟨?_, by omega, by rcases hv with hv | hv <;> omega⟩))
    rw [Nat.mod_eq_of_lt (show c.val.toNat / 262144 < 0x08 by
      rcases hv with hv | hv <;> omega)]

/-- A one-byte code point's encoding. -/
private theorem enc_mk1 {v : Nat} (hv : Nat.isValidChar v) (h : v ≤ 0x7f) :
    String.utf8EncodeChar (Char.ofNat v) = [UInt8.ofNat v] := by
  simp only [String.utf8EncodeChar, char_ofNat_toNat hv]
  rw [ite_eq_left h]

/-- A two-byte code point's encoding. -/
private theorem enc_mk2 {v : Nat} (hv : Nat.isValidChar v) (h1 : 0x80 ≤ v) (h2 : v ≤ 0x7ff) :
    String.utf8EncodeChar (Char.ofNat v) =
      [UInt8.ofNat (v / 64 + 0xc0), UInt8.ofNat (v % 64 + 0x80)] := by
  simp only [String.utf8EncodeChar, char_ofNat_toNat hv]
  rw [ite_eq_right (by omega), ite_eq_left h2, Nat.mod_eq_of_lt (show v / 64 < 0x20 by omega)]

/-- A three-byte code point's encoding. -/
private theorem enc_mk3 {v : Nat} (hv : Nat.isValidChar v) (h1 : 0x800 ≤ v) (h2 : v ≤ 0xffff) :
    String.utf8EncodeChar (Char.ofNat v) =
      [UInt8.ofNat (v / 4096 + 0xe0), UInt8.ofNat (v / 64 % 64 + 0x80),
       UInt8.ofNat (v % 64 + 0x80)] := by
  simp only [String.utf8EncodeChar, char_ofNat_toNat hv]
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left h2,
    Nat.mod_eq_of_lt (show v / 4096 < 0x10 by omega)]

/-- A four-byte code point's encoding. -/
private theorem enc_mk4 {v : Nat} (hv : Nat.isValidChar v) (h1 : 0x10000 ≤ v)
    (h2 : v ≤ 0x10ffff) :
    String.utf8EncodeChar (Char.ofNat v) =
      [UInt8.ofNat (v / 262144 + 0xf0), UInt8.ofNat (v / 4096 % 64 + 0x80),
       UInt8.ofNat (v / 64 % 64 + 0x80), UInt8.ofNat (v % 64 + 0x80)] := by
  simp only [String.utf8EncodeChar, char_ofNat_toNat hv]
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    Nat.mod_eq_of_lt (show v / 262144 < 0x08 by omega)]

/-! ### The loop's claim, and the two ways of carrying it -/

/-- What one call of `utf8_decode_loop` owes: on `some`, the code points it
appended are a character list encoding the window; on `none`, the window is
not valid UTF-8 at all. -/
private def DecClaim (b : Slice Std.U8) (n : Nat) (out : alloc.vec.Vec Std.U32)
    (k : Nat) : Option (alloc.vec.Vec Std.U32) → Prop
  | some o => ∃ l : List Char, chars o = chars out ++ l ∧
      l.flatMap String.utf8EncodeChar = win b k n
  | none => ¬ (winB b k n).IsValidUTF8

/-- The loop stops at the end of the window. -/
private theorem claim_stop {b : Slice Std.U8} {n k : Nat} {out : alloc.vec.Vec Std.U32}
    (h : n ≤ k) : DecClaim b n out k (some out) :=
  ⟨[], by simp, by simp [win_nil h]⟩

/-- A byte list's `ByteArray`, on an append. -/
private theorem toByteArray_append (x y : List UInt8) :
    (x ++ y).toByteArray = x.toByteArray ++ y.toByteArray := by
  apply ByteArray.ext
  simp [List.data_toByteArray]

/-- **One accepted character carries the claim.**  The window splits as the
character's own encoding followed by the rest, so a `some` gets one more
character at the front and a `none` stays invalid
(`ByteArray.isValidUTF8_utf8Encode_singleton_append_iff`). -/
private theorem claim_step {b : Slice Std.U8} {n k k' : Nat} {v : Std.U32}
    {out out' : alloc.vec.Vec Std.U32} {r : Option (alloc.vec.Vec Std.U32)}
    (hw : win b k n = String.utf8EncodeChar (Char.ofNat v.val) ++ win b k' n)
    (hpush : out'.val = out.val ++ [v])
    (ih : DecClaim b n out' k' r) : DecClaim b n out k r := by
  have hbw : winB b k n = [Char.ofNat v.val].utf8Encode ++ winB b k' n := by
    rw [winB, winB, hw, toByteArray_append, List.utf8Encode_singleton]
  cases r with
  | none =>
    rw [DecClaim] at ih ⊢
    rw [hbw, ByteArray.isValidUTF8_utf8Encode_singleton_append_iff]
    exact ih
  | some o =>
    obtain ⟨l, hl, he⟩ := ih
    refine ⟨Char.ofNat v.val :: l, ?_, ?_⟩
    · rw [hl, chars, chars, hpush]
      simp
    · rw [List.flatMap_cons, he, hw]

/-- The loop gave up: nothing encodes the window. -/
private theorem claim_stuck {b : Slice Std.U8} {n k : Nat}
    {out : alloc.vec.Vec Std.U32}
    (h : ∀ l : List Char, l.flatMap String.utf8EncodeChar ≠ win b k n) :
    DecClaim b n out k none := fun hc => by
  obtain ⟨l, hl⟩ := winB_valid_iff.mp hc
  exact h l hl

/-! ### What a valid window must start with -/

/-- The window's `m`-th byte, as a `getElem?`. -/
private theorem win_getElem? {b : Slice Std.U8} {k n m : Nat} (hn : n ≤ b.val.length)
    (hm : k + m < n) :
    (win b k n)[m]? = some (absByte (pByteAt b (k + m))) := by
  rw [List.getElem?_eq_getElem (by rw [win_length hn]; omega), win_getElem hn hm]

/-- **Nothing but these four shapes starts a window that is valid UTF-8.**
This is the reject direction of the decoder: every `ok none` the port returns
has to contradict all four, which after `absByte_eq_iff` is `omega`'s job. -/
private theorem win_lead {b : Slice Std.U8} {k n : Nat} {l : List Char}
    (hn : n ≤ b.val.length) (hk : k < n)
    (h : l.flatMap String.utf8EncodeChar = win b k n) :
    (∃ v : Nat, v ≤ 0x7f ∧ (pByteAt b k).val = v) ∨
    (∃ v : Nat, 0x80 ≤ v ∧ v ≤ 0x7ff ∧ k + 1 < n ∧
        (pByteAt b k).val = v / 64 + 0xc0 ∧
        (pByteAt b (k + 1)).val = v % 64 + 0x80) ∨
    (∃ v : Nat, 0x800 ≤ v ∧ v ≤ 0xffff ∧ (v < 0xd800 ∨ 0xdfff < v) ∧ k + 2 < n ∧
        (pByteAt b k).val = v / 4096 + 0xe0 ∧
        (pByteAt b (k + 1)).val = v / 64 % 64 + 0x80 ∧
        (pByteAt b (k + 2)).val = v % 64 + 0x80) ∨
    (∃ v : Nat, 0x10000 ≤ v ∧ v ≤ 0x10ffff ∧ k + 3 < n ∧
        (pByteAt b k).val = v / 262144 + 0xf0 ∧
        (pByteAt b (k + 1)).val = v / 4096 % 64 + 0x80 ∧
        (pByteAt b (k + 2)).val = v / 64 % 64 + 0x80 ∧
        (pByteAt b (k + 3)).val = v % 64 + 0x80) := by
  have hlen : (win b k n).length = n - k := win_length hn
  have hne : l ≠ [] := by
    rintro rfl
    rw [List.flatMap_nil] at h
    have := congrArg List.length h
    rw [hlen] at this
    simp at this
    omega
  obtain ⟨c, l', rfl⟩ := List.exists_cons_of_ne_nil hne
  rw [List.flatMap_cons] at h
  have hct : c.toNat = c.val.toNat := rfl
  have hpre : ∀ (e : List UInt8) (m : Nat), String.utf8EncodeChar c = e → m < e.length →
      (win b k n)[m]? = e[m]? := by
    rintro e m rfl hm
    rw [← h, List.getElem?_append_left hm]
  have hlong : ∀ (e : List UInt8), String.utf8EncodeChar c = e → e.length ≤ n - k := by
    rintro e rfl
    have := congrArg List.length h
    rw [hlen, List.length_append] at this
    omega
  have hbyte : ∀ (e : List UInt8) (m X : Nat), String.utf8EncodeChar c = e →
      e[m]? = some (UInt8.ofNat X) → X < 256 → m < e.length → k + m < n →
      (pByteAt b (k + m)).val = X := by
    intro e m X hce hem hX hm hkm
    have h1 : (win b k n)[m]? = some (UInt8.ofNat X) := by rw [hpre e m hce hm, hem]
    rw [win_getElem? hn hkm] at h1
    have h2 := absByte_eq_iff.mp (Option.some.inj h1)
    rw [h2]
    simp [Nat.mod_eq_of_lt hX]
  rcases enc_cases c with ⟨he, h1⟩ | ⟨he, h1, h2⟩ | ⟨he, h1, h2, h3⟩ | ⟨he, h1, h2⟩
  · exact Or.inl ⟨c.val.toNat, h1,
      by simpa using hbyte _ 0 _ he (by simp) (by omega) (by simp) (by omega)⟩
  · have hl2 := hlong _ he
    simp only [List.length_cons, List.length_nil] at hl2
    refine Or.inr (Or.inl ⟨c.val.toNat, h1, h2, by omega, ?_, ?_⟩)
    · simpa using hbyte _ 0 _ he (by simp) (by omega) (by simp) (by omega)
    · exact hbyte _ 1 _ he (by simp) (by omega) (by simp) (by omega)
  · have hl2 := hlong _ he
    simp only [List.length_cons, List.length_nil] at hl2
    refine Or.inr (Or.inr (Or.inl ⟨c.val.toNat, h1, h2, h3, by omega, ?_, ?_, ?_⟩))
    · simpa using hbyte _ 0 _ he (by simp) (by omega) (by simp) (by omega)
    · exact hbyte _ 1 _ he (by simp) (by omega) (by simp) (by omega)
    · exact hbyte _ 2 _ he (by simp) (by omega) (by simp) (by omega)
  · have hl2 := hlong _ he
    simp only [List.length_cons, List.length_nil] at hl2
    refine Or.inr (Or.inr (Or.inr ⟨c.val.toNat, h1, h2, by omega, ?_, ?_, ?_, ?_⟩))
    · simpa using hbyte _ 0 _ he (by simp) (by omega) (by simp) (by omega)
    · exact hbyte _ 1 _ he (by simp) (by omega) (by simp) (by omega)
    · exact hbyte _ 2 _ he (by simp) (by omega) (by simp) (by omega)
    · exact hbyte _ 3 _ he (by simp) (by omega) (by simp) (by omega)

/-! ### What an accepted character consumes

The mirror image of `win_lead`: the bytes the port consumed at `k` *are* the
encoding of the code point it pushed, so the window splits and `claim_step`
applies.  The hypotheses are exactly the port's own tests. -/

/-- One ASCII byte. -/
private theorem win_enc1 {b : Slice Std.U8} {k n V : Nat} (hn : n ≤ b.val.length) (hk : k < n)
    (hV : V ≤ 0x7f) (h0 : (pByteAt b k).val = V) :
    win b k n = String.utf8EncodeChar (Char.ofNat V) ++ win b (k + 1) n := by
  rw [enc_mk1 (Or.inl (by omega)) hV, win_cons hk hn]
  simp only [List.cons_append, List.nil_append, List.cons.injEq, and_true]
  exact byte_ofNat (by grind)

/-- A two-byte sequence. -/
private theorem win_enc2 {b : Slice Std.U8} {k n V : Nat} (hn : n ≤ b.val.length)
    (hk : k + 1 < n) (hV1 : 0x80 ≤ V) (hV2 : V ≤ 0x7ff)
    (h0 : (pByteAt b k).val = V / 64 + 0xc0)
    (h1 : (pByteAt b (k + 1)).val = V % 64 + 0x80) :
    win b k n = String.utf8EncodeChar (Char.ofNat V) ++ win b (k + 2) n := by
  rw [enc_mk2 (Or.inl (by omega)) hV1 hV2, win_cons (by omega) hn, win_cons (by omega) hn,
    show k + 1 + 1 = k + 2 from rfl]
  simp only [List.cons_append, List.nil_append, List.cons.injEq, and_true]
  exact ⟨byte_ofNat (by grind), byte_ofNat (by grind)⟩

/-- A three-byte sequence. -/
private theorem win_enc3 {b : Slice Std.U8} {k n V : Nat} (hn : n ≤ b.val.length)
    (hk : k + 2 < n) (hv : Nat.isValidChar V) (hV1 : 0x800 ≤ V) (hV2 : V ≤ 0xffff)
    (h0 : (pByteAt b k).val = V / 4096 + 0xe0)
    (h1 : (pByteAt b (k + 1)).val = V / 64 % 64 + 0x80)
    (h2 : (pByteAt b (k + 2)).val = V % 64 + 0x80) :
    win b k n = String.utf8EncodeChar (Char.ofNat V) ++ win b (k + 3) n := by
  rw [enc_mk3 hv hV1 hV2, win_cons (by omega) hn, win_cons (by omega) hn,
    win_cons (by omega) hn, show k + 1 + 1 = k + 2 from rfl,
    show k + 2 + 1 = k + 3 from rfl]
  simp only [List.cons_append, List.nil_append, List.cons.injEq, and_true]
  exact ⟨byte_ofNat (by grind), byte_ofNat (by grind),
    byte_ofNat (by grind)⟩

/-- A four-byte sequence. -/
private theorem win_enc4 {b : Slice Std.U8} {k n V : Nat} (hn : n ≤ b.val.length)
    (hk : k + 3 < n) (hV1 : 0x10000 ≤ V) (hV2 : V ≤ 0x10ffff)
    (h0 : (pByteAt b k).val = V / 262144 + 0xf0)
    (h1 : (pByteAt b (k + 1)).val = V / 4096 % 64 + 0x80)
    (h2 : (pByteAt b (k + 2)).val = V / 64 % 64 + 0x80)
    (h3 : (pByteAt b (k + 3)).val = V % 64 + 0x80) :
    win b k n = String.utf8EncodeChar (Char.ofNat V) ++ win b (k + 4) n := by
  rw [enc_mk4 (Or.inr ⟨by omega, by omega⟩) hV1 hV2, win_cons (by omega) hn,
    win_cons (by omega) hn, win_cons (by omega) hn, win_cons (by omega) hn,
    show k + 1 + 1 = k + 2 from rfl, show k + 2 + 1 = k + 3 from rfl,
    show k + 3 + 1 = k + 4 from rfl]
  simp only [List.cons_append, List.nil_append, List.cons.injEq, and_true]
  exact ⟨byte_ofNat (by grind), byte_ofNat (by grind),
    byte_ofNat (by grind), byte_ofNat (by grind)⟩

/-! ### The port's bit assembly, as arithmetic

The decoder's `(c0 as u32 & M) << S | …` chains, with the `|||` turned into
`+` by `or_add` wherever the right operand fits under the left's low zeros —
the same trick the encoder side (`utf8_of_bytes`) uses. -/

/-- `as u32` on a byte. -/
private theorem cast32_lift_val {x : Std.U8} {z : Std.U32}
    (h : lift (Std.UScalar.cast .U32 x) = ok z) : z.val = x.val := by
  rw [← lift_val h]; exact Std.U8.cast_U32_val_eq x

/-- Aeneas's `+` returned `ok`, so nothing wrapped. -/
private theorem uscalar_add_val {ty : Std.UScalarTy} {x y z : Std.UScalar ty}
    (h : x + y = ok z) : z.val = x.val + y.val := by
  have := Std.UScalar.add_equiv x y
  rw [h] at this; simp at this; omega

private theorem and31 (x : Nat) : x &&& 31 = x % 32 := by
  simpa using Nat.and_two_pow_sub_one_eq_mod x 5

private theorem and15 (x : Nat) : x &&& 15 = x % 16 := by
  simpa using Nat.and_two_pow_sub_one_eq_mod x 4

private theorem and7 (x : Nat) : x &&& 7 = x % 8 := by
  simpa using Nat.and_two_pow_sub_one_eq_mod x 3

private theorem or_add64 {A c : Nat} (hc : c < 64) (hA : A % 64 = 0) : A ||| c = A + c := by
  obtain ⟨a, rfl⟩ : (2 : Nat) ^ 6 ∣ A := by
    simpa using Nat.dvd_of_mod_eq_zero hA
  exact or_add 6 a (by simpa using hc)

private theorem or_add4096 {A c : Nat} (hc : c < 4096) (hA : A % 4096 = 0) :
    A ||| c = A + c := by
  obtain ⟨a, rfl⟩ : (2 : Nat) ^ 12 ∣ A := by
    simpa using Nat.dvd_of_mod_eq_zero hA
  exact or_add 12 a (by simpa using hc)

private theorem or_add262144 {A c : Nat} (hc : c < 262144) (hA : A % 262144 = 0) :
    A ||| c = A + c := by
  obtain ⟨a, rfl⟩ : (2 : Nat) ^ 18 ∣ A := by
    simpa using Nat.dvd_of_mod_eq_zero hA
  exact or_add 18 a (by simpa using hc)

/-- The three shift amounts the decoder uses, as `Nat`s. -/
private theorem sh6 : (6#i32).toNat = 6 := by rfl
private theorem sh12 : (12#i32).toNat = 12 := by rfl
private theorem sh18 : (18#i32).toNat = 18 := by rfl

/-- A `u32` shift left by six that did not wrap. -/
private theorem ushl32_6 {x z : Std.U32} (h : x <<< (6#i32) = ok z)
    (hb : x.val * 64 < 4294967296) : z.val = x.val * 64 := by
  rw [ushl_val h, sh6, show x.val <<< 6 = x.val * 64 from by rw [Nat.shiftLeft_eq]]
  exact Nat.mod_eq_of_lt hb

/-- A `u32` shift left by twelve that did not wrap. -/
private theorem ushl32_12 {x z : Std.U32} (h : x <<< (12#i32) = ok z)
    (hb : x.val * 4096 < 4294967296) : z.val = x.val * 4096 := by
  rw [ushl_val h, sh12, show x.val <<< 12 = x.val * 4096 from by rw [Nat.shiftLeft_eq]]
  exact Nat.mod_eq_of_lt hb

/-- A `u32` shift left by eighteen that did not wrap. -/
private theorem ushl32_18 {x z : Std.U32} (h : x <<< (18#i32) = ok z)
    (hb : x.val * 262144 < 4294967296) : z.val = x.val * 262144 := by
  rw [ushl_val h, sh18,
    show x.val <<< 18 = x.val * 262144 from by rw [Nat.shiftLeft_eq]]
  exact Nat.mod_eq_of_lt hb

/-! ### The loop -/

/-- **The reject step, as arithmetic.**  `win_lead`'s four shapes, packaged so
that each of the port's `return None` sites discharges them all with one
`omega` over the bytes it has read. -/
private theorem win_not_valid {b : Slice Std.U8} {n k : Nat}
    {out : alloc.vec.Vec Std.U32} (hn : n ≤ b.val.length) (hk : k < n)
    (H : ∀ v : Nat,
      ¬ ((v ≤ 0x7f ∧ (pByteAt b k).val = v) ∨
         (0x80 ≤ v ∧ v ≤ 0x7ff ∧ k + 1 < n ∧ (pByteAt b k).val = v / 64 + 0xc0 ∧
            (pByteAt b (k + 1)).val = v % 64 + 0x80) ∨
         (0x800 ≤ v ∧ v ≤ 0xffff ∧ (v < 0xd800 ∨ 0xdfff < v) ∧ k + 2 < n ∧
            (pByteAt b k).val = v / 4096 + 0xe0 ∧
            (pByteAt b (k + 1)).val = v / 64 % 64 + 0x80 ∧
            (pByteAt b (k + 2)).val = v % 64 + 0x80) ∨
         (0x10000 ≤ v ∧ v ≤ 0x10ffff ∧ k + 3 < n ∧
            (pByteAt b k).val = v / 262144 + 0xf0 ∧
            (pByteAt b (k + 1)).val = v / 4096 % 64 + 0x80 ∧
            (pByteAt b (k + 2)).val = v / 64 % 64 + 0x80 ∧
            (pByteAt b (k + 3)).val = v % 64 + 0x80))) :
    DecClaim b n out k none := by
  refine claim_stuck ?_
  intro l hl
  rcases win_lead hn hk hl with ⟨v, hv⟩ | ⟨v, hv⟩ | ⟨v, hv⟩ | ⟨v, hv⟩
  · exact H v (Or.inl hv)
  · exact H v (Or.inr (Or.inl hv))
  · exact H v (Or.inr (Or.inr (Or.inl hv)))
  · exact H v (Or.inr (Or.inr (Or.inr hv)))

set_option maxHeartbeats 2000000 in
/-- **`utf8_decode`'s loop carries `DecClaim`.**  Each of the port's five
lead-byte classes either accepts — and `win_enc1`..`win_enc4` split the window
into the character's own encoding and the rest — or rejects, and then
`win_not_valid` shows nothing could have encoded that window. -/
private theorem utf8_decode_loop_spec (b : Slice Std.U8) (n : Std.Usize)
    (hn : n.val ≤ b.val.length) (f : Nat) :
    ∀ (out : alloc.vec.Vec Std.U32) (k : Std.Usize)
      (r : Option (alloc.vec.Vec Std.U32)),
      n.val - k.val ≤ f →
      frontend.scan_scanner.utf8_decode_onto_loop b n out k = ok r →
      DecClaim b n.val out k.val r := by
  induction f with
  | zero =>
    intro out k r hf h
    rw [frontend.scan_scanner.utf8_decode_onto_loop.eq_def] at h
    rw [ite_eq_right (show ¬ (k < n) by scalar_tac)] at h
    simp only [Result.ok.injEq] at h
    rw [← h]
    exact claim_stop (show n.val ≤ k.val by scalar_tac)
  | succ f ih =>
    intro out k r hf h
    rw [frontend.scan_scanner.utf8_decode_onto_loop.eq_def] at h
    by_cases hlt : k < n
    case neg =>
      rw [ite_eq_right hlt] at h
      simp only [Result.ok.injEq] at h
      rw [← h]
      exact claim_stop (show n.val ≤ k.val by scalar_tac)
    rw [ite_eq_left hlt] at h
    have hk : k.val < n.val := by scalar_tac
    have hkb : k.val < b.val.length := by omega
    obtain ⟨c0, hc0, h⟩ := bind_eq_ok_iff.mp h
    have hp0 : pByteAt b k.val = c0 := by rw [pByteAt_val hkb, index_ok hkb hc0]
    -- one byte
    by_cases hlt128 : c0 < 128#u8
    case pos =>
      rw [ite_eq_left hlt128] at h
      have hc0n : c0.val < 128 := by scalar_tac
      obtain ⟨i, hi, h⟩ := bind_eq_ok_iff.mp h
      obtain ⟨out1, hout1, h⟩ := bind_eq_ok_iff.mp h
      obtain ⟨k1, hk1, h⟩ := bind_eq_ok_iff.mp h
      have hiv : i.val = c0.val := cast32_lift_val hi
      have hk1v : k1.val = k.val + 1 := by simpa using uscalar_add_val hk1
      refine claim_step (v := i) ?_ (vec_push_val hout1) (ih out1 k1 r (by omega) h)
      rw [hk1v]
      exact win_enc1 hn hk (by omega) (by rw [hp0, hiv])
    rw [ite_eq_right hlt128] at h
    have hc0n : 128 ≤ c0.val := by scalar_tac
    -- a continuation byte, or an overlong two-byte lead: no character starts here
    by_cases hlt194 : c0 < 194#u8
    case pos =>
      rw [ite_eq_left hlt194] at h
      have hc0n2 : c0.val < 194 := by scalar_tac
      simp only [Result.ok.injEq] at h
      rw [← h]
      exact win_not_valid hn hk (by intro v; rw [hp0]; omega)
    rw [ite_eq_right hlt194] at h
    have hc0n2 : 194 ≤ c0.val := by scalar_tac
    -- two bytes
    by_cases hlt224 : c0 < 224#u8
    case pos =>
      rw [ite_eq_left hlt224] at h
      have hc0n3 : c0.val < 224 := by scalar_tac
      obtain ⟨i, hi, h⟩ := bind_eq_ok_iff.mp h
      have hiv : i.val = k.val + 1 := by simpa using uscalar_add_val hi
      by_cases htr : n ≤ i
      case pos =>
        rw [ite_eq_left htr] at h
        have htr' : n.val ≤ k.val + 1 := by rw [← hiv]; scalar_tac
        simp only [Result.ok.injEq] at h
        rw [← h]
        exact win_not_valid hn hk (by intro v; rw [hp0]; omega)
      rw [ite_eq_right htr] at h
      have hkn1 : k.val + 1 < n.val := by rw [← hiv]; scalar_tac
      obtain ⟨c1, hc1, h⟩ := bind_eq_ok_iff.mp h
      have hp1 : pByteAt b (k.val + 1) = c1 := by
        rw [← hiv, pByteAt_val (by omega), index_ok (by omega) hc1]
      by_cases hb1 : c1 < 128#u8
      case pos =>
        rw [ite_eq_left hb1] at h
        have hb1' : c1.val < 128 := by scalar_tac
        simp only [Result.ok.injEq] at h
        rw [← h]
        exact win_not_valid hn hk (by intro v; rw [hp0, hp1]; omega)
      rw [ite_eq_right hb1] at h
      by_cases hb2 : 192#u8 ≤ c1
      case pos =>
        rw [ite_eq_left hb2] at h
        have hb2' : 192 ≤ c1.val := by scalar_tac
        simp only [Result.ok.injEq] at h
        rw [← h]
        exact win_not_valid hn hk (by intro v; rw [hp0, hp1]; omega)
      rw [ite_eq_right hb2] at h
      have hc1a : 128 ≤ c1.val := by scalar_tac
      have hc1b : c1.val < 192 := by scalar_tac
      obtain ⟨i1, hi1, h⟩ := bind_eq_ok_iff.mp h
      obtain ⟨i2, hi2, h⟩ := bind_eq_ok_iff.mp h
      obtain ⟨i3, hi3, h⟩ := bind_eq_ok_iff.mp h
      obtain ⟨i4, hi4, h⟩ := bind_eq_ok_iff.mp h
      obtain ⟨i5, hi5, h⟩ := bind_eq_ok_iff.mp h
      obtain ⟨i6, hi6, h⟩ := bind_eq_ok_iff.mp h
      obtain ⟨out1, hout1, h⟩ := bind_eq_ok_iff.mp h
      obtain ⟨k1, hk1, h⟩ := bind_eq_ok_iff.mp h
      have e2 : i2.val = c0.val % 32 := by
        rw [and_lift_val hi2, cast32_lift_val hi1]
        simpa using and31 c0.val
      have e3 : i3.val = c0.val % 32 * 64 := by
        rw [ushl32_6 hi3 (by rw [e2]; omega), e2]
      have e5 : i5.val = c1.val % 64 := by
        rw [and_lift_val hi5, cast32_lift_val hi4]
        simpa using and63 c1.val
      have e6 : i6.val = c0.val % 32 * 64 + c1.val % 64 := by
        rw [or_lift_val hi6, e3, e5]
        exact or_add64 (by omega) (by omega)
      have hk1v : k1.val = k.val + 2 := by simpa using uscalar_add_val hk1
      refine claim_step (v := i6) ?_ (vec_push_val hout1) (ih out1 k1 r (by omega) h)
      rw [hk1v]
      exact win_enc2 hn hkn1 (by omega) (by omega)
        (by grind) (by rw [hp1, e6]; omega)
    rw [ite_eq_right hlt224] at h
    have hc0n3 : 224 ≤ c0.val := by scalar_tac
    -- three bytes
    by_cases hlt240 : c0 < 240#u8
    case pos =>
      rw [ite_eq_left hlt240] at h
      have hc0n4 : c0.val < 240 := by scalar_tac
      obtain ⟨i, hi, h⟩ := bind_eq_ok_iff.mp h
      have hiv : i.val = k.val + 2 := by simpa using uscalar_add_val hi
      by_cases htr : n ≤ i
      case pos =>
        rw [ite_eq_left htr] at h
        have htr' : n.val ≤ k.val + 2 := by rw [← hiv]; scalar_tac
        simp only [Result.ok.injEq] at h
        rw [← h]
        exact win_not_valid hn hk (by intro v; rw [hp0]; omega)
      rw [ite_eq_right htr] at h
      have hkn2 : k.val + 2 < n.val := by rw [← hiv]; scalar_tac
      obtain ⟨i1, hi1, h⟩ := bind_eq_ok_iff.mp h
      have hi1v : i1.val = k.val + 1 := by simpa using uscalar_add_val hi1
      obtain ⟨c1, hc1, h⟩ := bind_eq_ok_iff.mp h
      obtain ⟨c2, hc2, h⟩ := bind_eq_ok_iff.mp h
      have hp1 : pByteAt b (k.val + 1) = c1 := by
        rw [← hi1v, pByteAt_val (by omega), index_ok (by omega) hc1]
      have hp2 : pByteAt b (k.val + 2) = c2 := by
        rw [← hiv, pByteAt_val (by omega), index_ok (by omega) hc2]
      by_cases hb1 : c1 < 128#u8
      case pos =>
        rw [ite_eq_left hb1] at h
        have hb1' : c1.val < 128 := by scalar_tac
        simp only [Result.ok.injEq] at h
        rw [← h]
        exact win_not_valid hn hk (by intro v; rw [hp0, hp1]; omega)
      rw [ite_eq_right hb1] at h
      by_cases hb2 : 192#u8 ≤ c1
      case pos =>
        rw [ite_eq_left hb2] at h
        have hb2' : 192 ≤ c1.val := by scalar_tac
        simp only [Result.ok.injEq] at h
        rw [← h]
        exact win_not_valid hn hk (by intro v; rw [hp0, hp1]; omega)
      rw [ite_eq_right hb2] at h
      by_cases hb3 : c2 < 128#u8
      case pos =>
        rw [ite_eq_left hb3] at h
        have hb3' : c2.val < 128 := by scalar_tac
        simp only [Result.ok.injEq] at h
        rw [← h]
        exact win_not_valid hn hk (by intro v; rw [hp0, hp2]; omega)
      rw [ite_eq_right hb3] at h
      by_cases hb4 : 192#u8 ≤ c2
      case pos =>
        rw [ite_eq_left hb4] at h
        have hb4' : 192 ≤ c2.val := by scalar_tac
        simp only [Result.ok.injEq] at h
        rw [← h]
        exact win_not_valid hn hk (by intro v; rw [hp0, hp2]; omega)
      rw [ite_eq_right hb4] at h
      have hc1a : 128 ≤ c1.val := by scalar_tac
      have hc1b : c1.val < 192 := by scalar_tac
      have hc2a : 128 ≤ c2.val := by scalar_tac
      have hc2b : c2.val < 192 := by scalar_tac
      obtain ⟨j2, hj2, h⟩ := bind_eq_ok_iff.mp h
      obtain ⟨j3, hj3, h⟩ := bind_eq_ok_iff.mp h
      obtain ⟨j4, hj4, h⟩ := bind_eq_ok_iff.mp h
      obtain ⟨j5, hj5, h⟩ := bind_eq_ok_iff.mp h
      obtain ⟨j6, hj6, h⟩ := bind_eq_ok_iff.mp h
      obtain ⟨j7, hj7, h⟩ := bind_eq_ok_iff.mp h
      obtain ⟨j8, hj8, h⟩ := bind_eq_ok_iff.mp h
      obtain ⟨j9, hj9, h⟩ := bind_eq_ok_iff.mp h
      obtain ⟨j10, hj10, h⟩ := bind_eq_ok_iff.mp h
      obtain ⟨V, hV, h⟩ := bind_eq_ok_iff.mp h
      have e3 : j3.val = c0.val % 16 := by
        rw [and_lift_val hj3, cast32_lift_val hj2]
        simpa using and15 c0.val
      have e4 : j4.val = c0.val % 16 * 4096 := by
        rw [ushl32_12 hj4 (by rw [e3]; omega), e3]
      have e6 : j6.val = c1.val % 64 := by
        rw [and_lift_val hj6, cast32_lift_val hj5]
        simpa using and63 c1.val
      have e7 : j7.val = c1.val % 64 * 64 := by
        rw [ushl32_6 hj7 (by rw [e6]; omega), e6]
      have e8 : j8.val = c0.val % 16 * 4096 + c1.val % 64 * 64 := by
        rw [or_lift_val hj8, e4, e7]
        exact or_add4096 (by omega) (by omega)
      have e10 : j10.val = c2.val % 64 := by
        rw [and_lift_val hj10, cast32_lift_val hj9]
        simpa using and63 c2.val
      have eV : V.val = c0.val % 16 * 4096 + c1.val % 64 * 64 + c2.val % 64 := by
        rw [or_lift_val hV, e8, e10]
        exact or_add64 (by omega) (by omega)
      by_cases hover : V < 2048#u32
      case pos =>
        rw [ite_eq_left hover] at h
        have hover' : V.val < 2048 := by scalar_tac
        simp only [Result.ok.injEq] at h
        rw [← h]
        exact win_not_valid hn hk (by intro v; rw [hp0, hp1, hp2]; grind)
      rw [ite_eq_right hover] at h
      have hover' : 2048 ≤ V.val := by scalar_tac
      by_cases hsur : 55296#u32 ≤ V
      case neg =>
        rw [ite_eq_right hsur] at h
        have hsur' : V.val < 55296 := by scalar_tac
        obtain ⟨out1, hout1, h⟩ := bind_eq_ok_iff.mp h
        obtain ⟨k1, hk1, h⟩ := bind_eq_ok_iff.mp h
        have hk1v : k1.val = k.val + 3 := by simpa using uscalar_add_val hk1
        refine claim_step (v := V) ?_ (vec_push_val hout1) (ih out1 k1 r (by omega) h)
        rw [hk1v]
        exact win_enc3 hn hkn2 (Or.inl (by omega)) (by omega) (by omega)
          (by grind) (by rw [hp1, eV]; omega) (by rw [hp2, eV]; omega)
      rw [ite_eq_left hsur] at h
      have hsur' : 55296 ≤ V.val := by scalar_tac
      by_cases hsur2 : V < 57344#u32
      case pos =>
        rw [ite_eq_left hsur2] at h
        have hsur2' : V.val < 57344 := by scalar_tac
        simp only [Result.ok.injEq] at h
        rw [← h]
        exact win_not_valid hn hk (by intro v; rw [hp0, hp1, hp2]; grind)
      rw [ite_eq_right hsur2] at h
      have hsur2' : 57344 ≤ V.val := by scalar_tac
      obtain ⟨out1, hout1, h⟩ := bind_eq_ok_iff.mp h
      obtain ⟨k1, hk1, h⟩ := bind_eq_ok_iff.mp h
      have hk1v : k1.val = k.val + 3 := by simpa using uscalar_add_val hk1
      refine claim_step (v := V) ?_ (vec_push_val hout1) (ih out1 k1 r (by omega) h)
      rw [hk1v]
      exact win_enc3 hn hkn2 (Or.inr ⟨by omega, by omega⟩) (by omega) (by omega)
        (by grind) (by rw [hp1, eV]; omega) (by rw [hp2, eV]; omega)
    rw [ite_eq_right hlt240] at h
    have hc0n4 : 240 ≤ c0.val := by scalar_tac
    -- four bytes, or a lead byte no character can have
    by_cases hlt245 : c0 < 245#u8
    case neg =>
      rw [ite_eq_right hlt245] at h
      have hc0n5 : 245 ≤ c0.val := by scalar_tac
      simp only [Result.ok.injEq] at h
      rw [← h]
      exact win_not_valid hn hk (by intro v; rw [hp0]; omega)
    rw [ite_eq_left hlt245] at h
    have hc0n5 : c0.val < 245 := by scalar_tac
    obtain ⟨i, hi, h⟩ := bind_eq_ok_iff.mp h
    have hiv : i.val = k.val + 3 := by simpa using uscalar_add_val hi
    by_cases htr : n ≤ i
    case pos =>
      rw [ite_eq_left htr] at h
      have htr' : n.val ≤ k.val + 3 := by rw [← hiv]; scalar_tac
      simp only [Result.ok.injEq] at h
      rw [← h]
      exact win_not_valid hn hk (by intro v; rw [hp0]; omega)
    rw [ite_eq_right htr] at h
    have hkn3 : k.val + 3 < n.val := by rw [← hiv]; scalar_tac
    obtain ⟨i1, hi1, h⟩ := bind_eq_ok_iff.mp h
    have hi1v : i1.val = k.val + 1 := by simpa using uscalar_add_val hi1
    obtain ⟨c1, hc1, h⟩ := bind_eq_ok_iff.mp h
    obtain ⟨i2, hi2, h⟩ := bind_eq_ok_iff.mp h
    have hi2v : i2.val = k.val + 2 := by simpa using uscalar_add_val hi2
    obtain ⟨c2, hc2, h⟩ := bind_eq_ok_iff.mp h
    obtain ⟨c3, hc3, h⟩ := bind_eq_ok_iff.mp h
    have hp1 : pByteAt b (k.val + 1) = c1 := by
      rw [← hi1v, pByteAt_val (by omega), index_ok (by omega) hc1]
    have hp2 : pByteAt b (k.val + 2) = c2 := by
      rw [← hi2v, pByteAt_val (by omega), index_ok (by omega) hc2]
    have hp3 : pByteAt b (k.val + 3) = c3 := by
      rw [← hiv, pByteAt_val (by omega), index_ok (by omega) hc3]
    by_cases hb1 : c1 < 128#u8
    case pos =>
      rw [ite_eq_left hb1] at h
      have hb1' : c1.val < 128 := by scalar_tac
      simp only [Result.ok.injEq] at h
      rw [← h]
      exact win_not_valid hn hk (by intro v; rw [hp0, hp1]; omega)
    rw [ite_eq_right hb1] at h
    by_cases hb2 : 192#u8 ≤ c1
    case pos =>
      rw [ite_eq_left hb2] at h
      have hb2' : 192 ≤ c1.val := by scalar_tac
      simp only [Result.ok.injEq] at h
      rw [← h]
      exact win_not_valid hn hk (by intro v; rw [hp0, hp1]; omega)
    rw [ite_eq_right hb2] at h
    by_cases hb3 : c2 < 128#u8
    case pos =>
      rw [ite_eq_left hb3] at h
      have hb3' : c2.val < 128 := by scalar_tac
      simp only [Result.ok.injEq] at h
      rw [← h]
      exact win_not_valid hn hk (by intro v; rw [hp0, hp2]; omega)
    rw [ite_eq_right hb3] at h
    by_cases hb4 : 192#u8 ≤ c2
    case pos =>
      rw [ite_eq_left hb4] at h
      have hb4' : 192 ≤ c2.val := by scalar_tac
      simp only [Result.ok.injEq] at h
      rw [← h]
      exact win_not_valid hn hk (by intro v; rw [hp0, hp2]; omega)
    rw [ite_eq_right hb4] at h
    by_cases hb5 : c3 < 128#u8
    case pos =>
      rw [ite_eq_left hb5] at h
      have hb5' : c3.val < 128 := by scalar_tac
      simp only [Result.ok.injEq] at h
      rw [← h]
      exact win_not_valid hn hk (by intro v; rw [hp0, hp3]; omega)
    rw [ite_eq_right hb5] at h
    by_cases hb6 : 192#u8 ≤ c3
    case pos =>
      rw [ite_eq_left hb6] at h
      have hb6' : 192 ≤ c3.val := by scalar_tac
      simp only [Result.ok.injEq] at h
      rw [← h]
      exact win_not_valid hn hk (by intro v; rw [hp0, hp3]; omega)
    rw [ite_eq_right hb6] at h
    have hc1a : 128 ≤ c1.val := by scalar_tac
    have hc1b : c1.val < 192 := by scalar_tac
    have hc2a : 128 ≤ c2.val := by scalar_tac
    have hc2b : c2.val < 192 := by scalar_tac
    have hc3a : 128 ≤ c3.val := by scalar_tac
    have hc3b : c3.val < 192 := by scalar_tac
    obtain ⟨m3, hm3, h⟩ := bind_eq_ok_iff.mp h
    obtain ⟨m4, hm4, h⟩ := bind_eq_ok_iff.mp h
    obtain ⟨m5, hm5, h⟩ := bind_eq_ok_iff.mp h
    obtain ⟨m6, hm6, h⟩ := bind_eq_ok_iff.mp h
    obtain ⟨m7, hm7, h⟩ := bind_eq_ok_iff.mp h
    obtain ⟨m8, hm8, h⟩ := bind_eq_ok_iff.mp h
    obtain ⟨m9, hm9, h⟩ := bind_eq_ok_iff.mp h
    obtain ⟨m10, hm10, h⟩ := bind_eq_ok_iff.mp h
    obtain ⟨m11, hm11, h⟩ := bind_eq_ok_iff.mp h
    obtain ⟨m12, hm12, h⟩ := bind_eq_ok_iff.mp h
    obtain ⟨m13, hm13, h⟩ := bind_eq_ok_iff.mp h
    obtain ⟨m14, hm14, h⟩ := bind_eq_ok_iff.mp h
    obtain ⟨m15, hm15, h⟩ := bind_eq_ok_iff.mp h
    obtain ⟨V, hV, h⟩ := bind_eq_ok_iff.mp h
    have e4 : m4.val = c0.val % 8 := by
      rw [and_lift_val hm4, cast32_lift_val hm3]
      simpa using and7 c0.val
    have e5 : m5.val = c0.val % 8 * 262144 := by
      rw [ushl32_18 hm5 (by rw [e4]; omega), e4]
    have e7 : m7.val = c1.val % 64 := by
      rw [and_lift_val hm7, cast32_lift_val hm6]
      simpa using and63 c1.val
    have e8 : m8.val = c1.val % 64 * 4096 := by
      rw [ushl32_12 hm8 (by rw [e7]; omega), e7]
    have e9 : m9.val = c0.val % 8 * 262144 + c1.val % 64 * 4096 := by
      rw [or_lift_val hm9, e5, e8]
      exact or_add262144 (by omega) (by omega)
    have e11 : m11.val = c2.val % 64 := by
      rw [and_lift_val hm11, cast32_lift_val hm10]
      simpa using and63 c2.val
    have e12 : m12.val = c2.val % 64 * 64 := by
      rw [ushl32_6 hm12 (by rw [e11]; omega), e11]
    have e13 : m13.val = c0.val % 8 * 262144 + c1.val % 64 * 4096 + c2.val % 64 * 64 := by
      rw [or_lift_val hm13, e9, e12]
      exact or_add4096 (by omega) (by omega)
    have e15 : m15.val = c3.val % 64 := by
      rw [and_lift_val hm15, cast32_lift_val hm14]
      simpa using and63 c3.val
    have eV : V.val =
        c0.val % 8 * 262144 + c1.val % 64 * 4096 + c2.val % 64 * 64 + c3.val % 64 := by
      rw [or_lift_val hV, e13, e15]
      exact or_add64 (by omega) (by omega)
    by_cases hover : V < 65536#u32
    case pos =>
      rw [ite_eq_left hover] at h
      have hover' : V.val < 65536 := by scalar_tac
      simp only [Result.ok.injEq] at h
      rw [← h]
      exact win_not_valid hn hk (by intro v; rw [hp0, hp1, hp2, hp3]; grind)
    rw [ite_eq_right hover] at h
    have hover' : 65536 ≤ V.val := by scalar_tac
    by_cases hbig : 1114111#u32 < V
    case pos =>
      rw [ite_eq_left hbig] at h
      have hbig' : 1114111 < V.val := by scalar_tac
      simp only [Result.ok.injEq] at h
      rw [← h]
      exact win_not_valid hn hk (by intro v; rw [hp0, hp1, hp2, hp3]; grind)
    rw [ite_eq_right hbig] at h
    have hbig' : V.val ≤ 1114111 := by scalar_tac
    obtain ⟨out1, hout1, h⟩ := bind_eq_ok_iff.mp h
    obtain ⟨k1, hk1, h⟩ := bind_eq_ok_iff.mp h
    have hk1v : k1.val = k.val + 4 := by simpa using uscalar_add_val hk1
    refine claim_step (v := V) ?_ (vec_push_val hout1) (ih out1 k1 r (by omega) h)
    rw [hk1v]
    exact win_enc4 hn hkn3 (by omega) (by omega)
      (by grind) (by rw [hp1, eV]; omega)
      (by rw [hp2, eV]; omega) (by rw [hp3, eV]; omega)

/-! ### `utf8_decode`, exact -/

/-- The port's `[j, e)` window is the `ByteArray` `String.fromUTF8?` is given. -/
private theorem absBytes_extract_winB (b : Slice Std.U8) (j e : Nat) :
    (absBytes b).extract j e = winB b j e := by
  apply ByteArray.ext
  rw [ByteArray.data_extract, winB, List.data_toByteArray]
  apply Array.ext'
  rw [Array.toList_extract]
  simp [absBytes, win]

/-- **`scan_scanner::utf8_decode` is Lean's `String.fromUTF8?`** on the window
`[j, e)` -- the first of `scan_string_refines`' two residues, discharged. -/
theorem utf8_decode_onto_spec {b : Slice Std.U8} {j e : Std.Usize}
    {out : alloc.vec.Vec Std.U32} {o : Option (alloc.vec.Vec Std.U32)}
    (h : frontend.scan_scanner.utf8_decode_onto b j e out = ok o) :
    o.map absString =
      (String.fromUTF8? ((absBytes b).extract j.val e.val)).map (absString out ++ ·) := by
  rw [frontend.scan_scanner.utf8_decode_onto] at h
  obtain ⟨n, hn, h⟩ := bind_eq_ok_iff.mp h
  have hnv : n.val = min e.val b.val.length := by
    split at hn
    · rename_i hc
      have hc' : e.val < b.val.length := by scalar_tac
      simp only [Result.ok.injEq] at hn
      rw [← hn]
      omega
    · rename_i hc
      have hc' : ¬ (e.val < b.val.length) := by scalar_tac
      simp only [Result.ok.injEq] at hn
      rw [← hn]
      have : (Slice.len b).val = b.val.length := by scalar_tac
      omega
  have hnb : n.val ≤ b.val.length := by omega
  have hclaim := utf8_decode_loop_spec b n hnb (n.val - j.val) out j o (le_refl _) h
  have hwin : (absBytes b).extract j.val e.val = winB b j.val n.val := by
    rw [absBytes_extract_winB, winB, winB, win_clamp hnv]
  cases o with
  | none =>
    rw [hwin, Option.map_none, fromUTF8_win_none hclaim]
    rfl
  | some res =>
    obtain ⟨l, hl, he⟩ := hclaim
    rw [hwin, Option.map_some, absString_chars, hl, fromUTF8_win he, Option.map_some,
      String.ofList_append, absString_chars]

/-- **`scan_scanner::utf8_decode` is Lean's `String.fromUTF8?`** on the window
`[j, e)` — the first of `scan_string_refines`' two residues, discharged. -/
theorem utf8_decode_spec : Utf8DecodeSpec := by
  intro b j e o h
  rw [frontend.scan_scanner.utf8_decode] at h
  rw [utf8_decode_onto_spec h]
  cases String.fromUTF8? ((absBytes b).extract j.val e.val) <;>
    simp [absString, alloc.vec.Vec.new]

/-! ## `unescape_go` (`Scan/Scanner.lean:606-655 unescapeGo`)

con-leche's runtime decoder walks the body once: a raw run (up to the next
backslash, `runEnd`) is validated by `String.fromUTF8?` when the walk reaches
it and appended, an escape appends its character, and a surrogate escape must
be the first half of a pair.  The port's loop is the same walk, step for step,
with `utf8_decode_onto` for the run (its spec, `utf8_decode_onto_spec`, is
`fromUTF8?` appended to the accumulator) and `Vec::push` for an escape.  No
validity side condition is needed: both sides push `Char.ofNat` of the same
`Nat`. -/

/-- The port's `+ 6` as con-leche's six steps. -/
private theorem absPos_add_six {i j : Std.Usize} (h : i + 6#usize = ok j) :
    absPos j = absPos i + 1 + 1 + 1 + 1 + 1 + 1 := by
  have hv : j.val = i.val + 6 := by have := HashMap.uscalar_add_eq h; scalar_tac
  have hb : j.val < USize.size := usize_val_lt_size j
  have s1 : (absPos i + 1).toNat = i.val + 1 := by
    rw [usize_succ _ (by rw [absPos_toNat]; omega), absPos_toNat]
  have s2 : (absPos i + 1 + 1).toNat = i.val + 2 := by
    rw [usize_succ _ (by rw [s1]; omega), s1]
  have s3 : (absPos i + 1 + 1 + 1).toNat = i.val + 3 := by
    rw [usize_succ _ (by rw [s2]; omega), s2]
  have s4 : (absPos i + 1 + 1 + 1 + 1).toNat = i.val + 4 := by
    rw [usize_succ _ (by rw [s3]; omega), s3]
  have s5 : (absPos i + 1 + 1 + 1 + 1 + 1).toNat = i.val + 5 := by
    rw [usize_succ _ (by rw [s4]; omega), s4]
  apply USize.toNat_inj.mp
  rw [usize_succ _ (by rw [s5]; omega), s5, absPos_toNat, hv]

/-- A cursor the port stepped forward really did move forward. -/
private theorem absPos_lt_step {i j : Std.Usize} (h : i.val < j.val) : absPos i < absPos j :=
  absPos_lt.mpr h

/-- The port's `Vec::push` on the code-point accumulator, as `String.push`. -/
private theorem absString_push {acc acc1 : alloc.vec.Vec Std.U32} {x : Std.U32}
    (h : alloc.vec.Vec.push acc x = ok acc1) :
    absString acc1 = (absString acc).push (Char.ofNat x.val) := by
  rw [absString, absString, vec_push_val h]
  simp [String.ofList_append]

/-- A tag the port fails with, con-leche fails with. -/
private theorem unescRel_err {t : frontend.scan_records.ErrTag} {t' : ConLeche.Frontend.ErrTag}
    {x : Except ConLeche.Frontend.ErrTag String} (ht : absErrTag t = some t')
    (hx : x = .error t') : UnescRel (.Err t) x := ⟨t', ht, hx⟩

set_option maxHeartbeats 1000000 in
-- the pair arm's nested `if`s on both sides, in one proof
/-- **`scan_scanner::unescape_go`'s loop refines `unescapeGo`**
(`Scan/Scanner.lean:606-655`), at any accumulator. -/
private theorem unescape_go_loop_refines (b : Slice Std.U8) (f : Nat) :
    ∀ (acc : alloc.vec.Vec Std.U32) (j : Std.Usize)
      (o : core.result.Result (alloc.vec.Vec Std.U32) frontend.scan_records.ErrTag),
      b.val.length - j.val ≤ f →
      frontend.scan_scanner.unescape_go_loop b acc j = ok o →
      UnescRel o (unescapeGo (absBytes b) (absPos j) (absString acc)) := by
  induction f using Nat.strong_induction_on with
  | _ f ih =>
  intro acc j o hf h
  rw [frontend.scan_scanner.unescape_go_loop.eq_def] at h
  rw [unescapeGo]
  by_cases hlen : j < Slice.len b
  case neg =>
    rw [ite_eq_right hlen] at h
    cases Result.ok_injective h
    rw [dite_eq_right (show ¬ (absPos j < (absBytes b).usize) by
      rw [absPos_lt_usize]; scalar_tac)]
    rfl
  rw [ite_eq_left hlen] at h
  have hjb : j.val < b.val.length := by scalar_tac
  rw [dite_eq_left (show absPos j < (absBytes b).usize by rw [absPos_lt_usize]; exact hjb)]
  obtain ⟨c, hc, h⟩ := bind_eq_ok_iff.mp h
  rw [uget_absPos, show pByteAt b j.val = c by rw [pByteAt_val hjb, index_ok hjb hc]]
  by_cases h92 : c = 92#u8
  case neg =>
    -- a raw run
    rw [ite_eq_right h92] at h
    rw [ite_eq_right (by rw [beq_iff_eq]; intro he; exact h92 (absByte_inj_iff.mp (he.trans rfl)))]
    obtain ⟨i2, hi2, h⟩ := bind_eq_ok_iff.mp h
    obtain ⟨k, hk, h⟩ := bind_eq_ok_iff.mp h
    obtain ⟨hkr, hkge⟩ := run_end_refines hk
    have hi2v : i2.val = j.val + 1 := by simpa using uscalar_add_val' hi2
    rw [← absPos_add_one hi2, ← hkr]
    obtain ⟨od, hod, h⟩ := bind_eq_ok_iff.mp h
    have hD := utf8_decode_onto_spec hod
    simp only [absPos_toNat]
    cases od with
    | none =>
      cases hq : String.fromUTF8? ((absBytes b).extract j.val k.val) with
      | some _ => rw [hq] at hD; simp at hD
      | none =>
        simp only []
        cases Result.ok_injective h
        exact unescRel_err rfl rfl
    | some s =>
      cases hq : String.fromUTF8? ((absBytes b).extract j.val k.val) with
      | none => rw [hq] at hD; simp at hD
      | some str =>
        rw [hq, Option.map_some, Option.map_some, Option.some.injEq] at hD
        simp only []
        rw [dite_eq_left (absPos_lt_step (by omega)), ← hD]
        exact ih (b.val.length - k.val) (by omega) s k o (le_refl _) h
  -- an escape
  rw [ite_eq_left h92] at h
  rw [ite_eq_left (by rw [h92]; rfl)]
  obtain ⟨i2, hi2, h⟩ := bind_eq_ok_iff.mp h
  obtain ⟨d, hd, h⟩ := bind_eq_ok_iff.mp h
  have hdv : byteAt (absBytes b) (absPos j + 1) = absByte d := by
    rw [byte_at_refines hd, ← absPos_add_one hi2]
  have hi2v : i2.val = j.val + 1 := by simpa using uscalar_add_val' hi2
  simp only [hdv]
  by_cases h117 : d = 117#u8
  case neg =>
    -- a short escape
    rw [ite_eq_right h117] at h
    rw [ite_eq_right (by rw [beq_iff_eq]; intro he; exact h117 (absByte_inj_iff.mp (he.trans rfl)))]
    obtain ⟨oe, hoe, h⟩ := bind_eq_ok_iff.mp h
    rw [← esc_char_refines hoe]
    cases oe with
    | none =>
      cases Result.ok_injective h
      exact unescRel_err rfl rfl
    | some v =>
      simp only [Option.map_some]
      obtain ⟨acc1, hacc1, h⟩ := bind_eq_ok_iff.mp h
      obtain ⟨j2, hj2, h⟩ := bind_eq_ok_iff.mp h
      have hj2v : j2.val = j.val + 2 := by simpa using uscalar_add_val' hj2
      rw [← absPos_add_two hj2, dite_eq_left (absPos_lt_step (by omega)),
        ← absString_push hacc1]
      exact ih (b.val.length - j2.val) (by omega) acc1 j2 o (le_refl _) h
  -- a `\u` escape
  rw [ite_eq_left h117] at h
  rw [ite_eq_left (by rw [h117]; rfl)]
  obtain ⟨i3, hi3, h⟩ := bind_eq_ok_iff.mp h
  obtain ⟨ox, hox, h⟩ := bind_eq_ok_iff.mp h
  have hx := hex4_refines hox
  rw [absPos_add_two hi3] at hx
  rw [← hx]
  cases ox with
  | none =>
    cases Result.ok_injective h
    exact unescRel_err rfl rfl
  | some x =>
  simp only [Option.map_some]
  obtain ⟨j6, hj6, h⟩ := bind_eq_ok_iff.mp h
  have hj6v : j6.val = j.val + 6 := by simpa using uscalar_add_val' hj6
  have hj6p : absPos j6 = absPos j + 1 + 1 + 1 + 1 + 1 + 1 := absPos_add_six hj6
  rw [← hj6p]
  by_cases hlo : x < 55296#u32
  · rw [ite_eq_left hlo] at h
    rw [ite_eq_left (by simp only [Bool.or_eq_true, decide_eq_true_eq]; left; scalar_tac)]
    obtain ⟨acc1, hacc1, h⟩ := bind_eq_ok_iff.mp h
    rw [dite_eq_left (absPos_lt_step (by omega)), ← absString_push hacc1]
    exact ih (b.val.length - j6.val) (by omega) acc1 j6 o (le_refl _) h
  rw [ite_eq_right hlo] at h
  by_cases hhi : 57344#u32 ≤ x
  · rw [ite_eq_left hhi] at h
    rw [ite_eq_left (by simp only [Bool.or_eq_true, decide_eq_true_eq]; right; scalar_tac)]
    obtain ⟨acc1, hacc1, h⟩ := bind_eq_ok_iff.mp h
    rw [dite_eq_left (absPos_lt_step (by omega)), ← absString_push hacc1]
    exact ih (b.val.length - j6.val) (by omega) acc1 j6 o (le_refl _) h
  rw [ite_eq_right hhi] at h
  rw [ite_eq_right (by simp only [Bool.or_eq_true, decide_eq_true_eq, not_or]; scalar_tac)]
  by_cases hlow : 56320#u32 ≤ x
  · rw [ite_eq_left hlow] at h
    rw [ite_eq_left (by scalar_tac)]
    cases Result.ok_injective h
    exact unescRel_err rfl rfl
  rw [ite_eq_right hlow] at h
  rw [ite_eq_right (by scalar_tac)]
  obtain ⟨i4, hi4, h⟩ := bind_eq_ok_iff.mp h
  have hb4 : byteAt (absBytes b) (absPos j6) = absByte i4 := (byte_at_refines hi4).symm
  by_cases e92 : i4 = 92#u8
  case neg =>
    rw [ite_eq_right e92] at h
    rw [ite_eq_right (by
      rw [hb4, Bool.and_eq_true, beq_iff_eq, not_and]
      intro he; exact absurd (absByte_inj_iff.mp (he.trans rfl)) e92)]
    cases Result.ok_injective h
    exact unescRel_err rfl rfl
  rw [ite_eq_left e92] at h
  obtain ⟨i5, hi5, h⟩ := bind_eq_ok_iff.mp h
  obtain ⟨i6, hi6, h⟩ := bind_eq_ok_iff.mp h
  have hb6 : byteAt (absBytes b) (absPos j6 + 1) = absByte i6 := by
    rw [← absPos_add_one hi5]; exact (byte_at_refines hi6).symm
  by_cases e117 : i6 = 117#u8
  case neg =>
    rw [ite_eq_right e117] at h
    rw [ite_eq_right (by
      rw [hb4, hb6, Bool.and_eq_true, beq_iff_eq, beq_iff_eq, not_and]
      intro _ he; exact absurd (absByte_inj_iff.mp (he.trans rfl)) e117)]
    cases Result.ok_injective h
    exact unescRel_err rfl rfl
  rw [ite_eq_left e117] at h
  rw [ite_eq_left (by rw [hb4, hb6, e92, e117]; rfl)]
  obtain ⟨i7, hi7, h⟩ := bind_eq_ok_iff.mp h
  obtain ⟨ox1, hox1, h⟩ := bind_eq_ok_iff.mp h
  have hx1 := hex4_refines hox1
  rw [absPos_add_two hi7] at hx1
  rw [← hx1]
  cases ox1 with
  | none =>
    cases Result.ok_injective h
    exact unescRel_err rfl rfl
  | some x1 =>
  simp only [Option.map_some]
  simp only at h
  by_cases hl2 : 56320#u32 ≤ x1
  case neg =>
    rw [ite_eq_right hl2] at h
    rw [ite_eq_right (by simp only [Bool.and_eq_true, decide_eq_true_eq, not_and]; intro hc; scalar_tac)]
    cases Result.ok_injective h
    exact unescRel_err rfl rfl
  rw [ite_eq_left hl2] at h
  by_cases hh2 : x1 < 57344#u32
  case neg =>
    rw [ite_eq_right hh2] at h
    rw [ite_eq_right (by simp only [Bool.and_eq_true, decide_eq_true_eq, not_and]; intro _; scalar_tac)]
    cases Result.ok_injective h
    exact unescRel_err rfl rfl
  rw [ite_eq_left hh2] at h
  rw [ite_eq_left (by simp only [Bool.and_eq_true, decide_eq_true_eq]; constructor <;> scalar_tac)]
  obtain ⟨i8, hi8, h⟩ := bind_eq_ok_iff.mp h
  obtain ⟨i9, hi9, h⟩ := bind_eq_ok_iff.mp h
  obtain ⟨i10, hi10, h⟩ := bind_eq_ok_iff.mp h
  obtain ⟨i11, hi11, h⟩ := bind_eq_ok_iff.mp h
  obtain ⟨i12, hi12, h⟩ := bind_eq_ok_iff.mp h
  obtain ⟨acc1, hacc1, h⟩ := bind_eq_ok_iff.mp h
  obtain ⟨j12, hj12, h⟩ := bind_eq_ok_iff.mp h
  have hj12v : j12.val = j6.val + 6 := by simpa using uscalar_add_val' hj12
  have hj12p : absPos j12 = absPos j6 + 1 + 1 + 1 + 1 + 1 + 1 := absPos_add_six hj12
  have hv : i12.val = 0x10000 + (x.val - 0xD800) * 0x400 + (x1.val - 0xDC00) := by
    have e8 := uscalar_sub_add hi8
    have e9 := uscalar_mul_val hi9
    have e10 := uscalar_add_val' hi10
    have e11 := uscalar_sub_add hi11
    have e12 := uscalar_add_val' hi12
    scalar_tac
  rw [← hj12p, dite_eq_left (absPos_lt_step (by omega)), ← hv, ← absString_push hacc1]
  exact ih (b.val.length - j12.val) (by omega) acc1 j12 o (le_refl _) h

/-- **`scan_scanner::unescape_go` is con-leche's `unescapeGo`** from the body's
start onto the empty string — the second of `scan_string_refines`' two
residues, discharged. -/
theorem unescape_spec : UnescapeSpec := by
  intro b o h
  have := unescape_go_loop_refines b (b.val.length - (0#usize : Std.Usize).val)
    (alloc.vec.Vec.new Std.U32) 0#usize o (le_refl _) h
  rwa [absPos_zero, show absString (alloc.vec.Vec.new Std.U32) = "" from rfl] at this

/-! ## The decoded slow paths

con-leche task #641: a key and every fixed spelling of the format may be
written with escapes, so each scanner that compares bytes in place falls back
to decoding the string (`scan_string`) and comparing the decoded text.  The
pieces below are what those fallbacks need; `scan_string_sim` is
`scan_string_refines` with its two `Prop`s discharged. -/

/-- **`scan_string` refines `scanString`**, hypothesis-free. -/
theorem scan_string_sim {b : Slice Std.U8} {i : Std.Usize}
    {o : core.result.Result ((alloc.vec.Vec Std.U32) × Std.Usize)
      frontend.scan_records.ScanErr}
    (h : frontend.scan_scanner.scan_string b i = ok o) :
    ScanSim absString o (scanString (absBytes b) (absPos i)) :=
  scan_string_refines utf8_decode_spec unescape_spec h

/-- **A failing `scan_string` fails where con-leche's does**: every tag it can
fail with is one of con-leche's, so the mirrored error is not a claim about
nothing. -/
theorem scan_string_err {b : Slice Std.U8} {i : Std.Usize} {e : frontend.scan_records.ScanErr}
    (h : frontend.scan_scanner.scan_string b i = ok (.Err e)) :
    scanString (absBytes b) (absPos i) = .err ⟨e.offset.val, (absErrTag e.what).getD .badUtf8⟩ ∧
      absErrTag e.what ≠ none := by
  have hs : ScanErrSim e (scanString (absBytes b) (absPos i)) := scan_string_sim h
  have ht : absErrTag e.what ≠ none := by
    rw [frontend.scan_scanner.scan_string] at h
    obtain ⟨c, -, h⟩ := bind_eq_ok_iff.mp h
    split at h
    · simp only [frontend.scan_scanner.err, Result.ok.injEq, core.result.Result.Err.injEq] at h
      rw [← h]; simp [absErrTag]
    · obtain ⟨i2, -, h⟩ := bind_eq_ok_iff.mp h
      obtain ⟨e1, -, h⟩ := bind_eq_ok_iff.mp h
      split at h
      · simp only [frontend.scan_scanner.err, Result.ok.injEq, core.result.Result.Err.injEq] at h
        rw [← h]; simp [absErrTag]
      · obtain ⟨esc, -, h⟩ := bind_eq_ok_iff.mp h
        split at h
        · obtain ⟨body, -, h⟩ := bind_eq_ok_iff.mp h
          obtain ⟨q, hq, h⟩ := bind_eq_ok_iff.mp h
          cases q with
          | Ok s =>
            obtain ⟨i4, -, h⟩ := bind_eq_ok_iff.mp h
            simp at h
          | Err t =>
            simp only [frontend.scan_scanner.err, Result.ok.injEq,
              core.result.Result.Err.injEq] at h
            rw [← h]
            obtain ⟨t', ht', -⟩ := unescape_spec body (.Err t) hq
            simp [ht']
        · obtain ⟨q, -, h⟩ := bind_eq_ok_iff.mp h
          cases q with
          | some s =>
            obtain ⟨i3, -, h⟩ := bind_eq_ok_iff.mp h
            simp at h
          | none =>
            simp only [frontend.scan_scanner.err, Result.ok.injEq,
              core.result.Result.Err.injEq] at h
            rw [← h]; simp [absErrTag]
  refine ⟨?_, ht⟩
  obtain ⟨t, htt⟩ := Option.ne_none_iff_exists'.mp ht
  rw [hs ⟨e.offset.val, t⟩ (by simp [absScanErr, htt]), htt]
  rfl

/-- `Vec.deref` is the vector's own list. -/
theorem vec_deref_val {α : Type} (v : alloc.vec.Vec α) : (alloc.vec.Vec.deref v).val = v.val :=
  Slice.from_val _ _

/-! ### Code points as characters -/

private theorem ofNat_toNat_of_valid {x : Nat} (h : x.isValidChar) : (Char.ofNat x).toNat = x := by
  simp [Char.ofNat, h, Char.ofNatAux, Char.toNat]

private theorem ofNat_toNat_of_invalid {x : Nat} (h : ¬ x.isValidChar) :
    (Char.ofNat x).toNat = 0 := by
  simp [Char.ofNat, h, Char.toNat]

private theorem isDigit_toNat (c : Char) :
    c.isDigit = (decide (48 ≤ c.toNat) && decide (c.toNat ≤ 57)) := by
  unfold Char.isDigit
  simp only [ge_iff_le, UInt32.le_iff_toNat_le]
  rfl

private theorem isDigit_ofNat (x : Nat) :
    (Char.ofNat x).isDigit = (decide (48 ≤ x) && decide (x ≤ 57)) := by
  rw [isDigit_toNat]
  by_cases h : x.isValidChar
  · rw [ofNat_toNat_of_valid h]
  · rw [ofNat_toNat_of_invalid h]
    have : 57 < x := by
      simp [Nat.isValidChar] at h; omega
    simp; omega

/-- Two code points name the same character, one of them a non-zero ASCII
one, exactly when they are equal. -/
private theorem ofNat_eq_ascii (x c : Nat) (hc0 : 0 < c) (hc : c < 128) :
    Char.ofNat x = Char.ofNat c ↔ x = c := by
  constructor
  · intro h
    have hcv : c.isValidChar := Or.inl (by omega)
    have h2 := congrArg Char.toNat h
    rw [ofNat_toNat_of_valid hcv] at h2
    by_cases hx : x.isValidChar
    · rwa [ofNat_toNat_of_valid hx] at h2
    · rw [ofNat_toNat_of_invalid hx] at h2; omega
  · intro h; rw [h]

private theorem map_ofNat_eq_ascii :
    ∀ (l L : List Nat), (∀ c ∈ L, 0 < c ∧ c < 128) →
      (l.map Char.ofNat = L.map Char.ofNat ↔ l = L)
  | [], [], _ => by simp
  | [], _ :: _, _ => by simp
  | _ :: _, [], _ => by simp
  | x :: l, c :: L, h => by
    simp only [List.map_cons, List.cons.injEq]
    rw [ofNat_eq_ascii x c (h c (List.mem_cons_self ..)).1 (h c (List.mem_cons_self ..)).2,
      map_ofNat_eq_ascii l L (fun d hd => h d (List.mem_cons_of_mem _ hd))]

/-- **A decoded string is a fixed ASCII spelling** exactly when its code
points are that spelling's. -/
theorem absString_eq_iff (s : alloc.vec.Vec Std.U32) (t : String) (L : List Nat)
    (hT : t.toList = L.map Char.ofNat) (hL : ∀ c ∈ L, 0 < c ∧ c < 128) :
    absString s = t ↔ s.val.map (·.val) = L := by
  rw [← String.toList_inj, hT, absString, String.toList_ofList,
    show s.val.map (fun c => Char.ofNat c.val) = (s.val.map (·.val)).map Char.ofNat by
      simp [List.map_map]]
  exact map_ofNat_eq_ascii _ L hL

private theorem foldl_congr_mem {α : Type} {f g : Nat → α → Nat} :
    ∀ (l : List α) (a : Nat), (∀ a c, c ∈ l → f a c = g a c) → l.foldl f a = l.foldl g a
  | [], _, _ => rfl
  | c :: l, a, h => by
    simp only [List.foldl_cons]
    rw [h a c (List.mem_cons_self ..)]
    exact foldl_congr_mem l _ (fun a' c' hc' => h a' c' (List.mem_cons_of_mem _ hc'))

private theorem decimalValue_ofList (l : List Nat) :
    decimalValue? (String.ofList (l.map Char.ofNat)) =
      if l ≠ [] ∧ ∀ c ∈ l, 48 ≤ c ∧ c ≤ 57 then some (l.foldl (fun a c => a * 10 + (c - 48)) 0)
      else none := by
  unfold decimalValue?
  simp only [String.all_bool_eq, String.toList_ofList, String.foldl_eq_foldl_toList]
  have hE : (String.ofList (l.map Char.ofNat)).isEmpty = l.isEmpty := by
    cases l <;> simp [String.isEmpty_iff]
  rw [hE]
  by_cases hd : l ≠ [] ∧ ∀ c ∈ l, 48 ≤ c ∧ c ≤ 57
  · rw [ite_eq_left hd, ite_eq_left]
    · congr 1
      rw [List.foldl_map]
      apply foldl_congr_mem
      intro a c hc
      have hcv : c.isValidChar := Or.inl (by have := hd.2 c hc; omega)
      rw [ofNat_toNat_of_valid hcv]; omega
    · simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff, List.all_map,
        List.all_eq_true, Function.comp_apply, isDigit_ofNat]
      refine ⟨hd.1, fun c hc => ?_⟩
      have := hd.2 c hc; simp [this]
  · rw [ite_eq_right hd, ite_eq_right]
    intro hc
    apply hd
    simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff, List.all_map,
        List.all_eq_true, Function.comp_apply, isDigit_ofNat] at hc
    refine ⟨hc.1, fun c h => ?_⟩
    have := hc.2 c h; simp at this; omega

/-- **`decimal_digits` is `decimalValue?`**, through `natOfDigits`. -/
theorem decimal_digits_refines {s : alloc.vec.Vec Std.U32} {o : Option (alloc.vec.Vec Std.U8)}
    (h : frontend.scan_scanner.decimal_digits (alloc.vec.Vec.deref s) = ok o) :
    o.map natOfDigits = decimalValue? (absString s) := by
  have hspec := decimal_digits_spec h
  rw [vec_deref_val] at hspec
  rw [absString, show s.val.map (fun c => Char.ofNat c.val) = (s.val.map (·.val)).map Char.ofNat by
      simp [List.map_map], decimalValue_ofList]
  have hD : DigitsU32 s.val ↔ (s.val.map (·.val) ≠ [] ∧ ∀ c ∈ s.val.map (·.val), 48 ≤ c ∧ c ≤ 57) := by
    simp [DigitsU32]
  cases o with
  | none =>
    rw [ite_eq_right (fun hc => hspec (hD.mpr hc))]; rfl
  | some ds =>
    obtain ⟨hd, hmap⟩ := hspec
    rw [ite_eq_left (hD.mp hd)]
    simp only [Option.map_some, Option.some.injEq]
    rw [natOfDigits, ← hmap, List.foldl_map]

/-! ## `scan_quoted_nat`, exact (`Scan/Scanner.lean:686-699`)

Deviation 2 of `scan_records.rs`'s module note again: the port returns the
literal's decimal **bytes** where con-leche returns `readNatAt`'s `Nat`.  The
bridge is `Abs.lean`'s `natOfDigits`, and the content is that con-leche's
`readNatAt` folds the same digits — `Scan/Kit.lean`'s `readNatAt_eq_natRun`
reduces `readNatAt` to the fold `natRun` once the run is known to be a
`skipDigits` run, and `natRun_eq` is its one-step unfolding.  A
literal written with escapes takes the slow path, `scan_string` and then
`decimal_digits` against `scanString` and `decimalValue?`. -/

/-- **`natRun` over a digit run is the fold over its bytes.** -/
private theorem natRun_run (b : Slice Std.U8) (s e : Std.Usize)
    (hel : e.val ≤ b.val.length)
    (hdig : ∀ (m : Nat) (hm : m < b.val.length), s.val ≤ m → m < e.val →
      48 ≤ (b.val[m]).val ∧ (b.val[m]).val ≤ 57)
    (hstop : ¬ (isDigit (absByte (pByteAt b e.val)) = true)) :
    ∀ (d : Nat) (k : Std.Usize) (acc : Nat), e.val - k.val ≤ d → s.val ≤ k.val →
      k.val ≤ e.val →
      natRun (absBytes b) (absPos k) acc
        = ((b.val.drop k.val).take (e.val - k.val)).foldl
            (fun a c => a * 10 + (c.val - 48)) acc := by
  intro d
  induction d with
  | zero =>
    intro k acc hd hsk hke
    have hke' : k.val = e.val := by omega
    rw [natRun_eq, show e.val - k.val = 0 by omega]
    simp only [List.take_zero, List.foldl_nil]
    split
    · rw [ite_eq_right (by rw [hke']; exact hstop)]
    · rfl
  | succ d ih =>
    intro k acc hd hsk hke
    rcases Nat.lt_or_ge k.val e.val with hlt | hge
    · have hkb : k.val < b.val.length := by omega
      obtain ⟨hlo, hhi⟩ := hdig k.val hkb hsk hlt
      have hpb : pByteAt b k.val = b.val[k.val] := by rw [pByteAt, dite_eq_left hkb]
      obtain ⟨k1, hk1, hk1v⟩ := usize_add_ok (i := k) (by
        have := Slice.length_ineq b; omega)
      rw [natRun_eq, ite_eq_left hkb,
        ite_eq_left (show isDigit (absByte (pByteAt b k.val)) = true by
          rw [hpb, isDigit]
          simp only [Bool.and_eq_true, le_absByte_iff, absByte_le_iff, decide_eq_true_eq,
            UInt8.reduceToNat]
          omega),
        ← absPos_add_one hk1, ih k1 _ (by omega) (by omega) (by omega)]
      rw [List.drop_eq_getElem_cons hkb,
        show e.val - k.val = (e.val - k1.val) + 1 by omega,
        List.take_succ_cons, List.foldl_cons, hk1v, hpb, absByte_toNat]
    · have hke' : k.val = e.val := by omega
      rw [natRun_eq, show e.val - k.val = 0 by omega]
      simp only [List.take_zero, List.foldl_nil]
      split
      · rw [ite_eq_right (by rw [hke']; exact hstop)]
      · rfl

/-- **`scan_scanner::scan_quoted_nat` refines `scanQuotedNat`**
(`Scan/Scanner.lean:686-699 scanQuotedNat`), the port's digit bytes against
con-leche's `Nat` through `natOfDigits`. -/
theorem scan_quoted_nat_refines {b : Slice Std.U8} {i : Std.Usize}
    {o : core.result.Result ((alloc.vec.Vec Std.U8) × Std.Usize)
      frontend.scan_records.ScanErr}
    (h : frontend.scan_scanner.scan_quoted_nat b i = ok o) :
    ScanSim natOfDigits o (scanQuotedNat (absBytes b) (absPos i)) := by
  rw [frontend.scan_scanner.scan_quoted_nat] at h
  rw [scanQuotedNat]
  obtain ⟨c, hc, h⟩ := bind_eq_ok_iff.mp h
  rw [show byteAt (absBytes b) (absPos i) = absByte c from (byte_at_refines hc).symm]
  split at h
  · rename_i hne
    rw [ite_eq_left (show (absByte c != 34) = true by
      simp only [bne_iff_ne, ne_eq, absByte_eq_iff, UInt8.reduceToNat]
      scalar_tac)]
    rw [frontend.scan_scanner.err] at h
    simp only [Result.ok.injEq] at h
    rw [← h]
    exact ScanSim.err (ScanErrSim.mk rfl (by rw [absPos_toNat]))
  · rename_i heq
    rw [ite_eq_right (show ¬ ((absByte c != 34) = true) by
      simp only [bne_iff_ne, ne_eq, absByte_eq_iff, UInt8.reduceToNat, not_not]
      scalar_tac)]
    obtain ⟨i2, hi2, h⟩ := bind_eq_ok_iff.mp h
    obtain ⟨e, he, h⟩ := bind_eq_ok_iff.mp h
    have hi2v : i2.val = i.val + 1 := usize_add_one_inv hi2
    have hsd : skipDigits (absBytes b) (absPos i2) = absPos e := (skip_digits_refines he).symm
    have hle : i2.val ≤ e.val := skip_digits_ge he
    rw [← absPos_add_one hi2, ← skip_digits_refines he]
    simp only []
    split at h
    · rename_i hnz
      have hnz' : ¬ e = i2 := by simpa using hnz
      obtain ⟨c1, hc1, h⟩ := bind_eq_ok_iff.mp h
      rw [show byteAt (absBytes b) (absPos e) = absByte c1 from (byte_at_refines hc1).symm]
      split at h
      · rename_i hq
        have hc1v : c1.val = 34 := by scalar_tac
        have hebv : pByteAt b e.val = c1 := by
          have := byte_at_eq b e
          rw [hc1] at this
          simpa using this.symm
        have hel : e.val < b.val.length := by
          by_contra hcon
          rw [pByteAt, dite_eq_right hcon] at hebv
          scalar_tac
        rw [ite_eq_left (show ((absPos e != absPos i2) && (absByte c1 == 34)) = true by
          simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, absByte_beq, decide_eq_true_eq,
            UInt8.reduceToNat]
          refine ⟨?_, hc1v⟩
          intro hcon
          exact hnz' (by
            have hh := congrArg USize.toNat hcon
            rw [absPos_toNat, absPos_toNat] at hh
            scalar_tac))]
        obtain ⟨body, hbody, h⟩ := bind_eq_ok_iff.mp h
        obtain ⟨ds, hds, h⟩ := bind_eq_ok_iff.mp h
        obtain ⟨i4, hi4, h⟩ := bind_eq_ok_iff.mp h
        simp only [Result.ok.injEq] at h
        rw [← h]
        refine ScanSim.ok ?_
        rw [absPos_add_one hi4]
        congr 1
        -- the value: `readNatAt` over the run is the fold over the port's bytes
        obtain ⟨-, hdig⟩ := skip_digits_digits he
        obtain ⟨-, h2, h3⟩ := range_index_val hbody
        have hdsv : ds.val = List.slice i2.val e.val b.val := by
          rw [to_vec_val hds, h3]
        rw [readNatAt_eq_natRun hsd,
          natRun_run b i2 e (by omega) hdig
            (by
              rw [hebv, isDigit]
              simp only [Bool.and_eq_true, le_absByte_iff, absByte_le_iff, decide_eq_true_eq,
                UInt8.reduceToNat, not_and]
              intro _
              omega)
            (e.val - i2.val) i2 0 (le_refl _) (le_refl _) hle]
        rw [natOfDigits, hdsv, List.slice]
      · -- the run does not end in a quote: the slow path
        rename_i hq
        rw [ite_eq_right (show ¬ ((absPos e != absPos i2) && (absByte c1 == 34)) = true by
          simp only [Bool.and_eq_true, absByte_beq, decide_eq_true_eq, UInt8.reduceToNat, not_and]
          intro _; scalar_tac)]
        obtain ⟨r, hr, h⟩ := bind_eq_ok_iff.mp h
        have hs := scan_string_sim hr
        rcases r with ⟨s, e2⟩ | er
        · rw [show scanString (absBytes b) (absPos i) = .ok (absString s) (absPos e2) from hs]
          simp only [] at h ⊢
          obtain ⟨o', ho, h⟩ := bind_eq_ok_iff.mp h
          have hdv := decimal_digits_refines ho
          rcases o' with _ | ds
          · rw [← hdv]
            simp only [Option.map_none]
            rw [frontend.scan_scanner.err] at h
            simp only [Result.ok.injEq] at h
            rw [← h]
            exact ScanSim.err (ScanErrSim.mk rfl (by rw [absPos_toNat]))
          · rw [← hdv]
            simp only [Option.map_some, Result.ok.injEq] at h ⊢
            rw [← h]
            exact ScanSim.ok rfl
        · simp only [Result.ok.injEq] at h
          rw [← h]
          obtain ⟨t, ht⟩ := Option.ne_none_iff_exists'.mp (scan_string_err hr).2
          exact ScanSim.err (ScanErrSim.mk ht (by rw [(scan_string_err hr).1, ht]; rfl))
    · -- an empty run: the slow path
      rename_i hz
      have hz' : e = i2 := by simp at hz; scalar_tac
      rw [ite_eq_right (show ¬ ((absPos e != absPos i2) &&
          (byteAt (absBytes b) (absPos e) == 34)) = true by
        simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, not_and]
        intro hc; exact absurd (by rw [hz']) hc)]
      obtain ⟨r, hr, h⟩ := bind_eq_ok_iff.mp h
      have hs := scan_string_sim hr
      rcases r with ⟨s, e2⟩ | er
      · rw [show scanString (absBytes b) (absPos i) = .ok (absString s) (absPos e2) from hs]
        simp only [] at h ⊢
        obtain ⟨o', ho, h⟩ := bind_eq_ok_iff.mp h
        have hdv := decimal_digits_refines ho
        rcases o' with _ | ds
        · rw [← hdv]
          simp only [Option.map_none]
          rw [frontend.scan_scanner.err] at h
          simp only [Result.ok.injEq] at h
          rw [← h]
          exact ScanSim.err (ScanErrSim.mk rfl (by rw [absPos_toNat]))
        · rw [← hdv]
          simp only [Option.map_some, Result.ok.injEq] at h ⊢
          rw [← h]
          exact ScanSim.ok rfl
      · simp only [Result.ok.injEq] at h
        rw [← h]
        obtain ⟨t, ht⟩ := Option.ne_none_iff_exists'.mp (scan_string_err hr).2
        exact ScanSim.err (ScanErrSim.mk ht (by rw [(scan_string_err hr).1, ht]; rfl))

/-! ## `scan_quoted_hex`, exact (`Scan/Scanner.lean` `hexDigitValue?`, `hexPairs?`, `hexValue?`,
`scanQuotedHex`): the byte array literal

The port reads the decoded string's code points where con-leche reads `s.toUTF8` (the
deviation in `scan_scanner.rs`' `hex_value` note).  `hexProxy` is the bridge: a code point
below 128 is its own UTF-8 byte, and any other code point (or the `'\0'` an invalid one
reads as) is no digit and puts a byte into the encoding that is no digit either, so both
sides are `none`.  Both sides are compared through con-leche's specification
`Spec.hexBytes?` (its `hexValue_spec`). -/

/-- A code point as the byte the digit test sees: itself below 128, otherwise a byte that
is no hexadecimal digit. -/
def hexProxy (c : Nat) : UInt8 := if c < 128 then UInt8.ofNat c else 255

private theorem hexProxy_toNat (c : Nat) :
    (hexProxy c).toNat = if c < 128 then c else 255 := by
  unfold hexProxy
  split
  · rename_i h; simp only [UInt8.toNat_ofNat', Nat.mod_eq_of_lt (show c < 2 ^ 8 by omega)]
  · rfl

/-- **`scan_scanner::hex_digit_value` is `Spec.hexDigit?`** on the code point's proxy. -/
private theorem hex_digit_value_ok {c : Std.U32} {o : Option Std.U8}
    (h : frontend.scan_scanner.hex_digit_value c = ok o) :
    o.map (·.val) = Spec.hexDigit? (hexProxy c.val) := by
  rw [frontend.scan_scanner.hex_digit_value] at h
  rw [Spec.hexDigit?, hexProxy_toNat]
  split_ifs at h ⊢ <;>
    (try (exfalso; scalar_tac)) <;>
    (try (obtain ⟨i, hi, h⟩ := bind_eq_ok_iff.mp h
          obtain ⟨v, hv, h⟩ := bind_eq_ok_iff.mp h
          simp only [Result.ok.injEq] at h
          subst h
          simp only [Option.map_some, Option.some.injEq]
          have := uscalar_sub_add hi
          rw [cast8_lift_val (by scalar_tac) hv]
          scalar_tac)) <;>
    (simp only [Result.ok.injEq] at h; subst h; rfl)

/-- A list with a byte that is no digit denotes no bytes. -/
private theorem hexBytes_none_of_mem :
    ∀ (l : List UInt8) (x : UInt8), x ∈ l → Spec.hexDigit? x = none → Spec.hexBytes? l = none
  | [], _, hx, _ => absurd hx (List.not_mem_nil)
  | [_], _, _, _ => rfl
  | a :: b :: cs, x, hx, hn => by
    simp only [List.mem_cons] at hx
    rcases hx with rfl | rfl | hx
    · simp [Spec.hexBytes?, hn]
    · cases ha : Spec.hexDigit? a <;> simp [Spec.hexBytes?, ha, hn]
    · have := hexBytes_none_of_mem cs x hx hn
      cases ha : Spec.hexDigit? a <;> cases hb : Spec.hexDigit? b <;>
        simp [Spec.hexBytes?, ha, hb, this]

/-- The first byte of a character that is no ASCII character is no digit. -/
private theorem enc_head_not_digit {c : Nat} (hc : 128 ≤ c) :
    ∃ x ∈ String.utf8EncodeChar (Char.ofNat c), Spec.hexDigit? x = none := by
  have hdig : ∀ n : Nat, (n = 0 ∨ (0xc0 ≤ n ∧ n < 256)) → Spec.hexDigit? (UInt8.ofNat n) = none := by
    intro n hn
    rw [Spec.hexDigit?]
    simp only [UInt8.toNat_ofNat']
    split_ifs <;> first | rfl | omega
  rcases enc_cases (Char.ofNat c) with ⟨he, h1⟩ | ⟨he, h1, h2⟩ | ⟨he, h1, h2, -⟩ | ⟨he, h1, h2⟩ <;>
    rw [he] <;> refine ⟨_, List.mem_cons_self .., hdig _ ?_⟩
  · left
    by_cases hv : Nat.isValidChar c
    · rw [char_ofNat_toNat hv] at h1; omega
    · rw [Char.ofNat, dite_eq_right hv]; rfl
  all_goals right; omega

/-- **The UTF-8 bytes of a decoded string, under the digit-pair reading**, are its code
points' proxies. -/
private theorem hexBytes_enc (l : List Nat) :
    Spec.hexBytes? ((l.map Char.ofNat).flatMap String.utf8EncodeChar) =
      Spec.hexBytes? (l.map hexProxy) := by
  by_cases hall : ∀ c ∈ l, c < 128
  · congr 1
    induction l with
    | nil => rfl
    | cons c l ih =>
      have hc := hall c (List.mem_cons_self ..)
      simp only [List.map_cons, List.flatMap_cons]
      rw [enc_mk1 (Or.inl (by omega)) (by omega), ih (fun d hd => hall d (List.mem_cons_of_mem _ hd))]
      simp [hexProxy, hc]
  · simp only [Classical.not_forall, not_lt] at hall
    obtain ⟨c, hcl, hc⟩ := hall
    obtain ⟨x, hx, hxn⟩ := enc_head_not_digit hc
    rw [hexBytes_none_of_mem _ x
        (List.mem_flatMap.mpr ⟨_, List.mem_map_of_mem hcl, hx⟩) hxn,
      hexBytes_none_of_mem _ (hexProxy c) (List.mem_map_of_mem hcl)
        (by rw [hexProxy, ite_eq_right (show ¬ c < 128 by omega)]; rfl)]

/-- `u8` arithmetic that returned `ok` did not wrap. -/
private theorem u8_mul_ok {x y z : Std.U8} (h : x * y = ok z) : z.val = x.val * y.val := by
  have := Std.UScalar.mul_equiv x y
  rw [show Std.UScalar.mul x y = ok z from h] at this; simpa using this.2.1

private theorem u8_add_ok {x y z : Std.U8} (h : x + y = ok z) : z.val = x.val + y.val := by
  have := Std.UScalar.add_equiv x y
  rw [h] at this; simp at this; omega

private theorem usize_add_two_inv {i j : Std.Usize} (h : i + 2#usize = ok j) :
    j.val = i.val + 2 := by
  have := Std.UScalar.add_equiv i (2#usize)
  rw [h] at this; simp at this; omega

/-- The loop's end: fewer than two code points left. -/
private theorem hex_pairs_loop_stop (cs : Slice Std.U32) {i : Std.Usize}
    {r : alloc.vec.Vec Std.U8} {o : Option (alloc.vec.Vec Std.U8)}
    (hlt : ¬ i.val + 1 < cs.val.length)
    (h : (if i < Slice.len cs then ok none else ok (some r)) = ok o) :
    o.map (fun v => v.val.map absByte) =
      (Spec.hexBytes? ((cs.val.drop i.val).map (hexProxy ·.val))).map
        (r.val.map absByte ++ ·) := by
  by_cases hi : i < Slice.len cs
  · rw [ite_eq_left hi] at h
    simp only [Result.ok.injEq] at h; subst h
    have hil : i.val < cs.val.length := by scalar_tac
    rw [List.drop_eq_getElem_cons hil, List.drop_eq_nil_of_le (by omega)]
    rfl
  · rw [ite_eq_right hi] at h
    simp only [Result.ok.injEq] at h; subst h
    rw [List.drop_eq_nil_of_le (by scalar_tac)]
    simp [Spec.hexBytes?]

/-- **`scan_scanner::hex_pairs` is `Spec.hexBytes?`** on the code points' proxies from `i`
on, appended to `r`. -/
private theorem hex_pairs_loop_ok (cs : Slice Std.U32) (f : Nat) :
    ∀ (i : Std.Usize) (r : alloc.vec.Vec Std.U8) (o : Option (alloc.vec.Vec Std.U8)),
      cs.val.length - i.val ≤ f →
      frontend.scan_scanner.hex_pairs_loop cs i r = ok o →
      o.map (fun v => v.val.map absByte) =
        (Spec.hexBytes? ((cs.val.drop i.val).map (hexProxy ·.val))).map
          (r.val.map absByte ++ ·) := by
  induction f with
  | zero =>
    intro i r o hf h
    rw [frontend.scan_scanner.hex_pairs_loop.eq_def] at h
    obtain ⟨i1, hi1, h⟩ := bind_eq_ok_iff.mp h
    have hi1v := usize_add_one_inv hi1
    rw [ite_eq_right (show ¬ (i1 < Slice.len cs) by scalar_tac)] at h
    exact hex_pairs_loop_stop cs (by omega) h
  | succ f ih =>
    intro i r o hf h
    rw [frontend.scan_scanner.hex_pairs_loop.eq_def] at h
    obtain ⟨i1, hi1, h⟩ := bind_eq_ok_iff.mp h
    have hi1v := usize_add_one_inv hi1
    by_cases hlt : i1 < Slice.len cs
    · rw [ite_eq_left hlt] at h
      have hil : i.val + 1 < cs.val.length := by scalar_tac
      obtain ⟨c0, hc0, h⟩ := bind_eq_ok_iff.mp h
      have hc0v : c0 = cs.val[i.val] := sindex_ok (by omega) hc0
      obtain ⟨o0, ho0, h⟩ := bind_eq_ok_iff.mp h
      have hd0 := hex_digit_value_ok ho0
      rw [List.drop_eq_getElem_cons (show i.val < cs.val.length by omega),
        List.drop_eq_getElem_cons hil]
      simp only [List.map_cons]
      rw [← hc0v]
      cases o0 with
      | none =>
        simp only [Result.ok.injEq] at h; subst h
        simp [Spec.hexBytes?, ← hd0]
      | some hi =>
        obtain ⟨c1, hc1, h⟩ := bind_eq_ok_iff.mp h
        have hc1v : c1 = cs.val[i.val + 1] := by
          have := sindex_ok (show i1.val < cs.val.length by omega) hc1
          simp only [hi1v] at this; exact this
        obtain ⟨o1, ho1, h⟩ := bind_eq_ok_iff.mp h
        have hd1 := hex_digit_value_ok ho1
        rw [← hc1v]
        cases o1 with
        | none =>
          simp only [Result.ok.injEq] at h; subst h
          cases hh : Spec.hexDigit? (hexProxy c0.val) <;> simp [Spec.hexBytes?, ← hd1, hh]
        | some lo =>
          obtain ⟨i5, hi5, h⟩ := bind_eq_ok_iff.mp h
          obtain ⟨i6, hi6, h⟩ := bind_eq_ok_iff.mp h
          obtain ⟨r1, hr1, h⟩ := bind_eq_ok_iff.mp h
          obtain ⟨i7, hi7, h⟩ := bind_eq_ok_iff.mp h
          have hi7v := usize_add_two_inv hi7
          have h5 := u8_mul_ok hi5
          have h6 := u8_add_ok hi6
          rw [ih i7 r1 o (by omega) h, vec_push_val hr1, hi7v]
          simp only [Option.map_some] at hd0 hd1
          simp only [Spec.hexBytes?, ← hd0, ← hd1, Option.bind_eq_bind, Option.bind_some,
            Option.pure_def]
          cases Spec.hexBytes? ((cs.val.drop (i.val + 2)).map (hexProxy ·.val)) with
          | none => rfl
          | some bs =>
            simp only [Option.map_some, Option.bind_some, List.map_append, List.map_cons,
              List.map_nil, List.append_assoc, List.singleton_append, Option.some.injEq]
            congr 2
            rw [absByte, h6, h5]
            rfl
    · rw [ite_eq_right hlt] at h
      exact hex_pairs_loop_stop cs (by scalar_tac) h

/-- **`scan_scanner::hex_value` is `hexValue?`** (`Scan/Scanner.lean` `hexValue?`), on the
decoded string's code points. -/
theorem hex_value_refines {s : alloc.vec.Vec Std.U32} {o : Option (alloc.vec.Vec Std.U8)}
    (h : frontend.scan_scanner.hex_value (alloc.vec.Vec.deref s) = ok o) :
    o.map absByteVec = hexValue? (absString s) := by
  rw [frontend.scan_scanner.hex_value, frontend.scan_scanner.hex_pairs] at h
  have hl := hex_pairs_loop_ok _ (alloc.vec.Vec.deref s).val.length 0#usize _ o (by simp) h
  rw [← hexValue_spec, Spec.hexValue?, absString, String.toUTF8_eq_toByteArray,
    String.toByteArray_ofList, utf8Encode_toByteArray, List.data_toByteArray,
    List.toList_toArray]
  have he := hexBytes_enc (s.val.map (·.val))
  simp only [List.map_map, Function.comp_def] at he
  rw [he]
  have h0 : (alloc.vec.Vec.new Std.U8).val = [] := rfl
  have hz : (0#usize).val = 0 := by simp
  rw [h0, hz, vec_deref_val, List.drop_zero] at hl
  simp only [List.map_nil, List.nil_append, Option.map_id'] at hl
  rw [← hl, Option.map_map]
  rfl

/-- **`scan_scanner::scan_quoted_hex` refines `scanQuotedHex`** (`Scan/Scanner.lean`
`scanQuotedHex`): a string, then its digit pairs. -/
theorem scan_quoted_hex_refines {b : Slice Std.U8} {i : Std.Usize}
    {o : core.result.Result ((alloc.vec.Vec Std.U8) × Std.Usize)
      frontend.scan_records.ScanErr}
    (h : frontend.scan_scanner.scan_quoted_hex b i = ok o) :
    ScanSim absByteVec o (scanQuotedHex (absBytes b) (absPos i)) := by
  rw [frontend.scan_scanner.scan_quoted_hex] at h
  rw [scanQuotedHex]
  obtain ⟨r, hr, h⟩ := bind_eq_ok_iff.mp h
  have hs := scan_string_sim hr
  rcases r with ⟨s, e2⟩ | er
  · rw [show scanString (absBytes b) (absPos i) = .ok (absString s) (absPos e2) from hs]
    simp only [] at h ⊢
    obtain ⟨o', ho, h⟩ := bind_eq_ok_iff.mp h
    have hdv := hex_value_refines ho
    rcases o' with _ | ds
    · rw [← hdv]
      simp only [Option.map_none]
      rw [frontend.scan_scanner.err] at h
      simp only [Result.ok.injEq] at h
      rw [← h]
      exact ScanSim.err (ScanErrSim.mk rfl (by rw [absPos_toNat]))
    · rw [← hdv]
      simp only [Option.map_some, Result.ok.injEq] at h ⊢
      rw [← h]
      exact ScanSim.ok rfl
  · simp only [Result.ok.injEq] at h
    rw [← h]
    obtain ⟨t, ht⟩ := Option.ne_none_iff_exists'.mp (scan_string_err hr).2
    exact ScanSim.err (ScanErrSim.mk ht (by rw [(scan_string_err hr).1, ht]; rfl))

/-! ### Fixed spellings, decoded (`Scan/Scanner.lean:701-707`, `775-779`)

`BinderInfoRec.ofString?` and `HintsRec.ofString?` are `match`es on string
literals; the port compares the decoded code points with each spelling's bytes
(`code_points_eq`, deviation 5 of the module note). -/

/-- A `[u8; N]` constant as the slice `match_lit`/`code_points_eq` reads. -/
private theorem lit_slice_val {n : Std.Usize} {S : Array Std.U8 n} {s : Slice Std.U8}
    (h : lift (Array.to_slice S) = ok s) : s.val = S.val := by
  have := lift_val h
  rw [← this]; simp

private theorem code_points_eq_loop_spec (s : Slice Std.U32) (lt : Slice Std.U8) (f : Nat) :
    ∀ (k : Std.Usize) (r : Bool), lt.val.length - k.val ≤ f → k.val ≤ lt.val.length →
      s.val.length = lt.val.length →
      (∀ m (_ : m < k.val) (hs : m < s.val.length) (hl : m < lt.val.length),
        (s.val[m]).val = (lt.val[m]).val) →
      frontend.scan_scanner.code_points_eq_loop s lt (Slice.len lt) k = ok r →
      r = decide (s.val.map (·.val) = lt.val.map (·.val)) := by
  have hstop : ∀ (k : Std.Usize), ¬ k < Slice.len lt → k.val ≤ lt.val.length →
      s.val.length = lt.val.length →
      (∀ m (_ : m < k.val) (hs : m < s.val.length) (hl : m < lt.val.length),
        (s.val[m]).val = (lt.val[m]).val) →
      true = decide (s.val.map (·.val) = lt.val.map (·.val)) := by
    intro k hlt hk hlen hagr
    have hke : k.val = lt.val.length := by scalar_tac
    symm; apply decide_eq_true
    apply List.ext_getElem (by simp [hlen])
    intro m h1 h2
    simp only [List.getElem_map]
    exact hagr m (by simp at h2; omega) (by simp at h1; omega) (by simp at h2; omega)
  induction f with
  | zero =>
    intro k r hf hk hlen hagr h
    rw [frontend.scan_scanner.code_points_eq_loop.eq_def] at h
    rw [ite_eq_right (show ¬ (k < Slice.len lt) by scalar_tac)] at h
    have : r = true := by simpa using h.symm
    rw [this]; exact hstop k (by scalar_tac) hk hlen hagr
  | succ f ih =>
    intro k r hf hk hlen hagr h
    rw [frontend.scan_scanner.code_points_eq_loop.eq_def] at h
    by_cases hlt : k < Slice.len lt
    · rw [ite_eq_left hlt] at h
      have hkl : k.val < lt.val.length := by scalar_tac
      have hks : k.val < s.val.length := by omega
      obtain ⟨x, hx, h⟩ := bind_eq_ok_iff.mp h
      obtain ⟨y, hy, h⟩ := bind_eq_ok_iff.mp h
      obtain ⟨z, hz, h⟩ := bind_eq_ok_iff.mp h
      have hxv : x = s.val[k.val] := sindex_ok hks hx
      have hyv : y = lt.val[k.val] := sindex_ok hkl hy
      have hzv : z.val = y.val := cast32_lift_val hz
      by_cases hne : (x != z) = true
      · rw [ite_eq_left hne] at h
        have : r = false := by simpa using h.symm
        rw [this]; symm; apply decide_eq_false
        intro heq
        have := congrArg (fun l => l[k.val]?) heq
        simp only [List.getElem?_map, List.getElem?_eq_getElem hks,
          List.getElem?_eq_getElem hkl, Option.map_some, Option.some.injEq] at this
        rw [← hxv, ← hyv, ← hzv] at this
        simp at hne; exact hne (by scalar_tac)
      · rw [ite_eq_right hne] at h
        obtain ⟨k1, hk1, h⟩ := bind_eq_ok_iff.mp h
        have hk1v := usize_add_one_inv hk1
        refine ih k1 r (by omega) (by omega) hlen ?_ h
        intro m hm hs hl
        by_cases hmk : m < k.val
        · exact hagr m hmk hs hl
        · have : m = k.val := by omega
          subst this
          rw [← hxv, ← hyv, ← hzv]
          simp at hne; scalar_tac
    · rw [ite_eq_right hlt] at h
      have : r = true := by simpa using h.symm
      rw [this]; exact hstop k hlt hk hlen hagr

/-- **`code_points_eq` compares the code points with the literal's bytes.** -/
theorem code_points_eq_refines {s : Slice Std.U32} {lt : Slice Std.U8} {r : Bool}
    (h : frontend.scan_scanner.code_points_eq s lt = ok r) :
    r = decide (s.val.map (·.val) = lt.val.map (·.val)) := by
  rw [frontend.scan_scanner.code_points_eq] at h
  by_cases hn : (Slice.len s != Slice.len lt) = true
  · rw [ite_eq_left hn] at h
    have : r = false := by simpa using h.symm
    rw [this]; symm; apply decide_eq_false
    intro heq
    have := congrArg List.length heq
    simp at this hn; exact hn (by scalar_tac)
  · rw [ite_eq_right hn] at h
    have hlen : s.val.length = lt.val.length := by simp at hn; scalar_tac
    exact code_points_eq_loop_spec s lt _ 0#usize r (le_refl _) (by simp) hlen
      (fun m hm => absurd hm (by simp)) h

/-- One spelling test of `binder_info_of_string`/`hints_of_string`: the port's
`code_points_eq` against a constant is con-leche's string equality. -/
private theorem spelling_test {sv : alloc.vec.Vec Std.U32} {n : Std.Usize}
    {S : Array Std.U8 n} {s1 : Slice Std.U8} {r : Bool} (t : String) (L : List Nat)
    (hS : S.val.map (·.val) = L) (hT : t.toList = L.map Char.ofNat)
    (hL : ∀ c ∈ L, 0 < c ∧ c < 128)
    (hs1 : lift (Array.to_slice S) = ok s1)
    (h : frontend.scan_scanner.code_points_eq (alloc.vec.Vec.deref sv) s1 = ok r) :
    r = decide (absString sv = t) := by
  rw [code_points_eq_refines h, vec_deref_val, lit_slice_val hs1, hS]
  exact decide_eq_decide.mpr (absString_eq_iff sv t L hT hL).symm

private theorem binderInfo_ofString_eq (x : String) :
    BinderInfoRec.ofString? x =
      if x = "default" then some .default
      else if x = "implicit" then some .implicit
      else if x = "strictImplicit" then some .strictImplicit
      else if x = "instImplicit" then some .instImplicit
      else none := by
  unfold BinderInfoRec.ofString?; split <;> simp_all

private theorem hints_ofString_eq (x : String) :
    HintsRec.ofString? x =
      if x = "abbrev" then some .abbrev
      else if x = "opaque" then some .opaque
      else none := by
  unfold HintsRec.ofString?; split <;> simp_all

/-- **`binder_info_of_string` refines `BinderInfoRec.ofString?`**
(`Scan/Scanner.lean:701-707`). -/
theorem binder_info_of_string_refines {sv : alloc.vec.Vec Std.U32}
    {o : Option frontend.scan_records.BinderInfoRec}
    (h : frontend.scan_scanner.binder_info_of_string (alloc.vec.Vec.deref sv) = ok o) :
    o.map absBinderInfoRec = BinderInfoRec.ofString? (absString sv) := by
  rw [binderInfo_ofString_eq]
  rw [frontend.scan_scanner.binder_info_of_string] at h
  obtain ⟨s1, hs1, h⟩ := bind_eq_ok_iff.mp h
  obtain ⟨b1, hb1, h⟩ := bind_eq_ok_iff.mp h
  have e1 := spelling_test "default" [100, 101, 102, 97, 117, 108, 116]
    (by simp [frontend.scan_scanner.binder_info_of_string.S_DEFAULT, Array.make]) rfl
    (by decide) hs1 hb1
  by_cases c1 : b1 = true
  · rw [ite_eq_left c1] at h
    rw [ite_eq_left (by simpa [e1] using c1), ← Result.ok_injective h]; rfl
  · rw [ite_eq_right c1] at h
    rw [ite_eq_right (by simpa [e1] using c1)]
    obtain ⟨s2, hs2, h⟩ := bind_eq_ok_iff.mp h
    obtain ⟨b2, hb2, h⟩ := bind_eq_ok_iff.mp h
    have e2 := spelling_test "implicit" [105, 109, 112, 108, 105, 99, 105, 116]
      (by simp [frontend.scan_scanner.binder_info_of_string.S_IMPLICIT, Array.make]) rfl
      (by decide) hs2 hb2
    by_cases c2 : b2 = true
    · rw [ite_eq_left c2] at h
      rw [ite_eq_left (by simpa [e2] using c2), ← Result.ok_injective h]; rfl
    · rw [ite_eq_right c2] at h
      rw [ite_eq_right (by simpa [e2] using c2)]
      obtain ⟨s3, hs3, h⟩ := bind_eq_ok_iff.mp h
      obtain ⟨b3, hb3, h⟩ := bind_eq_ok_iff.mp h
      have e3 := spelling_test "strictImplicit"
        [115, 116, 114, 105, 99, 116, 73, 109, 112, 108, 105, 99, 105, 116]
        (by simp [frontend.scan_scanner.binder_info_of_string.S_STRICT, Array.make]) rfl
        (by decide) hs3 hb3
      by_cases c3 : b3 = true
      · rw [ite_eq_left c3] at h
        rw [ite_eq_left (by simpa [e3] using c3), ← Result.ok_injective h]; rfl
      · rw [ite_eq_right c3] at h
        rw [ite_eq_right (by simpa [e3] using c3)]
        obtain ⟨s4, hs4, h⟩ := bind_eq_ok_iff.mp h
        obtain ⟨b4, hb4, h⟩ := bind_eq_ok_iff.mp h
        have e4 := spelling_test "instImplicit"
          [105, 110, 115, 116, 73, 109, 112, 108, 105, 99, 105, 116]
          (by simp [frontend.scan_scanner.binder_info_of_string.S_INST, Array.make]) rfl
          (by decide) hs4 hb4
        by_cases c4 : b4 = true
        · rw [ite_eq_left c4] at h
          rw [ite_eq_left (by simpa [e4] using c4), ← Result.ok_injective h]; rfl
        · rw [ite_eq_right c4] at h
          rw [ite_eq_right (by simpa [e4] using c4), ← Result.ok_injective h]; rfl

/-- **`hints_of_string` refines `HintsRec.ofString?`**
(`Scan/Scanner.lean:775-779`). -/
theorem hints_of_string_refines {sv : alloc.vec.Vec Std.U32}
    {o : Option frontend.scan_records.HintsRec}
    (h : frontend.scan_scanner.hints_of_string (alloc.vec.Vec.deref sv) = ok o) :
    o.map absHintsRec = HintsRec.ofString? (absString sv) := by
  rw [hints_ofString_eq]
  rw [frontend.scan_scanner.hints_of_string] at h
  obtain ⟨s1, hs1, h⟩ := bind_eq_ok_iff.mp h
  obtain ⟨b1, hb1, h⟩ := bind_eq_ok_iff.mp h
  have e1 := spelling_test "abbrev" [97, 98, 98, 114, 101, 118]
    (by simp [frontend.scan_scanner.hints_of_string.S_ABBREV, Array.make]) rfl
    (by decide) hs1 hb1
  by_cases c1 : b1 = true
  · rw [ite_eq_left c1] at h
    rw [ite_eq_left (by simpa [e1] using c1), ← Result.ok_injective h]; rfl
  · rw [ite_eq_right c1] at h
    rw [ite_eq_right (by simpa [e1] using c1)]
    obtain ⟨s2, hs2, h⟩ := bind_eq_ok_iff.mp h
    obtain ⟨b2, hb2, h⟩ := bind_eq_ok_iff.mp h
    have e2 := spelling_test "opaque" [111, 112, 97, 113, 117, 101]
      (by simp [frontend.scan_scanner.hints_of_string.S_OPAQUE, Array.make]) rfl
      (by decide) hs2 hb2
    by_cases c2 : b2 = true
    · rw [ite_eq_left c2] at h
      rw [ite_eq_left (by simpa [e2] using c2), ← Result.ok_injective h]; rfl
    · rw [ite_eq_right c2] at h
      rw [ite_eq_right (by simpa [e2] using c2), ← Result.ok_injective h]; rfl

/-! ### Keys, decoded (`Scan/Scanner.lean:725-735 keyOfMember`)

A key written with escapes is no key `keyAt` knows in place, so `keyOfMember`
decodes it and looks the text up (`Key.ofString`, `Records.lean:357-361`).
The port's `scan_scanner::key_of_string` has no table: every spelling of
`keyTable` is ASCII, so a text with a code point at or above `0x80` is none of
them, and any other text is laid out as a key behind an opening quote and
classified by `key_at` in place.  The bridge is con-leche's own
`keyAt_eq` (`ConLeche/Verify/Scan/Proof/KeyTable.lean`: on a key's bytes, `keyAt` is
the table lookup `keyOf`), after `keyAt_local`: `keyAt` reads no byte past the
key, so the closing quote `keyAt_eq` asks for may be added behind the port's
buffer. -/

private theorem usize_size_ge32 : 4294967296 ≤ USize.size := by
  rw [USize.size]; rcases System.Platform.numBits_eq with hb | hb <;> simp [hb]

/-- `toNat` of a small `USize` sum, for `keyAt_local`'s positions. -/
local macro "tn" : tactic => `(tactic| (
  have := usize_size_ge32
  have : USize.size = 2 ^ System.Platform.numBits := rfl
  simp (disch := omega) only [USize.toNat_add, USize.toNat_ofNat, Nat.mod_eq_of_lt]
  omega))

/-- A key length no spelling has is `kUnknown`, whatever the bytes. -/
private theorem keyAt_unknown_of {B : ByteArray} {i kl : USize}
    (h : ∀ n : Nat, 0 < n → n < 16 → ¬ kl = OfNat.ofNat n) : keyAt B i kl = .kUnknown := by
  unfold keyAt
  split <;> first | rfl | simp [h 1 (by omega) (by omega), h 2 (by omega) (by omega),
    h 3 (by omega) (by omega), h 4 (by omega) (by omega), h 5 (by omega) (by omega),
    h 6 (by omega) (by omega), h 7 (by omega) (by omega), h 8 (by omega) (by omega),
    h 9 (by omega) (by omega), h 10 (by omega) (by omega), h 11 (by omega) (by omega),
    h 12 (by omega) (by omega), h 14 (by omega) (by omega),
    h 15 (by omega) (by omega)]

private theorem ne_ofNat_of_toNat {kl : USize} {n : Nat} (hn : n < 16) (h : kl.toNat ≠ n) :
    ¬ kl = OfNat.ofNat n := by
  intro hc; apply h; rw [hc]
  have := usize_size_ge32
  have : USize.size = 2 ^ System.Platform.numBits := rfl
  simp only [USize.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)

-- the contextual `simp` at the end walks every arm of `keyAt`; the five flag keys
-- (#630) made the switch longer than the default budget allows
set_option maxHeartbeats 400000 in
/-- **`keyAt` reads only the key**: the first byte and, under a length it
knows, the key's remaining bytes — nothing past `i + kl`. -/
private theorem keyAt_local {B B' : ByteArray} {i kl : USize}
    (hov : i.toNat + kl.toNat + 2 < USize.size)
    (hag : ∀ q : USize, i.toNat < q.toNat → q.toNat ≤ i.toNat + kl.toNat →
      byteAt B q = byteAt B' q) :
    keyAt B i kl = keyAt B' i kl := by
  by_cases hk0 : kl.toNat = 0
  · have h0 : ∀ n : Nat, 0 < n → n < 16 → ¬ kl = OfNat.ofNat n :=
      fun n h1 h2 => ne_ofNat_of_toNat h2 (by omega)
    rw [keyAt_unknown_of h0, keyAt_unknown_of h0]
  · have hk : 1 ≤ kl.toNat := by omega
    have hkl : ∀ (n : Nat), (kl == (OfNat.ofNat n : USize)) = true → n < 16 → kl.toNat = n := by
      intro n h hn; have := usize_size_ge32
      have : USize.size = 2 ^ System.Platform.numBits := rfl
      have := congrArg USize.toNat (beq_iff_eq.mp h)
      rw [this]; simp only [USize.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
    have l1 : ∀ c0, (kl == 2) = true →
        lit1 B (i + 1 + 1) c0 = lit1 B' (i + 1 + 1) c0 := by
      intro c0 h; have := hkl 2 h (by omega); unfold lit1
      rw [hag (i + 1 + 1) (by tn) (by tn)]
    have l2 : ∀ c0 c1, (kl == 3) = true →
        lit2 B (i + 1 + 1) c0 c1 = lit2 B' (i + 1 + 1) c0 c1 := by
      intro c0 c1 h; have := hkl 3 h (by omega); unfold lit2
      rw [hag (i + 1 + 1) (by tn) (by tn), hag (i + 1 + 1 + 1) (by tn) (by tn)]
    have l3 : ∀ c0 c1 c2, (kl == 4) = true →
        lit3 B (i + 1 + 1) c0 c1 c2 = lit3 B' (i + 1 + 1) c0 c1 c2 := by
      intro c0 c1 c2 h; have := hkl 4 h (by omega); unfold lit3
      rw [hag (i + 1 + 1) (by tn) (by tn), hag (i + 1 + 1 + 1) (by tn) (by tn),
        hag (i + 1 + 1 + 2) (by tn) (by tn)]
    have l4 : ∀ c0 c1 c2 c3, (kl == 5) = true →
        lit4 B (i + 1 + 1) c0 c1 c2 c3 = lit4 B' (i + 1 + 1) c0 c1 c2 c3 := by
      intro c0 c1 c2 c3 h; have := hkl 5 h (by omega); unfold lit4
      rw [hag (i + 1 + 1) (by tn) (by tn), hag (i + 1 + 1 + 1) (by tn) (by tn),
        hag (i + 1 + 1 + 2) (by tn) (by tn), hag (i + 1 + 1 + 3) (by tn) (by tn)]
    have l5 : ∀ c0 c1 c2 c3 c4, (kl == 6) = true →
        lit5 B (i + 1 + 1) c0 c1 c2 c3 c4 = lit5 B' (i + 1 + 1) c0 c1 c2 c3 c4 := by
      intro c0 c1 c2 c3 c4 h; have := hkl 6 h (by omega); unfold lit5
      rw [hag (i + 1 + 1) (by tn) (by tn), hag (i + 1 + 1 + 1) (by tn) (by tn),
        hag (i + 1 + 1 + 2) (by tn) (by tn), hag (i + 1 + 1 + 3) (by tn) (by tn),
        hag (i + 1 + 1 + 4) (by tn) (by tn)]
    have l6 : ∀ c0 c1 c2 c3 c4 c5, (kl == 7) = true →
        lit6 B (i + 1 + 1) c0 c1 c2 c3 c4 c5 = lit6 B' (i + 1 + 1) c0 c1 c2 c3 c4 c5 := by
      intro c0 c1 c2 c3 c4 c5 h; have := hkl 7 h (by omega); unfold lit6
      rw [hag (i + 1 + 1) (by tn) (by tn), hag (i + 1 + 1 + 1) (by tn) (by tn),
        hag (i + 1 + 1 + 2) (by tn) (by tn), hag (i + 1 + 1 + 3) (by tn) (by tn),
        hag (i + 1 + 1 + 4) (by tn) (by tn), hag (i + 1 + 1 + 5) (by tn) (by tn)]
    have l7 : ∀ c0 c1 c2 c3 c4 c5 c6, (kl == 8) = true →
        lit7 B (i + 1 + 1) c0 c1 c2 c3 c4 c5 c6 = lit7 B' (i + 1 + 1) c0 c1 c2 c3 c4 c5 c6 := by
      intro c0 c1 c2 c3 c4 c5 c6 h; have := hkl 8 h (by omega); unfold lit7
      rw [hag (i + 1 + 1) (by tn) (by tn), hag (i + 1 + 1 + 1) (by tn) (by tn),
        hag (i + 1 + 1 + 2) (by tn) (by tn), hag (i + 1 + 1 + 3) (by tn) (by tn),
        hag (i + 1 + 1 + 4) (by tn) (by tn), hag (i + 1 + 1 + 5) (by tn) (by tn),
        hag (i + 1 + 1 + 6) (by tn) (by tn)]
    have l8 : ∀ c0 c1 c2 c3 c4 c5 c6 c7, (kl == 9) = true →
        lit8 B (i + 1 + 1) c0 c1 c2 c3 c4 c5 c6 c7 = lit8 B' (i + 1 + 1) c0 c1 c2 c3 c4 c5 c6 c7 := by
      intro c0 c1 c2 c3 c4 c5 c6 c7 h; have := hkl 9 h (by omega); unfold lit8
      rw [hag (i + 1 + 1) (by tn) (by tn), hag (i + 1 + 1 + 1) (by tn) (by tn),
        hag (i + 1 + 1 + 2) (by tn) (by tn), hag (i + 1 + 1 + 3) (by tn) (by tn),
        hag (i + 1 + 1 + 4) (by tn) (by tn), hag (i + 1 + 1 + 5) (by tn) (by tn),
        hag (i + 1 + 1 + 6) (by tn) (by tn), hag (i + 1 + 1 + 7) (by tn) (by tn)]
    have l9 : ∀ c0 c1 c2 c3 c4 c5 c6 c7 c8, (kl == 10) = true →
        lit9 B (i + 1 + 1) c0 c1 c2 c3 c4 c5 c6 c7 c8 = lit9 B' (i + 1 + 1) c0 c1 c2 c3 c4 c5 c6 c7 c8 := by
      intro c0 c1 c2 c3 c4 c5 c6 c7 c8 h; have := hkl 10 h (by omega); unfold lit9
      rw [hag (i + 1 + 1) (by tn) (by tn), hag (i + 1 + 1 + 1) (by tn) (by tn),
        hag (i + 1 + 1 + 2) (by tn) (by tn), hag (i + 1 + 1 + 3) (by tn) (by tn),
        hag (i + 1 + 1 + 4) (by tn) (by tn), hag (i + 1 + 1 + 5) (by tn) (by tn),
        hag (i + 1 + 1 + 6) (by tn) (by tn), hag (i + 1 + 1 + 7) (by tn) (by tn),
        hag (i + 1 + 1 + 8) (by tn) (by tn)]
    have l10 : ∀ c0 c1 c2 c3 c4 c5 c6 c7 c8 c9, (kl == 11) = true →
        lit10 B (i + 1 + 1) c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 = lit10 B' (i + 1 + 1) c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 := by
      intro c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 h; have := hkl 11 h (by omega); unfold lit10
      rw [hag (i + 1 + 1) (by tn) (by tn), hag (i + 1 + 1 + 1) (by tn) (by tn),
        hag (i + 1 + 1 + 2) (by tn) (by tn), hag (i + 1 + 1 + 3) (by tn) (by tn),
        hag (i + 1 + 1 + 4) (by tn) (by tn), hag (i + 1 + 1 + 5) (by tn) (by tn),
        hag (i + 1 + 1 + 6) (by tn) (by tn), hag (i + 1 + 1 + 7) (by tn) (by tn),
        hag (i + 1 + 1 + 8) (by tn) (by tn), hag (i + 1 + 1 + 9) (by tn) (by tn)]
    have l11 : ∀ c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10, (kl == 12) = true →
        lit11 B (i + 1 + 1) c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 = lit11 B' (i + 1 + 1) c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 := by
      intro c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 h; have := hkl 12 h (by omega); unfold lit11
      rw [hag (i + 1 + 1) (by tn) (by tn), hag (i + 1 + 1 + 1) (by tn) (by tn),
        hag (i + 1 + 1 + 2) (by tn) (by tn), hag (i + 1 + 1 + 3) (by tn) (by tn),
        hag (i + 1 + 1 + 4) (by tn) (by tn), hag (i + 1 + 1 + 5) (by tn) (by tn),
        hag (i + 1 + 1 + 6) (by tn) (by tn), hag (i + 1 + 1 + 7) (by tn) (by tn),
        hag (i + 1 + 1 + 8) (by tn) (by tn), hag (i + 1 + 1 + 9) (by tn) (by tn),
        hag (i + 1 + 1 + 10) (by tn) (by tn)]
    have l13 : ∀ c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12, (kl == 14) = true →
        lit13 B (i + 1 + 1) c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 = lit13 B' (i + 1 + 1) c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 := by
      intro c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 h; have := hkl 14 h (by omega); unfold lit13
      rw [hag (i + 1 + 1) (by tn) (by tn), hag (i + 1 + 1 + 1) (by tn) (by tn),
        hag (i + 1 + 1 + 2) (by tn) (by tn), hag (i + 1 + 1 + 3) (by tn) (by tn),
        hag (i + 1 + 1 + 4) (by tn) (by tn), hag (i + 1 + 1 + 5) (by tn) (by tn),
        hag (i + 1 + 1 + 6) (by tn) (by tn), hag (i + 1 + 1 + 7) (by tn) (by tn),
        hag (i + 1 + 1 + 8) (by tn) (by tn), hag (i + 1 + 1 + 9) (by tn) (by tn),
        hag (i + 1 + 1 + 10) (by tn) (by tn), hag (i + 1 + 1 + 11) (by tn) (by tn),
        hag (i + 1 + 1 + 12) (by tn) (by tn)]
    have l14 : ∀ c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13, (kl == 15) = true →
        lit14 B (i + 1 + 1) c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 = lit14 B' (i + 1 + 1) c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 := by
      intro c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 h; have := hkl 15 h (by omega); unfold lit14
      rw [hag (i + 1 + 1) (by tn) (by tn), hag (i + 1 + 1 + 1) (by tn) (by tn),
        hag (i + 1 + 1 + 2) (by tn) (by tn), hag (i + 1 + 1 + 3) (by tn) (by tn),
        hag (i + 1 + 1 + 4) (by tn) (by tn), hag (i + 1 + 1 + 5) (by tn) (by tn),
        hag (i + 1 + 1 + 6) (by tn) (by tn), hag (i + 1 + 1 + 7) (by tn) (by tn),
        hag (i + 1 + 1 + 8) (by tn) (by tn), hag (i + 1 + 1 + 9) (by tn) (by tn),
        hag (i + 1 + 1 + 10) (by tn) (by tn), hag (i + 1 + 1 + 11) (by tn) (by tn),
        hag (i + 1 + 1 + 12) (by tn) (by tn), hag (i + 1 + 1 + 13) (by tn) (by tn)]
    rw [keyAt, keyAt, hag (i + 1) (by tn) (by tn)]
    -- the arms are many and nested: the walk takes more steps than the default
    simp (config := {contextual := true, maxSteps := 2000000}) only
      [l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l13, l14]

-- the table is 71 entries long, and `simp` walks all of them at once
set_option maxRecDepth 4000 in
/-- Every spelling of the key table is at most fifteen bytes, each of them
non-zero ASCII. -/
private theorem keyTable_lits : ∀ e ∈ keyTable,
    (lit e.1).length ≤ 15 ∧ ∀ x ∈ lit e.1, 0 < x.toNat ∧ x.toNat < 128 := by
  simp only [keyTable, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true,
    and_true,
    lit_all, lit_app, lit_arg, lit_axiom, lit_binderInfo, lit_body, lit_bvar, lit_byteArrayVal, lit_cidx,
    lit_const, lit_ctor, lit_ctors, lit_def, lit_fn, lit_forallE, lit_hasEta,
    lit_hasLargeElim, lit_hasProjections, lit_hints, lit_i,
    lit_idx, lit_ie, lit_il, lit_imax, lit_in, lit_induct, lit_inductive, lit_isImpredicative,
    lit_isK, lit_isRec, lit_isReflexive, lit_isUnsafe, lit_k, lit_kind, lit_lam, lit_letE, lit_levelParams,
    lit_max, lit_meta, lit_name, lit_natVal, lit_nfields, lit_nondep, lit_num,
    lit_numFields, lit_numIndices, lit_numMinors, lit_numMotives, lit_numNested,
    lit_numParams, lit_opaque, lit_param, lit_pre, lit_proj, lit_quot, lit_recs,
    lit_regular, lit_rhs, lit_rules, lit_safety, lit_sort, lit_str, lit_strVal,
    lit_struct, lit_succ, lit_thm, lit_type, lit_typeName, lit_types, lit_us, lit_value]
  simp

/-- `Key.ofString` is the table lookup on the text's bytes. -/
private theorem ofString_keyOf (s : String) : Key.ofString s = keyOf (lit s) := by
  unfold Key.ofString keyOf
  have : (keyTable.find? fun x => x.1 == s) = keyTable.find? (fun (t, _) => lit t == lit s) := by
    congr 1
    funext x
    obtain ⟨t, _⟩ := x
    simp only
    by_cases ht : t = s
    · subst ht; simp
    · have : lit t ≠ lit s := fun hx => ht (lit_inj hx)
      rw [beq_eq_false_iff_ne.mpr ht, beq_eq_false_iff_ne.mpr this]
  rw [this]
  cases keyTable.find? (fun (t, _) => lit t == lit s) <;> rfl

private theorem keyOf_unknown_of {k : List UInt8} (h : ∀ e ∈ keyTable, lit e.1 ≠ k) :
    keyOf k = .kUnknown := by
  unfold keyOf
  cases hf : keyTable.find? (fun (s, _) => lit s == k) with
  | none => rfl
  | some e =>
    have hmem := List.mem_of_find?_eq_some hf
    have hk : lit e.1 = k := by simpa using List.find?_some hf
    exact absurd hk (h e hmem)

/-- The bytes of a decoded text. -/
private theorem lit_absString (sv : alloc.vec.Vec Std.U32) :
    lit (absString sv) = (sv.val.map fun c => Char.ofNat c.val).flatMap String.utf8EncodeChar := by
  rw [lit_eq_toByteArray, ← String.utf8Encode_toList, List.utf8Encode, absString,
    String.toList_ofList]

/-- An ASCII text's bytes are its code points. -/
private theorem flatMap_ascii :
    ∀ (l : List Std.U32), (∀ c ∈ l, c.val < 128) →
      (l.map fun c => Char.ofNat c.val).flatMap String.utf8EncodeChar =
        l.map fun c => UInt8.ofNat c.val
  | [], _ => rfl
  | c :: l, h => by
    have hc := h c (List.mem_cons_self ..)
    rw [List.map_cons, List.flatMap_cons, enc_mk1 (Or.inl (by omega)) (by omega),
      flatMap_ascii l (fun d hd => h d (List.mem_cons_of_mem _ hd))]
    rfl

/-- A code point at or above `0x80` puts a byte that is no key byte into the
text's encoding: a lead byte at or above `0xc0`, or a `0` when it is no scalar
value at all (`Char.ofNat`'s default). -/
private theorem lit_absString_bad (sv : alloc.vec.Vec Std.U32) {c : Std.U32} (hc : c ∈ sv.val)
    (h128 : 128 ≤ c.val) : ∃ x ∈ lit (absString sv), x.toNat = 0 ∨ 128 ≤ x.toNat := by
  rw [lit_absString]
  have hch : Char.ofNat c.val ∈ sv.val.map fun c => Char.ofNat c.val := List.mem_map_of_mem hc
  have hv : (Char.ofNat c.val).val.toNat = 0 ∨ 128 ≤ (Char.ofNat c.val).val.toNat := by
    by_cases hvc : c.val.isValidChar
    · right; have := ofNat_toNat_of_valid hvc
      change (Char.ofNat c.val).val.toNat = c.val at this; omega
    · left; exact ofNat_toNat_of_invalid hvc
  rcases enc_cases (Char.ofNat c.val) with ⟨he, hr⟩ | ⟨he, hr1, hr2⟩ | ⟨he, hr1, hr2, -⟩ |
      ⟨he, hr1, hr2⟩
  all_goals
    refine ⟨_, List.mem_flatMap.mpr ⟨_, hch, by rw [he]; exact List.mem_cons_self ..⟩, ?_⟩
    simp only [UInt8.toNat_ofNat', Nat.reducePow]
    omega

/-- **`key_of_string` refines `Key.ofString`** (`Records.lean:357-361`), at the
end of its loop: an ASCII text, laid out behind a quote. -/
private theorem key_of_string_stop (sv : alloc.vec.Vec Std.U32) {v : alloc.vec.Vec Std.U8}
    {key : frontend.scan_scanner.Key}
    (hv : v.val.map (·.val) = 34 :: sv.val.map (·.val))
    (hall : ∀ c ∈ sv.val, c.val < 128)
    (h : frontend.scan_scanner.key_at (alloc.vec.Vec.deref v) 0#usize
      (Slice.len (alloc.vec.Vec.deref sv)) = ok key) :
    absKey key = Key.ofString (absString sv) := by
  have hk := key_at_refines h
  have hn : (Slice.len (alloc.vec.Vec.deref sv)).val = sv.val.length := by
    simp [vec_deref_val]
  rw [hk, absPos_zero, ofString_keyOf, lit_absString, flatMap_ascii _ hall]
  generalize hbl : (sv.val.map fun c => UInt8.ofNat c.val) = bytesL
  have hlen : bytesL.length = sv.val.length := by rw [← hbl]; simp
  have hL : (alloc.vec.Vec.deref v).val.map absByte = 34 :: bytesL := by
    rw [vec_deref_val, ← hbl]
    have := congrArg (List.map UInt8.ofNat) hv
    rw [show absByte = fun x : Std.U8 => UInt8.ofNat x.val from rfl]
    simpa [List.map_map, Function.comp_def] using this
  have hB : absBytes (alloc.vec.Vec.deref v) = ⟨(34 :: bytesL).toArray⟩ := by rw [absBytes, hL]
  rw [hB]
  have hsz := usize_size_ge32
  generalize hkl : absPos (Slice.len (alloc.vec.Vec.deref sv)) = kl
  have hklv : kl.toNat = bytesL.length := by rw [← hkl, absPos_toNat, hn, hlen]
  by_cases hsmall : bytesL.length ≤ 15
  · have hbB : bytes ⟨(34 :: bytesL).toArray⟩ = 34 :: bytesL :=
      bytes_eq_of_size_lt (by simp [ByteArray.size]; omega)
    have hbB' : bytes ⟨((34 :: bytesL) ++ [34]).toArray⟩ = (34 :: bytesL) ++ [34] :=
      bytes_eq_of_size_lt (by simp [ByteArray.size]; omega)
    rw [keyAt_local (B' := ⟨((34 :: bytesL) ++ [34]).toArray⟩) (by simp; omega)]
    · rw [keyAt_eq (k := bytesL) (r := []) ?_ hklv]
      rw [tailAt, hbB']
      simp
    · intro q hq1 hq2
      simp only [USize.toNat_zero, Nat.zero_add] at hq1 hq2
      rw [byteAt_eq, byteAt_eq, tailAt, tailAt, hbB, hbB',
        List.drop_append_of_le_length (by simp; omega),
        List.drop_eq_getElem_cons (show q.toNat < (34 :: bytesL).length by simp; omega)]
      rfl
  · rw [keyAt_unknown_of (fun n h1 h2 => ne_ofNat_of_toNat h2 (by omega))]
    symm; apply keyOf_unknown_of
    intro e he hc
    have := (keyTable_lits e he).1
    rw [hc] at this; omega

private theorem key_of_string_loop_spec (sv : alloc.vec.Vec Std.U32) (f : Nat) :
    ∀ (k : Std.Usize) (v : alloc.vec.Vec Std.U8) (key : frontend.scan_scanner.Key),
      sv.val.length - k.val ≤ f → k.val ≤ sv.val.length →
      v.val.map (·.val) = 34 :: (sv.val.take k.val).map (·.val) →
      (∀ m (_ : m < k.val) (hm : m < sv.val.length), (sv.val[m]).val < 128) →
      frontend.scan_scanner.key_of_string_loop (alloc.vec.Vec.deref sv)
        (Slice.len (alloc.vec.Vec.deref sv)) v k = ok key →
      absKey key = Key.ofString (absString sv) := by
  have hlen : (alloc.vec.Vec.deref sv).val.length = sv.val.length := by rw [vec_deref_val]
  have hstop : ∀ (k : Std.Usize) (v : alloc.vec.Vec Std.U8) (key : frontend.scan_scanner.Key),
      ¬ k < Slice.len (alloc.vec.Vec.deref sv) → k.val ≤ sv.val.length →
      v.val.map (·.val) = 34 :: (sv.val.take k.val).map (·.val) →
      (∀ m (_ : m < k.val) (hm : m < sv.val.length), (sv.val[m]).val < 128) →
      frontend.scan_scanner.key_at (alloc.vec.Vec.deref v) 0#usize
        (Slice.len (alloc.vec.Vec.deref sv)) = ok key →
      absKey key = Key.ofString (absString sv) := by
    intro k v key hlt hk hv hdig h
    have hke : k.val = sv.val.length := by scalar_tac
    rw [hke, List.take_length] at hv
    refine key_of_string_stop sv hv ?_ h
    intro c hc
    obtain ⟨m, hm, hme⟩ := List.getElem_of_mem hc
    rw [← hme]; exact hdig m (by omega) hm
  induction f with
  | zero =>
    intro k v key hf hk hv hdig h
    rw [frontend.scan_scanner.key_of_string_loop.eq_def] at h
    rw [ite_eq_right (show ¬ (k < Slice.len (alloc.vec.Vec.deref sv)) by scalar_tac)] at h
    exact hstop k v key (by scalar_tac) hk hv hdig h
  | succ f ih =>
    intro k v key hf hk hv hdig h
    rw [frontend.scan_scanner.key_of_string_loop.eq_def] at h
    by_cases hlt : k < Slice.len (alloc.vec.Vec.deref sv)
    · rw [ite_eq_left hlt] at h
      have hkl : k.val < sv.val.length := by scalar_tac
      have hkl' : k.val < (alloc.vec.Vec.deref sv).val.length := by omega
      obtain ⟨c, hc, h⟩ := bind_eq_ok_iff.mp h
      have hcv : c = (alloc.vec.Vec.deref sv).val[k.val] := sindex_ok hkl' hc
      have hcm : c ∈ sv.val := by
        rw [hcv]; simp only [vec_deref_val]; exact List.getElem_mem hkl
      by_cases h128 : 128#u32 ≤ c
      · rw [ite_eq_left h128] at h
        have : key = .KUnknown := by simpa using h.symm
        subst this
        obtain ⟨x, hx, hxb⟩ := lit_absString_bad sv hcm (by scalar_tac)
        rw [ofString_keyOf]; symm
        apply keyOf_unknown_of
        intro e he hc'
        have := (keyTable_lits e he).2 x (by rw [hc']; exact hx)
        omega
      · rw [ite_eq_right h128] at h
        obtain ⟨y, hy, h⟩ := bind_eq_ok_iff.mp h
        have hyv : y.val = c.val := cast8_lift_val (by scalar_tac) hy
        obtain ⟨v1, hpush, h⟩ := bind_eq_ok_iff.mp h
        obtain ⟨k1, hk1, h⟩ := bind_eq_ok_iff.mp h
        have hk1v := usize_add_one_inv hk1
        refine ih k1 v1 key (by omega) (by omega) ?_ ?_ h
        · rw [vec_push_val hpush, List.map_append, hv, hk1v, List.take_add_one,
            List.getElem?_eq_getElem hkl, List.map_append]
          simp only [List.map_cons, List.map_nil, Option.toList_some, List.cons_append, hyv, hcv,
            vec_deref_val]
        · intro m hm hm'
          by_cases hmk : m < k.val
          · exact hdig m hmk hm'
          · have : m = k.val := by omega
            subst this
            have : (sv.val[k.val]) = c := by rw [hcv]; simp [vec_deref_val]
            rw [this]; scalar_tac
    · rw [ite_eq_right hlt] at h
      exact hstop k v key hlt hk hv hdig h

/-- **`scan_scanner::key_of_string` refines `Key.ofString`**
(`Scan/Records.lean:357-361`). -/
theorem key_of_string_refines {sv : alloc.vec.Vec Std.U32} {key : frontend.scan_scanner.Key}
    (h : frontend.scan_scanner.key_of_string (alloc.vec.Vec.deref sv) = ok key) :
    absKey key = Key.ofString (absString sv) := by
  rw [frontend.scan_scanner.key_of_string] at h
  obtain ⟨v, hv, h⟩ := bind_eq_ok_iff.mp h
  have hvv := vec_push_val hv
  exact key_of_string_loop_spec sv sv.val.length 0#usize v key (by simp) (by simp)
    (by rw [hvv]; simp [alloc.vec.Vec.new]) (fun m hm => absurd hm (by simp)) h

/-- The port's `usize` subtraction, abstracted: a difference the port returned
`ok` for did not underflow, so con-leche's machine word did not wrap. -/
theorem absPos_sub {x y z : Std.Usize} (h : x - y = ok z) :
    absPos z = absPos x - absPos y := by
  have h2 := UScalar.sub_equiv x y
  rw [h] at h2
  simp at h2
  have hy : y.val ≤ x.val := by scalar_tac
  have hz : z.val = x.val - y.val := by scalar_tac
  have hx : x.val < USize.size := usize_val_lt_size x
  have hsz : USize.size = 2 ^ System.Platform.numBits := rfl
  apply USize.toNat_inj.mp
  rw [USize.toNat_sub]
  simp only [absPos_toNat, hz]
  have hstep : 2 ^ System.Platform.numBits - y.val + x.val
      = (x.val - y.val) + 2 ^ System.Platform.numBits := by omega
  rw [hstep, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

/-- `key_beq k KUnknown` tests for the unknown key. -/
private theorem key_beq_unknown {k : frontend.scan_scanner.Key} {r : Bool}
    (h : frontend.scan_scanner.key_beq k .KUnknown = ok r) :
    r = (absKey k == .kUnknown) := by
  cases k <;> simp [frontend.scan_scanner.key_beq, frontend.scan_scanner.key_code] at h <;>
    subst h <;> decide

/-- **`key_of_member` refines `keyOfMember`** (`Scan/Scanner.lean:725-735`):
in place, or decoded and looked up. -/
theorem key_of_member_refines {b : Slice Std.U8} {i ke : Std.Usize}
    {k : frontend.scan_scanner.Key}
    (h : frontend.scan_scanner.key_of_member b i ke = ok k) :
    absKey k = keyOfMember (absBytes b) (absPos i) (absPos ke) := by
  rw [frontend.scan_scanner.key_of_member] at h
  rw [keyOfMember]
  obtain ⟨i1, hi1, h⟩ := bind_eq_ok_iff.mp h
  obtain ⟨i2, hi2, h⟩ := bind_eq_ok_iff.mp h
  obtain ⟨k0, hk0, h⟩ := bind_eq_ok_iff.mp h
  obtain ⟨b1, hb1, h⟩ := bind_eq_ok_iff.mp h
  have hk0A : absKey k0 = keyAt (absBytes b) (absPos i) (absPos ke - (absPos i + 1)) := by
    rw [key_at_refines hk0, absPos_sub hi2, absPos_add_one hi1]
  rw [← hk0A, key_beq_unknown hb1] at *
  by_cases hu : (absKey k0 == .kUnknown) = true
  · rw [ite_eq_left hu] at h
    rw [ite_eq_right (by simpa using hu)]
    obtain ⟨body, hbody, h⟩ := bind_eq_ok_iff.mp h
    obtain ⟨r, hr, h⟩ := bind_eq_ok_iff.mp h
    have hrel := unescape_spec body r hr
    rw [absBytes_range hbody] at hrel
    rw [show (absPos i + 1).toNat = i1.val by rw [← absPos_add_one hi1, absPos_toNat],
      absPos_toNat]
    cases r with
    | Ok s =>
      simp only [UnescRel] at hrel
      rw [hrel]
      exact key_of_string_refines h
    | Err t =>
      obtain ⟨t', -, hx⟩ := hrel
      rw [hx]
      simp only [Result.ok.injEq] at h
      rw [← h]; rfl
  · rw [ite_eq_right hu] at h
    rw [ite_eq_left (by simpa using hu)]
    simp only [Result.ok.injEq] at h
    rw [h]

/-! ## The `meta` header's skipper (`Scan/Scanner.lean:814-928`)

con-leche's seven mutually recursive skippers are one loop in the port, over
an explicit stack of the open containers (task #197: one frame per nesting
level overflowed the Rust stack where con-leche's smaller frames did not).
`skipK` is the continuation of con-leche's recursion — what the open
containers, innermost first, do with a value that has just ended — and the
loop's claim in each of its three modes is con-leche's matching skipper,
continued by `skipK` (`SkipLoopClaim`), by `partial_induct`.  The two guards
the loop drops are always true (`skipValue_gt`). -/

/-- The port's `+` on positions, abstracted: a step it returned `ok` for did
not wrap. -/
private theorem absPos_add {i y j : Std.Usize} (h : i + y = ok j) :
    absPos j = absPos i + absPos y := by
  have h2 := UScalar.add_equiv i y
  rw [h] at h2; simp at h2
  have hj : j.val = i.val + y.val := by scalar_tac
  have hb : i.val + y.val < USize.size := by have := usize_val_lt_size j; omega
  apply USize.toNat_inj.mp
  simp only [USize.toNat_add, absPos_toNat, hj]
  exact (Nat.mod_eq_of_lt hb).symm

/-- A port byte read at an in-range position, as `pByteAt`. -/
private theorem index_pByteAt {b : Slice Std.U8} {i : Std.Usize} {c : Std.U8}
    (hi : i.val < b.val.length) (h : Slice.index_usize b i = ok c) : c = pByteAt b i.val := by
  rw [slice_index_ok hi] at h; rw [pByteAt, dite_eq_left hi]; simpa using h.symm

/-- `scan_string`'s end is never `0`: it is one past a closing quote. -/
private theorem scan_string_end_ne {b : Slice Std.U8} {i e : Std.Usize}
    {s : alloc.vec.Vec Std.U32}
    (h : frontend.scan_scanner.scan_string b i = ok (.Ok (s, e))) : e.val ≠ 0 := by
  rw [frontend.scan_scanner.scan_string] at h
  obtain ⟨c, -, h⟩ := bind_eq_ok_iff.mp h
  split at h
  · simp [frontend.scan_scanner.err] at h
  obtain ⟨i2, -, h⟩ := bind_eq_ok_iff.mp h
  obtain ⟨e1, -, h⟩ := bind_eq_ok_iff.mp h
  split at h
  · simp [frontend.scan_scanner.err] at h
  obtain ⟨b1, -, h⟩ := bind_eq_ok_iff.mp h
  split at h
  · obtain ⟨body, -, h⟩ := bind_eq_ok_iff.mp h
    obtain ⟨r, -, h⟩ := bind_eq_ok_iff.mp h
    split at h
    · obtain ⟨i3, hi3, h⟩ := bind_eq_ok_iff.mp h
      have := usize_add_one_inv hi3
      simp only [Result.ok.injEq, core.result.Result.Ok.injEq, Prod.mk.injEq] at h
      rw [← h.2]; omega
    · simp [frontend.scan_scanner.err] at h
  · obtain ⟨o, -, h⟩ := bind_eq_ok_iff.mp h
    split at h
    · simp [frontend.scan_scanner.err] at h
    · obtain ⟨i3, hi3, h⟩ := bind_eq_ok_iff.mp h
      have := usize_add_one_inv hi3
      simp only [Result.ok.injEq, core.result.Result.Ok.injEq, Prod.mk.injEq] at h
      rw [← h.2]; omega

/-- `number_end` never moves back. -/
private theorem number_end_ge {b : Slice Std.U8} {i e : Std.Usize}
    (h : frontend.scan_scanner.number_end b i = ok e) : i.val ≤ e.val := by
  rw [frontend.scan_scanner.number_end] at h
  obtain ⟨c, -, h⟩ := bind_eq_ok_iff.mp h
  split at h
  · obtain ⟨i2, hi2, h⟩ := bind_eq_ok_iff.mp h
    have := usize_add_one_inv hi2
    obtain ⟨e1, he1, h⟩ := bind_eq_ok_iff.mp h
    split at h
    · simp only [Result.ok.injEq] at h; rw [← h]
    · simp only [Result.ok.injEq] at h
      rename_i hne
      have := skip_digits_ge (int_end_run he1 hne)
      rw [← h]; omega
  · by_cases hne : e = i
    · rw [hne]
    · exact skip_digits_ge (int_end_run h hne)

/-- **A value con-leche's skipper reads at `j` ends after `j`**, inside the
chunk (con-leche's `skip_all`, the agreement of the skippers with its JSON
parser).  It is what makes `skipElements`' and `skipMembers`' guards on a
nested value's end always true, so the port's loop drops them. -/
theorem skipValue_gt {B : ByteArray} {j : USize} (h : skipValue B j ≠ 0) :
    j < skipValue B j ∧ j < B.usize := by
  have hV := (skip_all B j).1
  obtain ⟨hS, hs, hp⟩ := skip_inv hV h
  obtain ⟨v, hpv⟩ := unitOf_some hS
  exact ⟨by rw [hp]; exact lt_posOf hs (parseValue_length hpv), lineRest_ne_nil_lt hpv⟩

/-- **What the open containers do with a value that ended at `e`**: the
continuation of con-leche's recursion, innermost container first (`true` an
array, `false` an object).  A `0` (no value) is `0` for the whole value. -/
def skipK (B : ByteArray) : List Bool → USize → USize
  | [], e => e
  | a :: s, e =>
    if e = 0 then 0 else skipK B s (if a then skipAfterElement B e else skipAfterMember B e)

private theorem skipK_zero (B : ByteArray) : ∀ s, skipK B s 0 = 0
  | [] => rfl
  | _ :: _ => by simp [skipK]

/-- `skipElements` is a value, then the array's continuation. -/
private theorem skipElements_eq (B : ByteArray) (j : USize) :
    skipElements B j = skipK B [true] (skipValue B j) := by
  rw [skipElements]
  by_cases h0 : skipValue B j = 0
  · simp [h0, skipK]
  · have hg := skipValue_gt h0
    have h0' : (skipValue B j == 0) = false := by simpa using h0
    simp only [h0', Bool.false_eq_true, ↓reduceIte, skipK, h0]
    rw [dite_eq_left hg]

/-- The pushed container's continuation, at the head of the stack. -/
private theorem skipK_cons (B : ByteArray) (a : Bool) (s : List Bool) (e : USize) :
    skipK B (a :: s) e = skipK B s (skipK B [a] e) := by
  by_cases h0 : e = 0
  · simp [skipK, h0, skipK_zero]
  · simp [skipK, h0]

private theorem absPos_ne_zero {i : Std.Usize} (h : i.val ≠ 0) : absPos i ≠ 0 := by
  intro hc
  have := congrArg USize.toNat hc
  rw [absPos_toNat] at this
  exact h (by simpa using this)

/-- What the loop claims in each of its three modes: `0` a value at `i`,
`1` a member at `i` of the innermost (object) container, `2` a value that
ended at `i`.  `op`'s list is the stack innermost LAST. -/
private def SkipLoopClaim (b : Slice Std.U8) (op : alloc.vec.Vec Bool) (i : Std.Usize)
    (mode : Std.U8) (e : Std.Usize) : Prop :=
  (mode = 0#u8 → absPos e = skipK (absBytes b) op.val.reverse (skipValue (absBytes b) (absPos i))) ∧
  (mode = 1#u8 → ∀ s, op.val.reverse = false :: s →
    absPos e = skipK (absBytes b) s (skipMembers (absBytes b) (absPos i))) ∧
  (mode ≠ 0#u8 → mode ≠ 1#u8 → i.val ≠ 0 →
    absPos e = skipK (absBytes b) op.val.reverse (absPos i))

private theorem skipLoopClaim_two {b : Slice Std.U8} {op : alloc.vec.Vec Bool} {i e : Std.Usize}
    (h : SkipLoopClaim b op i 2#u8 e) (hi : i.val ≠ 0) :
    absPos e = skipK (absBytes b) op.val.reverse (absPos i) :=
  h.2.2 (by decide) (by decide) hi

/-- One literal arm of the loop (`null`, `true`, `false`). -/
private theorem skip_lit_arm2 {b : Slice Std.U8} {op : alloc.vec.Vec Bool} {i i2 e : Std.Usize}
    {k : Std.Usize} {g : alloc.vec.Vec Bool → Std.Usize → Std.U8 → Result Std.Usize}
    (ih : ∀ op i mode e, g op i mode = ok e → SkipLoopClaim b op i mode e)
    {n : Std.Usize} {S : Array Std.U8 n} (str : String) (hk : 0 < k.val)
    (hstr : absBytes (Array.to_slice S) = str.toUTF8)
    (hnz : ∀ (m : Nat) (hm : m < (Array.to_slice S).val.length), (Array.to_slice S).val[m] ≠ 0#u8)
    (hi2 : i + 1#usize = ok i2)
    (h : (do
      let s ← lift (Array.to_slice S)
      let b1 ← frontend.scan_scanner.match_lit b i2 s
      if b1 then do let i3 ← i + k; g op i3 2#u8 else ok 0#usize) = ok e) :
    absPos e = skipK (absBytes b) op.val.reverse
      (if matchLit (absBytes b) (absPos i + 1) str.toUTF8 0 then absPos i + absPos k else 0) := by
  obtain ⟨s, hs, h⟩ := bind_eq_ok_iff.mp h
  have hsv : s = Array.to_slice S := by simpa using hs.symm
  subst hsv
  obtain ⟨b1, hb1, h⟩ := bind_eq_ok_iff.mp h
  have := match_lit_refines hnz hb1
  rw [hstr, absPos_add_one hi2] at this
  rw [← this]
  by_cases hb : b1 = true
  · rw [ite_eq_left hb] at h ⊢
    obtain ⟨i3, hi3, h⟩ := bind_eq_ok_iff.mp h
    have h2 := UScalar.add_equiv i k
    rw [hi3] at h2; simp at h2
    rw [← absPos_add hi3]
    refine skipLoopClaim_two (ih _ _ _ _ h) ?_
    have : i3.val = i.val + k.val := by scalar_tac
    omega
  · rw [ite_eq_right hb] at h ⊢
    have : (0#usize) = e := by simpa using h
    rw [← this, absPos_zero, skipK_zero]

private theorem vec_push_val {v v1 : alloc.vec.Vec Bool} {x : Bool}
    (h : alloc.vec.Vec.push v x = ok v1) : v1.val = v.val ++ [x] := by
  unfold alloc.vec.Vec.push at h
  dsimp only at h
  split at h
  · simp only [Result.ok.injEq] at h; rw [← h]; simp
  · simp at h

private theorem vec_index_val {v : alloc.vec.Vec Bool} {i : Std.Usize} {x : Bool}
    (h : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Bool) v i = ok x) :
    ∃ hi : i.val < v.val.length, x = v.val[i.val] := by
  rw [alloc.vec.Vec.index_slice_index, alloc.vec.Vec.index_usize] at h
  split at h
  · simp at h
  · rename_i y hy
    simp only [Result.ok.injEq] at h
    subst h
    have := List.getElem?_eq_some_iff.mp (by simpa using hy)
    exact ⟨this.1, this.2.symm⟩

private theorem vec_resize_val {v v1 : alloc.vec.Vec Bool} {n : Std.Usize}
    (hn : n.val < v.val.length)
    (h : alloc.vec.Vec.resize core.clone.CloneBool v n false = ok v1) :
    v1.val = v.val.take n.val := by
  unfold alloc.vec.Vec.resize at h
  rw [ite_eq_left hn] at h
  simp only [Result.ok.injEq] at h
  rw [← h]
  simp [List.resize, hn.le]

private theorem err0 {e : Std.Usize} (h : (ok 0#usize : Result Std.Usize) = ok e) :
    absPos e = 0 := by
  have : (0#usize) = e := by simpa using h
  rw [← this]; exact absPos_zero

/-- **The loop refines con-leche's seven skippers**, mode by mode. -/
private theorem skip_value_loop_sim {b : Slice Std.U8} :
    ∀ (op : alloc.vec.Vec Bool) (i : Std.Usize) (mode : Std.U8) (e : Std.Usize),
      frontend.scan_scanner.skip_value_loop b op i mode = ok e →
      SkipLoopClaim b op i mode e := by
  partial_induct frontend.scan_scanner.skip_value_loop
  intro g ih
  · intro op i mode e h
    beta_reduce at h
    by_cases hm0 : mode = 0#u8
    · -- a value at `i`: `skipValue`
      rw [ite_eq_left hm0] at h
      refine ⟨fun _ => ?_, fun h1 => absurd (hm0 ▸ h1) (by decide),
        fun h1 => absurd hm0 h1⟩
      rw [skipValue]
      by_cases hge : i ≥ Slice.len b
      · rw [ite_eq_left hge] at h
        rw [dite_eq_right (fun hc => by have := absPos_lt_usize.mp hc; scalar_tac),
          err0 h, skipK_zero]
      rw [ite_eq_right hge] at h
      have hi : i.val < b.val.length := by scalar_tac
      rw [dite_eq_left (absPos_lt_usize.mpr hi), uget_absPos]
      obtain ⟨c, hc, h⟩ := bind_eq_ok_iff.mp h
      rw [← index_pByteAt hi hc]
      by_cases h34 : c = 34#u8
      · rw [ite_eq_left h34] at h
        rw [ite_eq_left (show (absByte c == 34) = true by simp; scalar_tac)]
        obtain ⟨r, hr, h⟩ := bind_eq_ok_iff.mp h
        rcases r with ⟨s, e1⟩ | er
        · rw [show scanString (absBytes b) (absPos i) = .ok (absString s) (absPos e1) from
            scan_string_sim hr]
          exact skipLoopClaim_two (ih _ _ _ _ h) (scan_string_end_ne hr)
        · rw [(scan_string_err hr).1, err0 h, skipK_zero]
      rw [ite_eq_right h34] at h
      rw [ite_eq_right (show ¬ (absByte c == 34) = true by simp; scalar_tac)]
      by_cases h91 : c = 91#u8
      · -- `skipArrayRest (i + 1)`
        rw [ite_eq_left h91] at h
        rw [ite_eq_left (show (absByte c == 91) = true by simp; scalar_tac)]
        obtain ⟨i2, hi2, h⟩ := bind_eq_ok_iff.mp h
        have hi2v := usize_add_one_inv hi2
        rw [← absPos_add_one hi2, skipArrayRest]
        obtain ⟨j, hj, h⟩ := bind_eq_ok_iff.mp h
        obtain ⟨c2, hc2, h⟩ := bind_eq_ok_iff.mp h
        dsimp only
        rw [← skip_ws_refines hj, ← byte_at_refines hc2]
        by_cases h93 : c2 = 93#u8
        · rw [ite_eq_left h93] at h
          rw [ite_eq_left (show (absByte c2 == 93) = true by simp; scalar_tac)]
          obtain ⟨i4, hi4, h⟩ := bind_eq_ok_iff.mp h
          rw [← absPos_add_one hi4]
          exact skipLoopClaim_two (ih _ _ _ _ h) (by have := usize_add_one_inv hi4; omega)
        rw [ite_eq_right h93] at h
        rw [ite_eq_right (show ¬ (absByte c2 == 93) = true by simp; scalar_tac)]
        by_cases hij : i2 ≤ j
        · rw [ite_eq_left hij] at h
          rw [dite_eq_left (by rw [USize.le_iff_toNat_le, absPos_toNat, absPos_toNat]; scalar_tac)]
          obtain ⟨op1, hop1, h⟩ := bind_eq_ok_iff.mp h
          have hv : op1.val = op.val ++ [true] := by
            exact vec_push_val hop1
          have := (ih _ _ _ _ h).1 hm0
          rw [this, hv, List.reverse_append, List.reverse_singleton, List.singleton_append,
            skipK_cons, ← skipElements_eq]
        · rw [ite_eq_right hij] at h
          rw [dite_eq_right (by rw [USize.le_iff_toNat_le, absPos_toNat, absPos_toNat]; scalar_tac),
            err0 h, skipK_zero]
      rw [ite_eq_right h91] at h
      rw [ite_eq_right (show ¬ (absByte c == 91) = true by simp; scalar_tac)]
      by_cases h123 : c = 123#u8
      · -- `skipObjectRest (i + 1)`
        rw [ite_eq_left h123] at h
        rw [ite_eq_left (show (absByte c == 123) = true by simp; scalar_tac)]
        obtain ⟨i2, hi2, h⟩ := bind_eq_ok_iff.mp h
        have hi2v := usize_add_one_inv hi2
        rw [← absPos_add_one hi2, skipObjectRest]
        obtain ⟨j, hj, h⟩ := bind_eq_ok_iff.mp h
        obtain ⟨c2, hc2, h⟩ := bind_eq_ok_iff.mp h
        dsimp only
        rw [← skip_ws_refines hj, ← byte_at_refines hc2]
        by_cases h125 : c2 = 125#u8
        · rw [ite_eq_left h125] at h
          rw [ite_eq_left (show (absByte c2 == 125) = true by simp; scalar_tac)]
          obtain ⟨i4, hi4, h⟩ := bind_eq_ok_iff.mp h
          rw [← absPos_add_one hi4]
          exact skipLoopClaim_two (ih _ _ _ _ h) (by have := usize_add_one_inv hi4; omega)
        rw [ite_eq_right h125] at h
        rw [ite_eq_right (show ¬ (absByte c2 == 125) = true by simp; scalar_tac)]
        by_cases hij : i2 ≤ j
        · rw [ite_eq_left hij] at h
          rw [dite_eq_left (by rw [USize.le_iff_toNat_le, absPos_toNat, absPos_toNat]; scalar_tac)]
          obtain ⟨op1, hop1, h⟩ := bind_eq_ok_iff.mp h
          have hv : op1.val = op.val ++ [false] := by
            exact vec_push_val hop1
          exact (ih _ _ _ _ h).2.1 rfl _ (by rw [hv]; simp)
        · rw [ite_eq_right hij] at h
          rw [dite_eq_right (by rw [USize.le_iff_toNat_le, absPos_toNat, absPos_toNat]; scalar_tac),
            err0 h, skipK_zero]
      rw [ite_eq_right h123] at h
      rw [ite_eq_right (show ¬ (absByte c == 123) = true by simp; scalar_tac)]
      by_cases h110 : c = 110#u8
      · rw [ite_eq_left h110] at h
        rw [ite_eq_left (show (absByte c == 110) = true by simp; scalar_tac)]
        obtain ⟨i2, hi2, h⟩ := bind_eq_ok_iff.mp h
        have hv : (Array.to_slice frontend.scan_scanner.skip_value.S_ULL).val =
            [117#u8, 108#u8, 108#u8] := by
          simp [global_simps]
        rw [skip_lit_arm2 ih "ull" (by decide) (by rw [absBytes, hv]; decide)
          (by rw [hv]; decide) hi2 h]
        rfl
      rw [ite_eq_right h110] at h
      rw [ite_eq_right (show ¬ (absByte c == 110) = true by simp; scalar_tac)]
      by_cases h116 : c = 116#u8
      · rw [ite_eq_left h116] at h
        rw [ite_eq_left (show (absByte c == 116) = true by simp; scalar_tac)]
        obtain ⟨i2, hi2, h⟩ := bind_eq_ok_iff.mp h
        have hv : (Array.to_slice frontend.scan_scanner.skip_value.S_RUE).val =
            [114#u8, 117#u8, 101#u8] := by
          simp [global_simps]
        rw [skip_lit_arm2 ih "rue" (by decide) (by rw [absBytes, hv]; decide)
          (by rw [hv]; decide) hi2 h]
        rfl
      rw [ite_eq_right h116] at h
      rw [ite_eq_right (show ¬ (absByte c == 116) = true by simp; scalar_tac)]
      by_cases h102 : c = 102#u8
      · rw [ite_eq_left h102] at h
        rw [ite_eq_left (show (absByte c == 102) = true by simp; scalar_tac)]
        obtain ⟨i2, hi2, h⟩ := bind_eq_ok_iff.mp h
        have hv : (Array.to_slice frontend.scan_scanner.skip_value.S_ALSE).val =
            [97#u8, 108#u8, 115#u8, 101#u8] := by
          simp [global_simps]
        rw [skip_lit_arm2 ih "alse" (by decide) (by rw [absBytes, hv]; decide)
          (by rw [hv]; decide) hi2 h]
        rfl
      rw [ite_eq_right h102] at h
      rw [ite_eq_right (show ¬ (absByte c == 102) = true by simp; scalar_tac)]
      obtain ⟨e1, he1, h⟩ := bind_eq_ok_iff.mp h
      simp only []
      rw [← number_end_refines he1]
      by_cases hei : e1 = i
      · rw [ite_eq_left hei] at h
        rw [ite_eq_left (show (absPos e1 == absPos i) = true by simp; scalar_tac),
          err0 h, skipK_zero]
      · rw [ite_eq_right hei] at h
        rw [ite_eq_right (show ¬ (absPos e1 == absPos i) = true by
          simp; intro hx; exact hei (by scalar_tac))]
        have hge := number_end_ge he1
        exact skipLoopClaim_two (ih _ _ _ _ h) (by
          intro h0; apply hei; scalar_tac)
    rw [ite_eq_right hm0] at h
    by_cases hm1 : mode = 1#u8
    · -- a member at `i`: `skipMembers`, up to the member's value
      rw [ite_eq_left hm1] at h
      refine ⟨fun h0 => absurd (hm1 ▸ h0) (by decide), fun _ s hs => ?_,
        fun _ h1 => absurd hm1 h1⟩
      rw [skipMembers]
      obtain ⟨c, hc, h⟩ := bind_eq_ok_iff.mp h
      rw [← byte_at_refines hc]
      by_cases h34 : (c != 34#u8) = true
      · rw [ite_eq_left h34] at h
        rw [ite_eq_left (show (absByte c != 34) = true by simp at h34 ⊢; scalar_tac),
          err0 h, skipK_zero]
      rw [ite_eq_right h34] at h
      rw [ite_eq_right (show ¬ (absByte c != 34) = true by simp at h34 ⊢; scalar_tac)]
      obtain ⟨r, hr, h⟩ := bind_eq_ok_iff.mp h
      rcases r with ⟨s1, e1⟩ | er
      · rw [show scanString (absBytes b) (absPos i) = .ok (absString s1) (absPos e1) from
          scan_string_sim hr]
        simp only [] at h ⊢
        obtain ⟨j, hj, h⟩ := bind_eq_ok_iff.mp h
        obtain ⟨c2, hc2, h⟩ := bind_eq_ok_iff.mp h
        rw [← skip_ws_refines hj, ← byte_at_refines hc2]
        by_cases h58 : (c2 != 58#u8) = true
        · rw [ite_eq_left h58] at h
          rw [ite_eq_left (show (absByte c2 != 58) = true by simp at h58 ⊢; scalar_tac),
            err0 h, skipK_zero]
        rw [ite_eq_right h58] at h
        rw [ite_eq_right (show ¬ (absByte c2 != 58) = true by simp at h58 ⊢; scalar_tac)]
        obtain ⟨i3, hi3, h⟩ := bind_eq_ok_iff.mp h
        obtain ⟨k, hk, h⟩ := bind_eq_ok_iff.mp h
        rw [← absPos_add_one hi3, ← skip_ws_refines hk]
        by_cases hik : i < k
        · rw [ite_eq_left hik] at h
          by_cases hil : i < Slice.len b
          · rw [ite_eq_left hil] at h
            have hikv : i.val < k.val := by scalar_tac
            have hilv : i.val < b.val.length := by scalar_tac
            rw [dite_eq_left ⟨absPos_lt.mpr hikv, absPos_lt_usize.mpr hilv⟩]
            have := (ih _ _ _ _ h).1 rfl
            rw [this, hs, skipK_cons]
            congr 1
            by_cases h0 : skipValue (absBytes b) (absPos k) = 0
            · simp [h0, skipK]
            · have hg := skipValue_gt h0
              have hie : absPos i < skipValue (absBytes b) (absPos k) :=
                USize.lt_trans (absPos_lt.mpr hikv) hg.1
              have h0' : (skipValue (absBytes b) (absPos k) == 0) = false := by simpa using h0
              simp only [h0', Bool.false_eq_true, ↓reduceIte, skipK, h0]
              rw [dite_eq_left ⟨hie, absPos_lt_usize.mpr hilv⟩]
          · rw [ite_eq_right hil] at h
            rw [dite_eq_right (fun hc => hil (by have := absPos_lt_usize.mp hc.2; scalar_tac)),
              err0 h, skipK_zero]
        · rw [ite_eq_right hik] at h
          rw [dite_eq_right (fun hc => hik (by have := absPos_lt.mp hc.1; scalar_tac)),
            err0 h, skipK_zero]
      · rw [(scan_string_err hr).1, err0 h, skipK_zero]
    · -- a value ended at `i`: the innermost container's continuation
      rw [ite_eq_right hm1] at h
      refine ⟨fun h0 => absurd h0 hm0, fun h1 => absurd h1 hm1, fun _ _ hi0 => ?_⟩
      by_cases hn0 : alloc.vec.Vec.len op = 0#usize
      · rw [ite_eq_left hn0] at h
        have hnil : op.val = [] := by
          have := alloc.vec.Vec.len_val op; rw [hn0] at this
          exact List.eq_nil_of_length_eq_zero (by simpa using this.symm)
        have : i = e := by simpa using h
        rw [← this, hnil]; rfl
      rw [ite_eq_right hn0] at h
      have hlen : 0 < op.val.length := by
        have := alloc.vec.Vec.len_val op
        by_contra hz
        exact hn0 (by scalar_tac)
      obtain ⟨i1, hi1, h⟩ := bind_eq_ok_iff.mp h
      have hi1v : i1.val = op.val.length - 1 := by
        have h2 := UScalar.sub_equiv (alloc.vec.Vec.len op) 1#usize
        rw [hi1] at h2; simp at h2; have := alloc.vec.Vec.len_val op; scalar_tac
      obtain ⟨arr, harr, h⟩ := bind_eq_ok_iff.mp h
      obtain ⟨hil1, harr⟩ := vec_index_val harr
      have hsplit : op.val.reverse = arr :: (op.val.take i1.val).reverse := by
        have h1 : op.val = op.val.take i1.val ++ [arr] := by
          rw [harr, List.take_concat_get', show i1.val + 1 = op.val.length by omega,
            List.take_length]
        conv_lhs => rw [h1]
        simp
      rw [hsplit, skipK, ite_eq_right (absPos_ne_zero hi0)]
      obtain ⟨j, hj, h⟩ := bind_eq_ok_iff.mp h
      obtain ⟨c, hc, h⟩ := bind_eq_ok_iff.mp h
      cases arr
      · -- an object: `skipAfterMember`
        simp only [Bool.false_eq_true, ↓reduceIte]
        rw [skipAfterMember]
        dsimp only
        rw [← skip_ws_refines hj, ← byte_at_refines hc]
        by_cases h44 : c = 44#u8
        · rw [ite_eq_left h44] at h
          rw [ite_eq_left (show (absByte c == 44) = true by simp; scalar_tac)]
          obtain ⟨i2, hi2, h⟩ := bind_eq_ok_iff.mp h
          obtain ⟨k, hk, h⟩ := bind_eq_ok_iff.mp h
          rw [← absPos_add_one hi2, ← skip_ws_refines hk]
          by_cases hik : i < k
          · rw [ite_eq_left hik] at h
            by_cases hil : i < Slice.len b
            · rw [ite_eq_left hil] at h
              simp only [Bool.false_eq_true, ↓reduceIte] at h
              have hikv : i.val < k.val := by scalar_tac
              have hilv : i.val < b.val.length := by scalar_tac
              rw [dite_eq_left ⟨absPos_lt.mpr hikv, absPos_lt_usize.mpr hilv⟩]
              exact (ih _ _ _ _ h).2.1 rfl _ hsplit
            · rw [ite_eq_right hil] at h
              rw [dite_eq_right (fun hc => hil (by have := absPos_lt_usize.mp hc.2; scalar_tac)),
                err0 h, skipK_zero]
          · rw [ite_eq_right hik] at h
            rw [dite_eq_right (fun hc => hik (by have := absPos_lt.mp hc.1; scalar_tac)),
              err0 h, skipK_zero]
        · rw [ite_eq_right h44] at h
          rw [ite_eq_right (show ¬ (absByte c == 44) = true by simp; scalar_tac)]
          simp only [Bool.false_eq_true, ↓reduceIte, bind_ok] at h
          by_cases h125 : c = 125#u8
          · rw [ite_eq_left h125] at h
            rw [ite_eq_left (show (absByte c == 125) = true by simp; scalar_tac)]
            obtain ⟨op1, hop1, h⟩ := bind_eq_ok_iff.mp h
            have hv := vec_resize_val (by omega) hop1
            obtain ⟨i3, hi3, h⟩ := bind_eq_ok_iff.mp h
            rw [← absPos_add_one hi3, ← hv]
            have := (ih _ _ _ _ h).2.2 hm0 hm1 (by have := usize_add_one_inv hi3; omega)
            exact this
          · rw [ite_eq_right h125] at h
            rw [ite_eq_right (show ¬ (absByte c == 125) = true by simp; scalar_tac),
              err0 h, skipK_zero]
      · -- an array: `skipAfterElement`
        simp only [↓reduceIte]
        rw [skipAfterElement]
        dsimp only
        rw [← skip_ws_refines hj, ← byte_at_refines hc]
        by_cases h44 : c = 44#u8
        · rw [ite_eq_left h44] at h
          rw [ite_eq_left (show (absByte c == 44) = true by simp; scalar_tac)]
          obtain ⟨i2, hi2, h⟩ := bind_eq_ok_iff.mp h
          obtain ⟨k, hk, h⟩ := bind_eq_ok_iff.mp h
          rw [← absPos_add_one hi2, ← skip_ws_refines hk]
          by_cases hik : i < k
          · rw [ite_eq_left hik] at h
            by_cases hil : i < Slice.len b
            · rw [ite_eq_left hil] at h
              simp only [↓reduceIte] at h
              have hikv : i.val < k.val := by scalar_tac
              have hilv : i.val < b.val.length := by scalar_tac
              rw [dite_eq_left ⟨absPos_lt.mpr hikv, absPos_lt_usize.mpr hilv⟩]
              have := (ih _ _ _ _ h).1 rfl
              rw [this, hsplit, skipK_cons, ← skipElements_eq]
            · rw [ite_eq_right hil] at h
              rw [dite_eq_right (fun hc => hil (by have := absPos_lt_usize.mp hc.2; scalar_tac)),
                err0 h, skipK_zero]
          · rw [ite_eq_right hik] at h
            rw [dite_eq_right (fun hc => hik (by have := absPos_lt.mp hc.1; scalar_tac)),
              err0 h, skipK_zero]
        · rw [ite_eq_right h44] at h
          rw [ite_eq_right (show ¬ (absByte c == 44) = true by simp; scalar_tac)]
          simp only [↓reduceIte, bind_ok] at h
          by_cases h93 : c = 93#u8
          · rw [ite_eq_left h93] at h
            rw [ite_eq_left (show (absByte c == 93) = true by simp; scalar_tac)]
            obtain ⟨op1, hop1, h⟩ := bind_eq_ok_iff.mp h
            have hv := vec_resize_val (by omega) hop1
            obtain ⟨i3, hi3, h⟩ := bind_eq_ok_iff.mp h
            rw [← absPos_add_one hi3, ← hv]
            exact (ih _ _ _ _ h).2.2 hm0 hm1 (by have := usize_add_one_inv hi3; omega)
          · rw [ite_eq_right h93] at h
            rw [ite_eq_right (show ¬ (absByte c == 93) = true by simp; scalar_tac),
              err0 h, skipK_zero]

/-- **`skip_value` refines `skipValue`** (`Scan/Scanner.lean:834-855`): the
`meta` header's value, checked to be a JSON value and skipped — by one loop
over an explicit stack where con-leche recurses (task #197). -/
theorem skip_value_refines {b : Slice Std.U8} {i e : Std.Usize}
    (h : frontend.scan_scanner.skip_value b i = ok e) :
    absPos e = skipValue (absBytes b) (absPos i) := by
  have := (skip_value_loop_sim _ _ _ _ h).1 rfl
  simpa [skipK] using this

end ConRon.Refine2.Frontend
