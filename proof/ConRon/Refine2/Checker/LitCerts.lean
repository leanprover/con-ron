/-
# `ConRon.Refine2.Checker.LitCerts` — Theorem 2 for the literal certificates' gates

**Task #210** (con-leche #656/#657/#662/#663, lean4#16917).  The part of
`crates/con-ron-core/src/arena/decl_check.rs` that certifies the literal
constants: the byte array operations' recurrences (`check_byte_op`), the UTF-8
certificates at the declaration storing `String` (`check_str_cert_pin`) and
the `String.ofList`/`Char.ofNat` certificates of the old string-literal rule
(`check_of_list_gate`), against `proof/ConRon/Arena/DeclCheck.lean`'s twins.

The statement builders are `lockstep` zips (the twin's local lambdas are `def`s
on both sides).  The Rust walks its vectors by index where the twin recurses on
lists; each loop is stated at a cursor (`…From v i = (v.val.drop i).map …`),
as `certify_eqs` and `type_pins_guard` are in `Refine2/Checker/DeclCheck.lean`.
-/
import ConRon.Refine2.Checker.DeclCheck

open Aeneas Aeneas.Std Result
open ConRon.Generated

attribute [-grind] U32.bv_eq_imp_eq UScalar.val_eq_imp

namespace ConRon.Refine2

open ConRon.Arena

/-! ## The abstractions of the statement lists -/

/-- A UTF-8 certificate statement list: per certificate its variable count,
its hypotheses and its conclusion. -/
def absStrStmts (v : alloc.vec.Vec (Std.U64 × alloc.vec.Vec arena.handle.EIdx ×
    arena.handle.EIdx)) : List (Nat × List EIdx × EIdx) :=
  v.val.map fun q => (q.1.val, absEIdxL q.2.1, absEIdx q.2.2)

/-- A telescope certificate statement list: per certificate its binders' types
and its conclusion. -/
def absTeleStmts (v : alloc.vec.Vec (alloc.vec.Vec arena.handle.EIdx × arena.handle.EIdx)) :
    List (List EIdx × EIdx) :=
  v.val.map fun q => (absEIdxL q.1, absEIdx q.2)

/-- The UTF-8 ranges: per range its hypotheses and its bytes. -/
def absRanges (v : alloc.vec.Vec (alloc.vec.Vec arena.handle.EIdx ×
    alloc.vec.Vec arena.handle.EIdx)) : List (List EIdx × List EIdx) :=
  v.val.map fun q => (absEIdxL q.1, absEIdxL q.2)

/-- A list of handle lists. -/
def absEIdxLL (v : alloc.vec.Vec (alloc.vec.Vec arena.handle.EIdx)) : List (List EIdx) :=
  v.val.map absEIdxL

/-- `arena::decl_check::OfListCtx` as the twin's `OfListCtxA`, field for field. -/
def absOfListCtx (cx : arena.decl_check.OfListCtx) : OfListCtxA :=
  ⟨absEIdx cx.char_ty, absEIdx cx.list_char, absEIdx cx.list_u8, absEIdx cx.c,
    absEIdx cx.n, absEIdx cx.l, absEIdx cx.t, absEIdx cx.valid_t, absEIdx cx.heq⟩

namespace Lockstep

/-- `pin_list_utf8_encode` ⊑ `pinListUtf8Encode`, at slot `PIN_LIST_UTF8_ENCODE` (the
`Refine2/Core/LS/PrimsB.lean` slot readers' shape; its only readers are here). -/
@[lockstep] theorem pin_list_utf8_encode_ls {pers st lst}
    (hrel : AStateRel₀ pers st lst) (hinv : AStateInv pers st) :
    LSR pers (fun a b => b = absNIdx a) (arena.pins.pin_list_utf8_encode st) st lst
      pinListUtf8Encode := by
  rw [arena.pins.pin_list_utf8_encode, pinListUtf8Encode]
  exact PB.pin_slot_ls (by
    show ((arena.pins.PIN_LIST_UTF8_ENCODE : Std.Usize)).val = _
    rw [arena.pins.PIN_LIST_UTF8_ENCODE]; rfl) hrel hinv

/-- What a zip leaves when the Rust built its answer by pushes: the answer, read
off the pushes' list equations. -/
local macro "pushes_done" : tactic => `(tactic| all_goals
  (refine LS.pure ?_ ‹_› ‹_›
   simp_all [absEIdxLL, absEIdxL, absTeleStmts, absStrStmts, absRanges, alloc.vec.Vec.new]))

/-! ## The statements' small builders -/

@[lockstep] theorem ble_true_ls {pers st lst} {a b : arena.handle.EIdx}
    (hrel : AStateRel₀ pers st lst) (hinv : AStateInv pers st) :
    LS pers (fun a b => b = absEIdx a) (arena.decl_check.ble_true pers st a b) lst
      (bleTrue (absEIdx a) (absEIdx b)) := by
  rw [arena.decl_check.ble_true]
  unfold bleTrue
  lockstep

@[lockstep] theorem lit_k_ls {pers st lst} {k : Std.U64}
    (hrel : AStateRel₀ pers st lst) (hinv : AStateInv pers st) :
    LS pers (fun a b => b = absEIdx a) (arena.decl_check.lit_k pers st k) lst
      (litK k.val) := by
  rw [arena.decl_check.lit_k]
  unfold litK
  lockstep

@[lockstep] theorem utf8_geq_ls {pers st lst} {n : arena.handle.EIdx} {k : Std.U64}
    (hrel : AStateRel₀ pers st lst) (hinv : AStateInv pers st) :
    LS pers (fun a b => b = absEIdx a) (arena.decl_check.utf8_geq pers st n k) lst
      (utf8Geq (absEIdx n) k.val) := by
  rw [arena.decl_check.utf8_geq]
  unfold utf8Geq
  lockstep

@[lockstep] theorem utf8_leq_ls {pers st lst} {n : arena.handle.EIdx} {k : Std.U64}
    (hrel : AStateRel₀ pers st lst) (hinv : AStateInv pers st) :
    LS pers (fun a b => b = absEIdx a) (arena.decl_check.utf8_leq pers st n k) lst
      (utf8Leq (absEIdx n) k.val) := by
  rw [arena.decl_check.utf8_leq]
  unfold utf8Leq
  lockstep

@[lockstep] theorem utf8_u_ls {pers st lst} {x : arena.handle.EIdx}
    (hrel : AStateRel₀ pers st lst) (hinv : AStateInv pers st) :
    LS pers (fun a b => b = absEIdx a) (arena.decl_check.utf8_u pers st x) lst
      (utf8U (absEIdx x)) := by
  rw [arena.decl_check.utf8_u]
  unfold utf8U
  lockstep

@[lockstep] theorem utf8_byte_ls {pers st lst} {n : arena.handle.EIdx} {d m k : Std.U64}
    (hrel : AStateRel₀ pers st lst) (hinv : AStateInv pers st) :
    LS pers (fun a b => b = absEIdx a) (arena.decl_check.utf8_byte pers st n d m k) lst
      (utf8Byte (absEIdx n) d.val m.val k.val) := by
  rw [arena.decl_check.utf8_byte]
  unfold utf8Byte
  lockstep

@[lockstep] theorem utf8_range_bytes_ls {pers st lst} {n : arena.handle.EIdx}
    (hrel : AStateRel₀ pers st lst) (hinv : AStateInv pers st) :
    LS pers (fun a b => b = absEIdxLL a) (arena.decl_check.utf8_range_bytes pers st n) lst
      (utf8RangeBytes (absEIdx n)) := by
  rw [arena.decl_check.utf8_range_bytes]
  unfold utf8RangeBytes
  lockstep
  pushes_done

@[lockstep] theorem utf8_valid_ls {pers st lst} {bs : arena.handle.EIdx}
    (hrel : AStateRel₀ pers st lst) (hinv : AStateInv pers st) :
    LS pers (fun a b => b = absEIdx a) (arena.decl_check.utf8_valid pers st bs) lst
      (utf8Valid (absEIdx bs)) := by
  rw [arena.decl_check.utf8_valid]
  unfold utf8Valid
  lockstep

@[lockstep] theorem list_u8_ty_ls {pers st lst}
    (hrel : AStateRel₀ pers st lst) (hinv : AStateInv pers st) :
    LS pers (fun a b => b = absEIdx a) (arena.decl_check.list_u8_ty pers st) lst
      listU8Ty := by
  rw [arena.decl_check.list_u8_ty]
  unfold listU8Ty
  lockstep

@[lockstep] theorem str_cert_applied_ls {pers st lst} {proof : arena.handle.EIdx}
    {vars : Std.U64} {hyps : alloc.vec.Vec arena.handle.EIdx}
    (hrel : AStateRel₀ pers st lst) (hinv : AStateInv pers st) :
    LS pers (fun a b => b = absEIdx a) (arena.decl_check.str_cert_applied pers st proof vars hyps)
      lst (strCertApplied (absEIdx proof) vars.val (absEIdxL hyps)) := by
  rw [arena.decl_check.str_cert_applied]
  unfold strCertApplied
  lockstep

@[lockstep] theorem lit_cert_guard_ls {pers st lst} {rf lf}
    {hyps : alloc.vec.Vec arena.handle.EIdx} {concl proof : arena.handle.EIdx}
    (hrel : AStateRel₀ pers st lst) (hinv : AStateInv pers st)
    (hfe : IFEnvRelI pers rf lf) :
    LS pers (fun a b => b = id a) (arena.decl_check.lit_cert_guard pers st rf hyps concl proof)
      lst (litCertGuard lf (absEIdxL hyps) (absEIdx concl) (absEIdx proof)) := by
  rw [arena.decl_check.lit_cert_guard]
  unfold litCertGuard
  lockstep

@[lockstep] theorem of_ba_ls {pers st lst} {bs h : arena.handle.EIdx}
    (hrel : AStateRel₀ pers st lst) (hinv : AStateInv pers st) :
    LS pers (fun a b => b = absEIdx a) (arena.decl_check.of_ba pers st bs h) lst
      (ofBA (absEIdx bs) (absEIdx h)) := by
  rw [arena.decl_check.of_ba]
  unfold ofBA
  lockstep

@[lockstep] theorem eq_str_ls {pers st lst} {a b : arena.handle.EIdx}
    (hrel : AStateRel₀ pers st lst) (hinv : AStateInv pers st) :
    LS pers (fun a b => b = absEIdx a) (arena.decl_check.eq_str pers st a b) lst
      (eqStr (absEIdx a) (absEIdx b)) := by
  rw [arena.decl_check.eq_str]
  unfold eqStr
  lockstep

@[lockstep] theorem char_of_nat_cert_stmts_ls {pers st lst} {ofn : arena.handle.EIdx}
    (hrel : AStateRel₀ pers st lst) (hinv : AStateInv pers st) :
    LS pers (fun a b => b = absTeleStmts a) (arena.decl_check.char_of_nat_cert_stmts pers st ofn)
      lst (charOfNatCertStmts (absEIdx ofn)) := by
  rw [arena.decl_check.char_of_nat_cert_stmts]
  unfold charOfNatCertStmts
  lockstep
  pushes_done

@[lockstep] theorem of_list_bytes_eq_ls {pers st lst} {v : arena.handle.EIdx}
    (hrel : AStateRel₀ pers st lst) (hinv : AStateInv pers st) :
    LS pers (fun a b => b = (absEIdx a.1, absEIdx a.2))
      (arena.decl_check.of_list_bytes_eq pers st v) lst (ofListBytesEq (absEIdx v)) := by
  rw [arena.decl_check.of_list_bytes_eq]
  unfold ofListBytesEq
  lockstep

/-- A zip's twin side read up to an equation. -/
theorem LS_of_twin_eq {α β : Type} {pers : arena.store.PersTier} {R : α → β → Prop}
    {m : Result (core.result.Result α kernel.core_types.CheckError × arena.monad.AState)}
    {lst : AState} {t t' : AM β} (h : LS pers R m lst t) (e : t = t') : LS pers R m lst t' := by
  subst e; exact h

/-! ## The ranges' hypotheses: the Rust's loop over two arrays of bounds -/

/-- The Rust's lower bounds. -/
abbrev utf8Los : Aeneas.Std.Array Std.U64 5#usize :=
  Aeneas.Std.Array.make 5#usize [0#u64, 128#u64, 2048#u64, 57344#u64, 65536#u64]

/-- The Rust's upper bounds. -/
abbrev utf8His : Aeneas.Std.Array Std.U64 5#usize :=
  Aeneas.Std.Array.make 5#usize [127#u64, 2047#u64, 55295#u64, 65535#u64, 1114111#u64]

/-- One read of a five-element bounds array at a known index. -/
theorem utf8_bound_idx {l : List Std.U64} {hl : l.length = (5#usize : Std.Usize).val}
    {i : Std.Usize} {x : Std.U64} (hx : l[i.val]? = some x) :
    Aeneas.Std.Array.index_usize (Aeneas.Std.Array.make 5#usize l hl) i = ok x := by
  have hlt : i.val < l.length := by
    rcases Nat.lt_or_ge i.val l.length with h | h
    · exact h
    · rw [List.getElem?_eq_none h] at hx; cases hx
  obtain ⟨y, hy, hyv⟩ := WP.spec_imp_exists
    (Aeneas.Std.Array.index_usize_spec (Aeneas.Std.Array.make 5#usize l hl) i
      (by simpa using hlt))
  rw [hy, hyv]
  simp only [Aeneas.Std.Array.make_val]
  rw [List.getElem?_eq_getElem hlt] at hx
  exact congrArg ok (Option.some.inj hx)

set_option hygiene false in
/-- The loop's recursive call: the induction hypothesis at the next index, the
accumulator's pushes read off. -/
local macro "utf8_hyps_step" : tactic => `(tactic| all_goals
  (refine LS_of_twin_eq (ih1 _ _ ?_ ?_ ?_) ?_
   · simp_all
   · assumption
   · assumption
   · simp_all [absEIdxLL, absEIdxL, alloc.vec.Vec.new]))

theorem utf8_range_hyps_loop_aux {n : arena.handle.EIdx} (k : Nat) :
    ∀ (j : Nat), j + k = 5 → ∀ {pers st lst}
      (out : alloc.vec.Vec (alloc.vec.Vec arena.handle.EIdx)) (i : Std.Usize),
      i.val = j → AStateRel₀ pers st lst → AStateInv pers st →
      LS pers (fun v b => b = absEIdxLL v)
        (arena.decl_check.utf8_range_hyps_loop pers st n utf8Los utf8His out i) lst
        (do pure (absEIdxLL out ++
          (← utf8RangeHypsGo (absEIdx n) (j == 0) (utf8Bounds.drop j)))) := by
  induction k with
  | zero =>
    intro j hj pers st lst out i hi hrel hinv
    rw [arena.decl_check.utf8_range_hyps_loop.eq_def, ite_eq_left (by scalar_tac)]
    obtain rfl : j = 5 := by omega
    simp only [utf8Bounds, List.drop, utf8RangeHypsGo, List.append_nil, pure_bind]
    exact LS.pure rfl hrel hinv
  | succ k ih =>
    intro j hj pers st lst out i hi hrel hinv
    have ih1 := @ih (j + 1) (by omega) pers
    rw [arena.decl_check.utf8_range_hyps_loop.eq_def, ite_eq_right (by scalar_tac)]
    have hcase : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by omega
    rcases hcase with rfl | rfl | rfl | rfl | rfl
    · rw [ite_eq_right (by scalar_tac), utf8_bound_idx (x := 127#u64) (by simp [hi])]
      simp only [utf8Bounds, List.drop] at ih1 ⊢
      rw [utf8RangeHypsGo]
      lockstep
      utf8_hyps_step
    · rw [ite_eq_left (by scalar_tac), utf8_bound_idx (x := 128#u64) (by simp [hi]),
        utf8_bound_idx (x := 2047#u64) (by simp [hi])]
      simp only [utf8Bounds, List.drop] at ih1 ⊢
      rw [utf8RangeHypsGo]
      lockstep
      utf8_hyps_step
    · rw [ite_eq_left (by scalar_tac), utf8_bound_idx (x := 2048#u64) (by simp [hi]),
        utf8_bound_idx (x := 55295#u64) (by simp [hi])]
      simp only [utf8Bounds, List.drop] at ih1 ⊢
      rw [utf8RangeHypsGo]
      lockstep
      utf8_hyps_step
    · rw [ite_eq_left (by scalar_tac), utf8_bound_idx (x := 57344#u64) (by simp [hi]),
        utf8_bound_idx (x := 65535#u64) (by simp [hi])]
      simp only [utf8Bounds, List.drop] at ih1 ⊢
      rw [utf8RangeHypsGo]
      lockstep
      utf8_hyps_step
    · rw [ite_eq_left (by scalar_tac), utf8_bound_idx (x := 65536#u64) (by simp [hi]),
        utf8_bound_idx (x := 1114111#u64) (by simp [hi])]
      simp only [utf8Bounds, List.drop] at ih1 ⊢
      rw [utf8RangeHypsGo]
      lockstep
      utf8_hyps_step

@[lockstep] theorem utf8_range_hyps_ls {pers st lst} {n : arena.handle.EIdx}
    (hrel : AStateRel₀ pers st lst) (hinv : AStateInv pers st) :
    LS pers (fun a b => b = absEIdxLL a) (arena.decl_check.utf8_range_hyps pers st n) lst
      (utf8RangeHyps (absEIdx n)) := by
  rw [arena.decl_check.utf8_range_hyps, utf8RangeHyps]
  have h := utf8_range_hyps_loop_aux (n := n) 5 0 rfl (alloc.vec.Vec.new _) 0#usize rfl hrel hinv
  simpa [absEIdxLL, alloc.vec.Vec.new] using h

end Lockstep

end ConRon.Refine2
