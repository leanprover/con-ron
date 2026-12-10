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

/-! ## The cursor append (`arena::needs::nidx_append`, read here first) -/

/-- `nidx_append` ⊑ `nidxAppend`, by the distance to the end of `ns`. -/
theorem nidx_append_val (ns : alloc.vec.Vec arena.handle.NIdx) :
    ∀ (m : Nat) (acc : alloc.vec.Vec arena.handle.NIdx) (i stop : Std.Usize) {r},
      ns.val.length - i.val = m → arena.needs.nidx_append acc ns i stop = ok r →
      r.val.map absNIdx =
        nidxAppend (acc.val.map absNIdx) (ns.val.map absNIdx) i.val stop.val := by
  intro m
  induction m with
  | zero =>
    intro acc i stop r hm h
    rw [arena.needs.nidx_append.eq_def] at h
    simp only [nidxAppend]
    by_cases hs : i ≥ stop
    · simp only [hs, ↓reduceIte] at h
      cases Result.ok_injective h
      have : stop.val - i.val = 0 := by scalar_tac
      simp [this]
    · simp only [hs, ↓reduceIte] at h
      have hl : i ≥ alloc.vec.Vec.len ns := by scalar_tac
      simp only [hl, ↓reduceIte] at h
      cases Result.ok_injective h
      have : ns.val.length ≤ i.val := by scalar_tac
      simp [this]
  | succ m ih =>
    intro acc i stop r hm h
    rw [arena.needs.nidx_append.eq_def] at h
    simp only [nidxAppend]
    by_cases hs : i ≥ stop
    · simp only [hs, ↓reduceIte] at h
      cases Result.ok_injective h
      have : stop.val - i.val = 0 := by scalar_tac
      simp [this]
    · simp only [hs, ↓reduceIte] at h
      have hl : ¬ i ≥ alloc.vec.Vec.len ns := by scalar_tac
      simp only [hl, ↓reduceIte] at h
      have hlt : i.val < ns.val.length := by scalar_tac
      obtain ⟨n, hn, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
      have hnv : ns.val[i.val]? = some n := vec_index_some hn
      obtain ⟨n1, hn1, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
      have hn1v : n1 = n := dupId_nidx _ _ hn1
      obtain ⟨acc1, hacc1, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
      have hacc1v : acc1.val = acc.val ++ [n1] := ConRon.Refine.vec_push_val hacc1
      obtain ⟨i2, hi2, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
      have hi2v := ConRon.Refine.Nat.uadd_val hi2
      have := ih acc1 i2 stop (by simp at hi2v; omega) h
      rw [this, hacc1v, hn1v, hi2v]
      simp only [nidxAppend, List.map_append, List.map_cons, List.map_nil, List.append_assoc]
      congr 1
      have hd : (ns.val.map absNIdx).drop i.val =
          absNIdx n :: (ns.val.map absNIdx).drop (i.val + 1) := by
        rw [List.drop_eq_getElem_cons (by simpa using hlt)]
        simp [List.getElem?_eq_some_iff.mp hnv |>.2]
      have hk : stop.val - i.val = (stop.val - (i.val + 1)) + 1 := by scalar_tac
      rw [hd, hk, List.take_succ_cons]
      rfl

open Lockstep in
/-- `nidx_append` in the lockstep shape: a Rust-only value step, its answer the twin's
`nidxAppend`. -/
@[lockstep] theorem nidx_append_spec (acc ns : alloc.vec.Vec arena.handle.NIdx)
    (i stop : Std.Usize) :
    LSP (arena.needs.nidx_append acc ns i stop)
      (fun r => absNIdxList r = nidxAppend (absNIdxList acc) (absNIdxList ns) i.val stop.val) :=
  fun _ h => nidx_append_val ns _ acc i stop rfl h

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

/-! ## The ranges, zipped -/

theorem utf8_ranges_loop_val (hs bs : alloc.vec.Vec (alloc.vec.Vec arena.handle.EIdx)) :
    ∀ (m : Nat) (out : alloc.vec.Vec (alloc.vec.Vec arena.handle.EIdx ×
        alloc.vec.Vec arena.handle.EIdx)) (i : Std.Usize) {r},
      hs.val.length - i.val = m → arena.decl_check.utf8_ranges_loop hs bs out i = ok r →
      r.val = out.val ++ (hs.val.drop i.val).zip (bs.val.drop i.val) := by
  intro m
  induction m with
  | zero =>
    intro out i r hm h
    rw [arena.decl_check.utf8_ranges_loop.eq_def, ite_eq_left (by scalar_tac)] at h
    cases Result.ok_injective h
    rw [List.drop_eq_nil_of_le (by scalar_tac)]; simp
  | succ m ih =>
    intro out i r hm h
    rw [arena.decl_check.utf8_ranges_loop.eq_def, ite_eq_right (by scalar_tac)] at h
    dsimp only at h
    by_cases hb : i.val ≥ bs.val.length
    · rw [ite_eq_left (by scalar_tac)] at h
      cases Result.ok_injective h
      rw [List.drop_eq_nil_of_le (show bs.val.length ≤ i.val from hb)]; simp
    · rw [ite_eq_right (by scalar_tac)] at h
      have hlt : i.val < hs.val.length := by omega
      have hlb : i.val < bs.val.length := by omega
      obtain ⟨v, hv, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
      obtain ⟨v1, hv1, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
      obtain ⟨v2, hv2, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
      obtain ⟨v3, hv3, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
      obtain ⟨out1, hout1, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
      obtain ⟨i3, hi3, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
      have e1 : v1 = v := alloc.vec.Vec.ext _ _ (eidx_vec_dup_val hv1)
      have e3 : v3 = v2 := alloc.vec.Vec.ext _ _ (eidx_vec_dup_val hv3)
      have hvv := vec_index_some hv
      have hv2v := vec_index_some hv2
      have hi3v := ConRon.Refine.Nat.uadd_val hi3
      have := ih out1 i3 (by simp at hi3v; omega) h
      rw [this, ConRon.Refine.vec_push_val hout1, e1, e3, hi3v]
      rw [List.drop_eq_getElem_cons hlt, List.drop_eq_getElem_cons hlb]
      rw [List.getElem?_eq_getElem hlt] at hvv
      rw [List.getElem?_eq_getElem hlb] at hv2v
      simp only [Option.some.injEq] at hvv hv2v
      simp [hvv, hv2v]

@[lockstep] theorem utf8_ranges_loop_spec (hs bs : alloc.vec.Vec (alloc.vec.Vec arena.handle.EIdx)) :
    LSP (arena.decl_check.utf8_ranges_loop hs bs (alloc.vec.Vec.new _) 0#usize)
      (fun r => absRanges r = (absEIdxLL hs).zip (absEIdxLL bs)) := by
  intro r h
  have := utf8_ranges_loop_val hs bs _ _ _ rfl h
  simp [absRanges, this, absEIdxLL, alloc.vec.Vec.new, List.zip_map]

@[lockstep] theorem utf8_ranges_ls {pers st lst} {n : arena.handle.EIdx}
    (hrel : AStateRel₀ pers st lst) (hinv : AStateInv pers st) :
    LS pers (fun a b => b = absRanges a) (arena.decl_check.utf8_ranges pers st n) lst
      (utf8Ranges (absEIdx n)) := by
  rw [arena.decl_check.utf8_ranges, utf8Ranges]
  lockstep

/-! ## Bytes onto a list: the Rust's backward loop -/

/-- `bytesOnto` at a list with one more byte at its end: that byte goes on first. -/
theorem bytesOnto_append_single (x t : EIdx) :
    ∀ l : List EIdx, bytesOnto (l ++ [x]) t = (do
      let c ← byteListCons x t
      bytesOnto l c) := by
  intro l
  induction l with
  | nil => simp [bytesOnto]
  | cons b l ih => simp [bytesOnto, ih]

theorem bytes_onto_loop_aux (bs : alloc.vec.Vec arena.handle.EIdx) (k : Nat) :
    ∀ {pers st lst} (kk : Std.Usize) (acc : arena.handle.EIdx),
      kk.val = k → k ≤ bs.val.length → AStateRel₀ pers st lst → AStateInv pers st →
      LS pers (fun a b => b = absEIdx a)
        (arena.decl_check.bytes_onto_loop pers st bs kk acc) lst
        (bytesOnto ((bs.val.take k).map absEIdx) (absEIdx acc)) := by
  induction k with
  | zero =>
    intro pers st lst kk acc hk hle hrel hinv
    rw [arena.decl_check.bytes_onto_loop.eq_def, ite_eq_left (by scalar_tac)]
    simp only [List.take_zero, List.map_nil, bytesOnto]
    exact LS.pure rfl hrel hinv
  | succ k ih =>
    intro pers st lst kk acc hk hle hrel hinv
    rw [arena.decl_check.bytes_onto_loop.eq_def, ite_eq_right (by scalar_tac)]
    have hlt : k < bs.val.length := by omega
    have htake : bs.val.take (k + 1) = bs.val.take k ++ [bs.val[k]] := by
      rw [List.take_add_one, List.getElem?_eq_getElem hlt]; rfl
    simp only [htake, List.map_append, List.map_cons, List.map_nil, bytesOnto_append_single]
    lockstep

@[lockstep] theorem bytes_onto_ls {pers st lst} {bs : alloc.vec.Vec arena.handle.EIdx}
    {t : arena.handle.EIdx}
    (hrel : AStateRel₀ pers st lst) (hinv : AStateInv pers st) :
    LS pers (fun a b => b = absEIdx a) (arena.decl_check.bytes_onto pers st bs t) lst
      (bytesOnto (absEIdxL bs) (absEIdx t)) := by
  rw [arena.decl_check.bytes_onto]
  have h := fun acc => bytes_onto_loop_aux bs bs.val.length (pers := pers) (st := st) (lst := lst)
    (alloc.vec.Vec.len bs) acc (by simp) (le_refl _) hrel hinv
  simp only [List.take_length] at h
  simp only [absEIdxL]
  lockstep

/-! ## The UTF-8 certificate statements -/

/-- The ranges from a cursor on. -/
def absRangesFrom (v : alloc.vec.Vec (alloc.vec.Vec arena.handle.EIdx ×
    alloc.vec.Vec arena.handle.EIdx)) (i : Nat) : List (List EIdx × List EIdx) :=
  (v.val.drop i).map fun q => (absEIdxL q.1, absEIdxL q.2)

set_option hygiene false in
/-- A cursor loop's recursive call: the induction hypothesis at the next cursor, the
accumulator's push read off. -/
local macro "cursor_step" : tactic => `(tactic| all_goals
  (refine LS_of_twin_eq (ih _ _ ?_ ?_ ?_) ?_
   · simp_all; omega
   · assumption
   · assumption
   · simp_all [absStrStmts, absTeleStmts, absEIdxL, absEIdxLL, absRangesFrom]))

theorem str_cert_steps_loop_aux {l vl : arena.handle.EIdx}
    (rs : alloc.vec.Vec (alloc.vec.Vec arena.handle.EIdx × alloc.vec.Vec arena.handle.EIdx))
    (k : Nat) :
    ∀ {pers st lst} (out : alloc.vec.Vec (Std.U64 × alloc.vec.Vec arena.handle.EIdx ×
        arena.handle.EIdx)) (i : Std.Usize),
      rs.val.length - i.val = k → AStateRel₀ pers st lst → AStateInv pers st →
      LS pers (fun a b => b = absStrStmts a)
        (arena.decl_check.str_cert_steps_loop pers st l vl rs out i) lst
        (strCertSteps (absEIdx l) (absEIdx vl) (absStrStmts out) (absRangesFrom rs i.val)) := by
  induction k with
  | zero =>
    intro pers st lst out i hk hrel hinv
    rw [arena.decl_check.str_cert_steps_loop.eq_def]
    dsimp only
    rw [ite_eq_left (by scalar_tac)]
    rw [show absRangesFrom rs i.val = [] by
      simp only [absRangesFrom]; rw [List.drop_eq_nil_of_le (by scalar_tac)]; rfl]
    simp only [strCertSteps]
    exact LS.pure rfl hrel hinv
  | succ k ih =>
    intro pers st lst out i hk hrel hinv
    have hlt : i.val < rs.val.length := by omega
    rw [arena.decl_check.str_cert_steps_loop.eq_def]
    dsimp only
    rw [ite_eq_right (by scalar_tac)]
    rw [show absRangesFrom rs i.val = (absEIdxL rs.val[i.val].1, absEIdxL rs.val[i.val].2) ::
        absRangesFrom rs (i.val + 1) by
      simp only [absRangesFrom]; rw [List.drop_eq_getElem_cons hlt]; rfl]
    simp only [strCertSteps]
    refine LSP.bind (vec_index_spec _ _) fun p ⟨_, hp⟩ => ?_
    subst hp
    generalize (↑rs : List _)[↑i] = p
    obtain ⟨v, v1⟩ := p
    lockstep
    cursor_step

@[lockstep] theorem str_cert_steps_ls {pers st lst} {l vl : arena.handle.EIdx}
    {rs : alloc.vec.Vec (alloc.vec.Vec arena.handle.EIdx × alloc.vec.Vec arena.handle.EIdx)}
    {out : alloc.vec.Vec (Std.U64 × alloc.vec.Vec arena.handle.EIdx × arena.handle.EIdx)}
    (hrel : AStateRel₀ pers st lst) (hinv : AStateInv pers st) :
    LS pers (fun a b => b = absStrStmts a) (arena.decl_check.str_cert_steps pers st l vl rs out)
      lst (strCertSteps (absEIdx l) (absEIdx vl) (absStrStmts out) (absRanges rs)) := by
  rw [arena.decl_check.str_cert_steps]
  have h := str_cert_steps_loop_aux (l := l) (vl := vl) rs _ out 0#usize rfl hrel hinv
  simpa [absRangesFrom, absRanges] using h

@[lockstep] theorem str_cert_stmts_ls {pers st lst}
    (hrel : AStateRel₀ pers st lst) (hinv : AStateInv pers st) :
    LS pers (fun a b => b = absStrStmts a) (arena.decl_check.str_cert_stmts pers st) lst
      strCertStmts := by
  rw [arena.decl_check.str_cert_stmts]
  unfold strCertStmts
  lockstep
  refine LS_of_twin_eq (str_cert_steps_ls ‹_› ‹_›) ?_
  simp_all [absStrStmts, absEIdxL, alloc.vec.Vec.new]

/-! ## The `String.ofList` and `Char.ofNat` certificate statements -/

/-- `arena::core::append_eidx` is the list append (`of_list_step`'s binders). -/
@[lockstep] theorem append_eidx_ls (xs ys : alloc.vec.Vec arena.handle.EIdx) :
    LSP (arena.core.append_eidx xs ys)
      (fun r => absEIdxL xs ++ absEIdxL ys = absEIdxL r) := by
  intro r h
  rw [arena.core.append_eidx] at h
  have := append_eidx_from_abs h
  exact this.symm

attribute [local lockstep_inline] arena.decl_check.of_list_ctx_rest
attribute [local lockstep_simp] absOfListCtx

@[lockstep] theorem of_list_ctx_ls {pers st lst} {ofl : arena.handle.EIdx}
    (hrel : AStateRel₀ pers st lst) (hinv : AStateInv pers st) :
    LS pers (fun a b => b = absOfListCtx a) (arena.decl_check.of_list_ctx pers st ofl) lst
      (ofListCtx (absEIdx ofl)) := by
  rw [arena.decl_check.of_list_ctx]
  unfold ofListCtx
  lockstep

@[lockstep] theorem of_list_step_ls {pers st lst} {ofl : arena.handle.EIdx}
    {cx : arena.decl_check.OfListCtx} {hyps bs : alloc.vec.Vec arena.handle.EIdx}
    (hrel : AStateRel₀ pers st lst) (hinv : AStateInv pers st) :
    LS pers (fun a b => b = (absEIdxL a.1, absEIdx a.2))
      (arena.decl_check.of_list_step pers st ofl cx hyps bs) lst
      (ofListStep (absEIdx ofl) (absOfListCtx cx) (absEIdxL hyps) (absEIdxL bs)) := by
  rw [arena.decl_check.of_list_step]
  unfold ofListStep
  lockstep
  refine LS.pure ?_ ‹_› ‹_›
  simp_all [absEIdxL, alloc.vec.Vec.new]
  simp only [← List.cons_append]
  congr 1

/-- The telescope statements from a cursor on. -/
def absTeleStmtsFrom (v : alloc.vec.Vec (alloc.vec.Vec arena.handle.EIdx × arena.handle.EIdx))
    (i : Nat) : List (List EIdx × EIdx) :=
  (v.val.drop i).map fun q => (absEIdxL q.1, absEIdx q.2)

theorem of_list_steps_loop_aux {ofl e e1 e2 e3 e4 e5 e6 e7 e8 : arena.handle.EIdx}
    (rs : alloc.vec.Vec (alloc.vec.Vec arena.handle.EIdx × alloc.vec.Vec arena.handle.EIdx))
    (k : Nat) :
    ∀ {pers st lst} (out : alloc.vec.Vec (alloc.vec.Vec arena.handle.EIdx × arena.handle.EIdx))
      (i : Std.Usize),
      rs.val.length - i.val = k → AStateRel₀ pers st lst → AStateInv pers st →
      LS pers (fun a b => b = absTeleStmts a)
        (arena.decl_check.of_list_steps_loop pers st ofl e e1 e2 e3 e4 e5 e6 e7 e8 rs out i) lst
        (ofListStepsGo (absEIdx ofl)
          ⟨absEIdx e, absEIdx e1, absEIdx e2, absEIdx e3, absEIdx e4, absEIdx e5, absEIdx e6,
            absEIdx e7, absEIdx e8⟩
          (absTeleStmts out) (absRangesFrom rs i.val)) := by
  induction k with
  | zero =>
    intro pers st lst out i hk hrel hinv
    rw [arena.decl_check.of_list_steps_loop.eq_def]
    dsimp only
    rw [ite_eq_left (by scalar_tac)]
    rw [show absRangesFrom rs i.val = [] by
      simp only [absRangesFrom]; rw [List.drop_eq_nil_of_le (by scalar_tac)]; rfl]
    simp only [ofListStepsGo]
    exact LS.pure rfl hrel hinv
  | succ k ih =>
    intro pers st lst out i hk hrel hinv
    have hlt : i.val < rs.val.length := by omega
    rw [arena.decl_check.of_list_steps_loop.eq_def]
    dsimp only
    rw [ite_eq_right (by scalar_tac)]
    rw [show absRangesFrom rs i.val = (absEIdxL rs.val[i.val].1, absEIdxL rs.val[i.val].2) ::
        absRangesFrom rs (i.val + 1) by
      simp only [absRangesFrom]; rw [List.drop_eq_getElem_cons hlt]; rfl]
    simp only [ofListStepsGo]
    refine LSP.bind (vec_index_spec _ _) fun p ⟨_, hp⟩ => ?_
    subst hp
    generalize (↑rs : List _)[↑i] = p
    obtain ⟨v, v1⟩ := p
    lockstep
    cursor_step

@[lockstep] theorem of_list_steps_ls {pers st lst} {ofl : arena.handle.EIdx}
    {cx : arena.decl_check.OfListCtx}
    {out : alloc.vec.Vec (alloc.vec.Vec arena.handle.EIdx × arena.handle.EIdx)}
    (hrel : AStateRel₀ pers st lst) (hinv : AStateInv pers st) :
    LS pers (fun a b => b = absTeleStmts a) (arena.decl_check.of_list_steps pers st ofl cx out)
      lst (ofListSteps (absEIdx ofl) (absOfListCtx cx) (absTeleStmts out)) := by
  rw [arena.decl_check.of_list_steps]
  unfold ofListSteps
  have h := fun {st lst} (rs : alloc.vec.Vec _) =>
    of_list_steps_loop_aux (ofl := ofl) (e := cx.char_ty) (e1 := cx.list_char)
      (e2 := cx.list_u8) (e3 := cx.c) (e4 := cx.n) (e5 := cx.l) (e6 := cx.t)
      (e7 := cx.valid_t) (e8 := cx.heq) rs _ (pers := pers) (st := st) (lst := lst) out 0#usize rfl
  simp only [absRangesFrom, show ((0#usize : Std.Usize)).val = 0 from rfl, List.drop_zero] at h
  simp only [absOfListCtx]
  lockstep

@[lockstep] theorem of_list_cert_stmts_ls {pers st lst} {ofl : arena.handle.EIdx}
    (hrel : AStateRel₀ pers st lst) (hinv : AStateInv pers st) :
    LS pers (fun a b => b = absTeleStmts a) (arena.decl_check.of_list_cert_stmts pers st ofl)
      lst (ofListCertStmts (absEIdx ofl)) := by
  rw [arena.decl_check.of_list_cert_stmts]
  unfold ofListCertStmts
  lockstep
  refine LS_of_twin_eq (of_list_steps_ls ‹_› ‹_›) ?_
  simp_all [absTeleStmts, absEIdxL, alloc.vec.Vec.new, absOfListCtx]

/-! ## The certificates' environment -/

@[lockstep] theorem char_of_nat_env_names_ls {pers st lst}
    (hrel : AStateRel₀ pers st lst) (hinv : AStateInv pers st) :
    LS pers (fun a b => b = absNIdxList a) (arena.decl_check.char_of_nat_env_names st) lst
      charOfNatEnvNames := by
  rw [arena.decl_check.char_of_nat_env_names]
  unfold charOfNatEnvNames
  lockstep

@[lockstep] theorem str_cert_env_names_ls {pers st lst}
    (hrel : AStateRel₀ pers st lst) (hinv : AStateInv pers st) :
    LS pers (fun a b => b = absNIdxList a) (arena.decl_check.str_cert_env_names st) lst
      strCertEnvNames := by
  rw [arena.decl_check.str_cert_env_names]
  unfold strCertEnvNames
  lockstep
  refine LS.pure ?_ ‹_› ‹_›
  simp_all [absNIdxList, alloc.vec.Vec.new, nidxAppend]

theorem names_stored_loop_val {pers} {fe : arena.env.IFEnv} {lfe : IFEnv}
    (hctx : CoreCtx pers fe lfe) (ns : alloc.vec.Vec arena.handle.NIdx) :
    ∀ (m : Nat) (i : Std.Usize) {b},
      ns.val.length - i.val = m → arena.decl_check.names_stored_loop pers fe ns i = ok b →
      b = namesStored lfe ((ns.val.drop i.val).map absNIdx) := by
  intro m
  induction m with
  | zero =>
    intro i b hm h
    rw [arena.decl_check.names_stored_loop.eq_def] at h
    dsimp only at h
    rw [ite_eq_left (by scalar_tac)] at h
    cases Result.ok_injective h
    rw [List.drop_eq_nil_of_le (by scalar_tac)]; rfl
  | succ m ih =>
    intro i b hm h
    have hlt : i.val < ns.val.length := by omega
    rw [arena.decl_check.names_stored_loop.eq_def] at h
    dsimp only at h
    rw [ite_eq_right (by scalar_tac)] at h
    obtain ⟨n, hn, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
    obtain ⟨o, ho, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
    have hnv := vec_index_some hn
    rw [List.getElem?_eq_getElem hlt] at hnv
    have hf := ifenv_find_abs hctx ho
    obtain rfl := Option.some.inj hnv
    rw [List.drop_eq_getElem_cons hlt, List.map_cons, namesStored, ← hf]
    rcases o with _ | c
    · simp only [core.option.Option.is_none] at h
      cases Result.ok_injective h; rfl
    · simp only [core.option.Option.is_none] at h
      obtain ⟨i2, hi2, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
      have hi2v := ConRon.Refine.Nat.uadd_val hi2
      rw [ih i2 (by simp at hi2v; omega) h, hi2v]
      simp

@[lockstep] theorem names_stored_spec {pers} {fe : arena.env.IFEnv} {lfe : IFEnv}
    (hctx : CoreCtx pers fe lfe) (ns : alloc.vec.Vec arena.handle.NIdx) :
    LSP (arena.decl_check.names_stored pers fe ns)
      (fun b => TwinEq (namesStored lfe (absNIdxList ns)) b) := by
  intro b h
  rw [arena.decl_check.names_stored] at h
  have := names_stored_loop_val hctx ns _ 0#usize rfl h
  simp only [show ((0#usize : Std.Usize)).val = 0 from rfl, List.drop_zero] at this
  show _ = _
  simpa [absNIdxList] using this.symm

@[lockstep] theorem defn_lp_free_spec (ci : Option arena.env.IConstantInfo) :
    LSP (arena.decl_check.defn_lp_free ci)
      (fun b => TwinEq (defnLpFree (ci.map absIConstantInfo)) b) := by
  intro b h
  rw [arena.decl_check.defn_lp_free.eq_def] at h
  rcases ci with _ | c
  · cases Result.ok_injective h; rfl
  · cases c <;> simp only at h <;> cases Result.ok_injective h <;>
      simp only [defnLpFree, absIConstantInfo, absIConstantVal, TwinEq, Option.map_some]
    refine Bool.eq_iff_iff.mpr ?_
    simp only [List.isEmpty_iff, decide_eq_true_eq, List.map_eq_nil_iff]
    constructor <;> intro hh
    · rename_i cv _ _
      have : (alloc.vec.Vec.len cv.level_params : Std.Usize).val = 0 := by simp [hh]
      scalar_tac
    · have := congrArg Std.UScalar.val hh
      simpa using this

@[lockstep] theorem str_cert_env_guard_ls {pers st lst} {rf lf}
    (hrel : AStateRel₀ pers st lst) (hinv : AStateInv pers st)
    (hfe : IFEnvRelI pers rf lf) :
    LS pers (fun a b => b = id a) (arena.decl_check.str_cert_env_guard pers st rf) lst
      (strCertEnvGuard lf) := by
  have hctx := IFEnvInv.coreCtx hfe.rel hfe.inv
  rw [arena.decl_check.str_cert_env_guard]
  unfold strCertEnvGuard
  lockstep

@[lockstep] theorem char_of_nat_env_guard_ls {pers st lst} {rf lf}
    (hrel : AStateRel₀ pers st lst) (hinv : AStateInv pers st)
    (hfe : IFEnvRelI pers rf lf) :
    LS pers (fun a b => b = id a) (arena.decl_check.char_of_nat_env_guard pers st rf) lst
      (charOfNatEnvGuard lf) := by
  have hctx := IFEnvInv.coreCtx hfe.rel hfe.inv
  rw [arena.decl_check.char_of_nat_env_guard]
  unfold charOfNatEnvGuard
  lockstep

@[lockstep] theorem utf8_encode_stored_ls {pers st lst} {rf lf}
    (hrel : AStateRel₀ pers st lst) (hinv : AStateInv pers st)
    (hfe : IFEnvRelI pers rf lf) :
    LS pers (fun a b => b = absEIdx a) (arena.decl_check.utf8_encode_stored pers st rf) lst
      (utf8EncodeStored lf) := by
  rw [arena.decl_check.utf8_encode_stored]
  unfold utf8EncodeStored
  lockstep

@[lockstep] theorem of_list_proofs_of_spec (ps : arena.nat_op_pin_set.INatOpPinSet) (b : Bool) :
    LSP (arena.decl_check.of_list_proofs_of ps b)
      (fun r => TwinEq (ofListProofsOf (absINatOpPinSet ps) b) (absEIdxL r)) := by
  intro r h
  rw [arena.decl_check.of_list_proofs_of] at h
  cases b <;> cases Result.ok_injective h <;> rfl

@[lockstep] theorem of_list_type_pins_of_spec (ps : arena.nat_op_pin_set.INatOpPinSet) (b : Bool) :
    LSP (arena.decl_check.of_list_type_pins_of ps b)
      (fun r => TwinEq (ofListTypePinsOf (absINatOpPinSet ps) b) (absTypePinsI r)) := by
  intro r h
  rw [arena.decl_check.of_list_type_pins_of] at h
  cases b <;> cases Result.ok_injective h <;> rfl

@[lockstep] theorem of_list_cert_stmts_at_ls {pers st lst} {c : arena.handle.NIdx}
    {v : arena.handle.EIdx}
    (hrel : AStateRel₀ pers st lst) (hinv : AStateInv pers st) :
    LS pers (fun a b => b = absTeleStmts a) (arena.decl_check.of_list_cert_stmts_at pers st c v)
      lst (ofListCertStmtsAt (absNIdx c) (absEIdx v)) := by
  rw [arena.decl_check.of_list_cert_stmts_at]
  unfold ofListCertStmtsAt
  lockstep

/-! ## The certificates, checked -/

/-- A handle list from a cursor on. -/
def absEIdxLFromN (v : alloc.vec.Vec arena.handle.EIdx) (i : Nat) : List EIdx :=
  (v.val.drop i).map absEIdx

/-- The UTF-8 certificate statements from a cursor on. -/
def absStrStmtsFrom (v : alloc.vec.Vec (Std.U64 × alloc.vec.Vec arena.handle.EIdx ×
    arena.handle.EIdx)) (i : Nat) : List (Nat × List EIdx × EIdx) :=
  (v.val.drop i).map fun q => (q.1.val, absEIdxL q.2.1, absEIdx q.2.2)

theorem drop_map_nil {α β : Type} {l : List α} {f : α → β} {i : Nat} (h : l.length ≤ i) :
    (l.drop i).map f = [] := by
  rw [List.drop_eq_nil_of_le h]; rfl

theorem drop_map_cons {α β : Type} {l : List α} {f : α → β} {i : Nat} (h : i < l.length) :
    (l.drop i).map f = f l[i] :: (l.drop (i + 1)).map f := by
  rw [List.drop_eq_getElem_cons h]; rfl

theorem tele_applied_loop_aux (tys : alloc.vec.Vec arena.handle.EIdx) (k : Nat) :
    ∀ {pers st lst} (acc : arena.handle.EIdx) (i : Std.Usize),
      tys.val.length - i.val = k → AStateRel₀ pers st lst → AStateInv pers st →
      LS pers (fun a b => b = absEIdx a)
        (arena.decl_check.tele_applied_loop pers st tys acc i) lst
        (teleApplied (absEIdx acc) i.val (absEIdxLFromN tys i.val)) := by
  induction k with
  | zero =>
    intro pers st lst acc i hk hrel hinv
    rw [arena.decl_check.tele_applied_loop.eq_def]
    dsimp only
    rw [ite_eq_left (by scalar_tac), absEIdxLFromN, drop_map_nil (by omega)]
    simp only [teleApplied]
    exact LS.pure rfl hrel hinv
  | succ k ih =>
    intro pers st lst acc i hk hrel hinv
    have hlt : i.val < tys.val.length := by omega
    rw [arena.decl_check.tele_applied_loop.eq_def]
    dsimp only
    rw [ite_eq_right (by scalar_tac), absEIdxLFromN, drop_map_cons hlt]
    simp only [teleApplied]
    simp only [absEIdxLFromN] at ih
    lockstep

@[lockstep] theorem tele_applied_ls {pers st lst} {e : arena.handle.EIdx}
    {tys : alloc.vec.Vec arena.handle.EIdx}
    (hrel : AStateRel₀ pers st lst) (hinv : AStateInv pers st) :
    LS pers (fun a b => b = absEIdx a) (arena.decl_check.tele_applied pers st e tys) lst
      (teleApplied (absEIdx e) 0 (absEIdxL tys)) := by
  rw [arena.decl_check.tele_applied]
  have h := fun acc => tele_applied_loop_aux tys _ (pers := pers) (st := st) (lst := lst) acc
    0#usize rfl hrel hinv
  simp only [absEIdxLFromN, show ((0#usize : Std.Usize)).val = 0 from rfl, List.drop_zero] at h
  simp only [absEIdxL]
  lockstep

/-- The telescope certificate statements, from a cursor on. -/
def absTeleStmtsFromN (v : alloc.vec.Vec (alloc.vec.Vec arena.handle.EIdx × arena.handle.EIdx))
    (i : Nat) : List (List EIdx × EIdx) :=
  (v.val.drop i).map fun q => (absEIdxL q.1, absEIdx q.2)

theorem check_tele_certs_loop_aux {mode : kernel.env.CheckMode}
    (stmts : alloc.vec.Vec (alloc.vec.Vec arena.handle.EIdx × arena.handle.EIdx))
    (proofs : alloc.vec.Vec arena.handle.EIdx) (k : Nat) :
    ∀ {pers st lst} {rf lf} (i : Std.Usize),
      stmts.val.length - i.val = k → AStateRel₀ pers st lst → AStateInv pers st →
      IFEnvRelI pers rf lf →
      LS pers (fun a b => b = id a)
        (arena.decl_check.check_tele_certs_loop pers st mode rf stmts proofs i) lst
        (checkTeleCerts (ConRon.Refine.absMode mode) lf (absTeleStmtsFromN stmts i.val)
          (absEIdxLFromN proofs i.val)) := by
  induction k with
  | zero =>
    intro pers st lst rf lf i hk hrel hinv hfe
    rw [arena.decl_check.check_tele_certs_loop.eq_def]
    dsimp only
    rw [ite_eq_left (by scalar_tac), absTeleStmtsFromN, drop_map_nil (by omega)]
    by_cases hp : i.val < proofs.val.length
    · rw [ite_eq_right (by scalar_tac), ite_eq_left (by scalar_tac), absEIdxLFromN,
        drop_map_cons hp]
      simp only [checkTeleCerts]
      exact LS.pure rfl hrel hinv
    · rw [ite_eq_left (by scalar_tac), absEIdxLFromN, drop_map_nil (by omega)]
      simp only [checkTeleCerts]
      exact LS.pure rfl hrel hinv
  | succ k ih =>
    intro pers st lst rf lf i hk hrel hinv hfe
    have hctx := IFEnvInv.coreCtx hfe.rel hfe.inv
    have hlt : i.val < stmts.val.length := by omega
    rw [arena.decl_check.check_tele_certs_loop.eq_def]
    dsimp only
    rw [ite_eq_right (by scalar_tac), ite_eq_right (by scalar_tac), absTeleStmtsFromN,
      drop_map_cons hlt]
    by_cases hp : i.val < proofs.val.length
    · rw [ite_eq_right (by scalar_tac), absEIdxLFromN, drop_map_cons hp]
      simp only [checkTeleCerts]
      refine LSP.bind (vec_index_spec _ _) fun p ⟨_, hpq⟩ => ?_
      subst hpq
      generalize (↑stmts : List _)[↑i] = q
      obtain ⟨v, e⟩ := q
      simp only [absTeleStmtsFromN, absEIdxLFromN] at ih
      lockstep
    · rw [ite_eq_left (by scalar_tac), absEIdxLFromN,
        drop_map_nil (l := proofs.val) (by omega)]
      simp only [checkTeleCerts]
      exact LS.pure rfl hrel hinv

@[lockstep] theorem check_tele_certs_ls {pers st lst} {rf lf} {mode : kernel.env.CheckMode}
    {stmts : alloc.vec.Vec (alloc.vec.Vec arena.handle.EIdx × arena.handle.EIdx)}
    {proofs : alloc.vec.Vec arena.handle.EIdx}
    (hrel : AStateRel₀ pers st lst) (hinv : AStateInv pers st) (hfe : IFEnvRelI pers rf lf) :
    LS pers (fun a b => b = id a) (arena.decl_check.check_tele_certs pers st mode rf stmts proofs)
      lst (checkTeleCerts (ConRon.Refine.absMode mode) lf (absTeleStmts stmts) (absEIdxL proofs)) := by
  rw [arena.decl_check.check_tele_certs]
  have h := check_tele_certs_loop_aux (mode := mode) stmts proofs _ 0#usize rfl hrel hinv hfe
  simpa [absTeleStmtsFromN, absEIdxLFromN, absTeleStmts, absEIdxL] using h

theorem check_str_certs_loop_aux {mode : kernel.env.CheckMode}
    (stmts : alloc.vec.Vec (Std.U64 × alloc.vec.Vec arena.handle.EIdx × arena.handle.EIdx))
    (proofs : alloc.vec.Vec arena.handle.EIdx) (k : Nat) :
    ∀ {pers st lst} {rf lf} (i : Std.Usize),
      stmts.val.length - i.val = k → AStateRel₀ pers st lst → AStateInv pers st →
      IFEnvRelI pers rf lf →
      LS pers (fun a b => b = id a)
        (arena.decl_check.check_str_certs_loop pers st mode rf stmts proofs i) lst
        (checkStrCerts (ConRon.Refine.absMode mode) lf (absStrStmtsFrom stmts i.val)
          (absEIdxLFromN proofs i.val)) := by
  induction k with
  | zero =>
    intro pers st lst rf lf i hk hrel hinv hfe
    rw [arena.decl_check.check_str_certs_loop.eq_def]
    dsimp only
    rw [ite_eq_left (by scalar_tac), absStrStmtsFrom, drop_map_nil (by omega)]
    by_cases hp : i.val < proofs.val.length
    · rw [ite_eq_right (by scalar_tac), ite_eq_left (by scalar_tac), absEIdxLFromN,
        drop_map_cons hp]
      simp only [checkStrCerts]
      exact LS.pure rfl hrel hinv
    · rw [ite_eq_left (by scalar_tac), absEIdxLFromN, drop_map_nil (by omega)]
      simp only [checkStrCerts]
      exact LS.pure rfl hrel hinv
  | succ k ih =>
    intro pers st lst rf lf i hk hrel hinv hfe
    have hctx := IFEnvInv.coreCtx hfe.rel hfe.inv
    have hlt : i.val < stmts.val.length := by omega
    rw [arena.decl_check.check_str_certs_loop.eq_def]
    dsimp only
    rw [ite_eq_right (by scalar_tac), ite_eq_right (by scalar_tac), absStrStmtsFrom,
      drop_map_cons hlt]
    by_cases hp : i.val < proofs.val.length
    · rw [ite_eq_right (by scalar_tac), absEIdxLFromN, drop_map_cons hp]
      simp only [checkStrCerts]
      refine LSP.bind (vec_index_spec _ _) fun p ⟨_, hpq⟩ => ?_
      subst hpq
      generalize (↑stmts : List _)[↑i] = q
      obtain ⟨vars, v, e⟩ := q
      simp only [absStrStmtsFrom, absEIdxLFromN] at ih
      lockstep
    · rw [ite_eq_left (by scalar_tac), absEIdxLFromN,
        drop_map_nil (l := proofs.val) (by omega)]
      simp only [checkStrCerts]
      exact LS.pure rfl hrel hinv

@[lockstep] theorem check_str_certs_ls {pers st lst} {rf lf} {mode : kernel.env.CheckMode}
    {stmts : alloc.vec.Vec (Std.U64 × alloc.vec.Vec arena.handle.EIdx × arena.handle.EIdx)}
    {proofs : alloc.vec.Vec arena.handle.EIdx}
    (hrel : AStateRel₀ pers st lst) (hinv : AStateInv pers st) (hfe : IFEnvRelI pers rf lf) :
    LS pers (fun a b => b = id a) (arena.decl_check.check_str_certs pers st mode rf stmts proofs)
      lst (checkStrCerts (ConRon.Refine.absMode mode) lf (absStrStmts stmts) (absEIdxL proofs)) := by
  rw [arena.decl_check.check_str_certs]
  have h := check_str_certs_loop_aux (mode := mode) stmts proofs _ 0#usize rfl hrel hinv hfe
  simpa [absStrStmtsFrom, absEIdxLFromN, absStrStmts, absEIdxL] using h

/-! ## The variants' guards -/

@[lockstep] theorem str_pin_guard_rest_ls {pers st lst} {rf lf}
    {ps : arena.nat_op_pin_set.INatOpPinSet}
    (hrel : AStateRel₀ pers st lst) (hinv : AStateInv pers st) (hfe : IFEnvRelI pers rf lf) :
    LS pers (fun a b => b = id a) (arena.decl_check.str_pin_guard_rest pers st rf ps) lst
      (do
        if !(← typePinsGuard lf (absINatOpPinSet ps).stringTypePins) then pure false
        else groundGuards lf (absINatOpPinSet ps).stringPin) := by
  rw [arena.decl_check.str_pin_guard_rest]
  have h := @type_pins_guard_ls pers st lst rf lf ps.string_type_pins 0#usize hrel hinv hfe
  simp only [absTypePinsIFrom, show ((0#usize : Std.Usize)).val = 0 from rfl, List.drop_zero] at h
  simp only [absINatOpPinSet]
  lockstep

theorem str_pin_guard_loop_aux
    (stmts : alloc.vec.Vec (Std.U64 × alloc.vec.Vec arena.handle.EIdx × arena.handle.EIdx))
    (ps : arena.nat_op_pin_set.INatOpPinSet) (k : Nat) :
    ∀ {pers st lst} {rf lf} (i : Std.Usize),
      stmts.val.length - i.val = k → AStateRel₀ pers st lst → AStateInv pers st →
      IFEnvRelI pers rf lf →
      LS pers (fun a b => b = id a)
        (arena.decl_check.str_pin_guard_loop pers st rf stmts ps i) lst
        (do
          if !(← strPinGuardGo lf (absStrStmtsFrom stmts i.val)
              (absEIdxLFromN ps.string_proofs i.val)) then pure false
          else do
            if !(← typePinsGuard lf (absINatOpPinSet ps).stringTypePins) then pure false
            else groundGuards lf (absINatOpPinSet ps).stringPin) := by
  induction k with
  | zero =>
    intro pers st lst rf lf i hk hrel hinv hfe
    rw [arena.decl_check.str_pin_guard_loop.eq_def]
    dsimp only
    rw [ite_eq_left (by scalar_tac), absStrStmtsFrom, drop_map_nil (by omega)]
    simp only [strPinGuardGo]
    lockstep
  | succ k ih =>
    intro pers st lst rf lf i hk hrel hinv hfe
    have hlt : i.val < stmts.val.length := by omega
    rw [arena.decl_check.str_pin_guard_loop.eq_def]
    dsimp only
    rw [ite_eq_right (by scalar_tac), absStrStmtsFrom, drop_map_cons hlt]
    by_cases hp : i.val < ps.string_proofs.val.length
    · rw [ite_eq_right (by scalar_tac), absEIdxLFromN, drop_map_cons hp]
      simp only [strPinGuardGo]
      refine LSP.bind (vec_index_spec _ _) fun p ⟨_, hpq⟩ => ?_
      subst hpq
      generalize (↑stmts : List _)[↑i] = q
      obtain ⟨vars, v, e⟩ := q
      simp only [absStrStmtsFrom, absEIdxLFromN] at ih
      lockstep
    · rw [ite_eq_left (by scalar_tac), absEIdxLFromN,
        drop_map_nil (l := ps.string_proofs.val) (by omega)]
      simp only [strPinGuardGo]
      lockstep

@[lockstep] theorem str_pin_guard_ls {pers st lst} {rf lf}
    {stmts : alloc.vec.Vec (Std.U64 × alloc.vec.Vec arena.handle.EIdx × arena.handle.EIdx)}
    {ps : arena.nat_op_pin_set.INatOpPinSet}
    (hrel : AStateRel₀ pers st lst) (hinv : AStateInv pers st) (hfe : IFEnvRelI pers rf lf) :
    LS pers (fun a b => b = id a) (arena.decl_check.str_pin_guard pers st rf stmts ps) lst
      (strPinGuard lf (absStrStmts stmts) (absINatOpPinSet ps)) := by
  rw [arena.decl_check.str_pin_guard]
  have h := str_pin_guard_loop_aux stmts ps _ 0#usize rfl hrel hinv hfe
  simp only [absStrStmtsFrom, absEIdxLFromN, show ((0#usize : Std.Usize)).val = 0 from rfl,
    List.drop_zero] at h
  unfold strPinGuard
  simpa [absStrStmts, absINatOpPinSet, absEIdxL] using h

@[lockstep] theorem check_str_certs_at_ls {pers st lst} {rf lf} {mode : kernel.env.CheckMode}
    {stmts : alloc.vec.Vec (Std.U64 × alloc.vec.Vec arena.handle.EIdx × arena.handle.EIdx)}
    {ps : arena.nat_op_pin_set.INatOpPinSet}
    (hrel : AStateRel₀ pers st lst) (hinv : AStateInv pers st) (hfe : IFEnvRelI pers rf lf) :
    LS pers (fun a b => b = id a) (arena.decl_check.check_str_certs_at pers st mode rf stmts ps)
      lst (checkStrCertsAt (ConRon.Refine.absMode mode) lf (absStrStmts stmts)
        (absINatOpPinSet ps)) := by
  have hctx := IFEnvInv.coreCtx hfe.rel hfe.inv
  rw [arena.decl_check.check_str_certs_at]
  unfold checkStrCertsAt
  have h := fun {st lst} => @check_type_pins_ls pers st lst rf lf mode ps.string_type_pins 0#usize
  simp only [absTypePinsIFrom, show ((0#usize : Std.Usize)).val = 0 from rfl, List.drop_zero] at h
  simp only [absINatOpPinSet]
  lockstep

theorem of_list_proofs_at_loop_aux {c : arena.handle.NIdx} {v : arena.handle.EIdx}
    (proofs : alloc.vec.Vec arena.handle.EIdx) (k : Nat) :
    ∀ {pers st lst} (out : alloc.vec.Vec arena.handle.EIdx) (i : Std.Usize),
      proofs.val.length - i.val = k → AStateRel₀ pers st lst → AStateInv pers st →
      LS pers (fun a b => b = absEIdxL a)
        (arena.decl_check.of_list_proofs_at_loop pers st proofs c v out i) lst
        (do pure (absEIdxL out ++
          (← ofListProofsAt (absNIdx c) (absEIdx v) (absEIdxLFromN proofs i.val)))) := by
  induction k with
  | zero =>
    intro pers st lst out i hk hrel hinv
    rw [arena.decl_check.of_list_proofs_at_loop.eq_def]
    dsimp only
    rw [ite_eq_left (by scalar_tac), absEIdxLFromN, drop_map_nil (by omega)]
    simp only [ofListProofsAt]
    lockstep
  | succ k ih =>
    intro pers st lst out i hk hrel hinv
    have hlt : i.val < proofs.val.length := by omega
    rw [arena.decl_check.of_list_proofs_at_loop.eq_def]
    dsimp only
    rw [ite_eq_right (by scalar_tac), absEIdxLFromN, drop_map_cons hlt]
    simp only [ofListProofsAt]
    simp only [absEIdxLFromN] at ih
    lockstep

@[lockstep] theorem of_list_proofs_at_ls {pers st lst} {c : arena.handle.NIdx}
    {v : arena.handle.EIdx} {proofs : alloc.vec.Vec arena.handle.EIdx}
    (hrel : AStateRel₀ pers st lst) (hinv : AStateInv pers st) :
    LS pers (fun a b => b = absEIdxL a) (arena.decl_check.of_list_proofs_at pers st proofs c v)
      lst (ofListProofsAt (absNIdx c) (absEIdx v) (absEIdxL proofs)) := by
  rw [arena.decl_check.of_list_proofs_at]
  have h := of_list_proofs_at_loop_aux (c := c) (v := v) proofs _ (alloc.vec.Vec.new _) 0#usize
    rfl hrel hinv
  simpa [absEIdxLFromN, absEIdxL, alloc.vec.Vec.new] using h

theorem of_list_pin_guard_loop_aux {isOfList : Bool}
    (stmts : alloc.vec.Vec (alloc.vec.Vec arena.handle.EIdx × arena.handle.EIdx))
    (ps : arena.nat_op_pin_set.INatOpPinSet) (sps : alloc.vec.Vec arena.handle.EIdx) (k : Nat) :
    ∀ {pers st lst} {rf lf} (i : Std.Usize),
      stmts.val.length - i.val = k → AStateRel₀ pers st lst → AStateInv pers st →
      IFEnvRelI pers rf lf →
      LS pers (fun a b => b = id a)
        (arena.decl_check.of_list_pin_guard_loop pers st rf isOfList stmts ps sps i) lst
        (do
          if !(← ofListPinGuardGo lf (absTeleStmtsFromN stmts i.val) (absEIdxLFromN sps i.val))
          then pure false
          else if !(← typePinsGuard lf (ofListTypePinsOf (absINatOpPinSet ps) isOfList)) then
            pure false
          else if isOfList then groundGuards lf (absINatOpPinSet ps).ofListPin
          else pure true) := by
  induction k with
  | zero =>
    intro pers st lst rf lf i hk hrel hinv hfe
    rw [arena.decl_check.of_list_pin_guard_loop.eq_def]
    dsimp only
    rw [ite_eq_left (by scalar_tac), absTeleStmtsFromN, drop_map_nil (by omega)]
    simp only [ofListPinGuardGo]
    have h := fun {st lst} (tps : alloc.vec.Vec _) =>
      @type_pins_guard_ls pers st lst rf lf tps 0#usize
    simp only [absTypePinsIFrom, show ((0#usize : Std.Usize)).val = 0 from rfl,
      List.drop_zero] at h
    cases isOfList <;> simp only [absINatOpPinSet] <;> lockstep
  | succ k ih =>
    intro pers st lst rf lf i hk hrel hinv hfe
    have hlt : i.val < stmts.val.length := by omega
    rw [arena.decl_check.of_list_pin_guard_loop.eq_def]
    dsimp only
    rw [ite_eq_right (by scalar_tac), absTeleStmtsFromN, drop_map_cons hlt]
    by_cases hp : i.val < sps.val.length
    · rw [ite_eq_right (by scalar_tac), absEIdxLFromN, drop_map_cons hp]
      simp only [ofListPinGuardGo]
      refine LSP.bind (vec_index_spec _ _) fun p ⟨_, hpq⟩ => ?_
      subst hpq
      generalize (↑stmts : List _)[↑i] = q
      obtain ⟨v, e⟩ := q
      simp only [absTeleStmtsFromN, absEIdxLFromN] at ih
      lockstep
    · rw [ite_eq_left (by scalar_tac), absEIdxLFromN,
        drop_map_nil (l := sps.val) (by omega)]
      simp only [ofListPinGuardGo]
      have h := fun {st lst} (tps : alloc.vec.Vec _) =>
        @type_pins_guard_ls pers st lst rf lf tps 0#usize
      simp only [absTypePinsIFrom, show ((0#usize : Std.Usize)).val = 0 from rfl,
        List.drop_zero] at h
      cases isOfList <;> simp only [absINatOpPinSet] <;> lockstep

@[lockstep] theorem of_list_pin_guard_ls {pers st lst} {rf lf} {isOfList : Bool}
    {stmts : alloc.vec.Vec (alloc.vec.Vec arena.handle.EIdx × arena.handle.EIdx)}
    {ps : arena.nat_op_pin_set.INatOpPinSet} {sps : alloc.vec.Vec arena.handle.EIdx}
    (hrel : AStateRel₀ pers st lst) (hinv : AStateInv pers st) (hfe : IFEnvRelI pers rf lf) :
    LS pers (fun a b => b = id a)
      (arena.decl_check.of_list_pin_guard pers st rf isOfList stmts ps sps) lst
      (ofListPinGuard lf isOfList (absTeleStmts stmts) (absINatOpPinSet ps) (absEIdxL sps)) := by
  rw [arena.decl_check.of_list_pin_guard]
  have h := of_list_pin_guard_loop_aux (isOfList := isOfList) stmts ps sps _ 0#usize rfl hrel
    hinv hfe
  simp only [absTeleStmtsFromN, absEIdxLFromN, show ((0#usize : Std.Usize)).val = 0 from rfl,
    List.drop_zero] at h
  unfold ofListPinGuard
  simpa [absTeleStmts, absEIdxL] using h

@[lockstep] theorem check_of_list_certs_at_ls {pers st lst} {rf lf} {mode : kernel.env.CheckMode}
    {isOfList : Bool}
    {stmts : alloc.vec.Vec (alloc.vec.Vec arena.handle.EIdx × arena.handle.EIdx)}
    {ps : arena.nat_op_pin_set.INatOpPinSet} {sps : alloc.vec.Vec arena.handle.EIdx}
    (hrel : AStateRel₀ pers st lst) (hinv : AStateInv pers st) (hfe : IFEnvRelI pers rf lf) :
    LS pers (fun a b => b = id a)
      (arena.decl_check.check_of_list_certs_at pers st mode rf isOfList stmts ps sps) lst
      (checkOfListCertsAt (ConRon.Refine.absMode mode) lf isOfList (absTeleStmts stmts)
        (absINatOpPinSet ps) (absEIdxL sps)) := by
  have hctx := IFEnvInv.coreCtx hfe.rel hfe.inv
  rw [arena.decl_check.check_of_list_certs_at]
  unfold checkOfListCertsAt
  have h := fun {st lst} (tps : alloc.vec.Vec _) =>
    @check_type_pins_ls pers st lst rf lf mode tps 0#usize
  simp only [absTypePinsIFrom, show ((0#usize : Std.Usize)).val = 0 from rfl,
    List.drop_zero] at h
  cases isOfList <;> simp only [absINatOpPinSet] <;> lockstep

/-! ## The variant loops and the gates -/

theorem check_str_cert_loop_loop_aux {mode : kernel.env.CheckMode}
    (stmts : alloc.vec.Vec (Std.U64 × alloc.vec.Vec arena.handle.EIdx × arena.handle.EIdx))
    (pins : alloc.vec.Vec arena.nat_op_pin_set.INatOpPinSet) (k : Nat) :
    ∀ {pers st lst} {rf lf} (i : Std.Usize),
      pins.val.length - i.val = k → AStateRel₀ pers st lst → AStateInv pers st →
      IFEnvRelI pers rf lf →
      LS pers (fun a b => b = (fun _ : Unit => ()) a)
        (arena.decl_check.check_str_cert_loop_loop pers st mode rf stmts pins i) lst
        (checkStrCertLoop (ConRon.Refine.absMode mode) lf (absStrStmts stmts)
          (absINatOpPinSetLFrom pins i)) := by
  induction k with
  | zero =>
    intro pers st lst rf lf i hk hrel hinv hfe
    rw [arena.decl_check.check_str_cert_loop_loop.eq_def, pinSetFrom_nil pins i (by omega)]
    dsimp only
    rw [ite_eq_left (by scalar_tac)]
    simp only [checkStrCertLoop]
    lockstep
  | succ k ih =>
    intro pers st lst rf lf i hk hrel hinv hfe
    have hlt : i.val < pins.val.length := by omega
    rw [arena.decl_check.check_str_cert_loop_loop.eq_def, pinSetFrom_cons pins i hlt]
    dsimp only
    rw [ite_eq_right (by scalar_tac)]
    simp only [checkStrCertLoop]
    refine LSP.bind (vec_index_spec _ _) fun p ⟨_, hp⟩ => ?_
    subst hp
    simp only [absINatOpPinSetLFrom] at ih
    lockstep

@[lockstep] theorem check_str_cert_loop_ls {pers st lst} {rf lf} {mode : kernel.env.CheckMode}
    {stmts : alloc.vec.Vec (Std.U64 × alloc.vec.Vec arena.handle.EIdx × arena.handle.EIdx)}
    {pins : alloc.vec.Vec arena.nat_op_pin_set.INatOpPinSet}
    (hrel : AStateRel₀ pers st lst) (hinv : AStateInv pers st) (hfe : IFEnvRelI pers rf lf) :
    LS pers (fun a b => b = (fun _ : Unit => ()) a)
      (arena.decl_check.check_str_cert_loop pers st mode rf stmts pins) lst
      (checkStrCertLoop (ConRon.Refine.absMode mode) lf (absStrStmts stmts)
        (absINatOpPinSetL pins)) := by
  rw [arena.decl_check.check_str_cert_loop]
  have h := check_str_cert_loop_loop_aux (mode := mode) stmts pins _ 0#usize rfl hrel hinv hfe
  simpa [absINatOpPinSetLFrom, absINatOpPinSetL] using h

@[lockstep] theorem check_str_cert_pin_ls {pers st lst} {rf lf} {mode : kernel.env.CheckMode}
    {pins : alloc.vec.Vec arena.nat_op_pin_set.INatOpPinSet}
    (hrel : AStateRel₀ pers st lst) (hinv : AStateInv pers st) (hfe : IFEnvRelI pers rf lf) :
    LS pers (fun a b => b = (fun _ : Unit => ()) a)
      (arena.decl_check.check_str_cert_pin pers st mode pins rf) lst
      (checkStrCertPin (ConRon.Refine.absMode mode) (absINatOpPinSetL pins) lf) := by
  rw [arena.decl_check.check_str_cert_pin]
  unfold checkStrCertPin
  lockstep

theorem check_of_list_loop_loop_aux {mode : kernel.env.CheckMode} {c : arena.handle.NIdx}
    {v : arena.handle.EIdx} {isOfList : Bool}
    (stmts : alloc.vec.Vec (alloc.vec.Vec arena.handle.EIdx × arena.handle.EIdx))
    (pins : alloc.vec.Vec arena.nat_op_pin_set.INatOpPinSet) (k : Nat) :
    ∀ {pers st lst} {rf lf} (i : Std.Usize),
      pins.val.length - i.val = k → AStateRel₀ pers st lst → AStateInv pers st →
      IFEnvRelI pers rf lf →
      LS pers (fun a b => b = (fun _ : Unit => ()) a)
        (arena.decl_check.check_of_list_loop_loop pers st mode rf c v isOfList stmts pins i) lst
        (checkOfListLoop (ConRon.Refine.absMode mode) lf (absNIdx c) (absEIdx v) isOfList
          (absTeleStmts stmts) (absINatOpPinSetLFrom pins i)) := by
  induction k with
  | zero =>
    intro pers st lst rf lf i hk hrel hinv hfe
    rw [arena.decl_check.check_of_list_loop_loop.eq_def, pinSetFrom_nil pins i (by omega)]
    dsimp only
    rw [ite_eq_left (by scalar_tac)]
    simp only [checkOfListLoop]
    cases isOfList <;> lockstep
  | succ k ih =>
    intro pers st lst rf lf i hk hrel hinv hfe
    have hlt : i.val < pins.val.length := by omega
    rw [arena.decl_check.check_of_list_loop_loop.eq_def, pinSetFrom_cons pins i hlt]
    dsimp only
    rw [ite_eq_right (by scalar_tac)]
    simp only [checkOfListLoop]
    refine LSP.bind (vec_index_spec _ _) fun p ⟨_, hp⟩ => ?_
    subst hp
    simp only [absINatOpPinSetLFrom] at ih
    lockstep

@[lockstep] theorem check_of_list_loop_ls {pers st lst} {rf lf} {mode : kernel.env.CheckMode}
    {c : arena.handle.NIdx} {v : arena.handle.EIdx} {isOfList : Bool}
    {stmts : alloc.vec.Vec (alloc.vec.Vec arena.handle.EIdx × arena.handle.EIdx)}
    {pins : alloc.vec.Vec arena.nat_op_pin_set.INatOpPinSet}
    (hrel : AStateRel₀ pers st lst) (hinv : AStateInv pers st) (hfe : IFEnvRelI pers rf lf) :
    LS pers (fun a b => b = (fun _ : Unit => ()) a)
      (arena.decl_check.check_of_list_loop pers st mode rf c v isOfList stmts pins) lst
      (checkOfListLoop (ConRon.Refine.absMode mode) lf (absNIdx c) (absEIdx v) isOfList
        (absTeleStmts stmts) (absINatOpPinSetL pins)) := by
  rw [arena.decl_check.check_of_list_loop]
  have h := check_of_list_loop_loop_aux (mode := mode) (c := c) (v := v) (isOfList := isOfList)
    stmts pins _ 0#usize rfl hrel hinv hfe
  simpa [absINatOpPinSetLFrom, absINatOpPinSetL] using h

@[lockstep] theorem of_list_env_ok_ls {pers st lst} {rf lf} {isOfList ok2 : Bool}
    (hrel : AStateRel₀ pers st lst) (hinv : AStateInv pers st) (hfe : IFEnvRelI pers rf lf) :
    LS pers (fun a b => b = id a) (arena.decl_check.of_list_env_ok pers st rf isOfList ok2) lst
      (ofListEnvOk lf isOfList ok2) := by
  have hctx := IFEnvInv.coreCtx hfe.rel hfe.inv
  rw [arena.decl_check.of_list_env_ok]
  unfold ofListEnvOk
  cases isOfList <;> cases ok2 <;> lockstep

/-! ## The gates' pieces -/

@[lockstep] theorem check_byte_op_at_fe2_ls {pers st lst} {rf2 lf2} {c : arena.handle.NIdx}
    (hrel : AStateRel₀ pers st lst) (hinv : AStateInv pers st) (hfe : IFEnvRelI pers rf2 lf2) :
    LS pers (fun a b => b = a.map absEIdx) (arena.decl_check.check_byte_op_at_fe2 pers st rf2 c)
      lst (checkByteOpAtFe2 lf2 (absNIdx c)) := by
  have hctx := IFEnvInv.coreCtx hfe.rel hfe.inv
  rw [arena.decl_check.check_byte_op_at_fe2]
  unfold checkByteOpAtFe2
  lockstep

@[lockstep] theorem byte_op_env_fail_ls {pers st lst} {c : arena.handle.NIdx}
    (hrel : AStateRel₀ pers st lst) (hinv : AStateInv pers st) :
    LSR pers (fun a b => b = (fun _ : Unit => ()) a) (arena.decl_check.byte_op_env_fail st c)
      st lst (byteOpEnvFail (absNIdx c)) := by
  apply LSR.of_LS
  rw [arena.decl_check.byte_op_env_fail]
  unfold byteOpEnvFail
  lockstep_core

@[lockstep] theorem check_byte_op_eqs_ls {pers st lst} {rf lf} {mode : kernel.env.CheckMode}
    {c : arena.handle.NIdx} {value2 : arena.handle.EIdx}
    (hrel : AStateRel₀ pers st lst) (hinv : AStateInv pers st) (hfe : IFEnvRelI pers rf lf) :
    LS pers (fun a b => b = (fun _ : Unit => ()) a)
      (arena.decl_check.check_byte_op_eqs pers st mode rf c value2) lst
      (checkByteOpEqs (ConRon.Refine.absMode mode) lf (absNIdx c) (absEIdx value2)) := by
  rw [arena.decl_check.check_byte_op_eqs]
  unfold checkByteOpEqs
  have h := fun {st lst} (eqs : alloc.vec.Vec _) =>
    @subst_const0_pairs_nil_ls pers st lst c value2 eqs
  lockstep

@[lockstep] theorem check_of_list_gate_at_fe2_ls {pers st lst} {rf2 lf2} {c : arena.handle.NIdx}
    {isOfList : Bool}
    (hrel : AStateRel₀ pers st lst) (hinv : AStateInv pers st) (hfe : IFEnvRelI pers rf2 lf2) :
    LS pers (fun a b => b = (a.1, a.2.map absEIdx))
      (arena.decl_check.check_of_list_gate_at_fe2 pers st rf2 c isOfList) lst
      (checkOfListGateAtFe2 lf2 (absNIdx c) isOfList) := by
  have hctx := IFEnvInv.coreCtx hfe.rel hfe.inv
  rw [arena.decl_check.check_of_list_gate_at_fe2]
  unfold checkOfListGateAtFe2
  cases isOfList <;> lockstep

@[lockstep] theorem check_of_list_gate_at_ls {pers st lst} {rf lf} {mode : kernel.env.CheckMode}
    {pins : alloc.vec.Vec arena.nat_op_pin_set.INatOpPinSet} {c : arena.handle.NIdx}
    {isOfList ok2 : Bool} {value2 : Option arena.handle.EIdx}
    (hrel : AStateRel₀ pers st lst) (hinv : AStateInv pers st) (hfe : IFEnvRelI pers rf lf) :
    LS pers (fun a b => b = (fun _ : Unit => ()) a)
      (arena.decl_check.check_of_list_gate_at pers st mode pins rf c isOfList ok2 value2) lst
      (checkOfListGateAt (ConRon.Refine.absMode mode) (absINatOpPinSetL pins) lf (absNIdx c)
        isOfList ok2 (value2.map absEIdx)) := by
  have hctx := IFEnvInv.coreCtx hfe.rel hfe.inv
  rw [arena.decl_check.check_of_list_gate_at]
  unfold checkOfListGateAt
  cases isOfList <;> cases value2 <;> simp only [Option.map_none, Option.map_some] <;> lockstep

end Lockstep

/-! ## The two gates that hand the environment back -/

/-- A `Unit` step's lockstep judgement, then the environment handed back: the
gates' last two lines (`…; pure fe`). -/
theorem simEnv_of_ls {pers : arena.store.PersTier} {lst : AState}
    {m : Result (core.result.Result Unit kernel.core_types.CheckError × arena.monad.AState)}
    {x : AM Unit} {rf3 : arena.env.IFEnv} {lf3 : IFEnv}
    (h : Lockstep.LS pers (fun a b => b = (fun _ : Unit => ()) a) m lst x)
    (hfe : IFEnvRelI pers rf3 lf3) {r st'} (hm : m = ok (r, st')) :
    SimEnv pers lst (r, st', rf3) (do x; pure lf3) := by
  have := h r st' hm
  cases r with
  | Ok u =>
    obtain ⟨b, lst', hx, -, hrel, hinv⟩ := this
    exact ⟨lf3, lst', by rw [StateT.run_bind, hx]; rfl, hfe, hrel, hinv⟩
  | Err e =>
    show AErrSim e _
    rw [StateT.run_bind]; exact AErrSim.bind this _

/-- A twin step that ran, then the rest: `SimEnv` past a bind. -/
theorem simEnv_bind_ok {pers : arena.store.PersTier} {lst lst' : AState} {β : Type}
    {x : AM β} {g : β → AM IFEnv} {b : β}
    {o : core.result.Result Unit kernel.core_types.CheckError × arena.monad.AState ×
      arena.env.IFEnv}
    (hx : x.run lst = .ok (b, lst')) (h : SimEnv pers lst' o (g b)) :
    SimEnv pers lst o (x >>= g) := by
  unfold SimEnv at *
  rw [Lockstep.run_bind_ok hx]
  exact h

/-- `simEnv_of_ls` for a Rust read that keeps the state (`byte_op_env_fail`). -/
theorem simEnv_of_lsr {pers : arena.store.PersTier} {st : arena.monad.AState} {lst : AState}
    {m : Result (core.result.Result Unit kernel.core_types.CheckError)}
    {x : AM Unit} {rf3 : arena.env.IFEnv} {lf3 : IFEnv}
    (h : Lockstep.LSR pers (fun a b => b = (fun _ : Unit => ()) a) m st lst x)
    (hfe : IFEnvRelI pers rf3 lf3) {r} (hm : m = ok r) :
    SimEnv pers lst (r, st, rf3) (do x; pure lf3) := by
  have := h r hm
  cases r with
  | Ok u =>
    obtain ⟨b, lst', hx, -, hrel, hinv⟩ := this
    exact ⟨lf3, lst', by rw [StateT.run_bind, hx]; rfl, hfe, hrel, hinv⟩
  | Err e =>
    show AErrSim e _
    rw [StateT.run_bind]; exact AErrSim.bind this _

/-- **`check_byte_op` ⊑ `checkByteOp`**: the reads at the environment with the
definition pushed, then the tower and the recurrences at the environment without
it.  `hname`: the caller passes the definition's own name. -/
theorem check_byte_op_refines {pers st lst} {rf lf}
    {mode : kernel.env.CheckMode} {ci : arena.env.IConstantInfo} {c : arena.handle.NIdx} {o}
    (hrel : AStateRel₀ pers st lst) (hinv : AStateInv pers st)
    (hfe : IFEnvRel pers rf lf) (hfinv : IFEnvInv rf)
    (hname : absNIdx c = (absIConstantInfo ci).name)
    (hrun : arena.decl_check.check_byte_op pers st mode rf ci c = ok o) :
    SimEnv pers lst o
      (checkByteOp (ConRon.Refine.absMode mode) lf (absIConstantInfo ci) (absNIdx c)) := by
  rw [arena.decl_check.check_byte_op] at hrun
  obtain ⟨ii, hii, hrun⟩ := ConRon.Refine.bind_eq_ok_iff.mp hrun
  have hdup := i_constant_info_dup_abs hii
  obtain ⟨⟨prev, fe1⟩, h1, hrun⟩ := ConRon.Refine.bind_eq_ok_iff.mp hrun
  have hfeI : IFEnvRelI pers rf lf := ⟨hfe, hfinv⟩
  have hfe1 := (ifenv_push_temp_refines hfeI h1).1
  rw [hdup] at hfe1
  obtain ⟨⟨at2, st1⟩, h2, hrun⟩ := ConRon.Refine.bind_eq_ok_iff.mp hrun
  have hS := Lockstep.LS.toSim₀ (Lockstep.check_byte_op_at_fe2_ls hrel hinv hfe1) h2
  obtain ⟨fe2, h3, hrun⟩ := ConRon.Refine.bind_eq_ok_iff.mp hrun
  have hfe2p := ifenv_pop_temp_refines hfeI (by rw [hdup]; exact hname) h1 h3
  rw [hdup] at hfe2p
  obtain ⟨fe3, h3f, hrun⟩ := ConRon.Refine.bind_eq_ok_iff.mp hrun
  have hfe2 := ifenv_set_flags_refines hfe2p hfe h3f
  have hctx2 := IFEnvInv.coreCtx hfe2.rel hfe2.inv
  unfold checkByteOp
  cases at2 with
  | Err e =>
    obtain rfl := (Result.ok_injective hrun).symm
    simp only [SimEnv]
    rw [StateT.run_bind]; exact AErrSim.bind hS _
  | Ok a =>
    obtain ⟨lst1, hx1, hrel1, hinv1⟩ := hS.apply
    refine simEnv_bind_ok hx1 ?_
    cases a with
    | none =>
      simp only [Option.map_none] at hrun ⊢
      obtain ⟨r, hr, hrun⟩ := ConRon.Refine.bind_eq_ok_iff.mp hrun
      obtain rfl := (Result.ok_injective hrun).symm
      exact simEnv_of_lsr (Lockstep.byte_op_env_fail_ls hrel1 hinv1) hfe2 hr
    | some v =>
      simp only [Option.map_some] at hrun ⊢
      obtain ⟨⟨r, st2⟩, hr, hrun⟩ := ConRon.Refine.bind_eq_ok_iff.mp hrun
      have hT := Lockstep.LS.toSim₀ (A := id)
        (Lockstep.byte_op_tower_ok_ls (c := c) hrel1 hinv1 hctx2) hr
      cases r with
      | Err e =>
        obtain rfl := (Result.ok_injective hrun).symm
        simp only [SimEnv]
        rw [StateT.run_bind]; exact AErrSim.bind hT _
      | Ok b =>
        obtain ⟨lst2, hx2, hrel2, hinv2⟩ := hT.apply
        refine simEnv_bind_ok hx2 ?_
        cases b with
        | true =>
          change (if true = true then _ else _) = _ at hrun
          rw [ite_eq_left rfl] at hrun
          obtain ⟨⟨r1, st3⟩, hr1, hrun⟩ := ConRon.Refine.bind_eq_ok_iff.mp hrun
          obtain rfl := (Result.ok_injective hrun).symm
          simpa using simEnv_of_ls (Lockstep.check_byte_op_eqs_ls (mode := mode) (c := c)
            (value2 := v) hrel2 hinv2 hfe2) hfe2 hr1
        | false =>
          change (if false = true then _ else _) = _ at hrun
          rw [ite_eq_right Bool.false_ne_true] at hrun
          obtain ⟨r1, hr1, hrun⟩ := ConRon.Refine.bind_eq_ok_iff.mp hrun
          obtain rfl := (Result.ok_injective hrun).symm
          simpa using simEnv_of_lsr (Lockstep.byte_op_env_fail_ls (c := c) hrel2 hinv2) hfe2 hr1

/-- **`check_of_list_gate` ⊑ `checkOfListGate`**: at `String.ofList` or `Char.ofNat`,
the reads at the environment with the definition pushed, then the gate at the
environment without it; any other name passes.  `hname`: the caller passes the
definition's own name. -/
theorem check_of_list_gate_refines {pers st lst} {rf lf}
    {mode : kernel.env.CheckMode} {pins : alloc.vec.Vec arena.nat_op_pin_set.INatOpPinSet}
    {ci : arena.env.IConstantInfo} {c : arena.handle.NIdx} {o}
    (hrel : AStateRel₀ pers st lst) (hinv : AStateInv pers st)
    (hfe : IFEnvRel pers rf lf) (hfinv : IFEnvInv rf)
    (hname : absNIdx c = (absIConstantInfo ci).name)
    (hrun : arena.decl_check.check_of_list_gate pers st mode pins rf ci c = ok o) :
    SimEnv pers lst o
      (checkOfListGate (ConRon.Refine.absMode mode) (absINatOpPinSetL pins) lf
        (absIConstantInfo ci) (absNIdx c)) := by
  have hfeI : IFEnvRelI pers rf lf := ⟨hfe, hfinv⟩
  rw [arena.decl_check.check_of_list_gate] at hrun
  unfold checkOfListGate
  obtain ⟨r, hr, hrun⟩ := ConRon.Refine.bind_eq_ok_iff.mp hrun
  have hG := Lockstep.of_list_gate_names_ls hrel hinv r hr
  cases r with
  | Err e =>
    obtain rfl := (Result.ok_injective hrun).symm
    simp only [SimEnv]
    rw [StateT.run_bind]; exact AErrSim.bind hG _
  | Ok gs =>
    obtain ⟨b0, lst1, hx1, hb0, hrel1, hinv1⟩ := hG
    refine simEnv_bind_ok hx1 ?_
    obtain ⟨bc, hbc, hrun⟩ := ConRon.Refine.bind_eq_ok_iff.mp hrun
    have hbcv := Lockstep.nidx_vec_contains_spec gs c bc hbc
    subst hb0
    cases bc with
    | false =>
      rw [ite_eq_right Bool.false_ne_true] at hrun
      obtain rfl := (Result.ok_injective hrun).symm
      rw [← hbcv]
      exact ⟨lf, lst1, rfl, hfeI, hrel1, hinv1⟩
    | true =>
      rw [ite_eq_left rfl] at hrun
      rw [← hbcv]
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨r1, hr1, hrun⟩ := ConRon.Refine.bind_eq_ok_iff.mp hrun
      have hP := Lockstep.PB.pin_string_of_list_ls hrel1 hinv1 r1 hr1
      cases r1 with
      | Err e =>
        obtain rfl := (Result.ok_injective hrun).symm
        simp only [SimEnv]
        rw [StateT.run_bind]; exact AErrSim.bind hP _
      | Ok sl =>
        obtain ⟨sl', lst2, hx2, hsl, hrel2, hinv2⟩ := hP
        refine simEnv_bind_ok hx2 ?_
        subst hsl
        obtain ⟨bo, hbo, hrun⟩ := ConRon.Refine.bind_eq_ok_iff.mp hrun
        have hbov := nidx_eq2_abs_decide hbo
        obtain ⟨ii, hii, hrun⟩ := ConRon.Refine.bind_eq_ok_iff.mp hrun
        have hdup := i_constant_info_dup_abs hii
        obtain ⟨⟨prev, fe1⟩, h1, hrun⟩ := ConRon.Refine.bind_eq_ok_iff.mp hrun
        have hfe1 := (ifenv_push_temp_refines hfeI h1).1
        rw [hdup] at hfe1
        obtain ⟨⟨at2, st1⟩, h2, hrun⟩ := ConRon.Refine.bind_eq_ok_iff.mp hrun
        have hS := Lockstep.LS.toSim₀ (Lockstep.check_of_list_gate_at_fe2_ls (c := c)
          (isOfList := bo) hrel2 hinv2 hfe1) h2
        obtain ⟨fe2, h3, hrun⟩ := ConRon.Refine.bind_eq_ok_iff.mp hrun
        have hfe2p := ifenv_pop_temp_refines hfeI (by rw [hdup]; exact hname) h1 h3
        rw [hdup] at hfe2p
        obtain ⟨fe3, h3f, hrun⟩ := ConRon.Refine.bind_eq_ok_iff.mp hrun
        have hfe2 := ifenv_set_flags_refines hfe2p hfe h3f
        have hbo' : (absNIdx c == absNIdx sl) = bo := by
          rw [hbov]; exact beq_eq_decide _ _
        rw [hbo']
        cases at2 with
        | Err e =>
          obtain rfl := (Result.ok_injective hrun).symm
          simp only [SimEnv]
          rw [StateT.run_bind]; exact AErrSim.bind hS _
        | Ok p =>
          obtain ⟨ok2, value2⟩ := p
          obtain ⟨lst3, hx3, hrel3, hinv3⟩ := hS.apply
          refine simEnv_bind_ok hx3 ?_
          obtain ⟨⟨r2, st2⟩, h4, hrun⟩ := ConRon.Refine.bind_eq_ok_iff.mp hrun
          obtain rfl := (Result.ok_injective hrun).symm
          simpa using simEnv_of_ls (Lockstep.check_of_list_gate_at_ls (mode := mode)
            (pins := pins) (c := c) (isOfList := bo) (ok2 := ok2) (value2 := value2)
            hrel3 hinv3 hfe2) hfe2 h4

end ConRon.Refine2
