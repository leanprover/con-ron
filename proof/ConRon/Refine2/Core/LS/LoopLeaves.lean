/-
# `ConRon.Refine2.Core.LS.LoopLeaves` — specialised recursors: read, unfolded, looked for

Theorem 2 of `arena::loop_spec`, first part: open values, the constants of the specialised recursors,
`unspec` (a term leaves the loop) and the induction hypotheses that an ι step records.
-/
import ConRon.Refine2.Core.LS.LoopTables
import ConRon.Refine2.Core.LS.Leaves
import ConRon.Refine2.Core.LS.Shapes

-- the Core regions' `lockstep_simp` rules (scoped, task #97-P5-Core round 5)
open scoped ConRon.Refine2.Lockstep.CoreLSReg ConRon.Refine2.Lockstep.PA1.CoreLSReg

open Aeneas Aeneas.Std Result
open ConRon.Generated

attribute [-grind] U32.bv_eq_imp_eq UScalar.val_eq_imp

namespace ConRon.Refine2.Lockstep

open ConRon.Arena ConRon.Refine2 ConRon.Refine2.Lockstep.PA2

theorem store_run_bind' {α β : Type} (m : AM α) (k : α → AM β) (lst : AState) :
    ((m >>= k)).run lst = (m.run lst) >>= fun p => (k p.1).run p.2 := rfl

/-- The Rust's position of a stored count. -/
theorem clamp_to_val {n : Std.U64} {m r : Std.Usize} (h : arena.loop_spec.clamp_to n m = ok r) :
    r.val = clampTo n.val m.val := by
  rw [arena.loop_spec.clamp_to] at h
  obtain ⟨i, hi, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
  have hiv : i.val = m.val := by rw [← Result.ok_injective hi, usize_cast_u64_val']
  unfold clampTo
  by_cases hlt : n < i
  · rw [ite_eq_left hlt] at h
    have : n.val < m.val := by rw [← hiv]; exact hlt
    rw [ite_eq_left this, ← Result.ok_injective h]
    exact u64_cast_usize_val' (by scalar_tac) this
  · rw [ite_eq_right hlt] at h
    have : ¬ n.val < m.val := by rw [← hiv]; exact hlt
    rw [ite_eq_right this, ← Result.ok_injective h]

/-- A count's position in a vector, in the twin's normal form. -/
@[lockstep] theorem clamp_to_len_ls {α : Type} (n : Std.U64) (v : alloc.vec.Vec α) :
    LSP (arena.loop_spec.clamp_to n (alloc.vec.Vec.len v))
      (fun r => TwinEq (clampTo n.val v.val.length) (absSz r)) := by
  intro r h
  have := clamp_to_val h
  simp only [alloc.vec.Vec.len] at this
  have h1 : r.val = clampTo n.val v.val.length := by simpa using this
  exact h1.symm

section Open

attribute [local lockstep_simp] absEIdxArr ExprOps.absEIdxL List.size_toArray
  List.length_map List.getElem_toArray List.getElem_map

@[lockstep] theorem is_open_ls {pers st lst} (hrel : AStateRel₀ pers st lst)
    (hinv : AStateInv pers st) (e : arena.handle.EIdx) :
    LS pers (fun a b => b = a) (arena.loop_spec.is_open pers st e) lst (isOpen (absEIdx e)) := by
  rw [arena.loop_spec.is_open, isOpen]
  lockstep

theorem any_open_aux (n : Nat) : ∀ {pers st lst} (args : alloc.vec.Vec arena.handle.EIdx)
    (i : Std.Usize), args.val.length - i.val = n → AStateRel₀ pers st lst → AStateInv pers st →
    LS pers (fun a b => b = a) (arena.loop_spec.any_open pers st args i) lst
      (anyOpen (absEIdxArr args) (absSz i)) := by
  induction n with
  | zero =>
    intro pers st lst args i hn hrel hinv
    rw [arena.loop_spec.any_open, anyOpen]
    rw [dite_eq_right (by simp [absEIdxArr, absSz]; omega), ite_eq_left (by scalar_tac)]
    lockstep
  | succ n ih =>
    intro pers st lst args i hn hrel hinv
    rw [arena.loop_spec.any_open, anyOpen]
    rw [dite_eq_left (by simp [absEIdxArr, absSz]; omega), ite_eq_right (by scalar_tac)]
    lockstep

@[lockstep] theorem any_open_ls {pers st lst} (hrel : AStateRel₀ pers st lst)
    (hinv : AStateInv pers st) (args : alloc.vec.Vec arena.handle.EIdx) (i : Std.Usize) :
    LS pers (fun a b => b = a) (arena.loop_spec.any_open pers st args i) lst
      (anyOpen (absEIdxArr args) (absSz i)) := any_open_aux _ args i rfl hrel hinv

end Open

theorem eidx_copy_upto_new {args r : alloc.vec.Vec arena.handle.EIdx} {i s : Std.Usize}
    (h : arena.expr_ops.eidx_copy_upto args i s (alloc.vec.Vec.new arena.handle.EIdx) = ok r) :
    absEIdxArr r = eidxCopyUpto (absEIdxArr args) (absSz i) (absSz s) #[] := by
  have h1 := ExprOps.eidx_copy_upto_refines h
  apply Array.ext'
  simpa [ExprOps.absEIdxArr, ExprOps.absEIdxL, absEIdxArr, alloc.vec.Vec.new] using h1.symm

@[lockstep] theorem eidx_copy_upto_new_ls (args : alloc.vec.Vec arena.handle.EIdx) (i s : Std.Usize) :
    LSP (arena.expr_ops.eidx_copy_upto args i s (alloc.vec.Vec.new arena.handle.EIdx))
      (fun r => TwinEq (eidxCopyUpto (absEIdxArr args) (absSz i) (absSz s) #[]) (absEIdxArr r)) :=
  fun _ h => (eidx_copy_upto_new h).symm

@[lockstep] theorem inst_rev_range_at_ls {pers st lst} (hrel : AStateRel₀ pers st lst)
    (hinv : AStateInv pers st) (opn : Bool) (t : arena.handle.EIdx)
    (args : alloc.vec.Vec arena.handle.EIdx) (s i : Std.Usize) :
    LS pers (fun a b => b = absEIdx a) (arena.loop_spec.inst_rev_range_at pers st opn t args s i) lst
      (instRevRangeAt opn (absEIdx t) (absEIdxArr args) (absSz s) (absSz i)) := by
  rw [arena.loop_spec.inst_rev_range_at, instRevRangeAt]
  cases opn <;> simp only [Bool.false_eq_true, ite_true, ite_false] <;> lockstep

section Range

attribute [local lockstep_simp] absEIdxArr ExprOps.absEIdxL List.size_toArray
  List.length_map List.getElem_toArray List.getElem_map

theorem mk_app_range_aux (n : Nat) : ∀ {pers st lst} (f : arena.handle.EIdx)
    (args : alloc.vec.Vec arena.handle.EIdx) (i j : Std.Usize), j.val - i.val = n →
    AStateRel₀ pers st lst → AStateInv pers st →
    LS pers (fun a b => b = absEIdx a) (arena.loop_spec.mk_app_range pers st f args i j) lst
      (mkAppRange (absEIdx f) (absEIdxArr args) (absSz i) (absSz j)) := by
  induction n with
  | zero =>
    intro pers st lst f args i j hn hrel hinv
    rw [arena.loop_spec.mk_app_range, mkAppRange]
    rw [dite_eq_right (by simp [absEIdxArr, absSz]; omega), ite_eq_right (by scalar_tac)]
    lockstep
  | succ n ih =>
    intro pers st lst f args i j hn hrel hinv
    rw [arena.loop_spec.mk_app_range, mkAppRange]
    rw [ite_eq_left (by scalar_tac)]
    by_cases hi : i.val < args.val.length
    · rw [dite_eq_left (by simp [absEIdxArr, absSz]; omega)]
      lockstep
    · rw [dite_eq_right (by simp [absEIdxArr, absSz]; omega)]
      lockstep

@[lockstep] theorem mk_app_range_ls {pers st lst} (hrel : AStateRel₀ pers st lst)
    (hinv : AStateInv pers st) (f : arena.handle.EIdx)
    (args : alloc.vec.Vec arena.handle.EIdx) (i j : Std.Usize) :
    LS pers (fun a b => b = absEIdx a) (arena.loop_spec.mk_app_range pers st f args i j) lst
      (mkAppRange (absEIdx f) (absEIdxArr args) (absSz i) (absSz j)) :=
  mk_app_range_aux _ f args i j rfl hrel hinv

end Range

/-! ## The constants of the specialised recursors -/

theorem spec_base_abs : absU arena.loop_spec.SPEC_BASE = specBase := by
  rw [arena.loop_spec.SPEC_BASE, specBase]; rfl

section Const

@[lockstep] theorem spec_const_ls {pers st lst} (hrel : AStateRel₀ pers st lst)
    (hinv : AStateInv pers st) (i : Std.U64) :
    LS pers (fun a b => b = absEIdx a) (arena.loop_spec.spec_const pers st i) lst
      (specConst (absU i)) := by
  rw [arena.loop_spec.spec_const, specConst, ← spec_base_abs]
  lockstep

@[lockstep] theorem spec_num_ls {pers st lst} (hrel : AStateRel₀ pers st lst)
    (hinv : AStateInv pers st) (e : arena.handle.EIdx) :
    LSR pers (fun a b => b = Option.map absU a) (arena.loop_spec.spec_num pers st e) st lst
      (specNum? (absEIdx e)) := by
  apply LSR.of_LS
  rw [arena.loop_spec.spec_num, specNum?, ← spec_base_abs]
  lockstep

@[lockstep] theorem mentions_spec_ls {pers st lst} (hrel : AStateRel₀ pers st lst)
    (hinv : AStateInv pers st) (e : arena.handle.EIdx) :
    LSV pers (fun a b => b = a) (arena.loop_spec.mentions_spec pers st e) st lst
      (mentionsSpec (absEIdx e)) := by
  intro o hrun
  rw [arena.loop_spec.mentions_spec] at hrun
  obtain ⟨d, hd, hrun⟩ := ConRon.Refine.bind_eq_ok_iff.mp hrun
  obtain ⟨i, hi, hrun⟩ := ConRon.Refine.bind_eq_ok_iff.mp hrun
  obtain ⟨i1, hi1, hrun⟩ := ConRon.Refine.bind_eq_ok_iff.mp hrun
  obtain ⟨w, lst1, hx, hw, hrel1, hinv1⟩ := derived_e_ls hrel hinv e d hd
  refine ⟨(ConLeche.fvarOfData w).toNat == ConLeche.satRange, lst1, ?_, ?_, hrel1, hinv1⟩
  · show (derivedE (absEIdx e) >>= fun der => pure _).run lst = _
    rw [store_run_bind', hx]; rfl
  · have h1 := ConRon.Refine.Expr.fvar_of_data_val hi
    have h2 := sat_range_spec i1 hi1
    rw [← Result.ok_injective hrun, hw.2.1, ← h1, ← h2]
    show (i.val == i1.val) = decide (i = i1)
    rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff]
    exact ⟨fun h => UScalar.eq_of_val_eq h, fun h => congrArg _ h⟩

@[lockstep] theorem spec_head_ls {pers st lst} (hrel : AStateRel₀ pers st lst)
    (hinv : AStateInv pers st) (e : arena.handle.EIdx) :
    LSR pers (fun a b => b = Option.map (fun p => (absU p.1, absSpecRec p.2)) a)
      (arena.loop_spec.spec_head pers st e) st lst (specHead (absEIdx e)) := by
  apply LSR.of_LS
  rw [arena.loop_spec.spec_head, specHead]
  lockstep

end Const

/-! ## Unfolding one -/

theorem major_pos_abs {sr : arena.core_state.SpecRec} {i : Std.U64}
    (h : arena.loop_spec.major_pos sr = ok i) : absU i = (absSpecRec sr).majorPos := by
  rw [arena.loop_spec.major_pos] at h
  obtain ⟨j, hj, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
  have h1 := sub_nat_spec _ _ j hj
  have h2 := ConRon.Refine.Nat.uadd_val h
  simp only [absU, ISpecRec.majorPos, absSpecRec, h2, h1]

@[lockstep] theorem major_pos_ls (sr : arena.core_state.SpecRec) :
    LSP (arena.loop_spec.major_pos sr) (fun i => TwinEq (absSpecRec sr).majorPos (absU i)) :=
  fun _ h => (major_pos_abs h).symm

/-- The projections of a specialised recursor, from the cursor on. -/
def absProjsFrom (ps : alloc.vec.Vec (arena.handle.NIdx × Std.U64)) (i : Std.Usize) :
    List (NIdx × Nat) := (ps.val.drop i.val).map fun p => (absNIdx p.1, absU p.2)

theorem mk_projs_aux (n : Nat) : ∀ {pers st lst} (e : arena.handle.EIdx)
    (ps : alloc.vec.Vec (arena.handle.NIdx × Std.U64)) (i : Std.Usize), ps.val.length - i.val = n →
    AStateRel₀ pers st lst → AStateInv pers st →
    LS pers (fun a b => b = absEIdx a) (arena.loop_spec.mk_projs pers st e ps i) lst
      (mkProjs (absEIdx e) (absProjsFrom ps i)) := by
  induction n with
  | zero =>
    intro pers st lst e ps i hn hrel hinv
    rw [arena.loop_spec.mk_projs, absProjsFrom, List.drop_eq_nil_of_le (by omega), List.map_nil,
      mkProjs, ite_eq_left (by scalar_tac)]
    lockstep
  | succ n ih =>
    intro pers st lst e ps i hn hrel hinv
    have hi : i.val < ps.val.length := by omega
    rw [arena.loop_spec.mk_projs, absProjsFrom, List.drop_eq_getElem_cons hi, List.map_cons,
      mkProjs, ite_eq_right (by scalar_tac)]
    refine LS.bind_eq fun p hp => ?_
    obtain ⟨_, hx⟩ := ExprOps.vecIndexAt hp
    rw [hx]
    obtain ⟨sn, j⟩ := p
    have hrec : ∀ i3 : Std.Usize, i3.val = i.val + 1 →
        List.map (fun p : arena.handle.NIdx × Std.U64 => (absNIdx p.1, absU p.2)) (List.drop (i.val + 1) ps.val) =
        absProjsFrom ps i3 := fun i3 h => by rw [absProjsFrom, h]
    simp only [uncurry_apply_proj]
    lockstep
    exact hrec a (by simpa using hP) ▸ ih _ ps a (by simp at hP; omega) hrel hinv

/-! The fields of a record's abstraction, which stays folded. -/
section Fields
variable (sr : arena.core_state.SpecRec)
@[lockstep_simp] theorem absSpecRec_recN : (absSpecRec sr).recN = absNIdx sr.rec_n := rfl
@[lockstep_simp] theorem absSpecRec_us : (absSpecRec sr).us = absLsIdx sr.us := rfl
@[lockstep_simp] theorem absSpecRec_k : (absSpecRec sr).k = absU sr.k := rfl
@[lockstep_simp] theorem absSpecRec_pre : (absSpecRec sr).pre = absEIdxArr sr.pre := rfl
@[lockstep_simp] theorem absSpecRec_out : (absSpecRec sr).out = absEIdx sr.out := rfl
@[lockstep_simp] theorem absSpecRec_mI : (absSpecRec sr).mI = absU sr.m_i := rfl
@[lockstep_simp] theorem absSpecRec_rP : (absSpecRec sr).rP = absU sr.r_p := rfl
@[lockstep_simp] theorem absSpecRec_isK : (absSpecRec sr).isK = sr.is_k := rfl
@[lockstep_simp] theorem absSpecRec_rules :
    (absSpecRec sr).rules = List.map absIRecRule sr.rules.val := rfl
@[lockstep_simp] theorem absSpecRec_nP : (absSpecRec sr).nP = absU sr.n_p := rfl
@[lockstep_simp] theorem absSpecRec_isNat : (absSpecRec sr).isNat = sr.is_nat := rfl
@[lockstep_simp] theorem absSpecRec_projs :
    (absSpecRec sr).projs = absProjsFrom sr.projs 0#usize := rfl
@[lockstep_simp] theorem absSpecRec_root : (absSpecRec sr).root = absU sr.root := rfl
end Fields

@[lockstep] theorem spec_deref_ls (x : alloc.sync.Arc arena.core_state.SpecRec) :
    LSP (alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref alloc.alloc.Global x) (fun r => r = x) :=
  fun _ h => (Result.ok_injective h).symm

@[lockstep] theorem mk_projs_ls {pers st lst} (hrel : AStateRel₀ pers st lst)
    (hinv : AStateInv pers st) (e : arena.handle.EIdx)
    (ps : alloc.vec.Vec (arena.handle.NIdx × Std.U64)) (i : Std.Usize) :
    LS pers (fun a b => b = absEIdx a) (arena.loop_spec.mk_projs pers st e ps i) lst
      (mkProjs (absEIdx e) (absProjsFrom ps i)) := mk_projs_aux _ e ps i rfl hrel hinv

@[lockstep] theorem spec_unfold_head_ls {pers st lst} (hrel : AStateRel₀ pers st lst)
    (hinv : AStateInv pers st) (sr : arena.core_state.SpecRec)
    (args : alloc.vec.Vec arena.handle.EIdx) :
    LS pers (fun a b => b = absEIdx a) (arena.loop_spec.spec_unfold_head pers st sr args) lst
      (specUnfoldHead (absSpecRec sr) (absEIdxArr args)) := by
  rw [arena.loop_spec.spec_unfold_head, specUnfoldHead]
  lockstep

@[lockstep] theorem spec_unfold_ls {pers st lst} (hrel : AStateRel₀ pers st lst)
    (hinv : AStateInv pers st) (sr : arena.core_state.SpecRec)
    (args : alloc.vec.Vec arena.handle.EIdx) :
    LS pers (fun a b => b = absEIdx a) (arena.loop_spec.spec_unfold pers st sr args) lst
      (specUnfold (absSpecRec sr) (absEIdxArr args)) := by
  rw [arena.loop_spec.spec_unfold, specUnfold]
  lockstep
  -- glue: the major premise's successor, a sum on the twin's side
  rename_i j _ i hsum m h1
  have hs2 : i.val = j.val + 1 := by simpa using hsum
  have h2 : clampTo i.val args.val.length = absSz m := h1
  rw [hs2] at h2
  rw [h2]
  lockstep

section Rev

attribute [local lockstep_simp] absEIdxArr ExprOps.absEIdxL List.size_toArray
  List.length_map List.getElem_toArray List.getElem_map

theorem mk_app_rev_aux (m : Nat) : ∀ {pers st lst} (f : arena.handle.EIdx)
    (args : alloc.vec.Vec arena.handle.EIdx) (n : Std.Usize), n.val = m →
    AStateRel₀ pers st lst → AStateInv pers st →
    LS pers (fun a b => b = absEIdx a) (arena.loop_spec.mk_app_rev pers st f args n) lst
      (mkAppRev (absEIdx f) (absEIdxArr args) m) := by
  induction m with
  | zero =>
    intro pers st lst f args n hn hrel hinv
    rw [arena.loop_spec.mk_app_rev, mkAppRev, ite_eq_left (by scalar_tac)]
    lockstep
  | succ m ih =>
    intro pers st lst f args n hn hrel hinv
    rw [arena.loop_spec.mk_app_rev, mkAppRev, ite_eq_right (by scalar_tac)]
    by_cases hi : m < args.val.length
    · rw [dite_eq_left (by simp [absEIdxArr]; omega)]
      lockstep
    · rw [dite_eq_right (by simp [absEIdxArr]; omega)]
      lockstep

@[lockstep] theorem mk_app_rev_ls {pers st lst} (hrel : AStateRel₀ pers st lst)
    (hinv : AStateInv pers st) (f : arena.handle.EIdx) (args : alloc.vec.Vec arena.handle.EIdx)
    (n : Std.Usize) :
    LS pers (fun a b => b = absEIdx a) (arena.loop_spec.mk_app_rev pers st f args n) lst
      (mkAppRev (absEIdx f) (absEIdxArr args) (absSz n)) := mk_app_rev_aux _ f args n rfl hrel hinv

@[lockstep] theorem unspec_spine_ls {pers st lst} (hrel : AStateRel₀ pers st lst)
    (hinv : AStateInv pers st) (e : arena.handle.EIdx) (r : Option arena.handle.EIdx)
    (args : alloc.vec.Vec arena.handle.EIdx) (chg : Bool) :
    LS pers (fun a b => b = Option.map absEIdx a)
      (arena.loop_spec.unspec_spine pers st e r args chg) lst
      (unspecSpine (absEIdx e) (Option.map absEIdx r) (absEIdxArr args) chg) := by
  rw [arena.loop_spec.unspec_spine.eq_def, unspecSpine.eq_def]
  cases r <;> lockstep

@[lockstep] theorem or_self_ls (r : Option arena.handle.EIdx) (e : arena.handle.EIdx) :
    LSP (arena.loop_spec.or_self r e)
      (fun x => TwinEq (orSelf (Option.map absEIdx r) (absEIdx e)) (absEIdx x)) := by
  intro x h
  rw [arena.loop_spec.or_self.eq_def] at h
  cases r with
  | none => simp only [] at h; rw [dupId_eidx _ _ h]; rfl
  | some y => simp only [] at h; rw [dupId_eidx _ _ h]; rfl

@[lockstep] theorem opt_is_none_ls (r : Option arena.handle.EIdx) :
    LSP (arena.loop_spec.opt_is_none r) (fun b => TwinEq (Option.map absEIdx r).isNone b) := by
  intro x h
  rw [arena.loop_spec.opt_is_none.eq_def] at h
  cases r <;> (cases Result.ok_injective h; rfl)

theorem eidx_rev_upto_aux (m : Nat) : ∀ (args : alloc.vec.Vec arena.handle.EIdx) (n : Std.Usize)
    (out r : alloc.vec.Vec arena.handle.EIdx), n.val = m →
    arena.loop_spec.eidx_rev_upto args n out = ok r →
    eidxRevUpto (absEIdxArr args) m (absEIdxArr out) = absEIdxArr r := by
  induction m with
  | zero =>
    intro args n out r hn h
    rw [arena.loop_spec.eidx_rev_upto, ite_eq_left (by scalar_tac)] at h
    cases Result.ok_injective h; rfl
  | succ m ih =>
    intro args n out r hn h
    rw [arena.loop_spec.eidx_rev_upto, ite_eq_right (by scalar_tac)] at h
    obtain ⟨i, hi, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
    have hiv : i.val = m := by have := (ConRon.Refine.Nat.usub_val hi).2; simp at this; omega
    rw [eidxRevUpto]
    simp only at h
    by_cases hlt : m < args.val.length
    · rw [ite_eq_left (by scalar_tac)] at h
      rw [dite_eq_left (by simpa [absEIdxArr] using hlt)]
      obtain ⟨e, he, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
      obtain ⟨e1, he1, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
      obtain ⟨out1, ho, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
      rw [← ih args i out1 r hiv h]
      obtain ⟨_, hx⟩ := ExprOps.vecIndexAt he
      have hv := ConRon.Refine.vec_push_val ho
      rw [dupId_eidx _ _ he1] at hv
      congr 1
      subst hiv
      simp [absEIdxArr, hv, hx]
    · rw [ite_eq_right (by scalar_tac)] at h
      rw [dite_eq_right (by simpa [absEIdxArr] using hlt)]
      cases Result.ok_injective h; rfl

@[lockstep] theorem eidx_rev_upto_ls (args : alloc.vec.Vec arena.handle.EIdx) (n : Std.Usize) :
    LSP (arena.loop_spec.eidx_rev_upto args n (alloc.vec.Vec.new arena.handle.EIdx))
      (fun r => TwinEq (eidxRevUpto (absEIdxArr args) (absSz n) #[]) (absEIdxArr r)) :=
  fun r h => eidx_rev_upto_aux _ args n _ r rfl h

@[lockstep] theorem unspec_fvar_ls {pers st lst} (hrel : AStateRel₀ pers st lst)
    (hinv : AStateInv pers st) (e : arena.handle.EIdx)
    (args : alloc.vec.Vec arena.handle.EIdx) (chg : Bool) :
    LS pers (fun a b => b = Option.map absEIdx a)
      (arena.loop_spec.unspec_fvar pers st e args chg) lst
      (unspecFVar (absEIdx e) (absEIdxArr args) chg) := by
  rw [arena.loop_spec.unspec_fvar, unspecFVar]
  lockstep

@[lockstep] theorem record_out_ls {pers st lst} (hrel : AStateRel₀ pers st lst)
    (hinv : AStateInv pers st) (e : arena.handle.EIdx) (r : Option arena.handle.EIdx) :
    LSW pers (arena.loop_spec.record_out st e r) lst
      (recordOut (absEIdx e) (Option.map absEIdx r)) := by
  intro st' h
  rw [arena.loop_spec.record_out] at h
  obtain ⟨st1, h1, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
  obtain ⟨b, lst1, hx1, -, hrel1, hinv1⟩ := out_c_set_ls hrel hinv e r st1 h1
  unfold recordOut
  rw [store_run_bind', hx1]
  cases r with
  | none => cases Result.ok_injective h; exact ⟨(), lst1, rfl, trivial, hrel1, hinv1⟩
  | some x => exact in_c_set_ls hrel1 hinv1 x e st' h

end Rev

/-- The three walks of `unspec`, at a fuel. -/
structure UnspecLS (n : Nat) : Prop where
  go : ∀ {pers st lst} (fuel : Std.U64) (e : arena.handle.EIdx)
    (args : alloc.vec.Vec arena.handle.EIdx) (chg : Bool), fuel.val = n →
    AStateRel₀ pers st lst → AStateInv pers st →
    LS pers (fun a b => b = Option.map absEIdx a)
      (arena.loop_spec.unspec_go pers st fuel e args chg) lst
      (unspecGo n (absEIdx e) (absEIdxArr args) chg)
  app : ∀ {pers st lst} (fuel : Std.U64) (e : arena.handle.EIdx)
    (args : alloc.vec.Vec arena.handle.EIdx) (chg : Bool), fuel.val = n →
    AStateRel₀ pers st lst → AStateInv pers st →
    LS pers (fun a b => b = Option.map absEIdx a)
      (arena.loop_spec.unspec_app pers st fuel e args chg) lst
      (unspecApp n (absEIdx e) (absEIdxArr args) chg)
  node : ∀ {pers st lst} (fuel : Std.U64) (e : arena.handle.EIdx), fuel.val = n →
    AStateRel₀ pers st lst → AStateInv pers st →
    LS pers (fun a b => b = Option.map absEIdx a)
      (arena.loop_spec.unspec_node pers st fuel e) lst (unspecNode n (absEIdx e))

theorem unspec_all (n : Nat) : UnspecLS n := by
  induction n with
  | zero =>
    constructor
    · intro pers st lst fuel e args chg hn hrel hinv
      rw [arena.loop_spec.unspec_go, unspecGo, ite_eq_left (by scalar_tac)]
      lockstep
    · intro pers st lst fuel e args chg hn hrel hinv
      rw [arena.loop_spec.unspec_app, unspecApp, ite_eq_left (by scalar_tac)]
      lockstep
    · intro pers st lst fuel e hn hrel hinv
      rw [arena.loop_spec.unspec_node, unspecNode, ite_eq_left (by scalar_tac)]
      lockstep
  | succ n ih =>
    obtain ⟨ih1, ih2, ih3⟩ := ih
    constructor
    · intro pers st lst fuel e args chg hn hrel hinv
      rw [arena.loop_spec.unspec_go, unspecGo, ite_eq_right (by scalar_tac)]
      lockstep
    · intro pers st lst fuel e args chg hn hrel hinv
      rw [arena.loop_spec.unspec_app, unspecApp, ite_eq_right (by scalar_tac)]
      lockstep
    · intro pers st lst fuel e hn hrel hinv
      rw [arena.loop_spec.unspec_node, unspecNode, ite_eq_right (by scalar_tac)]
      lockstep

@[lockstep] theorem unspec_go_ls {pers st lst} (hrel : AStateRel₀ pers st lst)
    (hinv : AStateInv pers st) (fuel : Std.U64) (e : arena.handle.EIdx)
    (args : alloc.vec.Vec arena.handle.EIdx) (chg : Bool) :
    LS pers (fun a b => b = Option.map absEIdx a)
      (arena.loop_spec.unspec_go pers st fuel e args chg) lst
      (unspecGo (absU fuel) (absEIdx e) (absEIdxArr args) chg) :=
  (unspec_all _).go fuel e args chg rfl hrel hinv

@[lockstep] theorem unspec_ls {pers st lst} (hrel : AStateRel₀ pers st lst)
    (hinv : AStateInv pers st) (e : arena.handle.EIdx) :
    LS pers (fun a b => b = absEIdx a) (arena.loop_spec.unspec pers st e) lst
      (unspec (absEIdx e)) := by
  rw [arena.loop_spec.unspec, unspec]
  lockstep

@[lockstep] theorem enter_loop_ls {pers st lst} (hrel : AStateRel₀ pers st lst)
    (hinv : AStateInv pers st) (e : arena.handle.EIdx) :
    LSV pers (fun a b => b = absEIdx a) (arena.loop_spec.enter_loop st e) st lst
      (enterLoop (absEIdx e)) := by
  intro x h
  rw [arena.loop_spec.enter_loop] at h
  obtain ⟨o, ho, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
  obtain ⟨b, lst1, hx1, rfl, hrel1, hinv1⟩ := in_c_probe_ls hrel hinv e o ho
  unfold enterLoop
  rw [store_run_bind', hx1]
  cases o with
  | none => simp only [] at h; rw [dupId_eidx _ _ h]; exact ⟨_, lst1, rfl, rfl, hrel1, hinv1⟩
  | some y => cases Result.ok_injective h; exact ⟨_, lst1, rfl, rfl, hrel1, hinv1⟩

/-! ## The induction hypotheses -/

@[lockstep] theorem mark_hyp_ls {pers st lst} (hrel : AStateRel₀ pers st lst)
    (hinv : AStateInv pers st) (c cj : arena.handle.NIdx) (a : arena.handle.EIdx) :
    LS pers (fun _ _ => True) (arena.loop_spec.mark_hyp pers st c cj a) lst
      (markHyp (absNIdx c) (absNIdx cj) (absEIdx a)) := by
  rw [arena.loop_spec.mark_hyp, markHyp]
  lockstep

theorem mark_hyps_go_aux (n : Nat) : ∀ {pers st lst} (c cj : arena.handle.NIdx) (fuel : Std.U64)
    (e : arena.handle.EIdx), fuel.val = n → AStateRel₀ pers st lst → AStateInv pers st →
    LS pers (fun _ _ => True) (arena.loop_spec.mark_hyps_go pers st c cj fuel e) lst
      (markHypsGo (absNIdx c) (absNIdx cj) n (absEIdx e)) := by
  induction n with
  | zero =>
    intro pers st lst c cj fuel e hn hrel hinv
    rw [arena.loop_spec.mark_hyps_go, markHypsGo, ite_eq_left (by scalar_tac)]
    lockstep
  | succ n ih =>
    intro pers st lst c cj fuel e hn hrel hinv
    rw [arena.loop_spec.mark_hyps_go, markHypsGo, ite_eq_right (by scalar_tac)]
    lockstep

@[lockstep] theorem mark_hyps_go_ls {pers st lst} (hrel : AStateRel₀ pers st lst)
    (hinv : AStateInv pers st) (c cj : arena.handle.NIdx) (fuel : Std.U64) (e : arena.handle.EIdx) :
    LS pers (fun _ _ => True) (arena.loop_spec.mark_hyps_go pers st c cj fuel e) lst
      (markHypsGo (absNIdx c) (absNIdx cj) (absU fuel) (absEIdx e)) :=
  mark_hyps_go_aux _ c cj fuel e rfl hrel hinv

@[lockstep] theorem mark_hyps_ls {pers st lst} (hrel : AStateRel₀ pers st lst)
    (hinv : AStateInv pers st) (c cj : arena.handle.NIdx) (e : arena.handle.EIdx) :
    LS pers (fun _ _ => True) (arena.loop_spec.mark_hyps pers st c cj e) lst
      (markHyps (absNIdx c) (absNIdx cj) (absEIdx e)) := by
  rw [arena.loop_spec.mark_hyps, markHyps]
  refine LS.twin_get_bind ?_
  rw [hrel.pins.loopPartialEval]
  cases st.pins.loop_partial_eval <;> simp only [Bool.false_eq_true, ite_true, ite_false] <;> lockstep

end ConRon.Refine2.Lockstep
