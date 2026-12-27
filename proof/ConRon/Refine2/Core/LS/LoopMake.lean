/-
# `ConRon.Refine2.Core.LS.LoopMake` — specialised recursors, made

Theorem 2 of `arena::loop_spec`, second part: the recursor at a prefix (`get_spec`), projected
(`get_proj_spec`), its rule before normalisation, and the λs around a body.
-/
import ConRon.Refine2.Core.LS.LoopAnswer
import ConRon.Refine2.Core.LS.Iota
import ConRon.Refine2.Core.LS.WhnfCore

-- the Core regions' `lockstep_simp` rules (scoped, task #97-P5-Core round 5)
open scoped ConRon.Refine2.Lockstep.CoreLSReg ConRon.Refine2.Lockstep.PA1.CoreLSReg ConRon.Refine2.Lockstep.PB.CoreLSReg ConRon.Refine2.Lockstep.PC1.CoreLSReg ConRon.Refine2.Lockstep.PC2.CoreLSReg

open Aeneas Aeneas.Std Result
open ConRon.Generated

attribute [-grind] U32.bv_eq_imp_eq UScalar.val_eq_imp

namespace ConRon.Refine2.Lockstep

open ConRon.Arena ConRon.Refine2

/-! ## The prefix, over its variables -/

/-- A vector of words, as the twin's list. -/
def absUL (v : alloc.vec.Vec Std.U64) : List Nat := v.val.map absU

section Arr

attribute [local lockstep_simp] absEIdxArr ExprOps.absEIdxL List.size_toArray
  List.length_map List.getElem_toArray List.getElem_map

theorem max_bvar_aux (m : Nat) : ∀ {pers st lst} (pre : alloc.vec.Vec arena.handle.EIdx)
    (i : Std.Usize) (n : Std.U64), pre.val.length - i.val = m →
    AStateRel₀ pers st lst → AStateInv pers st →
    LS pers (fun a b => b = absU a) (arena.loop_spec.max_bvar pers st pre i n) lst
      (maxBVar (absEIdxArr pre) (absSz i) (absU n)) := by
  induction m with
  | zero =>
    intro pers st lst pre i n hm hrel hinv
    rw [arena.loop_spec.max_bvar, maxBVar]
    rw [dite_eq_right (by simp [absEIdxArr, absSz]; omega), ite_eq_left (by scalar_tac)]
    lockstep
  | succ m ih =>
    intro pers st lst pre i n hm hrel hinv
    rw [arena.loop_spec.max_bvar, maxBVar]
    rw [dite_eq_left (by simp [absEIdxArr, absSz]; omega), ite_eq_right (by scalar_tac)]
    lockstep

@[lockstep] theorem max_bvar_ls {pers st lst} (hrel : AStateRel₀ pers st lst)
    (hinv : AStateInv pers st) (pre : alloc.vec.Vec arena.handle.EIdx) (i : Std.Usize)
    (n : Std.U64) :
    LS pers (fun a b => b = absU a) (arena.loop_spec.max_bvar pers st pre i n) lst
      (maxBVar (absEIdxArr pre) (absSz i) (absU n)) := max_bvar_aux _ pre i n rfl hrel hinv

theorem any_loose_aux (m : Nat) : ∀ {pers st lst} (j : Std.U64)
    (pre : alloc.vec.Vec arena.handle.EIdx) (i : Std.Usize), pre.val.length - i.val = m →
    AStateRel₀ pers st lst → AStateInv pers st →
    LS pers (fun a b => b = a) (arena.loop_spec.any_loose pers st j pre i) lst
      (anyLoose (absU j) (absEIdxArr pre) (absSz i)) := by
  induction m with
  | zero =>
    intro pers st lst j pre i hm hrel hinv
    rw [arena.loop_spec.any_loose, anyLoose]
    rw [dite_eq_right (by simp [absEIdxArr, absSz]; omega), ite_eq_left (by scalar_tac)]
    lockstep
  | succ m ih =>
    intro pers st lst j pre i hm hrel hinv
    rw [arena.loop_spec.any_loose, anyLoose]
    rw [dite_eq_left (by simp [absEIdxArr, absSz]; omega), ite_eq_right (by scalar_tac)]
    lockstep

@[lockstep] theorem any_loose_ls {pers st lst} (hrel : AStateRel₀ pers st lst)
    (hinv : AStateInv pers st) (j : Std.U64) (pre : alloc.vec.Vec arena.handle.EIdx)
    (i : Std.Usize) :
    LS pers (fun a b => b = a) (arena.loop_spec.any_loose pers st j pre i) lst
      (anyLoose (absU j) (absEIdxArr pre) (absSz i)) := any_loose_aux _ j pre i rfl hrel hinv

theorem absUL_push {out out1 : alloc.vec.Vec Std.U64} {x : Std.U64}
    (h : alloc.vec.Vec.push out x = ok out1) : absUL out1 = absUL out ++ [absU x] := by
  simp [absUL, ConRon.Refine.vec_push_val h]

theorem prefix_bvars_aux (m : Nat) : ∀ {pers st lst} (pre : alloc.vec.Vec arena.handle.EIdx)
    (n : Std.U64) (out : alloc.vec.Vec Std.U64), n.val = m →
    AStateRel₀ pers st lst → AStateInv pers st →
    LS pers (fun a b => b = absUL a) (arena.loop_spec.prefix_bvars pers st pre n out) lst
      (prefixBVars (absEIdxArr pre) m (absUL out)) := by
  induction m with
  | zero =>
    intro pers st lst pre n out hm hrel hinv
    rw [arena.loop_spec.prefix_bvars, prefixBVars, ite_eq_left (by scalar_tac)]
    lockstep
  | succ m ih =>
    intro pers st lst pre n out hm hrel hinv
    rw [arena.loop_spec.prefix_bvars, prefixBVars, ite_eq_right (by scalar_tac)]
    refine LS.bind_eq fun i hi => ?_
    have hiv : absU i = m := by
      have := (ConRon.Refine.Nat.usub_val hi).2; simp [absU] at this ⊢; omega
    rw [← hiv]
    refine LS.bind (any_loose_ls hrel hinv i pre 0#usize) rfl (fun _ _ => errArm_ok) ?_
    rintro _ b st1 lst1 rfl hrel hinv
    cases b with
    | true =>
      refine LS.bind_eq fun out1 ho => ?_
      simp only [ite_true]
      rw [← absUL_push ho, hiv]
      exact ih pre i out1 hiv hrel hinv
    | false =>
      simp only [Bool.false_eq_true, ite_false]
      rw [hiv]
      exact ih pre i out hiv hrel hinv

@[lockstep] theorem prefix_bvars_ls {pers st lst} (hrel : AStateRel₀ pers st lst)
    (hinv : AStateInv pers st) (pre : alloc.vec.Vec arena.handle.EIdx) (n : Std.U64) :
    LS pers (fun a b => b = absUL a)
      (arena.loop_spec.prefix_bvars pers st pre n (alloc.vec.Vec.new Std.U64)) lst
      (prefixBVars (absEIdxArr pre) (absU n) []) := prefix_bvars_aux _ pre n _ rfl hrel hinv

end Arr

theorem absEIdxArr_push {out out1 : alloc.vec.Vec arena.handle.EIdx} {x : arena.handle.EIdx}
    (h : alloc.vec.Vec.push out x = ok out1) :
    absEIdxArr out1 = (absEIdxArr out).push (absEIdx x) := by
  simp [absEIdxArr, ConRon.Refine.vec_push_val h]

theorem renumber_aux (m : Nat) : ∀ {pers st lst} (n : Std.U64) (ps : alloc.vec.Vec Std.U64)
    (q : Std.Usize) (out : alloc.vec.Vec arena.handle.EIdx), n.val = m →
    AStateRel₀ pers st lst → AStateInv pers st →
    LS pers (fun a b => b = absEIdxArr a) (arena.loop_spec.renumber pers st n ps q out) lst
      (renumber m ((absUL ps).drop q.val) (absEIdxArr out)) := by
  induction m with
  | zero =>
    intro pers st lst n ps q out hm hrel hinv
    rw [arena.loop_spec.renumber, renumber.eq_def, ite_eq_left (by scalar_tac)]
    exact LS.pure rfl hrel hinv
  | succ m ih =>
    intro pers st lst n ps q out hm hrel hinv
    rw [arena.loop_spec.renumber, renumber.eq_def, ite_eq_right (by scalar_tac)]
    dsimp only
    have hdec : ∀ i, n - 1#u64 = ok i → i.val = m := fun i hi => by
      have := (ConRon.Refine.Nat.usub_val hi).2; simp at this; omega
    by_cases hq : q.val < ps.val.length
    · rw [ite_eq_left (by scalar_tac)]
      have hqL : q.val < (absUL ps).length := by simpa [absUL] using hq
      rw [List.drop_eq_getElem_cons hqL]
      refine LS.bind_eq fun p hp => ?_
      obtain ⟨_, hx⟩ := ExprOps.vecIndexAt hp
      have hxL : (absUL ps)[q.val] = absU p := by simp [absUL, hx]
      rw [hxL]
      refine LS.bind_eq fun i hi => ?_
      have hiv := hdec i hi
      dsimp only
      by_cases he : p = i
      · subst he
        rw [ite_eq_left rfl, ite_eq_left hiv]
        refine LS.bind_eq fun q1 hq1 => ?_
        have hq1v : q1.val = q.val + 1 := by simpa using ConRon.Refine.Nat.uadd_val hq1
        refine LS.bind_eq fun d hd => ?_
        have hdv := (ConRon.Refine.Nat.usub_val hd).2
        refine LS.bind_eq fun d1 hd1 => ?_
        have hd1v : absU d1 = ((absUL ps).drop (q.val + 1)).length := by
          rw [← Result.ok_injective hd1]
          simp only [absU, usize_cast_u64_val', hdv, List.length_drop, absUL, List.length_map]
          rw [hq1v]; simp [alloc.vec.Vec.len]
        rw [← hd1v]
        refine LS.bind (intern_e_bvar_ls hrel hinv d1) rfl (fun _ _ => errArm_ok) ?_
        rintro b _ st1 lst1 rfl hrel hinv
        refine LS.bind_eq fun out1 ho => ?_
        rw [← absEIdxArr_push ho, ← hq1v]
        exact ih p ps q1 out1 hiv hrel hinv
      · have hne : ¬ absU p = m := fun h => he (UScalar.eq_of_val_eq (h.trans hiv.symm))
        rw [ite_eq_right he, ite_eq_right hne]
        refine LS.bind (intern_e_bvar_ls hrel hinv 0#u64) rfl (fun _ _ => errArm_ok) ?_
        rintro b _ st1 lst1 rfl hrel hinv
        refine LS.bind_eq fun out1 ho => ?_
        rw [← absEIdxArr_push ho, ← hxL, ← List.drop_eq_getElem_cons hqL]
        exact ih i ps q out1 hiv hrel hinv
    · rw [ite_eq_right (by scalar_tac)]
      have h0 : (absUL ps).drop q.val = [] := List.drop_eq_nil_of_le (by simp [absUL]; omega)
      rw [h0]
      refine LS.bind (intern_e_bvar_ls hrel hinv 0#u64) rfl (fun _ _ => errArm_ok) ?_
      rintro b _ st1 lst1 rfl hrel hinv
      refine LS.bind_eq fun out1 ho => ?_
      refine LS.bind_eq fun i hi => ?_
      rw [← absEIdxArr_push ho, ← h0]
      exact ih i ps q out1 (hdec i hi) hrel hinv

@[lockstep] theorem renumber_ls {pers st lst} (hrel : AStateRel₀ pers st lst)
    (hinv : AStateInv pers st) (n : Std.U64) (ps : alloc.vec.Vec Std.U64) :
    LS pers (fun a b => b = absEIdxArr a)
      (arena.loop_spec.renumber pers st n ps 0#usize (alloc.vec.Vec.new arena.handle.EIdx)) lst
      (renumber (absU n) (absUL ps) #[]) := renumber_aux _ n ps 0#usize _ rfl hrel hinv

section Arr2

attribute [local lockstep_simp] absEIdxArr ExprOps.absEIdxL List.size_toArray
  List.length_map List.getElem_toArray List.getElem_map

theorem inst_lift_all_aux (m : Nat) : ∀ {pers st lst} (vs pre : alloc.vec.Vec arena.handle.EIdx)
    (i : Std.Usize) (out : alloc.vec.Vec arena.handle.EIdx), pre.val.length - i.val = m →
    AStateRel₀ pers st lst → AStateInv pers st →
    LS pers (fun a b => b = absEIdxArr a) (arena.loop_spec.inst_lift_all pers st vs pre i out) lst
      (instLiftAll (absEIdxArr vs) (absEIdxArr pre) (absSz i) (absEIdxArr out)) := by
  induction m with
  | zero =>
    intro pers st lst vs pre i out hm hrel hinv
    rw [arena.loop_spec.inst_lift_all, instLiftAll]
    rw [dite_eq_right (by simp [absEIdxArr, absSz]; omega), ite_eq_left (by scalar_tac)]
    exact LS.pure rfl hrel hinv
  | succ m ih =>
    intro pers st lst vs pre i out hm hrel hinv
    rw [arena.loop_spec.inst_lift_all, instLiftAll]
    rw [dite_eq_left (by simp [absEIdxArr, absSz]; omega), ite_eq_right (by scalar_tac)]
    refine LS.bind_eq fun e he => ?_
    obtain ⟨_, hx⟩ := ExprOps.vecIndexAt he
    have hxL : (absEIdxArr pre)[absSz i]'(by simp [absEIdxArr, absSz]; omega) = absEIdx e := by
      simp [absEIdxArr, absSz, hx]
    rw [hxL]
    refine LS.bind (instantiate_lift_fast_ls hrel hinv arena.core.CORE_WALK_FUEL e vs 0#u64)
      (by rw [core_walk_fuel_abs]; rfl) (fun _ _ => errArm_ok) ?_
    rintro b _ st1 lst1 rfl hrel hinv
    refine LS.bind_eq fun out1 ho => ?_
    refine LS.bind_eq fun i1 hi1 => ?_
    have hi1v : i1.val = i.val + 1 := by simpa using ConRon.Refine.Nat.uadd_val hi1
    rw [← absEIdxArr_push ho, show absSz i + 1 = absSz i1 from hi1v.symm]
    exact ih vs pre i1 out1 (by omega) hrel hinv

@[lockstep] theorem inst_lift_all_ls {pers st lst} (hrel : AStateRel₀ pers st lst)
    (hinv : AStateInv pers st) (vs pre : alloc.vec.Vec arena.handle.EIdx) :
    LS pers (fun a b => b = absEIdxArr a)
      (arena.loop_spec.inst_lift_all pers st vs pre 0#usize (alloc.vec.Vec.new arena.handle.EIdx)) lst
      (instLiftAll (absEIdxArr vs) (absEIdxArr pre) 0 #[]) :=
  inst_lift_all_aux _ vs pre 0#usize _ rfl hrel hinv

theorem inst_pre_aux (m : Nat) : ∀ {pers st lst} (opn : Bool)
    (pre args : alloc.vec.Vec arena.handle.EIdx) (k i : Std.Usize)
    (out : alloc.vec.Vec arena.handle.EIdx), pre.val.length - i.val = m →
    AStateRel₀ pers st lst → AStateInv pers st →
    LS pers (fun a b => b = absEIdxArr a) (arena.loop_spec.inst_pre pers st opn pre args k i out) lst
      (instPre opn (absEIdxArr pre) (absEIdxArr args) (absSz k) (absSz i) (absEIdxArr out)) := by
  induction m with
  | zero =>
    intro pers st lst opn pre args k i out hm hrel hinv
    rw [arena.loop_spec.inst_pre, instPre]
    rw [dite_eq_right (by simp [absEIdxArr, absSz]; omega), ite_eq_left (by scalar_tac)]
    exact LS.pure rfl hrel hinv
  | succ m ih =>
    intro pers st lst opn pre args k i out hm hrel hinv
    rw [arena.loop_spec.inst_pre, instPre]
    rw [dite_eq_left (by simp [absEIdxArr, absSz]; omega), ite_eq_right (by scalar_tac)]
    refine LS.bind_eq fun e he => ?_
    obtain ⟨_, hx⟩ := ExprOps.vecIndexAt he
    have hxL : (absEIdxArr pre)[absSz i]'(by simp [absEIdxArr, absSz]; omega) = absEIdx e := by
      simp [absEIdxArr, absSz, hx]
    rw [hxL]
    refine LS.bind (inst_rev_range_at_ls hrel hinv opn e args 0#usize k) rfl (fun _ _ => errArm_ok) ?_
    rintro b _ st1 lst1 rfl hrel hinv
    refine LS.bind_eq fun out1 ho => ?_
    refine LS.bind_eq fun i1 hi1 => ?_
    have hi1v : i1.val = i.val + 1 := by simpa using ConRon.Refine.Nat.uadd_val hi1
    rw [← absEIdxArr_push ho, show absSz i + 1 = absSz i1 from hi1v.symm]
    exact ih opn pre args k i1 out1 (by omega) hrel hinv

@[lockstep] theorem inst_pre_ls {pers st lst} (hrel : AStateRel₀ pers st lst)
    (hinv : AStateInv pers st) (opn : Bool) (pre args : alloc.vec.Vec arena.handle.EIdx)
    (k : Std.Usize) :
    LS pers (fun a b => b = absEIdxArr a)
      (arena.loop_spec.inst_pre pers st opn pre args k 0#usize (alloc.vec.Vec.new arena.handle.EIdx))
      lst (instPre opn (absEIdxArr pre) (absEIdxArr args) (absSz k) 0 #[]) :=
  inst_pre_aux _ opn pre args k 0#usize _ rfl hrel hinv

end Arr2

@[lockstep] theorem over_params_ls {pers st lst} (hrel : AStateRel₀ pers st lst)
    (hinv : AStateInv pers st) (ps : alloc.vec.Vec Std.U64)
    (pre : alloc.vec.Vec arena.handle.EIdx) :
    LS pers (fun a b => b = absEIdxArr a) (arena.loop_spec.over_params pers st ps pre) lst
      (overParams (absUL ps) (absEIdxArr pre)) := by
  rw [arena.loop_spec.over_params, overParams.eq_def]
  by_cases h0 : ps.val.length = 0
  · have : absUL ps = [] := List.eq_nil_of_length_eq_zero (by simpa [absUL] using h0)
    rw [this]
    dsimp only
    rw [ite_eq_left (by scalar_tac)]
    exact LS.pure rfl hrel hinv
  · obtain ⟨p, ps', hps⟩ := List.exists_cons_of_ne_nil (l := ps.val) (by
      intro h; simp [h] at h0)
    have hL : absUL ps = absU p :: ps'.map absU := by simp [absUL, hps]
    dsimp only
    rw [ite_eq_right (by scalar_tac)]
    refine LS.bind_eq fun p1 hp => ?_
    obtain ⟨_, hx⟩ := ExprOps.vecIndexAt hp
    obtain rfl : p1 = p := by simp [hps] at hx; exact hx.symm
    refine LS.bind_eq fun p2 hp2 => ?_
    have hp2v : absU p2 = absU p1 + 1 := by simpa using ConRon.Refine.Nat.uadd_val hp2
    rw [hL]
    dsimp only
    rw [← hL, ← hp2v]
    refine LS.bind (renumber_ls hrel hinv p2 ps) rfl (fun _ _ => errArm_ok) ?_
    rintro vs _ st1 lst1 rfl hrel hinv
    exact inst_lift_all_ls hrel hinv vs pre

/-- con-leche: ConLeche/Cached/LoopSpec.lean:334-342 abstractVars -/
@[lockstep] theorem abstract_vars_ls {pers st lst} (hrel : AStateRel₀ pers st lst)
    (hinv : AStateInv pers st) (pre : alloc.vec.Vec arena.handle.EIdx) :
    LS pers (fun a b => b = (absUL a.1, absEIdxArr a.2)) (arena.loop_spec.abstract_vars pers st pre) lst
      (abstractVars (absEIdxArr pre)) := by
  rw [arena.loop_spec.abstract_vars, abstractVars]
  refine LS.bind (max_bvar_ls hrel hinv pre 0#usize 0#u64) rfl (fun _ _ => errArm_ok) ?_
  rintro n _ st1 lst1 rfl hrel hinv
  change LS pers _ (if n ≤ 1#u64 then _ else _) _ (if absU n ≤ 1 then _ else _)
  by_cases h1 : n.val ≤ 1
  · rw [ite_eq_left (show n ≤ 1#u64 by scalar_tac), ite_eq_left (show absU n ≤ 1 from h1)]
    by_cases h2 : n.val = 1
    · rw [ite_eq_left (show n = 1#u64 by scalar_tac), ite_eq_right (show ¬ absU n = 0 by simp [absU, h2])]
      refine LS.bind_eq fun ps hps => ?_
      refine LS.pure ?_ hrel hinv
      simp [absUL, ConRon.Refine.vec_push_val hps, absU, alloc.vec.Vec.new]
    · rw [ite_eq_right (show ¬ n = 1#u64 by scalar_tac), ite_eq_left (show absU n = 0 by simp only [absU]; omega)]
      exact LS.pure (by simp [absUL, alloc.vec.Vec.new]) hrel hinv
  · rw [ite_eq_right (show ¬ n ≤ 1#u64 by scalar_tac), ite_eq_right (show ¬ absU n ≤ 1 from h1)]
    refine LS.bind (prefix_bvars_ls hrel hinv pre n) rfl (fun _ _ => errArm_ok) ?_
    rintro ps _ st2 lst2 rfl hrel hinv
    lockstep

/-! ## A new one -/

/-- The records' number, which the next one gets. -/
theorem specs_len_abs {pers st lst} (hrel : AStateRel₀ pers st lst) {i : Std.U64}
    (h : lift (UScalar.cast .U64 (alloc.vec.Vec.len st.caches.loops.specs)) = ok i) :
    lst.caches.loops.specs.size = absU i := by
  rw [← Array.length_toList, hrel.caches.loops.specs, List.length_map, ← Result.ok_injective h]
  simp only [absU, usize_cast_u64_val']
  simp [alloc.vec.Vec.len]

@[lockstep] theorem spec_ix_set_if_new_ls {pers st lst} (hrel : AStateRel₀ pers st lst)
    (hinv : AStateInv pers st) (k : arena.monad.EIdxNat) (i : Std.U64) :
    LSW pers (arena.loop_spec.spec_ix_set_if_new st k i) lst (specIxSetIfNew (absEIdxNat k) (absU i)) := by
  intro st' h
  rw [arena.loop_spec.spec_ix_set_if_new] at h
  obtain ⟨o, ho, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
  obtain ⟨b, lst1, hx1, rfl, hrel1, hinv1⟩ := spec_ix_probe_ls hrel hinv k o ho
  unfold specIxSetIfNew
  rw [store_run_bind', hx1]
  cases o with
  | none => exact spec_ix_set_ls hrel1 hinv1 k i st' h
  | some y => cases Result.ok_injective h; exact ⟨(), lst1, rfl, trivial, hrel1, hinv1⟩

section Rules

attribute [local lockstep_simp] absIRecRule_ctor absIRecRule_nfields

@[lockstep] theorem is_nat_rules_ls {pers st lst} (hrel : AStateRel₀ pers st lst)
    (hinv : AStateInv pers st) (nP : Std.U64) (rules : alloc.vec.Vec arena.env.IRecRule) :
    LSR pers (fun a b => b = a) (arena.loop_spec.is_nat_rules st nP rules) st lst
      (isNatRules (absU nP) (List.map absIRecRule rules.val)) := by
  apply LSR.of_LS
  rw [arena.loop_spec.is_nat_rules, isNatRules.eq_def]
  by_cases h2 : rules.val.length < 2
  · rw [ite_eq_left (by scalar_tac)]
    have h : rules.val = [] ∨ ∃ r, rules.val = [r] := by
      match h : rules.val with
      | [] => exact .inl rfl
      | [r] => exact .inr ⟨r, rfl⟩
      | _ :: _ :: _ => simp [h] at h2
    rcases h with h | ⟨r, h⟩ <;> rw [h] <;> exact LS.rust_ok_bind (LS.pure rfl hrel hinv)
  · obtain ⟨r0, r1, rs, hr⟩ : ∃ r0 r1 rs, rules.val = r0 :: r1 :: rs := by
      match h : rules.val with
      | [] => simp [h] at h2
      | [_] => simp [h] at h2
      | r0 :: r1 :: rs => exact ⟨r0, r1, rs, rfl⟩
    rw [ite_eq_right (by scalar_tac), hr]
    simp only [List.map_cons]
    have h0 : ∀ x, alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice arena.env.IRecRule) rules
        0#usize = ok x → x = r0 := fun x h => by
      obtain ⟨_, hx⟩ := ExprOps.vecIndexAt h; simp [hr] at hx; exact hx.symm
    have h1 : ∀ x, alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice arena.env.IRecRule) rules
        1#usize = ok x → x = r1 := fun x h => by
      obtain ⟨_, hx⟩ := ExprOps.vecIndexAt h; simp [hr] at hx; exact hx.symm
    lockstep
    -- glue: the last test is the twin's whole conjunction
    have e0 : rules.val[(0#usize : Std.Usize).val]'‹_› = r0 := by simp [hr]
    have e1 : rules.val[(1#usize : Std.Usize).val]'‹_› = r1 := by simp [hr]
    rw [e0] at hc
    refine LS.pure ?_ hrel hinv
    rename_i hd _ hd'
    rw [e0, decide_eq_true_eq] at hd
    rw [e1, decide_eq_true_eq] at hd'
    rw [e1, hd, hd', hc]
    rw [Bool.eq_iff_iff]
    simp only [BEq.rfl, Bool.true_and, decide_eq_true_eq]
    exact ⟨fun h => UScalar.eq_of_val_eq (by simpa using h), fun h => by rw [h]; rfl⟩

end Rules

theorem absEIdxNat_key {h : arena.handle.EIdx} {d : Std.U64} {k : arena.monad.EIdxNat}
    (hk : arena.monad.eidx_nat_key h d = ok k) : absEIdxNat k = (absEIdx h, absU d) :=
  eidx_nat_key_abs hk

theorem i_rec_rules_dup_val {rs v : alloc.vec.Vec arena.env.IRecRule}
    (h : arena.env.i_rec_rules_dup rs = ok v) : v.val = rs.val := by
  rw [PC2.i_rec_rules_dup_ls rs v h]

/-- con-leche: ConLeche/Cached/LoopSpec.lean:300-305 newSpecM -/
@[lockstep] theorem new_spec_ls {pers st lst} (hrel : AStateRel₀ pers st lst)
    (hinv : AStateInv pers st) (c : arena.handle.NIdx) (us : arena.handle.LsIdx)
    (mI rP : Std.U64) (isK : Bool) (rules : alloc.vec.Vec arena.env.IRecRule) (nP k : Std.U64)
    (pre : alloc.vec.Vec arena.handle.EIdx) (key out : arena.handle.EIdx) :
    LS pers (fun a b => b = absU a)
      (arena.loop_spec.new_spec st c us mI rP isK rules nP k pre key out) lst
      (newSpec (absNIdx c) (absLsIdx us) (absU mI) (absU rP) isK (List.map absIRecRule rules.val)
        (absU nP) (absU k) (absEIdxArr pre) (absEIdx key) (absEIdx out)) := by
  rw [arena.loop_spec.new_spec, newSpec]
  refine LSR.bind (is_nat_rules_ls hrel hinv nP rules) rfl (fun _ => errArm_ok) ?_
  rintro _ nat lst2 rfl hrel hinv
  refine LS.bind_eq fun i hi => ?_
  refine LS.twin_get_bind ?_
  rw [specs_len_abs hrel hi]
  refine LS.bind_eq fun k1 hk1 => ?_
  refine LS.bind_eq fun k2 hk2 => ?_
  refine LS.bind_eq fun n hn => ?_
  refine LS.bind_eq fun li hli => ?_
  refine LS.bind_eq fun v hv => ?_
  rw [dupId_nidx _ _ hn, dupId_lsidx _ _ hli]
  refine LSW.bind (specs_push_ls hrel hinv _) ?_ fun st3 lst3 hrel hinv => ?_
  · simp [absSpecRec, i_rec_rules_dup_val hv, absEIdxArr, alloc.vec.Vec.new]
  refine LSW.bind (spec_ix_set_ls hrel hinv k1 i) (by rw [absEIdxNat_key hk1]) fun st4 lst4 hrel hinv => ?_
  refine LSW.bind (spec_ix_set_if_new_ls hrel hinv k2 i) (by rw [absEIdxNat_key hk2])
    fun st5 lst5 hrel hinv => ?_
  exact LS.pure rfl hrel hinv

/-- con-leche: ConLeche/Cached/LoopSpec.lean:307-326 getSpecM -/
@[lockstep] theorem get_spec_ls {pers st lst} (hrel : AStateRel₀ pers st lst)
    (hinv : AStateInv pers st) (c : arena.handle.NIdx) (us : arena.handle.LsIdx)
    (mI rP : Std.U64) (isK : Bool) (rules : alloc.vec.Vec arena.env.IRecRule) (nP : Std.U64)
    (pre : alloc.vec.Vec arena.handle.EIdx) :
    LS pers (fun a b => b = (absU a.1, absUL a.2))
      (arena.loop_spec.get_spec pers st c us mI rP isK rules nP pre) lst
      (getSpec (absNIdx c) (absLsIdx us) (absU mI) (absU rP) isK (List.map absIRecRule rules.val)
        (absU nP) (absEIdxArr pre)) := by
  rw [arena.loop_spec.get_spec, getSpec]
  refine LS.bind (abstract_vars_ls hrel hinv pre) rfl (fun _ _ => errArm_ok) ?_
  rintro ⟨ps, pre1⟩ _ st2 lst2 rfl hrel hinv
  refine LS.bind_eq fun k hk => ?_
  have hkv : (absUL ps).length = absU k := by
    rw [← Result.ok_injective hk]
    simp only [absU, usize_cast_u64_val', absUL, List.length_map]
    simp [alloc.vec.Vec.len]
  dsimp only
  rw [hkv]
  lockstep

/-! ## The projected ones -/

theorem projs_dup_from_val (m : Nat) : ∀ (ps : alloc.vec.Vec (arena.handle.NIdx × Std.U64))
    (i : Std.Usize) (out r : alloc.vec.Vec (arena.handle.NIdx × Std.U64)), ps.val.length - i.val = m →
    arena.loop_spec.projs_dup_from ps i out = ok r → r.val = out.val ++ ps.val.drop i.val := by
  induction m with
  | zero =>
    intro ps i out r hm h
    rw [arena.loop_spec.projs_dup_from, ite_eq_left (by scalar_tac)] at h
    cases Result.ok_injective h
    rw [List.drop_eq_nil_of_le (by omega), List.append_nil]
  | succ m ih =>
    intro ps i out r hm h
    rw [arena.loop_spec.projs_dup_from, ite_eq_right (by scalar_tac)] at h
    obtain ⟨⟨n, j⟩, hp, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
    obtain ⟨_, hx⟩ := ExprOps.vecIndexAt hp
    obtain ⟨n1, hn1, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
    obtain ⟨out1, ho, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
    obtain ⟨i1, hi1, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
    have hi1v : i1.val = i.val + 1 := by simpa using ConRon.Refine.Nat.uadd_val hi1
    rw [ih ps i1 out1 r (by omega) h, ConRon.Refine.vec_push_val ho, dupId_nidx _ _ hn1,
      List.drop_eq_getElem_cons (by omega : i.val < ps.val.length), hx, hi1v]
    simp

theorem spec_rec_projected_abs {sr r : arena.core_state.SpecRec} {sn : arena.handle.NIdx}
    {j : Std.U64} (h : arena.loop_spec.spec_rec_projected sr sn j = ok r) :
    absSpecRec r = { absSpecRec sr with
      projs := (absSpecRec sr).projs ++ [(absNIdx sn, absU j)] } := by
  rw [arena.loop_spec.spec_rec_projected] at h
  obtain ⟨ps, h1, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
  obtain ⟨n, h2, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
  obtain ⟨ps1, h3, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
  obtain ⟨n1, h4, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
  obtain ⟨li, h5, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
  obtain ⟨v, h6, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
  obtain ⟨e, h7, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
  obtain ⟨v1, h8, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
  obtain ⟨o, h9, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
  rw [← Result.ok_injective h]
  have e1 := projs_dup_from_val _ _ _ _ _ rfl h1
  have e3 := ConRon.Refine.vec_push_val h3
  have e6 : v.val.map absEIdx = sr.pre.val.map absEIdx := by
    have := congrArg Array.toList (eidx_copy_upto_new h6)
    simp only [absEIdxArr, List.toList_toArray] at this
    rw [this, ExprOps.eidxCopyUpto_toList _ sr.pre.val.length _ _ _ (by simp only [absSz]; scalar_tac)]
    simp [absSz, alloc.vec.Vec.len]
  have e0 : ps.val = sr.projs.val := by simpa [alloc.vec.Vec.new] using e1
  simp only [absSpecRec, e6, i_rec_rules_dup_val h8, dupId_nidx _ _ h4, dupId_lsidx _ _ h5,
    dupId_eidx _ _ h7, e3, e0, dupId_nidx _ _ h2, opt_eidx_dup_id h9, List.map_append, List.map_cons, List.map_nil]

/-- con-leche: ConLeche/Cached/LoopSpec.lean:328-335 getProjSpecM — a total step that answers and
writes. -/
theorem LS.get_proj_spec {pers : arena.store.PersTier} {st : arena.monad.AState} {lst : AState}
    {γ δ : Type} {R : γ → δ → Prop}
    {k : Std.U64 × arena.monad.AState →
      Result (core.result.Result γ kernel.core_types.CheckError × arena.monad.AState)}
    {g : Nat → AM δ} (hrel : AStateRel₀ pers st lst) (hinv : AStateInv pers st) {i j : Std.U64}
    {sr : arena.core_state.SpecRec} {sn : arena.handle.NIdx}
    (hk : ∀ i' st1 lst1, AStateRel₀ pers st1 lst1 → AStateInv pers st1 →
      LS pers R (k (i', st1)) lst1 (g (absU i'))) :
    LS pers R (Std.bind (arena.loop_spec.get_proj_spec st i sr sn j) k) lst
      (getProjSpec (absU i) (absSpecRec sr) (absNIdx sn) (absU j) >>= g) := by
  rw [arena.loop_spec.get_proj_spec, getProjSpec]
  simp only [Std.bind_assoc, bind_assoc]
  refine LS.bind_eq fun sk hsk => ?_
  rw [spec_key_ls _ _ _ sk hsk]
  refine LSV.bind (proj_ix_probe_ls hrel hinv sk) rfl ?_
  rintro o _ lst1 rfl hrel hinv
  cases o with
  | some i2 => exact LS.rust_ok_bind (LS.twin_pure_bind (hk i2 st lst1 hrel hinv))
  | none =>
    simp only [Std.bind_assoc, bind_assoc, Option.map_none]
    refine LS.bind_eq fun i2 hi2 => ?_
    refine LS.twin_get_bind ?_
    rw [specs_len_abs hrel hi2]
    refine LS.bind_eq fun sr1 hsr => ?_
    refine LSW.bind (specs_push_ls hrel hinv sr1) (by rw [spec_rec_projected_abs hsr])
      fun st3 lst3 hrel hinv => ?_
    refine LSW.bind (proj_ix_set_ls hrel hinv sk i2) rfl
      fun st4 lst4 hrel hinv => ?_
    exact LS.rust_ok_bind (LS.twin_pure_bind (hk i2 st4 lst4 hrel hinv))

/-! ## The walks over projections and variables -/

theorem get_proj_specs_aux (m : Nat) : ∀ {pers st lst} (i : Std.U64)
    (ps : alloc.vec.Vec (arena.handle.NIdx × Std.U64)) (q : Std.Usize), ps.val.length - q.val = m →
    AStateRel₀ pers st lst → AStateInv pers st →
    LS pers (fun a b => b = absU a) (arena.loop_spec.get_proj_specs st i ps q) lst
      (getProjSpecs (absU i) (absProjsFrom ps q)) := by
  induction m with
  | zero =>
    intro pers st lst i ps q hm hrel hinv
    rw [arena.loop_spec.get_proj_specs, absProjsFrom, List.drop_eq_nil_of_le (by omega), List.map_nil,
      getProjSpecs, ite_eq_left (by scalar_tac)]
    exact LS.pure rfl hrel hinv
  | succ m ih =>
    intro pers st lst i ps q hm hrel hinv
    have hq : q.val < ps.val.length := by omega
    rw [arena.loop_spec.get_proj_specs, absProjsFrom, List.drop_eq_getElem_cons hq, List.map_cons,
      getProjSpecs, ite_eq_right (by scalar_tac)]
    refine LSV.bind (spec_at_ls hrel hinv i) rfl ?_
    rintro o _ lst1 rfl hrel hinv
    cases o with
    | none => dsimp only [Option.map_none]; lockstep
    | some sr =>
      dsimp only [Option.map_some]
      refine LSP.bind (spec_deref_ls sr) fun sr1 hsr => ?_
      subst hsr
      refine LS.bind_eq fun p hp => ?_
      obtain ⟨_, hx⟩ := ExprOps.vecIndexAt hp
      obtain ⟨n, j⟩ := p
      rw [hx]
      refine LS.get_proj_spec hrel hinv fun i' st1 lst1 hrel hinv => ?_
      refine LS.bind_eq fun q1 hq1 => ?_
      have hq1v : q1.val = q.val + 1 := by simpa using ConRon.Refine.Nat.uadd_val hq1
      rw [← hq1v]
      exact ih i' ps q1 (by omega) hrel hinv

@[lockstep] theorem get_proj_specs_ls {pers st lst} (hrel : AStateRel₀ pers st lst)
    (hinv : AStateInv pers st) (i : Std.U64) (ps : alloc.vec.Vec (arena.handle.NIdx × Std.U64))
    (q : Std.Usize) :
    LS pers (fun a b => b = absU a) (arena.loop_spec.get_proj_specs st i ps q) lst
      (getProjSpecs (absU i) (absProjsFrom ps q)) := get_proj_specs_aux _ i ps q rfl hrel hinv

theorem app_vars_aux (m : Nat) : ∀ {pers st lst} (f : arena.handle.EIdx) (ps : alloc.vec.Vec Std.U64)
    (q : Std.Usize), ps.val.length - q.val = m → AStateRel₀ pers st lst → AStateInv pers st →
    LS pers (fun a b => b = absEIdx a) (arena.loop_spec.app_vars pers st f ps q) lst
      (appVars (absEIdx f) ((absUL ps).drop q.val)) := by
  induction m with
  | zero =>
    intro pers st lst f ps q hm hrel hinv
    rw [arena.loop_spec.app_vars, List.drop_eq_nil_of_le (by simp [absUL]; omega), appVars,
      ite_eq_left (by scalar_tac)]
    lockstep
  | succ m ih =>
    intro pers st lst f ps q hm hrel hinv
    have hqL : q.val < (absUL ps).length := by simp [absUL]; omega
    rw [arena.loop_spec.app_vars, List.drop_eq_getElem_cons hqL, appVars, ite_eq_right (by scalar_tac)]
    refine LS.bind_eq fun p hp => ?_
    obtain ⟨_, hx⟩ := ExprOps.vecIndexAt hp
    have hxL : (absUL ps)[q.val] = absU p := by simp [absUL, hx]
    rw [hxL]
    refine LS.bind (intern_e_bvar_ls hrel hinv p) rfl (fun _ _ => errArm_ok) ?_
    rintro b _ st1 lst1 rfl hrel hinv
    refine LS.bind_eq fun e he => ?_
    rw [dupId_eidx _ _ he]
    refine LS.bind (intern_e_app_ls hrel hinv f b) rfl (fun _ _ => errArm_ok) ?_
    rintro g _ st2 lst2 rfl hrel hinv
    refine LS.bind_eq fun q1 hq1 => ?_
    have hq1v : q1.val = q.val + 1 := by simpa using ConRon.Refine.Nat.uadd_val hq1
    rw [← hq1v]
    exact ih g ps q1 (by omega) hrel hinv

@[lockstep] theorem app_vars_ls {pers st lst} (hrel : AStateRel₀ pers st lst)
    (hinv : AStateInv pers st) (f : arena.handle.EIdx) (ps : alloc.vec.Vec Std.U64) :
    LS pers (fun a b => b = absEIdx a) (arena.loop_spec.app_vars pers st f ps 0#usize) lst
      (appVars (absEIdx f) (absUL ps)) := app_vars_aux _ f ps 0#usize rfl hrel hinv

/-- con-leche: ConLeche/Cached/LoopSpec.lean:396-405 specAppM -/
@[lockstep] theorem spec_app_ls {pers st lst} (hrel : AStateRel₀ pers st lst)
    (hinv : AStateInv pers st) (c : arena.handle.NIdx) (us : arena.handle.LsIdx)
    (mI rP : Std.U64) (isK : Bool) (rules : alloc.vec.Vec arena.env.IRecRule) (nP : Std.U64)
    (pre : alloc.vec.Vec arena.handle.EIdx) (projs : alloc.vec.Vec (arena.handle.NIdx × Std.U64))
    (args : alloc.vec.Vec arena.handle.EIdx) (s : Std.Usize) :
    LS pers (fun a b => b = absEIdx a)
      (arena.loop_spec.spec_app pers st c us mI rP isK rules nP pre projs args s) lst
      (specApp (absNIdx c) (absLsIdx us) (absU mI) (absU rP) isK (List.map absIRecRule rules.val)
        (absU nP) (absEIdxArr pre) (absProjsFrom projs 0#usize) (absEIdxArr args) (absSz s)) := by
  rw [arena.loop_spec.spec_app, specApp]
  lockstep

/-! ## A projection folded into its loop -/

/-- **A stack of projections** `stk[..h]`, the top at `stk[h - 1]`, against the twin's list, head on
top. -/
def ProjStk (stk : alloc.vec.Vec (arena.handle.NIdx × Std.U64)) (h : Std.Usize)
    (l : List (NIdx × Nat)) : Prop :=
  h.val ≤ stk.val.length ∧ (stk.val.take h.val).reverse.map (fun p => (absNIdx p.1, absU p.2)) = l

theorem ProjStk.empty {stk} : ProjStk stk 0#usize [] := ⟨by simp, by simp⟩

/-- The top of a stack that is not empty, as the Rust reads it, and the rest. -/
theorem ProjStk.top {stk h l} (hs : ProjStk stk h l) (h0 : h.val ≠ 0) :
    ∃ i p l', h - 1#usize = ok i ∧ alloc.vec.Vec.index_usize stk i = ok p ∧ h.val = i.val + 1 ∧
      l = (absNIdx p.1, absU p.2) :: l' ∧ ProjStk stk i l' := by
  obtain ⟨hle, hl⟩ := hs
  obtain ⟨i, hi, hiv⟩ := ConRon.Refine.usize_sub_ok (i := h) (by omega)
  have hlt : i.val < stk.val.length := by omega
  obtain ⟨p, hp, hpv⟩ := WP.spec_imp_exists (alloc.vec.Vec.index_usize_spec stk i (by scalar_tac))
  have hh : h.val = i.val + 1 := by omega
  refine ⟨i, p, _, hi, hp, hh, ?_, by omega, rfl⟩
  rw [← hl, hh, List.take_add_one, List.getElem?_eq_getElem hlt, Option.toList_some,
    List.reverse_append, hpv]
  simp

theorem ProjStk.push {stk stk1 h h1 l} (hs : ProjStk stk h l) {sn : arena.handle.NIdx} {j : Std.U64}
    (hr : arena.core.projs_push stk h sn j = ok stk1) (hh : h1.val = h.val + 1) :
    ProjStk stk1 h1 ((absNIdx sn, absU j) :: l) := by
  obtain ⟨hle, hl⟩ := hs
  rw [arena.core.projs_push] at hr
  dsimp only at hr
  by_cases hlt : h.val < stk.val.length
  · rw [ite_eq_left (by scalar_tac)] at hr
    obtain ⟨⟨y, back⟩, hq, hr⟩ := ConRon.Refine.bind_eq_ok_iff.mp hr
    let _ : Inhabited (arena.handle.NIdx × Std.U64) := ⟨(sn, j)⟩
    obtain ⟨-, -, rfl⟩ := ConRon.Refine.HashMap.vec_index_mut_eq hq
    cases Result.ok_injective hr
    refine ⟨by rw [alloc.vec.Vec.set_val_eq, hh]; simp; omega, ?_⟩
    rw [alloc.vec.Vec.set_val_eq, hh, List.take_add_one, List.take_set_of_le (Nat.le_refl _),
      List.getElem?_set_self hlt]
    simp [← hl]
  · rw [ite_eq_right (by scalar_tac)] at hr
    have hv := ConRon.Refine.vec_push_val hr
    have heq : h.val = stk.val.length := by omega
    rw [heq, List.take_length] at hl
    refine ⟨by rw [hv]; simp; omega, ?_⟩
    rw [hv, hh, heq, List.take_of_length_le (by simp)]
    simp [← hl]

theorem get_proj_specs_down_ls (m : Nat) : ∀ {pers st lst} (i : Std.U64)
    {stk : alloc.vec.Vec (arena.handle.NIdx × Std.U64)} {h : Std.Usize} {l : List (NIdx × Nat)},
    h.val = m → ProjStk stk h l → AStateRel₀ pers st lst → AStateInv pers st →
    LS pers (fun a b => b = absU a) (arena.loop_spec.get_proj_specs_down st i stk h) lst
      (getProjSpecs (absU i) l) := by
  induction m with
  | zero =>
    intro pers st lst i stk h l hm hs hrel hinv
    obtain ⟨_, rfl⟩ := hs
    rw [arena.loop_spec.get_proj_specs_down, ite_eq_left (by scalar_tac), hm]
    exact LS.pure rfl hrel hinv
  | succ m ih =>
    intro pers st lst i stk h l hm hs hrel hinv
    obtain ⟨i1, p, l', hi, hp, hv, rfl, hs'⟩ := hs.top (by omega)
    rw [arena.loop_spec.get_proj_specs_down, ite_eq_right (by scalar_tac), getProjSpecs]
    refine LSV.bind (spec_at_ls hrel hinv i) rfl ?_
    rintro o _ lst1 rfl hrel hinv
    cases o with
    | none => dsimp only [Option.map_none]; lockstep
    | some sr =>
      dsimp only [Option.map_some]
      refine LSP.bind (spec_deref_ls sr) fun sr1 hsr => ?_
      subst hsr
      simp only [hi, bind_ok, alloc.vec.Vec.index_slice_index, hp]
      exact LS.get_proj_spec hrel hinv fun i' st1 lst1 hrel hinv => ih i' (by omega) hs' hrel hinv

theorem fold_projs_ls {pers st lst} (hrel : AStateRel₀ pers st lst)
    (hinv : AStateInv pers st) (b : arena.handle.EIdx) (sn : arena.handle.NIdx) (j : Std.U64)
    {stk : alloc.vec.Vec (arena.handle.NIdx × Std.U64)} {h : Std.Usize} {l : List (NIdx × Nat)}
    (hs : ProjStk stk h l) :
    LS pers (fun a b => b = Option.map absEIdx a) (arena.loop_spec.fold_projs pers st b sn j stk h) lst
      (foldProjs (absEIdx b) (absNIdx sn) (absU j) l) := by
  rw [arena.loop_spec.fold_projs, foldProjs]
  lockstep
  refine LS.get_proj_spec hrel hinv fun i' _ _ hrel hinv => ?_
  have h1 := get_proj_specs_down_ls _ i' rfl hs hrel hinv
  lockstep

/-- One projection, of a term that is none. -/
@[lockstep] theorem fold_projs_nil_ls {pers st lst} (hrel : AStateRel₀ pers st lst)
    (hinv : AStateInv pers st) (b : arena.handle.EIdx) (sn : arena.handle.NIdx) (j : Std.U64) :
    LS pers (fun a b => b = Option.map absEIdx a)
      (arena.loop_spec.fold_projs pers st b sn j (alloc.vec.Vec.new (arena.handle.NIdx × Std.U64)) 0#usize)
      lst (foldProjs (absEIdx b) (absNIdx sn) (absU j) []) := fold_projs_ls hrel hinv b sn j .empty

/-! ## λs -/

theorem close_lams_at_aux (m : Nat) : ∀ {pers st lst} (z : arena.handle.EIdx) (n : Std.U64)
    (b : arena.handle.EIdx), n.val = m → AStateRel₀ pers st lst → AStateInv pers st →
    LS pers (fun a b => b = absEIdx a) (arena.loop_spec.close_lams_at pers st z n b) lst
      (closeLamsNAt (absEIdx z) m (absEIdx b)) := by
  induction m with
  | zero =>
    intro pers st lst z n b hm hrel hinv
    rw [arena.loop_spec.close_lams_at, closeLamsNAt, ite_eq_left (by scalar_tac)]
    lockstep
  | succ m ih =>
    intro pers st lst z n b hm hrel hinv
    rw [arena.loop_spec.close_lams_at, closeLamsNAt, ite_eq_right (by scalar_tac)]
    lockstep

@[lockstep] theorem close_lams_at_ls {pers st lst} (hrel : AStateRel₀ pers st lst)
    (hinv : AStateInv pers st) (z : arena.handle.EIdx) (n : Std.U64) (b : arena.handle.EIdx) :
    LS pers (fun a b => b = absEIdx a) (arena.loop_spec.close_lams_at pers st z n b) lst
      (closeLamsNAt (absEIdx z) (absU n) (absEIdx b)) := close_lams_at_aux _ z n b rfl hrel hinv

@[lockstep] theorem close_lams_ls {pers st lst} (hrel : AStateRel₀ pers st lst)
    (hinv : AStateInv pers st) (n : Std.U64) (b : arena.handle.EIdx) :
    LS pers (fun a b => b = absEIdx a) (arena.loop_spec.close_lams pers st n b) lst
      (closeLamsN (absU n) (absEIdx b)) := by
  rw [arena.loop_spec.close_lams, closeLamsN]
  lockstep

/-! ## The rule before normalisation -/

theorem app_bvars_aux (m : Nat) : ∀ {pers st lst} (f : arena.handle.EIdx) (k : Std.U64),
    k.val = m → AStateRel₀ pers st lst → AStateInv pers st →
    LS pers (fun a b => b = absEIdx a) (arena.loop_spec.app_bvars pers st f k) lst
      (appBVars (absEIdx f) m) := by
  induction m with
  | zero =>
    intro pers st lst f k hm hrel hinv
    rw [arena.loop_spec.app_bvars, appBVars, ite_eq_left (by scalar_tac)]
    lockstep
  | succ m ih =>
    intro pers st lst f k hm hrel hinv
    rw [arena.loop_spec.app_bvars, appBVars, ite_eq_right (by scalar_tac)]
    lockstep

@[lockstep] theorem app_bvars_ls {pers st lst} (hrel : AStateRel₀ pers st lst)
    (hinv : AStateInv pers st) (f : arena.handle.EIdx) (k : Std.U64) :
    LS pers (fun a b => b = absEIdx a) (arena.loop_spec.app_bvars pers st f k) lst
      (appBVars (absEIdx f) (absU k)) := app_bvars_aux _ f k rfl hrel hinv

theorem eidx_copy_upto_abs {xs out r : alloc.vec.Vec arena.handle.EIdx} {k i : Std.Usize}
    (h : arena.expr_ops.eidx_copy_upto xs k i out = ok r) :
    absEIdxArr r = eidxCopyUpto (absEIdxArr xs) (absSz k) (absSz i) (absEIdxArr out) := by
  have h1 := ExprOps.eidx_copy_upto_refines h
  apply Array.ext'
  simpa [ExprOps.absEIdxArr, ExprOps.absEIdxL, absEIdxArr] using h1.symm

@[lockstep] theorem spec_rule_body_at_ls {pers st lst} (hrel : AStateRel₀ pers st lst)
    (hinv : AStateInv pers st) (i : Std.U64) (sr : arena.core_state.SpecRec) (nf : Std.U64)
    (body : arena.handle.EIdx) :
    LS pers (fun a b => b = absEIdx a) (arena.loop_spec.spec_rule_body_at pers st i sr nf body) lst
      (specRuleBodyAt (absU i) (absSpecRec sr) (absU nf) (absEIdx body)) := by
  rw [arena.loop_spec.spec_rule_body_at, specRuleBodyAt]
  refine LS.bind (spec_const_ls hrel hinv i) rfl (fun _ _ => errArm_ok) ?_
  rintro c _ st1 lst1 rfl hrel hinv
  refine LS.bind (app_bvars_ls hrel hinv c sr.k) rfl (fun _ _ => errArm_ok) ?_
  rintro r _ st2 lst2 rfl hrel hinv
  refine LS.bind_eq fun n1 _ => ?_
  refine LS.bind_eq fun vs0 h0 => ?_
  refine LS.bind_eq fun vs hvs => ?_
  have e : eidxCopyUpto (absSpecRec sr).pre (absSpecRec sr).pre.size 0 #[absEIdx r] = absEIdxArr vs := by
    rw [eidx_copy_upto_abs hvs, absEIdxArr_push h0]
    simp [absSpecRec, absEIdxArr, alloc.vec.Vec.with_capacity, absSz, alloc.vec.Vec.len]
  rw [e, ← core_walk_fuel_abs]
  exact instantiate_lift_fast_ls hrel hinv _ body vs nf

section
attribute [local lockstep_simp] absIRecRule_ctor absIRecRule_nfields absIRecRule_rhs

@[lockstep] theorem spec_rule_body_ls {pers st fe lfe lst} (hx : ExprOpsHyp pers)
    (hrel : AStateRel₀ pers st lst) (hinv : AStateInv pers st) (hctx : CoreCtx pers fe lfe)
    (i : Std.U64) (sr : arena.core_state.SpecRec) (rl : arena.env.IRecRule) :
    LS pers (fun a b => b = absEIdx a) (arena.loop_spec.spec_rule_body pers st fe i sr rl) lst
      (specRuleBody lfe (absU i) (absSpecRec sr) (absIRecRule rl)) := by
  rw [arena.loop_spec.spec_rule_body, specRuleBody]
  lockstep_c2

end

end ConRon.Refine2.Lockstep
