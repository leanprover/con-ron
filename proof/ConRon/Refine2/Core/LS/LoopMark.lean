/-
# `ConRon.Refine2.Core.LS.LoopMark` — markers

Theorem 2 of `arena::loop_spec`, last part: the marker of a term (`mark_of`), the walks that put markers
where a stored body is not evaluated (`mark_stored`), and the arguments with which a loop is entered
(`mark_entry`).
-/
import ConRon.Refine2.Core.LS.LoopSpecialise

-- the Core regions' `lockstep_simp` rules (scoped, task #97-P5-Core round 5)
open scoped ConRon.Refine2.Lockstep.CoreLSReg ConRon.Refine2.Lockstep.PA1.CoreLSReg ConRon.Refine2.Lockstep.PB.CoreLSReg ConRon.Refine2.Lockstep.PC1.CoreLSReg ConRon.Refine2.Lockstep.PC2.CoreLSReg

open Aeneas Aeneas.Std Result
open ConRon.Generated

attribute [-grind] U32.bv_eq_imp_eq UScalar.val_eq_imp

namespace ConRon.Refine2.Lockstep

open ConRon.Arena ConRon.Refine2
open ConRon.Refine2.Lockstep.PC2

/-- A read at the end of a function: its answer, wrapped. -/
theorem LSV.tail {γ δ : Type} {pers : arena.store.PersTier} {R : γ → δ → Prop} {m : Result γ}
    {st : arena.monad.AState} {lst : AState} {x : AM δ} (h : LSV pers R m st lst x) :
    LS pers R (Std.bind m fun o => ok (core.result.Result.Ok o, st)) lst x := by
  intro o st' hm
  obtain ⟨a, ha, h2⟩ := ConRon.Refine.bind_eq_ok_iff.mp hm
  cases Result.ok_injective h2
  exact h a ha

/-- con-leche: ConLeche/Cached/LoopSpec.lean:212-215 knownAsM -/
@[lockstep] theorem known_as_ls {pers st lst} (hrel : AStateRel₀ pers st lst)
    (hinv : AStateInv pers st) (e : arena.handle.EIdx) :
    LS pers (fun a b => b = Option.map absEIdx a) (arena.loop_spec.known_as pers st e) lst
      (knownAs (absEIdx e)) := by
  rw [arena.loop_spec.known_as, knownAs]
  lockstep
  exact (in_c_probe_ls hrel hinv e).tail

/-! ## The marker of a term -/

/-- con-leche: ConLeche/Cached/LoopSpec.lean:529-539 getMarkM -/
@[lockstep] theorem get_mark_ls {pers st lst} (hrel : AStateRel₀ pers st lst)
    (hinv : AStateInv pers st) (body : arena.handle.EIdx) (k : Std.U64) :
    LS pers (fun a b => b = absU a) (arena.loop_spec.get_mark pers st body k) lst
      (getMark (absEIdx body) (absU k)) := by
  rw [arena.loop_spec.get_mark, getMark]
  refine LS.bind_eq fun k1 hk1 => ?_
  rw [← absEIdxNat_key hk1]
  refine LSV.bind (mark_ix_probe_ls hrel hinv k1) rfl ?_
  rintro o _ lst1 rfl hrel hinv
  cases o with
  | some i => exact LS.pure rfl hrel hinv
  | none =>
    dsimp only [Option.map_none]
    refine LS.bind (unspec_ls hrel hinv body) rfl (fun _ _ => errArm_ok) ?_
    rintro out _ st1 lst1 rfl hrel hinv
    refine LS.bind (LS.ofSim₀ fun _ h => intern_n_node_run₀ hrel hinv .Anonymous trivial h) rfl
      (fun _ _ => errArm_ok) ?_
    rintro nm _ st2 lst2 rfl hrel hinv
    refine LSR.bind (empty_levels_ls hrel hinv) rfl (fun _ => errArm_ok) ?_
    rintro us _ lst3 rfl hrel hinv
    refine LS.bind_eq fun i hi => ?_
    refine LS.twin_get_bind ?_
    rw [specs_len_abs hrel hi]
    refine LS.bind_eq fun e he => ?_
    refine LSW.bind (specs_push_ls hrel hinv _) ?_ fun st3 lst3 hrel hinv => ?_
    · simp [absSpecRec, dupId_eidx _ _ he, alloc.vec.Vec.new, absU]
    refine LSW.bind (mark_ix_set_ls hrel hinv k1 i) rfl fun st4 lst4 hrel hinv => ?_
    exact LS.pure rfl hrel hinv

/-- con-leche: ConLeche/Cached/LoopSpec.lean:541-546 markM -/
@[lockstep] theorem mark_of_ls {pers st lst} (hrel : AStateRel₀ pers st lst)
    (hinv : AStateInv pers st) (e : arena.handle.EIdx) :
    LS pers (fun a b => b = absEIdx a) (arena.loop_spec.mark_of pers st e) lst (markOf (absEIdx e)) := by
  rw [arena.loop_spec.mark_of, markOf]
  refine LS.bind_eq fun e1 he => ?_
  refine LS.bind_eq fun pre hpre => ?_
  have h1 : #[absEIdx e] = absEIdxArr pre := by
    rw [absEIdxArr_push hpre, dupId_eidx _ _ he]; simp [absEIdxArr, alloc.vec.Vec.with_capacity]
  rw [h1]
  refine LS.bind (abstract_vars_ls hrel hinv pre) rfl (fun _ _ => errArm_ok) ?_
  rintro ⟨ps, pre1⟩ _ st1 lst1 rfl hrel hinv
  dsimp only
  refine LS.bind_eq fun body hb => ?_
  have hb' : (absEIdxArr pre1).getD 0 (absEIdx e) = absEIdx body := by
    have := get_d_eidx_ls pre1 0#u64 e body hb
    simpa [TwinEq, absEIdxArr, absEIdxList, Array.getD_eq_getD_getElem?] using this
  refine LS.bind_eq fun k hk => ?_
  have hkv : (absUL ps).length = absU k := by
    rw [← Result.ok_injective hk]
    simp only [absU, usize_cast_u64_val', absUL, List.length_map]
    simp [alloc.vec.Vec.len]
  rw [hb', hkv]
  lockstep

/-! ## What stays in a rule -/

theorem is_direct_aux (m : Nat) : ∀ {pers st lst} (fuel : Std.U64) (e : arena.handle.EIdx),
    fuel.val = m → AStateRel₀ pers st lst → AStateInv pers st →
    LSR pers (fun a b => b = a) (arena.loop_spec.is_direct pers st fuel e) st lst
      (isDirect m (absEIdx e)) := by
  induction m with
  | zero =>
    intro pers st lst fuel e hm hrel hinv
    apply LSR.of_LS
    rw [arena.loop_spec.is_direct, isDirect, ite_eq_left (by scalar_tac)]
    lockstep
  | succ m ih =>
    intro pers st lst fuel e hm hrel hinv
    apply LSR.of_LS
    rw [arena.loop_spec.is_direct, isDirect, ite_eq_right (by scalar_tac)]
    lockstep

@[lockstep] theorem is_direct_ls {pers st lst} (hrel : AStateRel₀ pers st lst) (hinv : AStateInv pers st)
    (fuel : Std.U64) (e : arena.handle.EIdx) :
    LSR pers (fun a b => b = a) (arena.loop_spec.is_direct pers st fuel e) st lst
      (isDirect (absU fuel) (absEIdx e)) := is_direct_aux _ fuel e rfl hrel hinv

@[lockstep] theorem is_former_ls {pers fe lfe} (hctx : CoreCtx pers fe lfe) (n : arena.handle.NIdx) :
    LSP (arena.loop_spec.is_former pers fe n) (fun b => TwinEq (isFormer lfe (absNIdx n)) b) := by
  intro b h
  rw [arena.loop_spec.is_former] at h
  obtain ⟨o, ho, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
  unfold isFormer
  rw [← ifenv_find_abs hctx ho]
  rcases o with _ | ci
  · cases Result.ok_injective h; rfl
  · cases ci <;> (cases Result.ok_injective h; rfl)

@[lockstep] theorem keeps_head_ls {pers st fe lfe lst} (hrel : AStateRel₀ pers st lst)
    (hinv : AStateInv pers st) (hctx : CoreCtx pers fe lfe) (e : arena.handle.EIdx) :
    LSR pers (fun a b => b = a) (arena.loop_spec.keeps_head pers st fe e) st lst
      (keepsHead lfe (absEIdx e)) := by
  apply LSR.of_LS
  rw [arena.loop_spec.keeps_head, keepsHead]
  lockstep

theorem is_code_aux (m : Nat) : ∀ {pers st fe lfe lst} (fuel : Std.U64) (e : arena.handle.EIdx),
    fuel.val = m → AStateRel₀ pers st lst → AStateInv pers st → CoreCtx pers fe lfe →
    LSR pers (fun a b => b = a) (arena.loop_spec.is_code pers st fe fuel e) st lst
      (isCode lfe m (absEIdx e)) := by
  induction m with
  | zero =>
    intro pers st fe lfe lst fuel e hm hrel hinv hctx
    apply LSR.of_LS
    rw [arena.loop_spec.is_code, isCode, ite_eq_left (by scalar_tac)]
    lockstep
  | succ m ih =>
    intro pers st fe lfe lst fuel e hm hrel hinv hctx
    apply LSR.of_LS
    rw [arena.loop_spec.is_code, isCode, ite_eq_right (by scalar_tac)]
    lockstep

@[lockstep] theorem is_code_ls {pers st fe lfe lst} (hrel : AStateRel₀ pers st lst)
    (hinv : AStateInv pers st) (hctx : CoreCtx pers fe lfe) (fuel : Std.U64) (e : arena.handle.EIdx) :
    LSR pers (fun a b => b = a) (arena.loop_spec.is_code pers st fe fuel e) st lst
      (isCode lfe (absU fuel) (absEIdx e)) := is_code_aux _ fuel e rfl hrel hinv hctx

/-! ## Rebuilding -/

@[lockstep] theorem upd_app_ls {pers st lst} (hrel : AStateRel₀ pers st lst) (hinv : AStateInv pers st)
    (e f a f2 a2 : arena.handle.EIdx) :
    LS pers (fun a b => b = absEIdx a) (arena.loop_spec.upd_app pers st e f a f2 a2) lst
      (updApp (absEIdx e) (absEIdx f) (absEIdx a) (absEIdx f2) (absEIdx a2)) := by
  rw [arena.loop_spec.upd_app, updApp]
  lockstep

@[lockstep] theorem upd_proj_ls {pers st lst} (hrel : AStateRel₀ pers st lst) (hinv : AStateInv pers st)
    (e : arena.handle.EIdx) (sn : arena.handle.NIdx) (j : Std.U64) (b b2 : arena.handle.EIdx) :
    LS pers (fun a b => b = absEIdx a) (arena.loop_spec.upd_proj pers st e sn j b b2) lst
      (updProj (absEIdx e) (absNIdx sn) (absU j) (absEIdx b) (absEIdx b2)) := by
  rw [arena.loop_spec.upd_proj, updProj]
  lockstep

/-! ## The walk over an argument -/

/-- The three walks, at a fuel. -/
structure MarkArgLS (n : Nat) : Prop where
  arg : ∀ {pers st fe lfe lst} (fuel : Std.U64) (e : arena.handle.EIdx), fuel.val = n →
    AStateRel₀ pers st lst → AStateInv pers st → CoreCtx pers fe lfe →
    LS pers (fun a b => b = absEIdx a) (arena.loop_spec.mark_arg pers st fe fuel e) lst
      (markArg lfe n (absEIdx e))
  app : ∀ {pers st fe lfe lst} (fuel : Std.U64) (e : arena.handle.EIdx), fuel.val = n →
    AStateRel₀ pers st lst → AStateInv pers st → CoreCtx pers fe lfe →
    LS pers (fun a b => b = absEIdx a) (arena.loop_spec.mark_arg_app pers st fe fuel e) lst
      (markArgApp lfe n (absEIdx e))
  args : ∀ {pers st fe lfe lst} (fuel : Std.U64) (e : arena.handle.EIdx), fuel.val = n →
    AStateRel₀ pers st lst → AStateInv pers st → CoreCtx pers fe lfe →
    LS pers (fun a b => b = absEIdx a) (arena.loop_spec.mark_args pers st fe fuel e) lst
      (markArgs lfe n (absEIdx e))

theorem mark_arg_all (n : Nat) : MarkArgLS n := by
  induction n with
  | zero =>
    constructor
    · intro pers st fe lfe lst fuel e hn hrel hinv hctx
      rw [arena.loop_spec.mark_arg, markArg, ite_eq_left (by scalar_tac)]
      lockstep
    · intro pers st fe lfe lst fuel e hn hrel hinv hctx
      rw [arena.loop_spec.mark_arg_app, markArgApp, ite_eq_left (by scalar_tac)]
      lockstep
    · intro pers st fe lfe lst fuel e hn hrel hinv hctx
      rw [arena.loop_spec.mark_args, markArgs, ite_eq_left (by scalar_tac)]
      lockstep
  | succ n ih =>
    obtain ⟨ih1, ih2, ih3⟩ := ih
    constructor
    · intro pers st fe lfe lst fuel e hn hrel hinv hctx
      rw [arena.loop_spec.mark_arg, markArg, ite_eq_right (by scalar_tac)]
      lockstep
    · intro pers st fe lfe lst fuel e hn hrel hinv hctx
      rw [arena.loop_spec.mark_arg_app, markArgApp, ite_eq_right (by scalar_tac)]
      lockstep
    · intro pers st fe lfe lst fuel e hn hrel hinv hctx
      rw [arena.loop_spec.mark_args, markArgs, ite_eq_right (by scalar_tac)]
      lockstep

@[lockstep] theorem mark_arg_ls {pers st fe lfe lst} (hrel : AStateRel₀ pers st lst)
    (hinv : AStateInv pers st) (hctx : CoreCtx pers fe lfe) (fuel : Std.U64) (e : arena.handle.EIdx) :
    LS pers (fun a b => b = absEIdx a) (arena.loop_spec.mark_arg pers st fe fuel e) lst
      (markArg lfe (absU fuel) (absEIdx e)) := (mark_arg_all _).1 fuel e rfl hrel hinv hctx

/-! ## The walk over a body -/

@[lockstep] theorem stuck_arg_ls (p n : Std.U64) :
    LSP (arena.loop_spec.stuck_arg p n)
      (fun o => TwinEq (stuckArg (absU p) (absU n)) (Option.map absU o)) := by
  intro o h
  rw [arena.loop_spec.stuck_arg] at h
  unfold stuckArg
  show _ = _
  by_cases hlt : p.val < n.val
  · rw [ite_eq_left (by scalar_tac)] at h
    obtain ⟨i, hi, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
    obtain ⟨j, hj, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
    have h1 := ConRon.Refine.Nat.usub_val hi
    have h2 := ConRon.Refine.Nat.usub_val hj
    rw [← Result.ok_injective h, ite_eq_left hlt]
    simp [absU, h1, h2]
  · rw [ite_eq_right (by scalar_tac)] at h
    rw [← Result.ok_injective h, ite_eq_right hlt]; rfl

@[lockstep] theorem stuck_pred_ls (n : Option Std.U64) :
    LSP (arena.loop_spec.stuck_pred n) (fun o => TwinEq (stuckPred (Option.map absU n)) (Option.map absU o)) := by
  intro o h
  rw [arena.loop_spec.stuck_pred.eq_def] at h
  show _ = _
  cases n with
  | none => rw [← Result.ok_injective h]; rfl
  | some k =>
    dsimp only at h
    by_cases h0 : k.val = 0
    · rw [ite_eq_left (by scalar_tac)] at h
      rw [← Result.ok_injective h]; simp [stuckPred, absU, h0]
    · rw [ite_eq_right (by scalar_tac)] at h
      obtain ⟨i, hi, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
      have h1 := ConRon.Refine.Nat.usub_val hi
      rw [← Result.ok_injective h]
      obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero h0
      simp [absU, stuckPred, hj, h1]

theorem stuck_here_abs {n : Option Std.U64} {b : Bool} (h : arena.loop_spec.stuck_here n = ok b) :
    (Option.map absU n == some 0) = b := by
  rw [arena.loop_spec.stuck_here.eq_def] at h
  cases n with
  | none => exact Result.ok_injective h
  | some k =>
    rw [← Result.ok_injective h, Bool.eq_iff_iff]
    simp only [Option.map_some, beq_iff_eq, Option.some.injEq, decide_eq_true_eq, absU]
    exact ⟨fun h => UScalar.eq_of_val_eq h, fun h => by rw [h]; rfl⟩

@[lockstep] theorem stuck_on_ls {pers st fe lfe lst} (hrel : AStateRel₀ pers st lst)
    (hinv : AStateInv pers st) (hctx : CoreCtx pers fe lfe) (h e : arena.handle.EIdx) :
    LSR pers (fun a b => b = Option.map absU a) (arena.loop_spec.stuck_on pers st fe h e) st lst
      (stuckOn lfe (absEIdx h) (absEIdx e)) := by
  apply LSR.of_LS
  rw [arena.loop_spec.stuck_on, stuckOn]
  lockstep_c2

@[lockstep] theorem is_forced_arg_ls {pers st fe lfe lst} (hrel : AStateRel₀ pers st lst)
    (hinv : AStateInv pers st) (hctx : CoreCtx pers fe lfe) (h : arena.handle.EIdx) :
    LS pers (fun a b => b = a) (arena.loop_spec.is_forced_arg pers st fe h) lst
      (isForcedArg lfe (absEIdx h)) := by
  rw [arena.loop_spec.is_forced_arg, isForcedArg]
  lockstep_c2

/-- The three walks, at a fuel. -/
structure MarkBodyLS (n : Nat) : Prop where
  body : ∀ {pers st fe lfe lst} (fuel : Std.U64) (e : arena.handle.EIdx), fuel.val = n →
    AStateRel₀ pers st lst → AStateInv pers st → CoreCtx pers fe lfe →
    LS pers (fun a b => b = absEIdx a) (arena.loop_spec.mark_body pers st fe fuel e) lst
      (markBody lfe n (absEIdx e))
  forced : ∀ {pers st fe lfe lst} (fuel : Std.U64) (e : arena.handle.EIdx), fuel.val = n →
    AStateRel₀ pers st lst → AStateInv pers st → CoreCtx pers fe lfe →
    LS pers (fun a b => b = absEIdx a) (arena.loop_spec.mark_forced pers st fe fuel e) lst
      (markForced lfe n (absEIdx e))
  spine : ∀ {pers st fe lfe lst} (fuel : Std.U64) (e : arena.handle.EIdx) (k : Option Std.U64),
    fuel.val = n → AStateRel₀ pers st lst → AStateInv pers st → CoreCtx pers fe lfe →
    LS pers (fun a b => b = absEIdx a) (arena.loop_spec.mark_spine pers st fe fuel e k) lst
      (markSpine lfe n (absEIdx e) (Option.map absU k))

theorem mark_body_all (n : Nat) : MarkBodyLS n := by
  induction n with
  | zero =>
    constructor
    · intro pers st fe lfe lst fuel e hn hrel hinv hctx
      rw [arena.loop_spec.mark_body, markBody, ite_eq_left (by scalar_tac)]
      lockstep
    · intro pers st fe lfe lst fuel e hn hrel hinv hctx
      rw [arena.loop_spec.mark_forced, markForced, ite_eq_left (by scalar_tac)]
      lockstep
    · intro pers st fe lfe lst fuel e k hn hrel hinv hctx
      rw [arena.loop_spec.mark_spine, markSpine, ite_eq_left (by scalar_tac)]
      lockstep
  | succ n ih =>
    obtain ⟨ih1, ih2, ih3⟩ := ih
    constructor
    · intro pers st fe lfe lst fuel e hn hrel hinv hctx
      rw [arena.loop_spec.mark_body, markBody, ite_eq_right (by scalar_tac)]
      lockstep
    · intro pers st fe lfe lst fuel e hn hrel hinv hctx
      rw [arena.loop_spec.mark_forced, markForced, ite_eq_right (by scalar_tac)]
      lockstep
    · intro pers st fe lfe lst fuel e k hn hrel hinv hctx
      rw [arena.loop_spec.mark_spine, markSpine, ite_eq_right (by scalar_tac)]
      -- whether the last argument is the one that the head is stuck on, on both sides
      obtain ⟨b, hb⟩ : ∃ b, arena.loop_spec.stuck_here k = ok b := by
        rw [arena.loop_spec.stuck_here.eq_def]; cases k <;> exact ⟨_, rfl⟩
      rw [stuck_here_abs hb]
      simp only [hb, bind_ok]
      cases b <;> simp only [ite_true, Bool.false_eq_true, ite_false, Std.bind_assoc] <;> lockstep

/-- con-leche: ConLeche/Cached/LoopSpec.lean:667-672 markStoredM -/
@[lockstep] theorem mark_stored_ls {pers st fe lfe lst} (hrel : AStateRel₀ pers st lst)
    (hinv : AStateInv pers st) (hctx : CoreCtx pers fe lfe) (e : arena.handle.EIdx) :
    LS pers (fun a b => b = absEIdx a) (arena.loop_spec.mark_stored pers st fe e) lst
      (markStored lfe (absEIdx e)) := by
  rw [arena.loop_spec.mark_stored, markStored, ← core_walk_fuel_abs]
  refine LS.bind ((mark_body_all _).1 arena.core.CORE_WALK_FUEL e rfl hrel hinv hctx) rfl
    (fun _ _ => errArm_ok) ?_
  rintro r _ st1 lst1 rfl hrel hinv
  lockstep

/-! ## The arguments of a loop -/

@[lockstep] theorem mark_code_one_ls {pers st fe lfe lst} (hrel : AStateRel₀ pers st lst)
    (hinv : AStateInv pers st) (hctx : CoreCtx pers fe lfe) (a : arena.handle.EIdx) :
    LS pers (fun a b => b = absEIdx a) (arena.loop_spec.mark_code_one pers st fe a) lst
      (markCodeOne lfe (absEIdx a)) := by
  rw [arena.loop_spec.mark_code_one, markCodeOne]
  lockstep

theorem mark_code_aux (m : Nat) : ∀ {pers st fe lfe lst} (args : alloc.vec.Vec arena.handle.EIdx)
    (i : Std.Usize) (out : alloc.vec.Vec arena.handle.EIdx), args.val.length - i.val = m →
    AStateRel₀ pers st lst → AStateInv pers st → CoreCtx pers fe lfe →
    LS pers (fun a b => b = absEIdxArr a) (arena.loop_spec.mark_code pers st fe args i out) lst
      (markCode lfe (absEIdxArr args) (absSz i) (absEIdxArr out)) := by
  induction m with
  | zero =>
    intro pers st fe lfe lst args i out hm hrel hinv hctx
    rw [arena.loop_spec.mark_code, markCode]
    rw [dite_eq_right (by simp [absEIdxArr, absSz]; omega), ite_eq_left (by scalar_tac)]
    exact LS.pure rfl hrel hinv
  | succ m ih =>
    intro pers st fe lfe lst args i out hm hrel hinv hctx
    rw [arena.loop_spec.mark_code, markCode]
    rw [dite_eq_left (by simp [absEIdxArr, absSz]; omega), ite_eq_right (by scalar_tac)]
    refine LS.bind_eq fun e he => ?_
    obtain ⟨_, hx⟩ := ExprOps.vecIndexAt he
    have hxL : (absEIdxArr args)[absSz i]'(by simp [absEIdxArr, absSz]; omega) = absEIdx e := by
      simp [absEIdxArr, absSz, hx]
    rw [hxL]
    refine LS.bind (mark_code_one_ls hrel hinv hctx e) rfl (fun _ _ => errArm_ok) ?_
    rintro b _ st1 lst1 rfl hrel hinv
    refine LS.bind_eq fun out1 ho => ?_
    refine LS.bind_eq fun i1 hi1 => ?_
    have hi1v : i1.val = i.val + 1 := by simpa using ConRon.Refine.Nat.uadd_val hi1
    rw [← absEIdxArr_push ho, show absSz i + 1 = absSz i1 from hi1v.symm]
    exact ih args i1 out1 (by omega) hrel hinv hctx

theorem any_code_aux (m : Nat) : ∀ {pers st fe lfe lst} (args : alloc.vec.Vec arena.handle.EIdx)
    (i : Std.Usize), args.val.length - i.val = m →
    AStateRel₀ pers st lst → AStateInv pers st → CoreCtx pers fe lfe →
    LSR pers (fun a b => b = a) (arena.loop_spec.any_code pers st fe args i) st lst
      (anyCode lfe (absEIdxArr args) (absSz i)) := by
  induction m with
  | zero =>
    intro pers st fe lfe lst args i hm hrel hinv hctx
    apply LSR.of_LS
    rw [arena.loop_spec.any_code, anyCode]
    rw [dite_eq_right (by simp [absEIdxArr, absSz]; omega), ite_eq_left (by scalar_tac)]
    exact LS.rust_ok_bind (LS.pure rfl hrel hinv)
  | succ m ih =>
    intro pers st fe lfe lst args i hm hrel hinv hctx
    apply LSR.of_LS
    rw [arena.loop_spec.any_code, anyCode]
    rw [dite_eq_left (by simp [absEIdxArr, absSz]; omega), ite_eq_right (by scalar_tac)]
    simp only [Std.bind_assoc]
    refine LS.bind_eq fun e he => ?_
    obtain ⟨_, hx⟩ := ExprOps.vecIndexAt he
    have hxL : (absEIdxArr args)[absSz i]'(by simp [absEIdxArr, absSz]; omega) = absEIdx e := by
      simp [absEIdxArr, absSz, hx]
    rw [hxL]
    lockstep

/-- con-leche: ConLeche/Cached/LoopSpec.lean:681-685 markEntryM -/
@[lockstep] theorem mark_entry_ls {pers st fe lfe lst} (hrel : AStateRel₀ pers st lst)
    (hinv : AStateInv pers st) (hctx : CoreCtx pers fe lfe) (args : alloc.vec.Vec arena.handle.EIdx) :
    LS pers (fun a b => b = absEIdxArr a) (arena.loop_spec.mark_entry pers st fe args) lst
      (markEntry lfe (absEIdxArr args)) := by
  rw [arena.loop_spec.mark_entry, markEntry]
  refine LSR.bind (any_code_aux _ args 0#usize rfl hrel hinv hctx) rfl (fun _ => errArm_ok) ?_
  rintro _ b lst1 rfl hrel hinv
  cases b with
  | false => exact LS.pure rfl hrel hinv
  | true =>
    have := mark_code_aux _ args 0#usize
      (alloc.vec.Vec.with_capacity arena.handle.EIdx (alloc.vec.Vec.len args)) rfl hrel hinv hctx
    simpa [absEIdxArr, alloc.vec.Vec.with_capacity, absSz] using this

/-- con-leche: ConLeche/Cached/CoreC.lean:1457-1478 loopIotaI — the parameters of a specialised recursor. -/
theorem push_bvars_aux (m : Nat) : ∀ {pers st lst} (ps : alloc.vec.Vec Std.U64) (q : Std.Usize)
    (out : alloc.vec.Vec arena.handle.EIdx), ps.val.length - q.val = m →
    AStateRel₀ pers st lst → AStateInv pers st →
    LS pers (fun a b => b = absEIdxArr a) (arena.loop_spec.push_bvars pers st ps q out) lst
      (pushBVars ((absUL ps).drop q.val) (absEIdxArr out)) := by
  induction m with
  | zero =>
    intro pers st lst ps q out hm hrel hinv
    rw [arena.loop_spec.push_bvars, List.drop_eq_nil_of_le (by simp [absUL]; omega), pushBVars,
      ite_eq_left (by scalar_tac)]
    exact LS.pure rfl hrel hinv
  | succ m ih =>
    intro pers st lst ps q out hm hrel hinv
    have hqL : q.val < (absUL ps).length := by simp [absUL]; omega
    rw [arena.loop_spec.push_bvars, List.drop_eq_getElem_cons hqL, pushBVars, ite_eq_right (by scalar_tac)]
    refine LS.bind_eq fun p hp => ?_
    obtain ⟨_, hx⟩ := ExprOps.vecIndexAt hp
    have hxL : (absUL ps)[q.val] = absU p := by simp [absUL, hx]
    rw [hxL]
    refine LS.bind (intern_e_bvar_ls hrel hinv p) rfl (fun _ _ => errArm_ok) ?_
    rintro b _ st1 lst1 rfl hrel hinv
    refine LS.bind_eq fun out1 ho => ?_
    refine LS.bind_eq fun q1 hq1 => ?_
    have hq1v : q1.val = q.val + 1 := by simpa using ConRon.Refine.Nat.uadd_val hq1
    rw [← absEIdxArr_push ho, ← hq1v]
    exact ih ps q1 out1 (by omega) hrel hinv

@[lockstep] theorem push_bvars_ls {pers st lst} (hrel : AStateRel₀ pers st lst)
    (hinv : AStateInv pers st) (ps : alloc.vec.Vec Std.U64) :
    LS pers (fun a b => b = absEIdxArr a)
      (arena.loop_spec.push_bvars pers st ps 0#usize (alloc.vec.Vec.new arena.handle.EIdx)) lst
      (pushBVars (absUL ps) #[]) := push_bvars_aux _ ps 0#usize _ rfl hrel hinv

end ConRon.Refine2.Lockstep
