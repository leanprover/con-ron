/-
# `ConRon.Refine2.Core.LS.LoopSpecialise` — specialising a normalised body; the hot definitions

Theorem 2 of `arena::loop_spec`, third part: what may be specialised, the walk that specialises what a
normalised body is stuck on, the operations on literals, and the definitions that a body calls.
-/
import ConRon.Refine2.Core.LS.LoopMake

-- the Core regions' `lockstep_simp` rules (scoped, task #97-P5-Core round 5)
open scoped ConRon.Refine2.Lockstep.CoreLSReg ConRon.Refine2.Lockstep.PA1.CoreLSReg ConRon.Refine2.Lockstep.PB.CoreLSReg ConRon.Refine2.Lockstep.PC1.CoreLSReg ConRon.Refine2.Lockstep.PC2.CoreLSReg

open Aeneas Aeneas.Std Result
open ConRon.Generated

attribute [-grind] U32.bv_eq_imp_eq UScalar.val_eq_imp

namespace ConRon.Refine2.Lockstep

open ConRon.Arena ConRon.Refine2

/-! ## What may be specialised -/

theorem ctor_params_abs {pers : arena.store.PersTier} {fe lfe} (hctx : CoreCtx pers fe lfe)
    {rules : alloc.vec.Vec arena.env.IRecRule} {n : Std.U64}
    (h : arena.loop_spec.ctor_params pers fe rules = ok n) :
    ctorParams lfe (List.map absIRecRule rules.val) = absU n := by
  rw [arena.loop_spec.ctor_params] at h
  match hr : rules.val with
  | [] =>
    rw [ite_eq_left (by scalar_tac)] at h
    cases Result.ok_injective h; rfl
  | r0 :: rs =>
    rw [ite_eq_right (by have := congrArg List.length hr; simp at this; scalar_tac)] at h
    obtain ⟨ir, hir, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
    obtain ⟨_, hx⟩ := ExprOps.vecIndexAt hir
    obtain rfl : ir = r0 := by simp [hr] at hx; exact hx.symm
    obtain ⟨o, ho, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
    rw [List.map_cons, ctorParams, show (absIRecRule ir).ctor = absNIdx ir.ctor from rfl,
      ← ifenv_find_abs hctx ho]
    rcases o with _ | ci
    · cases Result.ok_injective h; rfl
    · cases ci <;> (cases Result.ok_injective h; rfl)

@[lockstep] theorem ctor_params_ls {pers fe lfe} (hctx : CoreCtx pers fe lfe)
    (rules : alloc.vec.Vec arena.env.IRecRule) :
    LSP (arena.loop_spec.ctor_params pers fe rules)
      (fun n => TwinEq (ctorParams lfe (List.map absIRecRule rules.val)) (absU n)) :=
  fun _ h => ctor_params_abs hctx h

theorem specialisable_rules_aux {pers : arena.store.PersTier} {fe lfe} (hctx : CoreCtx pers fe lfe)
    {isK : Bool} {nP : Std.U64} {rules : alloc.vec.Vec arena.env.IRecRule} (m : Nat) :
    ∀ {i : Std.Usize} {b : Bool}, rules.val.length - i.val = m →
      arena.loop_spec.specialisable_rules pers fe isK nP rules i = ok b →
      specialisableRules lfe isK (absU nP) (List.map absIRecRule (rules.val.drop i.val)) = b := by
  induction m with
  | zero =>
    intro i b hm h
    rw [arena.loop_spec.specialisable_rules, ite_eq_left (by scalar_tac)] at h
    cases Result.ok_injective h
    rw [List.drop_eq_nil_of_le (by omega)]; rfl
  | succ m ih =>
    intro i b hm h
    rw [arena.loop_spec.specialisable_rules, ite_eq_right (by scalar_tac)] at h
    obtain ⟨ir, hir, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
    obtain ⟨_, hx⟩ := ExprOps.vecIndexAt hir
    obtain ⟨o, ho, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
    rw [List.drop_eq_getElem_cons (by omega : i.val < rules.val.length), List.map_cons, hx,
      specialisableRules, show (absIRecRule ir).ctor = absNIdx ir.ctor from rfl,
      ← ifenv_find_abs hctx ho]
    rcases o with _ | ci
    · cases Result.ok_injective h; rfl
    · cases ci with
      | CtorInfo cvj nP2 nF T =>
        simp only [Option.map_some, absIConstantInfo] at h ⊢
        by_cases he : nP2 = nP
        · rw [ite_eq_left he] at h
          obtain ⟨n, hn, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
          obtain ⟨b1, hb1, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
          have hb := iota_no_cert_abs hctx hb1
          have hn' : recFireLevelCount (absIRecRule ir) (absIConstantVal cvj).levelParams = absU n :=
            (rec_fire_level_count_abs hn).symm
          rw [hn', ← hb, he]
          cases b1 with
          | false =>
            simp only [Bool.false_eq_true, ite_false] at h
            cases Result.ok_injective h; simp
          | true =>
            simp only [ite_true] at h
            obtain ⟨i1, hi1, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
            have hi1v : i1.val = i.val + 1 := by simpa using ConRon.Refine.Nat.uadd_val hi1
            simp only [BEq.rfl, Bool.and_self, ite_true]
            rw [← hi1v]
            exact ih (by omega) h
        · rw [ite_eq_right he] at h
          cases Result.ok_injective h
          have : (absU nP2 == absU nP) = false :=
            beq_eq_false_iff_ne.mpr fun h => he (UScalar.eq_of_val_eq h)
          simp [this]
      | _ => cases Result.ok_injective h; rfl

@[lockstep] theorem specialisable_rules_ls {pers fe lfe} (hctx : CoreCtx pers fe lfe) (isK : Bool)
    (nP : Std.U64) (rules : alloc.vec.Vec arena.env.IRecRule) :
    LSP (arena.loop_spec.specialisable_rules pers fe isK nP rules 0#usize)
      (fun b => TwinEq (specialisableRules lfe isK (absU nP) (List.map absIRecRule rules.val)) b) :=
  fun _ h => by
    have := specialisable_rules_aux hctx _ rfl h
    simp only [show (0#usize : Std.Usize).val = 0 from rfl, List.drop_zero] at this
    exact this

@[lockstep] theorem specialisable_ls {pers st fe lfe lst} (hrel : AStateRel₀ pers st lst)
    (hinv : AStateInv pers st) (hctx : CoreCtx pers fe lfe) (cv : arena.env.IConstantVal)
    (us : arena.handle.LsIdx) (mI rP : Std.U64) (isK : Bool)
    (rules : alloc.vec.Vec arena.env.IRecRule) :
    LSR pers (fun a b => b = a) (arena.loop_spec.specialisable pers st fe cv us mI rP isK rules) st lst
      (specialisable lfe (absIConstantVal cv) (absLsIdx us) (absU mI) (absU rP) isK
        (List.map absIRecRule rules.val)) := by
  apply LSR.of_LS
  rw [arena.loop_spec.specialisable, specialisable]
  lockstep_c2

/-! ## Vectors -/

theorem set_eidx_abs {args r : alloc.vec.Vec arena.handle.EIdx} {i : Std.Usize} {x : arena.handle.EIdx}
    (h : arena.loop_spec.set_eidx args i x = ok r) :
    setEidx (absEIdxArr args) (absSz i) (absEIdx x) = absEIdxArr r := by
  rw [arena.loop_spec.set_eidx] at h
  obtain ⟨o1, h1, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
  obtain ⟨o2, h2, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
  obtain ⟨i1, h3, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
  have h3v : i1.val = i.val + 1 := by simpa using ConRon.Refine.Nat.uadd_val h3
  rw [eidx_copy_upto_abs h, absEIdxArr_push h2, eidx_copy_upto_abs h1]
  unfold setEidx
  simp only [absSz, h3v]
  simp [absEIdxArr, alloc.vec.Vec.with_capacity, alloc.vec.Vec.len]

@[lockstep] theorem set_eidx_ls (args : alloc.vec.Vec arena.handle.EIdx) (i : Std.Usize)
    (x : arena.handle.EIdx) :
    LSP (arena.loop_spec.set_eidx args i x)
      (fun r => TwinEq (setEidx (absEIdxArr args) (absSz i) (absEIdx x)) (absEIdxArr r)) :=
  fun _ h => set_eidx_abs h

theorem any_non_bvar_aux (args : alloc.vec.Vec arena.handle.EIdx) (k : Std.Usize) (m : Nat) :
    ∀ {i : Std.Usize} {b : Bool}, k.val - i.val = m → arena.loop_spec.any_non_bvar args i k = ok b →
      anyNonBVar (absEIdxArr args) (absSz i) (absSz k) = b := by
  induction m with
  | zero =>
    intro i b hm h
    rw [arena.loop_spec.any_non_bvar, ite_eq_right (by scalar_tac)] at h
    cases Result.ok_injective h
    rw [anyNonBVar, dite_eq_right (by simp only [absSz]; omega)]
  | succ m ih =>
    intro i b hm h
    rw [arena.loop_spec.any_non_bvar, ite_eq_left (by scalar_tac)] at h
    dsimp only at h
    rw [anyNonBVar]
    by_cases hi : i.val < args.val.length
    · rw [ite_eq_left (by scalar_tac)] at h
      rw [dite_eq_left (by simp [absEIdxArr, absSz]; omega)]
      obtain ⟨e, he, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
      obtain ⟨_, hx⟩ := ExprOps.vecIndexAt he
      obtain ⟨t, ht, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
      have hxL : (absEIdxArr args)[absSz i]'(by simp [absEIdxArr, absSz]; omega) = absEIdx e := by
        simp [absEIdxArr, absSz, hx]
      rw [hxL, eidx_tag_abs ht]
      by_cases h1 : t = arena.handle.ETAG_BVAR
      · rw [ite_eq_left h1] at h
        rw [ite_eq_left ((etag_dec etag_bvar_abs).mpr h1)]
        obtain ⟨i1, hi1, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
        have hi1v : i1.val = i.val + 1 := by simpa using ConRon.Refine.Nat.uadd_val hi1
        rw [show absSz i + 1 = absSz i1 from hi1v.symm]
        exact ih (by omega) h
      · rw [ite_eq_right h1] at h
        rw [ite_eq_right (fun hx => h1 ((etag_dec etag_bvar_abs).mp hx))]
        exact Result.ok_injective h
    · rw [ite_eq_right (by scalar_tac)] at h
      cases Result.ok_injective h
      rw [dite_eq_right (by simp [absEIdxArr, absSz]; omega)]

@[lockstep] theorem any_non_bvar_ls (args : alloc.vec.Vec arena.handle.EIdx) (k : Std.Usize) :
    LSP (arena.loop_spec.any_non_bvar args 0#usize k)
      (fun b => TwinEq (anyNonBVar (absEIdxArr args) 0 (absSz k)) b) :=
  fun _ h => any_non_bvar_aux args k _ rfl h

/-! ## The operations on literals -/

@[lockstep] theorem rule_nat_var_ls {pers st lst} (hrel : AStateRel₀ pers st lst)
    (hinv : AStateInv pers st) (first : Bool) (ctor : arena.handle.NIdx) :
    LSR pers (fun a b => b = Option.map absU a) (arena.loop_spec.rule_nat_var st first ctor) st lst
      (ruleNatVar first (absNIdx ctor)) := by
  apply LSR.of_LS
  rw [arena.loop_spec.rule_nat_var, ruleNatVar]
  lockstep

@[lockstep] theorem lit_op_arity_ls {pers st lst} (hrel : AStateRel₀ pers st lst)
    (hinv : AStateInv pers st) (c : arena.handle.NIdx) :
    LS pers (fun a b => b = Option.map absU a) (arena.loop_spec.lit_op_arity st c) lst
      (litOpArity? (absNIdx c)) := by
  rw [arena.loop_spec.lit_op_arity, litOpArity?]
  lockstep

@[lockstep] theorem is_pending_lit_op_ls {pers st lst} (hrel : AStateRel₀ pers st lst)
    (hinv : AStateInv pers st) (body opn : Bool) (c : arena.handle.NIdx) (nargs : Std.U64) :
    LS pers (fun a b => b = a) (arena.loop_spec.is_pending_lit_op st body opn c nargs) lst
      (isPendingLitOp body opn (absNIdx c) (absU nargs)) := by
  rw [arena.loop_spec.is_pending_lit_op, isPendingLitOp]
  lockstep
  rename_i n hopn
  refine LS.pure ?_ hrel hinv
  have : (nargs = n) ↔ nargs.val = n.val := ⟨fun h => h ▸ rfl, Std.UScalar.eq_of_val_eq⟩
  have hlt : ¬ absU nargs < absU n := by simpa [absU] using hc
  rw [Bool.eq_false_iff.mpr hopn, decide_eq_false hlt]
  simp [this]
  rfl

attribute [local lockstep_inline] arena.loop_spec.lit_op_names_rest

@[lockstep] theorem lit_op_names_ls {pers st lst} (hrel : AStateRel₀ pers st lst)
    (hinv : AStateInv pers st) :
    LS pers (fun a b => b = absNIdxList a) (arena.loop_spec.lit_op_names st) lst litOpNames := by
  rw [arena.loop_spec.lit_op_names, litOpNames]
  lockstep

theorem all_defn_or_absent_aux {pers : arena.store.PersTier} {fe lfe} (hctx : CoreCtx pers fe lfe)
    {ns : alloc.vec.Vec arena.handle.NIdx} (m : Nat) :
    ∀ {i : Std.Usize} {b : Bool}, ns.val.length - i.val = m →
      arena.loop_spec.all_defn_or_absent pers fe ns i = ok b →
      allDefnOrAbsent lfe (List.map absNIdx (ns.val.drop i.val)) = b := by
  induction m with
  | zero =>
    intro i b hm h
    rw [arena.loop_spec.all_defn_or_absent, ite_eq_left (by scalar_tac)] at h
    cases Result.ok_injective h
    rw [List.drop_eq_nil_of_le (by omega)]; rfl
  | succ m ih =>
    intro i b hm h
    rw [arena.loop_spec.all_defn_or_absent, ite_eq_right (by scalar_tac)] at h
    obtain ⟨n, hn, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
    obtain ⟨_, hx⟩ := ExprOps.vecIndexAt hn
    obtain ⟨o, ho, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
    rw [List.drop_eq_getElem_cons (by omega : i.val < ns.val.length), List.map_cons, hx,
      allDefnOrAbsent, ← ifenv_find_abs hctx ho]
    have next : ∀ {i1 : Std.Usize}, i + 1#usize = ok i1 →
        arena.loop_spec.all_defn_or_absent pers fe ns i1 = ok b →
        allDefnOrAbsent lfe (List.map absNIdx (ns.val.drop (i.val + 1))) = b := by
      intro i1 hi1 h
      have hi1v : i1.val = i.val + 1 := by simpa using ConRon.Refine.Nat.uadd_val hi1
      rw [← hi1v]; exact ih (by omega) h
    rcases o with _ | ci
    · obtain ⟨i1, hi1, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
      exact next hi1 h
    · cases ci with
      | DefnInfo cv v hint =>
        obtain ⟨i1, hi1, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
        exact next hi1 h
      | _ => cases Result.ok_injective h; rfl

@[lockstep] theorem all_defn_or_absent_ls {pers fe lfe} (hctx : CoreCtx pers fe lfe)
    (ns : alloc.vec.Vec arena.handle.NIdx) :
    LSP (arena.loop_spec.all_defn_or_absent pers fe ns 0#usize)
      (fun b => TwinEq (allDefnOrAbsent lfe (absNIdxList ns)) b) :=
  fun _ h => by
    have := all_defn_or_absent_aux hctx _ rfl h
    simp only [show (0#usize : Std.Usize).val = 0 from rfl, List.drop_zero] at this
    exact this

@[lockstep] theorem plain_ctor_or_absent_ls {pers fe lfe} (hctx : CoreCtx pers fe lfe)
    (n : arena.handle.NIdx) :
    LSP (arena.loop_spec.plain_ctor_or_absent pers fe n)
      (fun b => TwinEq (plainCtorOrAbsent lfe (absNIdx n)) b) := by
  intro b h
  rw [arena.loop_spec.plain_ctor_or_absent] at h
  obtain ⟨o, ho, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
  unfold plainCtorOrAbsent
  rw [← ifenv_find_abs hctx ho]
  rcases o with _ | ci
  · cases Result.ok_injective h; rfl
  · cases ci with
    | CtorInfo cv _ _ _ =>
      obtain ⟨t, ht, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
      cases Result.ok_injective h
      show (!((absEIdx cv.ty).tag == ETag.forallE)) = _
      rw [eidx_tag_abs ht]
      by_cases h1 : t = arena.handle.ETAG_FORALL_E
      · rw [(etag_dec etag_forallE_abs).mpr h1, h1]; simp
      · rw [Bool.eq_false_iff.mpr (fun hx => h1 ((etag_dec etag_forallE_abs).mp hx))]
        simp [h1]
    | _ => cases Result.ok_injective h; rfl

@[lockstep] theorem ctor_or_absent_ls {pers fe lfe} (hctx : CoreCtx pers fe lfe)
    (n : arena.handle.NIdx) :
    LSP (arena.loop_spec.ctor_or_absent pers fe n)
      (fun b => TwinEq (ctorOrAbsent lfe (absNIdx n)) b) := by
  intro b h
  rw [arena.loop_spec.ctor_or_absent] at h
  obtain ⟨o, ho, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
  unfold ctorOrAbsent
  rw [← ifenv_find_abs hctx ho]
  rcases o with _ | ci
  · cases Result.ok_injective h; rfl
  · cases ci <;> (cases Result.ok_injective h; rfl)

@[lockstep] theorem is_stored_ctor_ls {pers fe lfe} (hctx : CoreCtx pers fe lfe)
    (n : arena.handle.NIdx) :
    LSP (arena.loop_spec.is_stored_ctor pers fe n)
      (fun b => TwinEq (isStoredCtor lfe (absNIdx n)) b) := by
  intro b h
  rw [arena.loop_spec.is_stored_ctor] at h
  obtain ⟨o, ho, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
  unfold isStoredCtor
  rw [← ifenv_find_abs hctx ho]
  rcases o with _ | ci
  · cases Result.ok_injective h; rfl
  · cases ci <;> (cases Result.ok_injective h; rfl)

@[lockstep] theorem lit_ops_ok_ls {pers st fe lfe lst} (hrel : AStateRel₀ pers st lst)
    (hinv : AStateInv pers st) (hctx : CoreCtx pers fe lfe) :
    LS pers (fun a b => b = a) (arena.loop_spec.lit_ops_ok pers st fe) lst (litOpsOk lfe) := by
  rw [arena.loop_spec.lit_ops_ok, litOpsOk]
  lockstep

/-! ## The walk -/

/-- The twin tests a stored count against the spine and reads the spine there, `if h : p < args.size`;
the Rust's position of the count (`clamp_to`) takes its place, the reads with it. -/
macro "loop_pos" : tactic => `(tactic| (
  simp only [TwinEq] at *
  first
  | refine LS.twin_dite_pos ?hpos ?_
    case hpos =>
      simp only [List.size_toArray, List.length_map]; simp only [*, absSz] <;> scalar_tac
    try simp only [← getElem!_pos]
  | refine LS.twin_dite_neg ?hpos ?_
    case hpos =>
      simp only [List.size_toArray, List.length_map]; simp only [*, absSz] <;> scalar_tac
  try simp only [List.size_toArray, List.length_map, *]))

attribute [local lockstep_simp] map_getElem!_absEIdx

/-- The four walks of `specialise`, at a fuel. -/
structure SpecialiseLS (n : Nat) : Prop where
  spec : ∀ {pers st fe lfe lst} (fuel : Std.U64) (e : arena.handle.EIdx), fuel.val = n →
    AStateRel₀ pers st lst → AStateInv pers st → CoreCtx pers fe lfe →
    LS pers (fun a b => b = absEIdx a) (arena.loop_spec.specialise pers st fe fuel e) lst
      (specialise lfe n (absEIdx e))
  const : ∀ {pers st fe lfe lst} (fuel : Std.U64) (e h : arena.handle.EIdx), fuel.val = n →
    AStateRel₀ pers st lst → AStateInv pers st → CoreCtx pers fe lfe →
    LS pers (fun a b => b = absEIdx a) (arena.loop_spec.specialise_const pers st fe fuel e h) lst
      (specialiseConst lfe n (absEIdx e) (absEIdx h))
  atSpec : ∀ {pers st fe lfe lst} (fuel : Std.U64) (e : arena.handle.EIdx), fuel.val = n →
    AStateRel₀ pers st lst → AStateInv pers st → CoreCtx pers fe lfe →
    LS pers (fun a b => b = absEIdx a) (arena.loop_spec.specialise_spec pers st fe fuel e) lst
      (specialiseSpec lfe n (absEIdx e))
  head : ∀ {pers st fe lfe lst} (fuel : Std.U64) (e : arena.handle.EIdx), fuel.val = n →
    AStateRel₀ pers st lst → AStateInv pers st → CoreCtx pers fe lfe →
    LS pers (fun a b => b = absEIdx a) (arena.loop_spec.specialise_head pers st fe fuel e) lst
      (specialiseHead lfe n (absEIdx e))

theorem specialise_all (n : Nat) : SpecialiseLS n := by
  induction n with
  | zero =>
    constructor
    · intro pers st fe lfe lst fuel e hn hrel hinv hctx
      rw [arena.loop_spec.specialise, specialise, ite_eq_left (by scalar_tac)]
      lockstep
    · intro pers st fe lfe lst fuel e h hn hrel hinv hctx
      rw [arena.loop_spec.specialise_const, specialiseConst, ite_eq_left (by scalar_tac)]
      lockstep
    · intro pers st fe lfe lst fuel e hn hrel hinv hctx
      rw [arena.loop_spec.specialise_spec, specialiseSpec, ite_eq_left (by scalar_tac)]
      lockstep
    · intro pers st fe lfe lst fuel e hn hrel hinv hctx
      rw [arena.loop_spec.specialise_head, specialiseHead, ite_eq_left (by scalar_tac)]
      lockstep
  | succ n ih =>
    obtain ⟨ih1, ih2, ih3, ih4⟩ := ih
    constructor
    · intro pers st fe lfe lst fuel e hn hrel hinv hctx
      rw [arena.loop_spec.specialise, specialise, ite_eq_right (by scalar_tac)]
      lockstep
    · intro pers st fe lfe lst fuel e h hn hrel hinv hctx
      rw [arena.loop_spec.specialise_const, specialiseConst, ite_eq_right (by scalar_tac)]
      lockstep_c2
      all_goals (loop_pos; lockstep_c2)
    · intro pers st fe lfe lst fuel e hn hrel hinv hctx
      rw [arena.loop_spec.specialise_spec, specialiseSpec, ite_eq_right (by scalar_tac)]
      lockstep_c2
      all_goals (loop_pos; lockstep_c2)
    · intro pers st fe lfe lst fuel e hn hrel hinv hctx
      rw [arena.loop_spec.specialise_head, specialiseHead, ite_eq_right (by scalar_tac)]
      lockstep

@[lockstep] theorem specialise_ls {pers st fe lfe lst} (hrel : AStateRel₀ pers st lst)
    (hinv : AStateInv pers st) (hctx : CoreCtx pers fe lfe) (fuel : Std.U64)
    (e : arena.handle.EIdx) :
    LS pers (fun a b => b = absEIdx a) (arena.loop_spec.specialise pers st fe fuel e) lst
      (specialise lfe (absU fuel) (absEIdx e)) :=
  (specialise_all _).1 fuel e rfl hrel hinv hctx

end ConRon.Refine2.Lockstep
