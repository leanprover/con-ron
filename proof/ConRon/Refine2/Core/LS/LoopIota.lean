/-
# `ConRon.Refine2.Core.LS.LoopIota` — the ι step inside the loop

Theorem 2 of `arena::core`, the loops' part: a major premise prepared inside `whnf`'s loop
(`prepare_in_loop`), and a rule fired there, or on the term that the redex stands for (`iota_in_loop`).
-/
import ConRon.Refine2.Core.LS.LoopMark

-- the Core regions' `lockstep_simp` rules (scoped, task #97-P5-Core round 5)
open scoped ConRon.Refine2.Lockstep.CoreLSReg ConRon.Refine2.Lockstep.PA1.CoreLSReg ConRon.Refine2.Lockstep.PB.CoreLSReg ConRon.Refine2.Lockstep.PC1.CoreLSReg ConRon.Refine2.Lockstep.PC2.CoreLSReg ConRon.Refine2.Lockstep.PD.CoreLSReg

open Aeneas Aeneas.Std Result
open ConRon.Generated

attribute [-grind] U32.bv_eq_imp_eq UScalar.val_eq_imp

attribute [local lockstep_simp] ConRon.Refine2.absIConstantVal

namespace ConRon.Refine2.Lockstep

open ConRon.Arena ConRon.Refine2
open ConRon.Refine2.Lockstep.PC2

/-! ## Which major premises are head-normalised first -/

/-- `head_normalised_one` ⊑ `headNormalisedOne`, pure on both sides. -/
@[lockstep] theorem head_normalised_one_ls {pers fe lfe} (hctx : CoreCtx pers fe lfe)
    (ctor : arena.handle.NIdx) :
    LSP (arena.core.head_normalised_one pers fe ctor)
      (fun b => TwinEq (headNormalisedOne lfe (absNIdx ctor)) b) := by
  rw [arena.core.head_normalised_one, headNormalisedOne]
  lockstep_c2
  all_goals (intro b h; cases Result.ok_injective h; simp_all [TwinEq, absIConstantInfo])

/-- `head_normalised_first` ⊑ `headNormalisedFirst`, pure on both sides. -/
@[lockstep] theorem head_normalised_first_ls {pers fe lfe} (hctx : CoreCtx pers fe lfe)
    (rules : alloc.vec.Vec arena.env.IRecRule) :
    LSP (arena.core.head_normalised_first pers fe rules)
      (fun b => TwinEq (headNormalisedFirst lfe (rules.val.map absIRecRule)) b) := by
  intro b h
  rw [arena.core.head_normalised_first] at h
  obtain ⟨z, hz, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
  unfold TwinEq headNormalisedFirst
  rw [← rules_never_zero_abs hctx hz]
  cases z with
  | false => exact Result.ok_injective h
  | true =>
    simp only [ite_true] at h ⊢
    by_cases hl : rules.val.length = 1
    · obtain ⟨r, hr⟩ := List.length_eq_one_iff.mp hl
      rw [ite_eq_left (by scalar_tac)] at h
      obtain ⟨r1, hr1, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
      obtain ⟨_, hx⟩ := ExprOps.vecIndexAt hr1
      have hrr : r1 = r := by simpa [hr] using hx.symm
      subst hrr
      rw [hr]
      exact head_normalised_one_ls hctx _ _ h
    · rw [ite_eq_right (by scalar_tac)] at h
      rw [← Result.ok_injective h]
      split
      · next h1 => exact absurd (by simpa using congrArg List.length h1) hl
      · rfl

/-! The components of a rule record, as the twin reads them. -/
attribute [local lockstep_simp] absIRecRule_ctor absIRecRule_nfields absIRecRule_fire
  absIRecRule_rhs

@[lockstep] theorem spec_nat_var_ls {pers st fe lfe sr rl lst}
    (hrel : AStateRel₀ pers st lst) (hinv : AStateInv pers st)
    (hctx : CoreCtx pers fe lfe) :
    LSR pers (fun a b => b = Option.map absU a)
      (arena.core.spec_nat_var pers st fe sr rl) st lst
      (specNatVar lfe (absSpecRec sr) (absIRecRule rl)) := by
  apply LSR.of_LS
  rw [arena.core.spec_nat_var, specNatVar]
  lockstep_c2

/-! ## Major premises inside the loop -/

@[lockstep] theorem is_open_ctor_ls {pers st nv e lst}
    (hrel : AStateRel₀ pers st lst) (hinv : AStateInv pers st)
    :
    LS pers (fun a b => b = a)
      (arena.core.is_open_ctor pers st nv e) lst
      (isOpenCtor (Option.map absU nv) (absEIdx e)) := by
  rw [arena.core.is_open_ctor, isOpenCtor]
  lockstep_c2
  exact LS.pure (by rw [beq_eq_decide]; exact decide_eq_decide.mpr (by scalar_tac)) hrel hinv

@[lockstep] theorem open_major_view_ls {pers st v lst}
    (hrel : AStateRel₀ pers st lst) (hinv : AStateInv pers st)
    :
    LS pers (fun a b => b = absMajorView a)
      (arena.core.open_major_view pers st v) lst
      (openMajorView (absMajorView v)) := by
  rw [arena.core.open_major_view, openMajorView]
  refine LS.twin_get_bind ?_
  rw [hrel.caches.loops.natVar]
  lockstep_c2

@[lockstep] theorem rescue_in_loop_ls {f : Nat} (hk : KnotRel f)
    {pers st mode eager lane fu fe lfe depth rec_name is_k rules major lst}
    (hx : ExprOpsHyp pers) (hrel : AStateRel₀ pers st lst) (hinv : AStateInv pers st)
    (hctx : CoreCtx pers fe lfe) (hf : absU fu = f) :
    LS pers (fun a b => b = absMajorView a)
      (arena.core.rescue_in_loop pers st mode eager lane fu fe depth rec_name is_k rules major) lst
      (rescueInLoop (ConRon.Refine.absMode mode) (laneKnot (ConRon.Refine.absMode mode) eager lfe lane f) lfe (absU depth) (absNIdx rec_name) is_k (rules.val.map absIRecRule) (absEIdx major)) := by
  rw [arena.core.rescue_in_loop, rescueInLoop]
  lockstep
  refine LS.enter_body (v := none) ‹_› ‹_› fun b lb st1 lst1 hb hrel hinv => ?_
  lockstep_c2

@[lockstep] theorem proof_in_loop_ls {f : Nat} (hk : KnotRel f)
    {pers st mode eager lane fu fe lfe depth rules e lst}
    (hx : ExprOpsHyp pers) (hrel : AStateRel₀ pers st lst) (hinv : AStateInv pers st)
    (hctx : CoreCtx pers fe lfe) (hf : absU fu = f) :
    LS pers (fun a b => b = a)
      (arena.core.proof_in_loop pers st mode eager lane fu fe depth rules e) lst
      (proofInLoop (laneKnot (ConRon.Refine.absMode mode) eager lfe lane f) lfe (absU depth) (rules.val.map absIRecRule) (absEIdx e)) := by
  rw [arena.core.proof_in_loop, proofInLoop]
  lockstep
  refine LS.enter_body (v := none) ‹_› ‹_› fun b lb st1 lst1 hb hrel hinv => ?_
  lockstep_c2

@[lockstep] theorem prepare_open_ls {f : Nat} (hk : KnotRel f)
    {pers st mode eager lane fu fe lfe depth is_k first major v lst}
    (_hx : ExprOpsHyp pers) (hrel : AStateRel₀ pers st lst) (hinv : AStateInv pers st)
    (hctx : CoreCtx pers fe lfe) (hf : absU fu = f) :
    LS pers (fun a b => b = absMajorView a)
      (arena.core.prepare_open pers st mode eager lane fu fe depth is_k first major v) lst
      (prepareOpen (laneKnot (ConRon.Refine.absMode mode) eager lfe lane f) lfe (absU depth) is_k first (absEIdx major) (absMajorView v)) := by
  rw [arena.core.prepare_open, prepareOpen]
  lockstep_c2

@[lockstep] theorem prepare_whnf_in_ls {f : Nat} (hk : KnotRel f)
    {pers st mode eager lane fu fe lfe depth rec_name is_k first rules e lst}
    (hx : ExprOpsHyp pers) (hrel : AStateRel₀ pers st lst) (hinv : AStateInv pers st)
    (hctx : CoreCtx pers fe lfe) (hf : absU fu = f) :
    LS pers (fun a b => b = absMajorView a)
      (arena.core.prepare_whnf_in pers st mode eager lane fu fe depth rec_name is_k first rules e) lst
      (prepareWhnfIn (ConRon.Refine.absMode mode) (laneKnot (ConRon.Refine.absMode mode) eager lfe lane f) lfe (absU depth) (absNIdx rec_name) is_k first (rules.val.map absIRecRule) (absEIdx e)) := by
  rw [arena.core.prepare_whnf_in, prepareWhnfIn]
  lockstep_c2

@[lockstep] theorem prepare_closed_ls {f : Nat} (hk : KnotRel f)
    {pers st mode eager lane fu fe lfe depth rec_name is_k first rules v lst}
    (hx : ExprOpsHyp pers) (hrel : AStateRel₀ pers st lst) (hinv : AStateInv pers st)
    (hctx : CoreCtx pers fe lfe) (hf : absU fu = f) :
    LS pers (fun a b => b = absMajorView a)
      (arena.core.prepare_closed pers st mode eager lane fu fe depth rec_name is_k first rules v) lst
      (prepareClosed (ConRon.Refine.absMode mode) (laneKnot (ConRon.Refine.absMode mode) eager lfe lane f) lfe (absU depth) (absNIdx rec_name) is_k first (rules.val.map absIRecRule) (absMajorView v)) := by
  rw [arena.core.prepare_closed, prepareClosed]
  lockstep_c2

@[lockstep] theorem prepare_after_ls {f : Nat} (hk : KnotRel f)
    {pers st mode eager lane fu fe lfe depth rec_name is_k first rules v lst}
    (hx : ExprOpsHyp pers) (hrel : AStateRel₀ pers st lst) (hinv : AStateInv pers st)
    (hctx : CoreCtx pers fe lfe) (hf : absU fu = f) :
    LS pers (fun a b => b = absMajorView a)
      (arena.core.prepare_after pers st mode eager lane fu fe depth rec_name is_k first rules v) lst
      (prepareAfter (ConRon.Refine.absMode mode) (laneKnot (ConRon.Refine.absMode mode) eager lfe lane f) lfe (absU depth) (absNIdx rec_name) is_k first (rules.val.map absIRecRule) (absMajorView v)) := by
  rw [arena.core.prepare_after, prepareAfter]
  lockstep_c2

@[lockstep] theorem prepare_in_loop_ls {f : Nat} (hk : KnotRel f)
    {pers st mode eager lane fu fe lfe depth rec_name is_k rules major lst}
    (hx : ExprOpsHyp pers) (hrel : AStateRel₀ pers st lst) (hinv : AStateInv pers st)
    (hctx : CoreCtx pers fe lfe) (hf : absU fu = f) :
    LS pers (fun a b => b = absMajorView a)
      (arena.core.prepare_in_loop pers st mode eager lane fu fe depth rec_name is_k rules major) lst
      (prepareInLoop (ConRon.Refine.absMode mode) (laneKnot (ConRon.Refine.absMode mode) eager lfe lane f) lfe (absU depth) (absNIdx rec_name) is_k (rules.val.map absIRecRule) (absEIdx major)) := by
  rw [arena.core.prepare_in_loop, prepareInLoop]
  lockstep_c2

/-! ## The ι step inside the loop -/

@[lockstep] theorem iota_fire_in_ls {pers st c us cv r_p cn_p rl e args margs lst}
    (hx : ExprOpsHyp pers) (hrel : AStateRel₀ pers st lst) (hinv : AStateInv pers st)
    :
    LS pers (fun a b => b = absEIdx a)
      (arena.core.iota_fire_in pers st c us cv r_p cn_p rl e args margs) lst
      (iotaFireIn (absNIdx c) (absLsIdx us) (absIConstantVal cv) (absU r_p) (absU cn_p) (absIRecRule rl) (absEIdx e) (absEIdxArr args) (absEIdxArr margs)) := by
  rw [arena.core.iota_fire_in, iotaFireIn]
  lockstep_c2
  rw [← ‹absEIdxArr _ = iotaValsAt _ _ _ _ _›]
  lockstep_c2

@[lockstep] theorem iota_outside_ls {f : Nat} (hk : KnotRel f)
    {pers st mode eager lane fu fe lfe depth m_i e n lst}
    (hx : ExprOpsHyp pers) (hrel : AStateRel₀ pers st lst) (hinv : AStateInv pers st)
    (hctx : CoreCtx pers fe lfe) (hf : absU fu = f) :
    LS pers (fun a b => b = Option.map absEIdx a)
      (arena.core.iota_outside pers st mode eager lane fu fe depth m_i e n) lst
      (iotaOutside (ConRon.Refine.absMode mode) (laneKnot (ConRon.Refine.absMode mode) eager lfe lane f) lfe (absU depth) (absU m_i) (absEIdx e) (absU n)) := by
  rw [arena.core.iota_outside, iotaOutside]
  lockstep
  refine LS.enter_body (v := none) ‹_› ‹_› fun b lb st1 lst1 hb hrel hinv => ?_
  lockstep_c2

@[lockstep] theorem iota_in_loop_at_ls {f : Nat} (hk : KnotRel f)
    {pers st mode eager lane fu fe lfe depth c us cv m_i r_p is_k rules e args v lst}
    (hx : ExprOpsHyp pers) (hrel : AStateRel₀ pers st lst) (hinv : AStateInv pers st)
    (hctx : CoreCtx pers fe lfe) (hf : absU fu = f) :
    LS pers (fun a b => b = Option.map absEIdx a)
      (arena.core.iota_in_loop_at pers st mode eager lane fu fe depth c us cv m_i r_p is_k rules e args v) lst
      (iotaInLoopAt (ConRon.Refine.absMode mode) (laneKnot (ConRon.Refine.absMode mode) eager lfe lane f) lfe (absU depth) (absNIdx c) (absLsIdx us) (absIConstantVal cv) (absU m_i) (absU r_p) is_k (rules.val.map absIRecRule) (absEIdx e) (absEIdxArr args) (absMajorView v)) := by
  rw [arena.core.iota_in_loop_at.eq_def, iotaInLoopAt.eq_def]
  lockstep_c2

@[lockstep] theorem iota_in_loop_ls {f : Nat} (hk : KnotRel f)
    {pers st mode eager lane fu fe lfe depth c us cv m_i r_p is_k rules e args lst}
    (hx : ExprOpsHyp pers) (hrel : AStateRel₀ pers st lst) (hinv : AStateInv pers st)
    (hctx : CoreCtx pers fe lfe) (hf : absU fu = f) :
    LS pers (fun a b => b = Option.map absEIdx a)
      (arena.core.iota_in_loop pers st mode eager lane fu fe depth c us cv m_i r_p is_k rules e args) lst
      (iotaInLoop (ConRon.Refine.absMode mode) (laneKnot (ConRon.Refine.absMode mode) eager lfe lane f) lfe (absU depth) (absNIdx c) (absLsIdx us) (absIConstantVal cv) (absU m_i) (absU r_p) is_k (rules.val.map absIRecRule) (absEIdx e) (absEIdxArr args)) := by
  rw [arena.core.iota_in_loop, iotaInLoop]
  lockstep_c2

end ConRon.Refine2.Lockstep
