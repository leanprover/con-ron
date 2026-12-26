/-
# `ConRon.Refine2.Core.LS.LoopAnswer` — what the loops read off an answer

`is_applied_lit`, `is_whnf_answer`, and `whnf` of an operation's argument inside the loop.
-/
import ConRon.Refine2.Core.LS.LoopLeaves
import ConRon.Refine2.Core.LS.PrimsB

-- the Core regions' `lockstep_simp` rules (scoped, task #97-P5-Core round 5)
open scoped ConRon.Refine2.Lockstep.CoreLSReg ConRon.Refine2.Lockstep.PA1.CoreLSReg ConRon.Refine2.Lockstep.PB.CoreLSReg

open Aeneas Aeneas.Std Result
open ConRon.Generated

attribute [-grind] U32.bv_eq_imp_eq UScalar.val_eq_imp

namespace ConRon.Refine2.Lockstep

open ConRon.Arena ConRon.Refine2

@[lockstep] theorem is_applied_lit_ls {pers st lst} (hrel : AStateRel₀ pers st lst)
    (hinv : AStateInv pers st) (e : arena.handle.EIdx) :
    LS pers (fun a b => b = a) (arena.core.is_applied_lit pers st e) lst
      (isAppliedLit (absEIdx e)) := by
  rw [arena.core.is_applied_lit, isAppliedLit]
  lockstep
  -- glue: the twin's test is one disjunction
  simp only [decide_eq_true_eq] at hc
  rw [beq_eq_false_iff_ne.mpr hc, Bool.false_or]
  exact LS.pure (by rw [Bool.eq_iff_iff]; simp) hrel hinv

@[lockstep] theorem is_whnf_answer_ls {pers st fe lfe lst} (hrel : AStateRel₀ pers st lst)
    (hinv : AStateInv pers st) (hctx : CoreCtx pers fe lfe) (e : arena.handle.EIdx) :
    LS pers (fun a b => b = a) (arena.core.is_whnf_answer pers st fe e) lst
      (isWhnfAnswer lfe (absEIdx e)) := by
  rw [arena.core.is_whnf_answer, isWhnfAnswer]
  lockstep

@[lockstep] theorem whnf_arg_in_ls {f : Nat} (hk : KnotRel f)
    {pers st mode eager lane fu fe lfe depth e lst}
    (hrel : AStateRel₀ pers st lst) (hinv : AStateInv pers st)
    (hctx : CoreCtx pers fe lfe) (hf : absU fu = f) :
    LS pers (fun a b => b = absEIdx a)
      (arena.core.whnf_arg_in pers st mode eager lane fu fe depth e) lst
      (whnfArgIn (laneKnot (ConRon.Refine.absMode mode) eager lfe lane f) lfe (absU depth)
        (absEIdx e)) := by
  rw [arena.core.whnf_arg_in, whnfArgIn]
  lockstep
  refine LS.enter_body (v := none) ‹_› ‹_› fun b lb st1 lst1 hb hrel hinv => ?_
  lockstep

@[lockstep] theorem whnf_arg_ls {f : Nat} (hk : KnotRel f)
    {pers st mode eager lane fu fe lfe hot depth e lst}
    (hrel : AStateRel₀ pers st lst) (hinv : AStateInv pers st)
    (hctx : CoreCtx pers fe lfe) (hf : absU fu = f) :
    LS pers (fun a b => b = absEIdx a)
      (arena.core.whnf_arg pers st mode eager lane fu fe hot depth e) lst
      (whnfArg (laneKnot (ConRon.Refine.absMode mode) eager lfe lane f) lfe hot (absU depth)
        (absEIdx e)) := by
  rw [arena.core.whnf_arg, whnfArg]
  cases hot <;> simp only [Bool.false_eq_true, ite_true, ite_false] <;> lockstep

end ConRon.Refine2.Lockstep
