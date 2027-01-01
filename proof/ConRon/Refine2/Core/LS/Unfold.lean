/-
# `ConRon.Refine2.Core.LS.Unfold` — the δ step, with its β steps, in lockstep

`arena::core::unfold_definition` against `Arena.unfoldDefinition` (task #230,
con-leche task #703): the head's stored definition, its three arms
(`unfold_definition_at`) and the helpers of the first two (`head_redex`,
`head_beta`, `prefix_open`), each one `lockstep` over its twin.
-/
import ConRon.Refine2.Core.LS.LoopLeaves
import ConRon.Refine2.Core.LS.PropRead
import ConRon.Refine2.Core.LS.Iota

-- the Core regions' `lockstep_simp` rules (scoped, task #97-P5-Core round 5)
open scoped ConRon.Refine2.Lockstep.CoreLSReg ConRon.Refine2.Lockstep.PA1.CoreLSReg ConRon.Refine2.Lockstep.PB.CoreLSReg ConRon.Refine2.Lockstep.PC1.CoreLSReg ConRon.Refine2.Lockstep.PC2.CoreLSReg ConRon.Refine2.Lockstep.PD.CoreLSReg

open Aeneas Aeneas.Std Result
open ConRon.Generated

attribute [-grind] U32.bv_eq_imp_eq UScalar.val_eq_imp

attribute [local lockstep_simp] ConRon.Refine2.absIConstantVal

namespace ConRon.Refine2.Lockstep

open ConRon.Arena ConRon.Refine2
open ConRon.Refine2.Lockstep.PC2

attribute [local lockstep_simp] List.size_toArray List.length_map

@[lockstep] theorem head_beta_ls {pers st e lst}
    (_hx : ExprOpsHyp pers) (hrel : AStateRel₀ pers st lst) (hinv : AStateInv pers st) :
    LS pers (fun a b => b = absEIdx a) (arena.core.head_beta pers st e) lst
      (headBeta (absEIdx e)) := by
  rw [arena.core.head_beta, headBeta]
  lockstep_c2

@[lockstep] theorem head_redex_ls {pers st opn v r lst}
    (hx : ExprOpsHyp pers) (hrel : AStateRel₀ pers st lst) (hinv : AStateInv pers st) :
    LS pers (fun a b => b = absEIdx a) (arena.core.head_redex pers st opn v r) lst
      (headRedex opn (absEIdx v) (absEIdx r)) := by
  rw [arena.core.head_redex, headRedex]
  lockstep_c2

@[lockstep] theorem prefix_open_ls {pers st opn k e lst}
    (hrel : AStateRel₀ pers st lst) (hinv : AStateInv pers st) :
    LS pers (fun a b => b = a) (arena.core.prefix_open pers st opn k e) lst
      (prefixOpen opn (absU k) (absEIdx e)) := by
  rw [arena.core.prefix_open, prefixOpen]
  lockstep_c2

@[lockstep] theorem unfold_definition_at_ls {pers st opn e n lps val us lst}
    (hx : ExprOpsHyp pers) (hrel : AStateRel₀ pers st lst) (hinv : AStateInv pers st) :
    LS pers (fun a b => b = Option.map absEIdx a)
      (arena.core.unfold_definition_at pers st opn e n lps val us) lst
      (unfoldDefinitionAt opn (absEIdx e) (absNIdx n) (lps.val.map absNIdx) (absEIdx val)
        (absLsIdx us)) := by
  rw [arena.core.unfold_definition_at, unfoldDefinitionAt]
  lockstep_c2

@[lockstep] theorem unfold_definition_ls {pers st fe lfe opn e lst}
    (hx : ExprOpsHyp pers) (hrel : AStateRel₀ pers st lst) (hinv : AStateInv pers st)
    (hctx : CoreCtx pers fe lfe) :
    LS pers (fun a b => b = Option.map absEIdx a)
      (arena.core.unfold_definition pers st fe opn e) lst
      (unfoldDefinition lfe opn (absEIdx e)) := by
  rw [arena.core.unfold_definition, unfoldDefinition]
  lockstep_c2

end ConRon.Refine2.Lockstep
