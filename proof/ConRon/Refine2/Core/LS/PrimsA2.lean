/-
# `ConRon.Refine2.Core.LS.PrimsA2` — region A2's primitive pairs

Task #97-P5-Core round 5, region A2 (the shape helpers and small loops).  The
`@[lockstep]` pairs `Core/LS/Shapes.lean` needs that no earlier file has:
the Rust-only value steps on binder data (`prop_when::dup`,
`prop_when::beq`, `prop_when::is_never`, `verified_checks`, the `usize → u64`
cast, `NIdx` equality), the store-level name builders
(`ifenv_find_proj`) and the interns `intern_e_const` /
`intern_l_node`.  The interns and the name builders intern, so they are
stated here and wait on the foundation's intern slice.
-/
import ConRon.Refine2.Core.LS.Prims

-- the Core regions' `lockstep_simp` rules (scoped, task #97-P5-Core round 5)
open scoped ConRon.Refine2.Lockstep.CoreLSReg

open Aeneas Aeneas.Std Result
open ConRon.Generated

attribute [-grind] U32.bv_eq_imp_eq UScalar.val_eq_imp

namespace ConRon.Refine2.Lockstep.PA2

open ConRon.Arena ConRon.Refine2 ConRon.Refine2.Lockstep


/-! ## Rust-only value steps -/

@[lockstep] theorem verified_checks_ls (m : kernel.env.CheckMode) :
    LSP (kernel.env.verified_checks m)
      (fun b => b = (ConRon.Refine.absMode m).verifiedChecks) :=
  by
  intro b h
  cases m <;> (simp only [kernel.env.verified_checks, Result.ok.injEq] at h; rw [← h]; rfl)

/-- `usize as u64`: a widening, so the value is kept. -/
@[lockstep] theorem cast_u64_usize_ls (i : Std.Usize) :
    LSP (lift (UScalar.cast .U64 i)) (fun r : Std.U64 => r.val = i.val) := by
  intro r h
  simp only [lift, Result.ok.injEq] at h
  subst h
  rw [UScalar.cast_val_eq]
  apply Nat.mod_eq_of_lt
  have := i.hBounds
  simp only [UScalarTy.numBits] at this ⊢
  cases System.Platform.numBits_eq with
  | inl h => rw [h] at this; omega
  | inr h => rw [h] at this; omega

@[lockstep] theorem nidx_eq2_ls (a b : arena.handle.NIdx) :
    LSP (arena.handle.NIdx.Insts.Con_ron_coreRonHashmapEq2.eq2 a b)
      (fun o => o = (absNIdx a == absNIdx b)) := by
  intro o h
  rw [arena.handle.NIdx.Insts.Con_ron_coreRonHashmapEq2.eq2] at h
  rw [← Result.ok_injective h]
  by_cases hab : a = b
  · subst hab; simp
  · have h1 : a.word ≠ b.word := by
      intro hc; exact hab (by cases a; cases b; simp_all)
    have h2 : absNIdx a ≠ absNIdx b := fun hc => hab (absNIdx_inj hc)
    simp [h1, h2]

@[lockstep] theorem dup2_nidx_ls (h : arena.handle.NIdx) :
    LSP (arena.handle.NIdx.Insts.Con_ron_coreRonHashmapDup.dup2 h) (fun e => e = h) :=
  fun _ he => dupId_nidx _ _ he

@[lockstep] theorem dup2_lidx_ls (h : arena.handle.LIdx) :
    LSP (arena.handle.LIdx.Insts.Con_ron_coreRonHashmapDup.dup2 h) (fun e => e = h) :=
  fun _ he => dupId_lidx _ _ he

@[lockstep] theorem cons_eidx_ls (a : arena.handle.EIdx) (xs : alloc.vec.Vec arena.handle.EIdx) :
    LSP (arena.expr_ops.cons_eidx a xs)
      (fun r => absEIdxList r = absEIdx a :: absEIdxList xs) :=
  fun _ h => ExprOps.cons_eidx_refines h

end ConRon.Refine2.Lockstep.PA2
