/-
# `ConRon.Refine2.Core.LS.ByteOps` — Theorem 2 (lockstep) for the certified byte array operations

Task #210 (con-leche's #656/#657, lean4#16917).  `arena::core`'s byte array
section against `Arena/Core.lean`'s twins: the constructor forms the
recurrences are stated over (`byte_array_of_list`, `byte_list_cons`,
`byte_list_nil`, `byte_nat`, `char_code`), the pinned types (`byte_op_ty`, `byte_op_stored_ok`), the support
guards (`byte_array_supported`, `byte_lit_supported`, `byte_op_guard`,
`byte_op_reads`), the projection towers (`struct_type_valued`,
`byte_field_ok`, `bit_vec_fin_ok`, `byte_tower_ok`, `char_tower_ok`,
`byte_op_tower_ok`) and `decl_stores_string`.  The recurrences
(`byte_op_equations`) are stated beside `nat_op_equations` in the Checker tier,
whose `nat_ap1`/`nat_ap2`/`push_eq` lemmas they read.  Nothing here is in the knot:
the declaration checks (`arena::decl_check`, `arena::check_decl`) read them.
-/
import ConRon.Refine2.Core.LS.Lits
import ConRon.Refine2.Core.LS.ProjGuard

-- the Core regions' `lockstep_simp` rules (scoped, task #97-P5-Core round 5)
open scoped ConRon.Refine2.Lockstep.CoreLSReg ConRon.Refine2.Lockstep.PA1.CoreLSReg ConRon.Refine2.Lockstep.PB.CoreLSReg

open Aeneas Aeneas.Std Result
open ConRon.Generated

attribute [-grind] U32.bv_eq_imp_eq UScalar.val_eq_imp

attribute [local lockstep_simp] ConRon.Refine2.absIConstantVal

namespace ConRon.Refine2.Lockstep

open ConRon.Arena ConRon.Refine2

/-! ## Readers the byte array guards and the declaration checks share

`nat_lit_supported` (at the core's `CoreCtx`), `nat_lit_names` and `str_lit_names`, stated
once here, below both the byte array guards and their declaration-check callers
(`Checker/DeclCheck.lean`, `Checker/IndexBuild.lean`, `Checker/Needs.lean`). -/

@[lockstep] theorem nat_lit_supported_ls {pers st lst} {rf lf}
    (hrel : AStateRel₀ pers st lst) (hinv : AStateInv pers st)
    (hctx : CoreCtx pers rf lf) :
    LS pers (fun a b => b = a) (arena.core.nat_lit_supported pers st rf) lst
      (natLitSupported lf) := by
  rw [arena.core.nat_lit_supported, natLitSupported]
  lockstep

@[lockstep] theorem nat_lit_names_ls {pers st lst}
    (hrel : AStateRel₀ pers st lst) (hinv : AStateInv pers st) :
    LSR pers (fun a b => b = absNIdxList a) (arena.env.nat_lit_names st) st lst natLitNames := by
  apply LSR.of_LS
  rw [arena.env.nat_lit_names, natLitNames]
  lockstep

/-- `str_lit_names` ⊑ `strLitNames`: the `Nat` names (`nat_lit_names_ls`), then eleven pin reads. -/
@[lockstep] theorem str_lit_names_ls {pers st lst}
    (hrel : AStateRel₀ pers st lst) (hinv : AStateInv pers st) :
    LSR pers (fun a b => b = absNIdxList a) (arena.env.str_lit_names st) st lst strLitNames := by
  apply LSR.of_LS
  rw [arena.env.str_lit_names, strLitNames]
  simp only [arena.env.str_lit_names_rest]
  lockstep

/-! ## The constructor forms -/

@[lockstep] theorem byte_array_of_list_ls {pers st l lst}
    (hrel : AStateRel₀ pers st lst) (hinv : AStateInv pers st) :
    LS pers (fun a b => b = absEIdx a) (arena.core.byte_array_of_list pers st l) lst
      (byteArrayOfList (absEIdx l)) := by
  rw [arena.core.byte_array_of_list, byteArrayOfList]
  lockstep

@[lockstep] theorem byte_list_cons_ls {pers st x l lst}
    (hrel : AStateRel₀ pers st lst) (hinv : AStateInv pers st) :
    LS pers (fun a b => b = absEIdx a) (arena.core.byte_list_cons pers st x l) lst
      (byteListCons (absEIdx x) (absEIdx l)) := by
  rw [arena.core.byte_list_cons, byteListCons]
  lockstep

@[lockstep] theorem byte_list_nil_ls {pers st lst}
    (hrel : AStateRel₀ pers st lst) (hinv : AStateInv pers st) :
    LS pers (fun a b => b = absEIdx a) (arena.core.byte_list_nil pers st) lst byteListNil := by
  rw [arena.core.byte_list_nil, byteListNil]
  lockstep

@[lockstep] theorem byte_nat_ls {pers st x lst}
    (hrel : AStateRel₀ pers st lst) (hinv : AStateInv pers st) :
    LS pers (fun a b => b = absEIdx a) (arena.core.byte_nat pers st x) lst
      (byteNat (absEIdx x)) := by
  rw [arena.core.byte_nat, byteNat]
  lockstep

@[lockstep] theorem char_code_ls {pers st c lst}
    (hrel : AStateRel₀ pers st lst) (hinv : AStateInv pers st) :
    LS pers (fun a b => b = absEIdx a) (arena.core.char_code pers st c) lst
      (charCode (absEIdx c)) := by
  rw [arena.core.char_code, charCode]
  lockstep

/-! ## The pinned types -/

@[lockstep] theorem byte_op_ty_ls {pers st c lst}
    (hrel : AStateRel₀ pers st lst) (hinv : AStateInv pers st) :
    LS pers (fun a b => b = absEIdx a) (arena.core.byte_op_ty pers st c) lst
      (byteOpTy (absNIdx c)) := by
  rw [arena.core.byte_op_ty, byteOpTy]
  lockstep

@[lockstep] theorem byte_op_stored_ok_ls {pers st fe lfe n lst}
    (hrel : AStateRel₀ pers st lst) (hinv : AStateInv pers st) (hctx : CoreCtx pers fe lfe) :
    LS pers (fun a b => b = a) (arena.core.byte_op_stored_ok pers st fe n) lst
      (byteOpStoredOk lfe (absNIdx n)) := by
  rw [arena.core.byte_op_stored_ok, byteOpStoredOk]
  lockstep

/-! ## The support guards -/

attribute [lockstep_inline] arena.core.byte_array_supported_rest arena.core.byte_op_reads_array

@[lockstep] theorem byte_array_supported_ls {pers st fe lfe lst}
    (hrel : AStateRel₀ pers st lst) (hinv : AStateInv pers st) (hctx : CoreCtx pers fe lfe) :
    LS pers (fun a b => b = a) (arena.core.byte_array_supported pers st fe) lst
      (byteArraySupported lfe) := by
  rw [arena.core.byte_array_supported, byteArraySupported]
  lockstep

@[lockstep] theorem byte_lit_supported_ls {pers st fe lfe lst}
    (hrel : AStateRel₀ pers st lst) (hinv : AStateInv pers st) (hctx : CoreCtx pers fe lfe) :
    LS pers (fun a b => b = a) (arena.core.byte_lit_supported pers st fe) lst
      (byteLitSupported lfe) := by
  rw [arena.core.byte_lit_supported, byteLitSupported]
  lockstep

@[lockstep] theorem byte_op_guard_ls {pers st fe lfe c lst}
    (hrel : AStateRel₀ pers st lst) (hinv : AStateInv pers st) (hctx : CoreCtx pers fe lfe) :
    LS pers (fun a b => b = a) (arena.core.byte_op_guard pers st fe c) lst
      (byteOpGuard lfe (absNIdx c)) := by
  rw [arena.core.byte_op_guard, byteOpGuard]
  lockstep

@[lockstep] theorem byte_op_reads_ls {pers st c lst}
    (hrel : AStateRel₀ pers st lst) (hinv : AStateInv pers st) :
    LS pers (fun a b => b = absNIdxList a) (arena.core.byte_op_reads st c) lst
      (byteOpReads (absNIdx c)) := by
  rw [arena.core.byte_op_reads, byteOpReads]
  lockstep

/-! ## The projection towers -/

/-- `arena::core::FieldBody` as the twin's `FieldBody`. -/
def absFieldBody : arena.core.FieldBody → FieldBody
  | .AppOf n => .appOf (absNIdx n)
  | .IsConst n => .isConst (absNIdx n)

attribute [local lockstep_simp] absFieldBody

@[lockstep] theorem app_of_const_ls {pers st n e lst}
    (hrel : AStateRel₀ pers st lst) (hinv : AStateInv pers st) :
    LS pers (fun a b => b = a) (arena.core.app_of_const pers st n e) lst
      (appOfConst (absNIdx n) (absEIdx e)) := by
  rw [arena.core.app_of_const, appOfConst]
  lockstep

@[lockstep] theorem field_body_ok_ls {pers st body e lst}
    (hrel : AStateRel₀ pers st lst) (hinv : AStateInv pers st) :
    LS pers (fun a b => b = a) (arena.core.field_body_ok pers st body e) lst
      (fieldBodyOk (absFieldBody body) (absEIdx e)) := by
  rcases body with n | n <;> rw [arena.core.field_body_ok.eq_def] <;>
    simp only [absFieldBody, fieldBodyOk] <;> lockstep

@[lockstep] theorem struct_type_valued_ls {pers st fe lfe t lst}
    (hrel : AStateRel₀ pers st lst) (hinv : AStateInv pers st) (hctx : CoreCtx pers fe lfe) :
    LS pers (fun a b => b = a) (arena.core.struct_type_valued pers st fe t) lst
      (structTypeValued lfe (absNIdx t)) := by
  rw [arena.core.struct_type_valued, structTypeValued]
  lockstep

@[lockstep] theorem byte_field_ok_ls {pers st fe lfe t np body lst}
    (hrel : AStateRel₀ pers st lst) (hinv : AStateInv pers st) (hctx : CoreCtx pers fe lfe) :
    LS pers (fun a b => b = a) (arena.core.byte_field_ok pers st fe t np body) lst
      (byteFieldOk lfe (absNIdx t) (absU np) (absFieldBody body)) := by
  rw [arena.core.byte_field_ok, byteFieldOk]
  lockstep

@[lockstep] theorem bit_vec_fin_ok_ls {pers st fe lfe lst}
    (hrel : AStateRel₀ pers st lst) (hinv : AStateInv pers st) (hctx : CoreCtx pers fe lfe) :
    LS pers (fun a b => b = a) (arena.core.bit_vec_fin_ok pers st fe) lst (bitVecFinOk lfe) := by
  rw [arena.core.bit_vec_fin_ok, bitVecFinOk]
  lockstep

@[lockstep] theorem byte_tower_ok_ls {pers st fe lfe lst}
    (hrel : AStateRel₀ pers st lst) (hinv : AStateInv pers st) (hctx : CoreCtx pers fe lfe) :
    LS pers (fun a b => b = a) (arena.core.byte_tower_ok pers st fe) lst (byteTowerOk lfe) := by
  rw [arena.core.byte_tower_ok, byteTowerOk]
  lockstep

@[lockstep] theorem char_tower_ok_ls {pers st fe lfe lst}
    (hrel : AStateRel₀ pers st lst) (hinv : AStateInv pers st) (hctx : CoreCtx pers fe lfe) :
    LS pers (fun a b => b = a) (arena.core.char_tower_ok pers st fe) lst (charTowerOk lfe) := by
  rw [arena.core.char_tower_ok, charTowerOk]
  lockstep

@[lockstep] theorem byte_op_tower_ok_ls {pers st fe lfe c lst}
    (hrel : AStateRel₀ pers st lst) (hinv : AStateInv pers st) (hctx : CoreCtx pers fe lfe) :
    LS pers (fun a b => b = a) (arena.core.byte_op_tower_ok pers st fe c) lst
      (byteOpTowerOk lfe (absNIdx c)) := by
  rw [arena.core.byte_op_tower_ok, byteOpTowerOk]
  lockstep

/-! ## The declaration that stores `String` -/

/-- `block_has_name`'s loop ⊑ `blockHasName`, from the cursor on. -/
theorem block_has_name_loop_abs (block : alloc.vec.Vec arena.env.IConstantInfo)
    (n : arena.handle.NIdx) (k : Nat) :
    ∀ (i : Std.Usize) {b : Bool}, block.val.length - i.val = k →
      arena.core.block_has_name_loop block n i = ok b →
      b = blockHasName ((block.val.drop i.val).map absIConstantInfo) (absNIdx n) := by
  induction k with
  | zero =>
    intro i b hk h
    rw [arena.core.block_has_name_loop.eq_def,
      ite_eq_left (show i >= alloc.vec.Vec.len block by scalar_tac)] at h
    rw [← Result.ok_injective h, List.drop_eq_nil_of_le (by omega)]
    rfl
  | succ k ih =>
    intro i b hk h
    have hlt : i.val < block.val.length := by omega
    rw [arena.core.block_has_name_loop.eq_def,
      ite_eq_right (show ¬ i >= alloc.vec.Vec.len block by scalar_tac)] at h
    rw [List.drop_eq_getElem_cons hlt, List.map_cons, blockHasName]
    obtain ⟨c, hc, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
    obtain ⟨_, rfl⟩ := ConRon.Refine.ExprOps.vec_index_val hc
    obtain ⟨m, hm, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
    have hmv : absNIdx m = (absIConstantInfo block.val[i.val]).name :=
      (i_constant_info_name_ls _ m hm).symm
    obtain ⟨e, he, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
    have hev := PB.nidx_eq2_spec _ _ e he
    rw [← hmv, ← hev]
    cases e with
    | true => rw [ite_eq_left rfl] at h; exact (Result.ok_injective h).symm
    | false =>
      rw [ite_eq_right (by simp)] at h
      obtain ⟨i2, hi2, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
      have hi2v := ConRon.Refine.Nat.uadd_val hi2
      rw [ih i2 (by simp at hi2v; omega) h, show i2.val = i.val + 1 by simpa using hi2v]
      simp

@[lockstep] theorem block_has_name_spec (block : alloc.vec.Vec arena.env.IConstantInfo)
    (n : arena.handle.NIdx) :
    LSP (arena.core.block_has_name block n)
      (fun b => TwinEq (blockHasName (block.val.map absIConstantInfo) (absNIdx n)) b) := by
  intro b h
  rw [arena.core.block_has_name] at h
  have := block_has_name_loop_abs block n _ 0#usize rfl h
  simpa [TwinEq] using this.symm

@[lockstep] theorem decl_stores_string_ls {pers st d lst}
    (hrel : AStateRel₀ pers st lst) (hinv : AStateInv pers st) :
    LSR pers (fun a b => b = a) (arena.core.decl_stores_string st d) st lst
      (declStoresString (absIDeclaration d)) := by
  apply LSR.of_LS
  rcases d <;> rw [arena.core.decl_stores_string.eq_def] <;>
    simp only [absIDeclaration, declStoresString] <;> lockstep

end ConRon.Refine2.Lockstep

/-! ## Axiom census -/

/-- info: 'ConRon.Refine2.Lockstep.byte_op_guard_ls' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ConRon.Refine2.Lockstep.byte_op_guard_ls

/-- info: 'ConRon.Refine2.Lockstep.decl_stores_string_ls' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ConRon.Refine2.Lockstep.decl_stores_string_ls
