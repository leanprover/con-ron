/-
# `ConRon.Refine2.Checker.BuiltinNames` — Theorem 2 for the constants the checker knows

`install::builtin_names` against `Arena/Install.lean`'s `builtinNames`: the certified operations,
the constants the checker takes at their usual statements only, and the basis types it takes as
pinned.
-/
import ConRon.Refine2.Checker.Needs
import ConRon.Refine2.Checker.Axioms
import ConRon.Refine2.Promote.Intern
import ConRon.Refine.BasisNames

open Aeneas Aeneas.Std Result
open ConRon.Generated

namespace ConRon.Refine2

open ConRon.Arena

open Lockstep in
/-- `certified_ops` ⊑ `certifiedOps`. -/
@[lockstep] theorem certified_ops_ls {pers st lst} (hrel : AStateRel₀ pers st lst)
    (hinv : AStateInv pers st) :
    LS pers (fun a b => b = absNIdxList a) (arena.install.certified_ops st) lst certifiedOps := by
  rw [arena.install.certified_ops, certifiedOps]
  lockstep
  refine LS.pure ?_ ‹_› ‹_›
  simp_all [absNIdxList, nidxAppend, alloc.vec.Vec.len, ← List.map_take]

open Lockstep in
/-- `quot_lift_name` is con-leche's, its code points in order. -/
@[lockstep] theorem quot_lift_name_spec :
    LSP kernel.basis_names.quot_lift_name
      (fun n => ConRon.Refine.absName n = ConLeche.quotLiftName ∧ ConRon.Refine.NameWF n) :=
  fun _ h => ConRon.Refine.BasisNames.quot_lift_name_refines h

open Lockstep in
/-- `quot_ind_name` is con-leche's, its code points in order. -/
@[lockstep] theorem quot_ind_name_spec :
    LSP kernel.basis_names.quot_ind_name
      (fun n => ConRon.Refine.absName n = ConLeche.quotIndName ∧ ConRon.Refine.NameWF n) :=
  fun _ h => ConRon.Refine.BasisNames.quot_ind_name_refines h

open Lockstep in
/-- `intern_name` at a name con-leche spells out. -/
@[lockstep] theorem intern_name_at_ls {pers st lst} (hrel : AStateRel₀ pers st lst)
    (hinv : AStateInv pers st) {n : kernel.name.Name} {nm : ConLeche.Name}
    (hn : ConRon.Refine.absName n = nm ∧ ConRon.Refine.NameWF n) :
    LS pers (fun a b => b = absNIdx a) (arena.monad.intern_name pers st n) lst (internName nm) :=
  hn.1 ▸ LS.ofSim₀ fun _ h => intern_name_run₀ hrel hinv hn.2 h

open Lockstep in
/-- `certified_quots` ⊑ `certifiedQuots`. -/
@[lockstep] theorem certified_quots_ls {pers st lst} (hrel : AStateRel₀ pers st lst)
    (hinv : AStateInv pers st) (out : alloc.vec.Vec arena.handle.NIdx) :
    LS pers (fun a b => b = absNIdxList a) (arena.install.certified_quots pers st out) lst
      (certifiedQuots (absNIdxList out)) := by
  rw [arena.install.certified_quots, certifiedQuots]
  lockstep

open Lockstep in
/-- `certified_names` ⊑ `certifiedNames`. -/
@[lockstep] theorem certified_names_ls {pers st lst} (hrel : AStateRel₀ pers st lst)
    (hinv : AStateInv pers st) :
    LS pers (fun a b => b = absNIdxList a) (arena.install.certified_names pers st) lst
      certifiedNames := by
  rw [arena.install.certified_names, certifiedNames]
  lockstep

open Lockstep in
/-- `builtin_names` ⊑ `builtinNames`. -/
@[lockstep] theorem builtin_names_ls {pers st lst} (hrel : AStateRel₀ pers st lst)
    (hinv : AStateInv pers st) :
    LS pers (fun a b => b = absNIdxList a) (arena.install.builtin_names pers st) lst
      builtinNames := by
  rw [arena.install.builtin_names, builtinNames]
  lockstep
  refine LS.pure ?_ ‹_› ‹_›
  simp_all [absNIdxList, nidxAppend, alloc.vec.Vec.len, ← List.map_take]

end ConRon.Refine2
