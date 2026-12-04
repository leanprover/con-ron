/-
# `ConRon.Refine2.Frontend.ExportCInd` — the inductive record

**Task #97-P5-Frontend**, the second of `frontend/export_c.rs`'s three files:
`validate_ind_d` (the half of an inductive record's processing that reads the
state and changes nothing) and `install_ind_d` (the half that changes it), and
their twenty-five helpers.

## Why this is twenty-seven functions against the twin's two

`validateIndD` is one 100-line `do` block with **two `for`/`mut` loops** and
eleven verdicts; `installIndD` is one 60-line block.  Aeneas copies the code
AFTER a loop into every exit of it, so each loop is its own function whose
tail is one line (`export_c.rs`'s own note, and `con_ron_core`'s arrangement
before it).  Eleven of the twenty-seven are message builders, and their
statements are in `Refine2/Frontend/ExportC.lean`, as explicit no-claims.

**The eleven verdicts are what this tier must not weaken.**  DESIGN §8.3:
*"names are compared for inequality throughout the checker"*, and the parse's
redundant-field checks are the reason a contradicted `numFields` or a
duplicated constructor name is a REJECT and not an accept.  Task #97e part 1
measured them: 23 of the 60 fixtures the arena agreed on at that point were
`validateIndD` rejects.  So `validate_ind_d_refines` is the load-bearing
statement of this file and the helpers exist to feed it.

## What the helper statements are stated against

Eleven of the helpers are PURE or read only the index tables, and their
statement is an equation against the twin's own expression, written inline —
`any_ty_unsafe` is `tys.any (·.isUnsafe)`, `flatten_listed` is
`listed.flatten`, and so on.  The `check_*` and `order_*` ones are the two
`for` loops' bodies and the loops themselves; they are stated with `SimLV`
(a `SimLR` whose `LineErr::Verdict` arm is a twin verdict of the same kind)
against `Refine2/Frontend/SpecInd.lean`'s transcriptions, which keep the
twin's own `forIn` encoding so that `validateIndD_unfold` is `rfl` (ruling
F12, task #97-T2-LOCKSTEP).

**Task #105** (con-leche's `uniform-inds` merge) leaves `validate_ind_d`
untouched — every guard is still the parse's own — but deletes `install_ind_d`'s
projection-owner table, block record and modeller gate: the kernel's uniform
installer does what they used to, so `note_ind_blocks_refines`,
`install_gen_refines` and `install_ind_tail` are gone and `install_ind_d_refines`
is a plain `SimD` composition of `ind_block_of_refines` and `push_decl_refines`.

## `sorry` count in this file: 0
-/
import ConRon.Refine2.Frontend.ExportC
import ConRon.Refine2.Frontend.SpecInd

open Aeneas Aeneas.Std Result
open ConRon.Generated

attribute [-grind] U32.bv_eq_imp_eq UScalar.val_eq_imp

namespace ConRon.Refine2.Frontend

open ConRon.Arena
open ConRon.Arena.Frontend
open ConLeche.Frontend (IdTable NameRec LevelRec ExprRec CVRec HintsRec RuleRec
  IndTypeRec IndCtorRec IndRecRec DeclRec LineRec)

/-! ## The block's own fields -/

/-- **An early-exit `any` loop.**  The port's `while` that answers `bf` at the
first element satisfying `p` and `!bf` at the end is the twin's `any` (at
`bf = true`) or `all` of the complement (at `bf = false`). -/
theorem any_loop_gen {X : Type} {xs : List X} {p : X → Bool} {bf : Bool}
    {loop : Std.Usize → Result Bool}
    (hend : ∀ i v, xs.length ≤ i.val → loop i = ok v → v = !bf)
    (hstep : ∀ i v, (hi : i.val < xs.length) → loop i = ok v →
      (p (xs[i.val]'hi) = true ∧ v = bf) ∨
      (p (xs[i.val]'hi) = false ∧ ∃ i1 : Std.Usize, i1.val = i.val + 1 ∧ loop i1 = ok v)) :
    ∀ i v, loop i = ok v → v = (if (xs.drop i.val).any p then bf else !bf) := by
  suffices H : ∀ (k : Nat) i v, xs.length - i.val = k → loop i = ok v →
      v = (if (xs.drop i.val).any p then bf else !bf) from fun i v h => H _ i v rfl h
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro i v hk h
    by_cases hi : i.val < xs.length
    · rw [List.drop_eq_getElem_cons hi, List.any_cons]
      rcases hstep i v hi h with ⟨hp, rfl⟩ | ⟨hp, i1, hi1, h1⟩
      · simp [hp]
      · have := ih (xs.length - i1.val) (by omega) i1 v rfl h1
        rw [hi1] at this
        simpa [hp] using this
    · rw [List.drop_eq_nil_of_le (by omega)]
      simpa using hend i v (by omega) h

/-- **`any_ty_unsafe`** — the twin's `tys.any (·.isUnsafe)`: an `unsafe
inductive` is DECLINED, not an error. -/
theorem any_ty_unsafe_refines {tys v}
    (h : frontend.export_c.any_ty_unsafe tys = ok v) :
    v = (absIndTypeRecs tys).any (·.isUnsafe) := by
  rw [frontend.export_c.any_ty_unsafe] at h
  have H := any_loop_gen (xs := absIndTypeRecs tys) (p := (·.isUnsafe)) (bf := true)
    (loop := fun i => frontend.export_c.any_ty_unsafe_loop tys (alloc.vec.Vec.len tys) i)
    (fun i v hn h => by
      rw [frontend.export_c.any_ty_unsafe_loop.eq_def] at h
      rw [ite_eq_right (show ¬ i < alloc.vec.Vec.len tys by simp [absIndTypeRecs] at hn; scalar_tac)] at h
      exact (Result.ok_injective h).symm)
    (fun i v hi h => by
      have hi' : i.val < tys.val.length := by simpa [absIndTypeRecs] using hi
      rw [frontend.export_c.any_ty_unsafe_loop.eq_def] at h
      rw [ite_eq_left (show i < alloc.vec.Vec.len tys by scalar_tac)] at h
      obtain ⟨x, hx, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
      have hx' := vec_index_eq hi' hx
      have hxs : (absIndTypeRecs tys)[i.val]'hi = absIndTypeRec x := by
        simp [absIndTypeRecs, ← hx']
      rw [hxs]
      by_cases hu : x.is_unsafe = true
      · rw [ite_eq_left hu] at h
        exact Or.inl ⟨hu, (Result.ok_injective h).symm⟩
      · rw [ite_eq_right hu] at h
        obtain ⟨i1, hi1, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
        have := ConRon.Refine.Nat.uadd_val hi1
        exact Or.inr ⟨by simpa [absIndTypeRec] using hu, i1, by simp at this; omega, h⟩)
    0#usize v h
  simp only [show ((0#usize : Std.Usize)).val = 0 from rfl, List.drop_zero] at H
  rw [H]; cases (absIndTypeRecs tys).any (·.isUnsafe) <;> rfl

/-- **`any_ty_nested`** — the twin's `tys.any (·.numNested != 0)`, the flag
that turns the recursor checks off. -/
theorem any_ty_nested_refines {tys v}
    (h : frontend.export_c.any_ty_nested tys = ok v) :
    v = (absIndTypeRecs tys).any (·.numNested != 0) := by
  rw [frontend.export_c.any_ty_nested] at h
  have H := any_loop_gen (xs := absIndTypeRecs tys) (p := (·.numNested != 0)) (bf := true)
    (loop := fun i => frontend.export_c.any_ty_nested_loop tys (alloc.vec.Vec.len tys) i)
    (fun i v hn h => by
      rw [frontend.export_c.any_ty_nested_loop.eq_def] at h
      rw [ite_eq_right (show ¬ i < alloc.vec.Vec.len tys by simp [absIndTypeRecs] at hn; scalar_tac)] at h
      exact (Result.ok_injective h).symm)
    (fun i v hi h => by
      have hi' : i.val < tys.val.length := by simpa [absIndTypeRecs] using hi
      rw [frontend.export_c.any_ty_nested_loop.eq_def] at h
      rw [ite_eq_left (show i < alloc.vec.Vec.len tys by scalar_tac)] at h
      obtain ⟨x, hx, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
      have hx' := vec_index_eq hi' hx
      have hxs : (absIndTypeRecs tys)[i.val]'hi = absIndTypeRec x := by
        simp [absIndTypeRecs, ← hx']
      rw [hxs]
      by_cases hu : (x.num_nested != 0#u64) = true
      · rw [ite_eq_left hu] at h
        refine Or.inl ⟨?_, (Result.ok_injective h).symm⟩
        simp only [bne_iff_ne, ne_eq, UScalar.eq_equiv] at hu
        simpa [absIndTypeRec, absU64] using hu
      · rw [ite_eq_right hu] at h
        obtain ⟨i1, hi1, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
        have := ConRon.Refine.Nat.uadd_val hi1
        refine Or.inr ⟨?_, i1, by simp at this; omega, h⟩
        simp only [bne_iff_ne, ne_eq, UScalar.eq_equiv, Classical.not_not] at hu
        simpa [absIndTypeRec, absU64] using hu)
    0#usize v h
  simp only [show ((0#usize : Std.Usize)).val = 0 from rfl, List.drop_zero] at H
  rw [H]; cases (absIndTypeRecs tys).any (·.numNested != 0) <;> rfl

/-- **`all_num_params`** — the twin's `nPs.all (· == nPd)`: the declared
parameter count is well defined for the block exactly when its type records
agree on it. -/
theorem all_num_params_refines {tys n_pd v}
    (h : frontend.export_c.all_num_params tys n_pd = ok v) :
    v = ((absIndTypeRecs tys).map (·.numParams)).all (· == absU n_pd) := by
  rw [frontend.export_c.all_num_params] at h
  have H := any_loop_gen (xs := absIndTypeRecs tys) (p := (·.numParams != absU n_pd))
    (bf := false)
    (loop := fun i => frontend.export_c.all_num_params_loop tys n_pd (alloc.vec.Vec.len tys) i)
    (fun i v hn h => by
      rw [frontend.export_c.all_num_params_loop.eq_def] at h
      rw [ite_eq_right (show ¬ i < alloc.vec.Vec.len tys by simp [absIndTypeRecs] at hn; scalar_tac)] at h
      exact (Result.ok_injective h).symm)
    (fun i v hi h => by
      have hi' : i.val < tys.val.length := by simpa [absIndTypeRecs] using hi
      rw [frontend.export_c.all_num_params_loop.eq_def] at h
      rw [ite_eq_left (show i < alloc.vec.Vec.len tys by scalar_tac)] at h
      obtain ⟨x, hx, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
      have hx' := vec_index_eq hi' hx
      have hxs : (absIndTypeRecs tys)[i.val]'hi = absIndTypeRec x := by
        simp [absIndTypeRecs, ← hx']
      rw [hxs]
      by_cases hu : (x.num_params != n_pd) = true
      · rw [ite_eq_left hu] at h
        refine Or.inl ⟨?_, (Result.ok_injective h).symm⟩
        simp only [bne_iff_ne, ne_eq, UScalar.eq_equiv] at hu
        simpa [absIndTypeRec, absU64, absU] using hu
      · rw [ite_eq_right hu] at h
        obtain ⟨i1, hi1, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
        have := ConRon.Refine.Nat.uadd_val hi1
        refine Or.inr ⟨?_, i1, by simp at this; omega, h⟩
        simp only [bne_iff_ne, ne_eq, UScalar.eq_equiv, Classical.not_not] at hu
        simpa [absIndTypeRec, absU64, absU] using hu)
    0#usize v h
  simp only [show ((0#usize : Std.Usize)).val = 0 from rfl, List.drop_zero] at H
  rw [H, List.all_map]
  cases hany : (absIndTypeRecs tys).any (·.numParams != absU n_pd)
  · simp only [Bool.not_false, Bool.false_eq_true, ↓reduceIte]
    symm
    rw [List.all_eq_true]
    intro x hx
    have := List.any_eq_false.mp hany x hx
    simpa using this
  · simp only [↓reduceIte]
    symm
    rw [List.all_eq_false]
    obtain ⟨x, hx, hp⟩ := List.any_eq_true.mp hany
    exact ⟨x, hx, by simpa using hp⟩

/-- **`ind_type_rec_flags`** — the twin's `indTypeRecFlags`, through
`absIndFlags`. -/
theorem ind_type_rec_flags_eq (t : frontend.scan_records.IndTypeRec) :
    frontend.export_c.ind_type_rec_flags t =
      ok (match t.is_impredicative, t.is_k, t.has_projections, t.has_eta, t.has_large_elim with
        | some i, some k, some p, some e, some l => some ⟨i, k, p, e, l⟩
        | _, _, _, _, _ => none) := by
  rcases t with ⟨cv, ctors, ir, iu, ni, nn, np, al, fi, fk, fp, fe, fl⟩
  rcases fi with _ | fi <;> rcases fk with _ | fk <;> rcases fp with _ | fp <;>
    rcases fe with _ | fe <;> rcases fl with _ | fl <;> rfl

theorem ind_type_rec_flags_abs (t : frontend.scan_records.IndTypeRec) :
    (match t.is_impredicative, t.is_k, t.has_projections, t.has_eta, t.has_large_elim with
        | some i, some k, some p, some e, some l =>
          some (⟨i, k, p, e, l⟩ : kernel.env.IndFlags)
        | _, _, _, _, _ => none).map ConRon.Refine.absIndFlags
      = indTypeRecFlags (absIndTypeRec t) := by
  rcases t with ⟨cv, ctors, ir, iu, ni, nn, np, al, fi, fk, fp, fe, fl⟩
  rcases fi with _ | fi <;> rcases fk with _ | fk <;> rcases fp with _ | fp <;>
    rcases fe with _ | fe <;> rcases fl with _ | fl <;> rfl

/-- **`ind_type_rec_flags_partial`** — the twin's `indTypeRecFlagsPartial`. -/
theorem ind_type_rec_flags_partial_refines {t v}
    (h : frontend.export_c.ind_type_rec_flags_partial t = ok v) :
    v = indTypeRecFlagsPartial (absIndTypeRec t) := by
  rw [frontend.export_c.ind_type_rec_flags_partial, ind_type_rec_flags_eq, bind_ok] at h
  rcases t with ⟨cv, ctors, ir, iu, ni, nn, np, al, fi, fk, fp, fe, fl⟩
  rcases fi with _ | fi <;> rcases fk with _ | fk <;> rcases fp with _ | fp <;>
    rcases fe with _ | fe <;> rcases fl with _ | fl <;>
    simp [core.option.Option.is_none, core.option.Option.is_some] at h <;>
    simp [← h, absIndTypeRec, indTypeRecFlagsPartial, indTypeRecFlags]

/-- **`any_ty_flags_partial`** — the twin's `tys.any indTypeRecFlagsPartial`. -/
theorem any_ty_flags_partial_refines {tys v}
    (h : frontend.export_c.any_ty_flags_partial tys = ok v) :
    v = (absIndTypeRecs tys).any indTypeRecFlagsPartial := by
  rw [frontend.export_c.any_ty_flags_partial] at h
  have H := any_loop_gen (xs := absIndTypeRecs tys) (p := indTypeRecFlagsPartial) (bf := true)
    (loop := fun i =>
      frontend.export_c.any_ty_flags_partial_loop tys (alloc.vec.Vec.len tys) i)
    (fun i v hn h => by
      rw [frontend.export_c.any_ty_flags_partial_loop.eq_def] at h
      rw [ite_eq_right (show ¬ i < alloc.vec.Vec.len tys by simp [absIndTypeRecs] at hn; scalar_tac)] at h
      exact (Result.ok_injective h).symm)
    (fun i v hi h => by
      have hi' : i.val < tys.val.length := by simpa [absIndTypeRecs] using hi
      rw [frontend.export_c.any_ty_flags_partial_loop.eq_def] at h
      rw [ite_eq_left (show i < alloc.vec.Vec.len tys by scalar_tac)] at h
      obtain ⟨x, hx, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
      obtain ⟨bp, hbp, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
      have hx' := vec_index_eq hi' hx
      have hxs : (absIndTypeRecs tys)[i.val]'hi = absIndTypeRec x := by
        simp [absIndTypeRecs, ← hx']
      rw [hxs, ← ind_type_rec_flags_partial_refines hbp]
      by_cases hu : bp = true
      · rw [ite_eq_left hu] at h
        exact Or.inl ⟨hu, (Result.ok_injective h).symm⟩
      · rw [ite_eq_right hu] at h
        obtain ⟨i1, hi1, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
        have := ConRon.Refine.Nat.uadd_val hi1
        exact Or.inr ⟨by simpa using hu, i1, by simp at this; omega, h⟩)
    0#usize v h
  simp only [show ((0#usize : Std.Usize)).val = 0 from rfl, List.drop_zero] at H
  rw [H]; cases (absIndTypeRecs tys).any indTypeRecFlagsPartial <;> rfl

/-- An early-exit `all` loop, read through `any_loop_gen` at `bf = false`. -/
theorem all_of_any_loop {xs : List IndTypeRec} {p : IndTypeRec → Bool} {v : Bool}
    (H : v = (if (xs.any fun x => !p x) then false else !false)) : v = xs.all p := by
  rw [H]
  cases hany : xs.any (fun x => !p x)
  · simp only [Bool.not_false, Bool.false_eq_true, ↓reduceIte]
    symm
    rw [List.all_eq_true]
    intro x hx
    have := List.any_eq_false.mp hany x hx
    simpa using this
  · simp only [↓reduceIte]
    symm
    rw [List.all_eq_false]
    obtain ⟨x, hx, hp⟩ := List.any_eq_true.mp hany
    exact ⟨x, hx, by simpa using hp⟩

/-- **`all_ty_flagged`** — the twin's `tys.all (indTypeRecFlags · |>.isSome)`. -/
theorem all_ty_flagged_refines {tys v}
    (h : frontend.export_c.all_ty_flagged tys = ok v) :
    v = (absIndTypeRecs tys).all (fun t => (indTypeRecFlags t).isSome) := by
  rw [frontend.export_c.all_ty_flagged] at h
  have H := any_loop_gen (xs := absIndTypeRecs tys) (p := fun t => !(indTypeRecFlags t).isSome)
    (bf := false)
    (loop := fun i => frontend.export_c.all_ty_flagged_loop tys (alloc.vec.Vec.len tys) i)
    (fun i v hn h => by
      rw [frontend.export_c.all_ty_flagged_loop.eq_def] at h
      rw [ite_eq_right (show ¬ i < alloc.vec.Vec.len tys by simp [absIndTypeRecs] at hn; scalar_tac)] at h
      exact (Result.ok_injective h).symm)
    (fun i v hi h => by
      have hi' : i.val < tys.val.length := by simpa [absIndTypeRecs] using hi
      rw [frontend.export_c.all_ty_flagged_loop.eq_def] at h
      rw [ite_eq_left (show i < alloc.vec.Vec.len tys by scalar_tac)] at h
      obtain ⟨x, hx, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
      obtain ⟨fo, hfo, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
      have hfa : fo.map ConRon.Refine.absIndFlags = indTypeRecFlags (absIndTypeRec x) := by
        rw [ind_type_rec_flags_eq] at hfo
        rw [← Result.ok_injective hfo]
        exact ind_type_rec_flags_abs x
      have hx' := vec_index_eq hi' hx
      have hxs : (absIndTypeRecs tys)[i.val]'hi = absIndTypeRec x := by
        simp [absIndTypeRecs, ← hx']
      rw [hxs, ← hfa, Option.isSome_map]
      dsimp +instances only [core.option.Option.is_some] at h
      by_cases hs : fo.isSome = true
      · rw [ite_eq_left hs] at h
        obtain ⟨i1, hi1, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
        have := ConRon.Refine.Nat.uadd_val hi1
        exact Or.inr ⟨by cases fo <;> simp_all, i1, by simp at this; omega, h⟩
      · rw [ite_eq_right hs] at h
        exact Or.inl ⟨by cases fo <;> simp_all, (Result.ok_injective h).symm⟩)
    0#usize v h
  simp only [show ((0#usize : Std.Usize)).val = 0 from rfl, List.drop_zero] at H
  exact all_of_any_loop H

/-- **`all_ty_unflagged`** — the twin's `tys.all (indTypeRecFlags · |>.isNone)`. -/
theorem all_ty_unflagged_refines {tys v}
    (h : frontend.export_c.all_ty_unflagged tys = ok v) :
    v = (absIndTypeRecs tys).all (fun t => (indTypeRecFlags t).isNone) := by
  rw [frontend.export_c.all_ty_unflagged] at h
  have H := any_loop_gen (xs := absIndTypeRecs tys) (p := fun t => !(indTypeRecFlags t).isNone)
    (bf := false)
    (loop := fun i => frontend.export_c.all_ty_unflagged_loop tys (alloc.vec.Vec.len tys) i)
    (fun i v hn h => by
      rw [frontend.export_c.all_ty_unflagged_loop.eq_def] at h
      rw [ite_eq_right (show ¬ i < alloc.vec.Vec.len tys by simp [absIndTypeRecs] at hn; scalar_tac)] at h
      exact (Result.ok_injective h).symm)
    (fun i v hi h => by
      have hi' : i.val < tys.val.length := by simpa [absIndTypeRecs] using hi
      rw [frontend.export_c.all_ty_unflagged_loop.eq_def] at h
      rw [ite_eq_left (show i < alloc.vec.Vec.len tys by scalar_tac)] at h
      obtain ⟨x, hx, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
      obtain ⟨fo, hfo, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
      have hfa : fo.map ConRon.Refine.absIndFlags = indTypeRecFlags (absIndTypeRec x) := by
        rw [ind_type_rec_flags_eq] at hfo
        rw [← Result.ok_injective hfo]
        exact ind_type_rec_flags_abs x
      have hx' := vec_index_eq hi' hx
      have hxs : (absIndTypeRecs tys)[i.val]'hi = absIndTypeRec x := by
        simp [absIndTypeRecs, ← hx']
      rw [hxs, ← hfa, Option.isNone_map]
      dsimp +instances only [core.option.Option.is_none] at h
      by_cases hs : fo.isNone = true
      · rw [ite_eq_left hs] at h
        obtain ⟨i1, hi1, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
        have := ConRon.Refine.Nat.uadd_val hi1
        exact Or.inr ⟨by cases fo <;> simp_all, i1, by simp at this; omega, h⟩
      · rw [ite_eq_right hs] at h
        exact Or.inl ⟨by cases fo <;> simp_all, (Result.ok_injective h).symm⟩)
    0#usize v h
  simp only [show ((0#usize : Std.Usize)).val = 0 from rfl, List.drop_zero] at H
  exact all_of_any_loop H

/-- **`block_flags_err`** — the twin's `blockFlagsErrD`, up to the message: the
port answers a message exactly when the twin does. -/
theorem block_flags_err_isSome {tys o}
    (h : frontend.export_c.block_flags_err tys = ok o) :
    o.isSome = (blockFlagsErrD (absIndTypeRecs tys)).isSome := by
  rw [frontend.export_c.block_flags_err] at h
  obtain ⟨b, hb, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
  rw [any_ty_flags_partial_refines hb] at h
  rw [blockFlagsErrD]
  split at h
  · rename_i hp
    rw [ite_eq_left hp]
    obtain ⟨_, -, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
    obtain ⟨_, -, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
    cases Result.ok_injective h; rfl
  · rename_i hp
    rw [ite_eq_right hp]
    obtain ⟨b1, hb1, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
    rw [all_ty_flagged_refines hb1] at h
    split at h
    · rename_i ha
      cases Result.ok_injective h
      simp [ha]
    · rename_i ha
      obtain ⟨b2, hb2, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
      rw [all_ty_unflagged_refines hb2] at h
      split at h
      · rename_i hn
        cases Result.ok_injective h
        simp [hn]
      · rename_i hn
        obtain ⟨_, -, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
        obtain ⟨_, -, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
        cases Result.ok_injective h
        simp [ha, hn]

/-- **`ty_names_of`** — the twin's `tys.mapM fun t => st.name t.cv.name`. -/
theorem ty_names_of_refines {rsd lsd lst tys o} (hd : StateDRel rsd lsd)
    (h : frontend.export_c.ty_names_of rsd tys = ok o) :
    SimLR absNIdxL lst o
      ((absIndTypeRecs tys).mapM fun t => lsd.name t.cv.name) := by
  rw [frontend.export_c.ty_names_of] at h
  exact simLR_cursor0 (absX := absIndTypeRec) (xs := tys)
    (loop := fun out i =>
      frontend.export_c.ty_names_of_loop rsd tys out (alloc.vec.Vec.len tys) i)
    (fun out i o hn h => by
      rw [frontend.export_c.ty_names_of_loop.eq_def] at h
      rw [ite_eq_right (show ¬ i < alloc.vec.Vec.len tys by scalar_tac)] at h
      exact (Result.ok_injective h).symm)
    (fun out i o hi h => by
      rw [frontend.export_c.ty_names_of_loop.eq_def] at h
      rw [ite_eq_left (show i < alloc.vec.Vec.len tys by scalar_tac)] at h
      obtain ⟨x, hx, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
      obtain ⟨r, hr, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
      refine ⟨r, by rw [vec_index_eq hi hx]; exact st_name_refines hd hr, ?_⟩
      cases r with
      | Err e => exact Or.inl ⟨e, rfl, (Result.ok_injective h).symm⟩
      | Ok y =>
        obtain ⟨out1, hout1, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
        obtain ⟨i1, hi1, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
        obtain ⟨e1, e2⟩ := cursor_push hout1 hi1
        exact Or.inr ⟨y, out1, i1, rfl, e1, e2, h⟩)
    rfl h

/-- **`ty_types_of`** — the twin's `tys.mapM fun t => getDeclD st t.cv.type`. -/
theorem ty_types_of_refines {rsd lsd lst tys o} (hd : StateDRel rsd lsd)
    (h : frontend.export_c.ty_types_of rsd tys = ok o) :
    SimLR absEIdxL lst o
      ((absIndTypeRecs tys).mapM fun t => getDeclD lsd t.cv.type) := by
  rw [frontend.export_c.ty_types_of] at h
  exact simLR_cursor0 (absX := absIndTypeRec) (xs := tys)
    (loop := fun out i =>
      frontend.export_c.ty_types_of_loop rsd tys out (alloc.vec.Vec.len tys) i)
    (fun out i o hn h => by
      rw [frontend.export_c.ty_types_of_loop.eq_def] at h
      rw [ite_eq_right (show ¬ i < alloc.vec.Vec.len tys by scalar_tac)] at h
      exact (Result.ok_injective h).symm)
    (fun out i o hi h => by
      rw [frontend.export_c.ty_types_of_loop.eq_def] at h
      rw [ite_eq_left (show i < alloc.vec.Vec.len tys by scalar_tac)] at h
      obtain ⟨x, hx, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
      obtain ⟨r, hr, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
      refine ⟨r, by rw [vec_index_eq hi hx]; exact get_decl_d_refines hd hr, ?_⟩
      cases r with
      | Err e => exact Or.inl ⟨e, rfl, (Result.ok_injective h).symm⟩
      | Ok y =>
        obtain ⟨out1, hout1, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
        obtain ⟨i1, hi1, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
        obtain ⟨e1, e2⟩ := cursor_push hout1 hi1
        exact Or.inr ⟨y, out1, i1, rfl, e1, e2, h⟩)
    rfl h

/-- **`listed_ctors_of`** — the twin's `tys.mapM fun t => t.ctors.mapM
st.name`. -/
theorem listed_ctors_of_refines {rsd lsd lst tys o} (hd : StateDRel rsd lsd)
    (h : frontend.export_c.listed_ctors_of rsd tys = ok o) :
    SimLR (fun v => v.val.map absNIdxL) lst o
      ((absIndTypeRecs tys).mapM fun t => t.ctors.mapM lsd.name) := by
  rw [frontend.export_c.listed_ctors_of] at h
  exact simLR_cursor0 (absY := absNIdxL) (absX := absIndTypeRec) (xs := tys)
    (loop := fun out i =>
      frontend.export_c.listed_ctors_of_loop rsd tys out (alloc.vec.Vec.len tys) i)
    (fun out i o hn h => by
      rw [frontend.export_c.listed_ctors_of_loop.eq_def] at h
      rw [ite_eq_right (show ¬ i < alloc.vec.Vec.len tys by scalar_tac)] at h
      exact (Result.ok_injective h).symm)
    (fun out i o hi h => by
      rw [frontend.export_c.listed_ctors_of_loop.eq_def] at h
      rw [ite_eq_left (show i < alloc.vec.Vec.len tys by scalar_tac)] at h
      obtain ⟨x, hx, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
      obtain ⟨r, hr, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
      refine ⟨r, by rw [vec_index_eq hi hx]; exact st_names_refines hd hr, ?_⟩
      cases r with
      | Err e => exact Or.inl ⟨e, rfl, (Result.ok_injective h).symm⟩
      | Ok y =>
        obtain ⟨out1, hout1, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
        obtain ⟨i1, hi1, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
        obtain ⟨e1, e2⟩ := cursor_push hout1 hi1
        exact Or.inr ⟨y, out1, i1, rfl, e1, e2, h⟩)
    rfl h

/-- **`ctor_names_of`** — the twin's `cts.mapM fun c => st.name c.cv.name`. -/
theorem ctor_names_of_refines {rsd lsd lst cts o} (hd : StateDRel rsd lsd)
    (h : frontend.export_c.ctor_names_of rsd cts = ok o) :
    SimLR absNIdxL lst o
      ((absIndCtorRecs cts).mapM fun c => lsd.name c.cv.name) := by
  rw [frontend.export_c.ctor_names_of] at h
  exact simLR_cursor0 (absX := absIndCtorRec) (xs := cts)
    (loop := fun out i =>
      frontend.export_c.ctor_names_of_loop rsd cts out (alloc.vec.Vec.len cts) i)
    (fun out i o hn h => by
      rw [frontend.export_c.ctor_names_of_loop.eq_def] at h
      rw [ite_eq_right (show ¬ i < alloc.vec.Vec.len cts by scalar_tac)] at h
      exact (Result.ok_injective h).symm)
    (fun out i o hi h => by
      rw [frontend.export_c.ctor_names_of_loop.eq_def] at h
      rw [ite_eq_left (show i < alloc.vec.Vec.len cts by scalar_tac)] at h
      obtain ⟨x, hx, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
      obtain ⟨r, hr, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
      refine ⟨r, by rw [vec_index_eq hi hx]; exact st_name_refines hd hr, ?_⟩
      cases r with
      | Err e => exact Or.inl ⟨e, rfl, (Result.ok_injective h).symm⟩
      | Ok y =>
        obtain ⟨out1, hout1, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
        obtain ⟨i1, hi1, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
        obtain ⟨e1, e2⟩ := cursor_push hout1 hi1
        exact Or.inr ⟨y, out1, i1, rfl, e1, e2, h⟩)
    rfl h

/-- **`flatten_listed`** — the twin's `listed.flatten`. -/
theorem flatten_listed_refines {listed v}
    (h : frontend.export_c.flatten_listed listed = ok v) :
    absNIdxL v = (listed.val.map absNIdxL).flatten := by
  rw [frontend.export_c.flatten_listed] at h
  -- the inner loop: one listed vector, from `j`
  have hin : ∀ (i : Std.Usize) (w : alloc.vec.Vec arena.handle.NIdx),
      listed.val[i.val]? = some w →
      ∀ (k : Nat) (j : Std.Usize) out o, w.val.length - j.val = k →
      frontend.export_c.flatten_listed_loop0_loop0 listed out i (alloc.vec.Vec.len w) j = ok o →
      o.val = out.val ++ w.val.drop j.val := by
    intro i w hw k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro j out o hk h
      rw [frontend.export_c.flatten_listed_loop0_loop0.eq_def] at h
      by_cases hj : j < alloc.vec.Vec.len w
      · rw [ite_eq_left hj] at h
        have hj' : j.val < w.val.length := by scalar_tac
        obtain ⟨v, hv, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
        have hv' := vec_index_some hv
        rw [hw] at hv'
        cases hv'
        obtain ⟨n, hn, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
        have hn' := vec_index_eq hj' hn
        obtain ⟨n1, hn1, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
        have hn1v : n1 = n := dupId_nidx _ _ hn1
        obtain ⟨out1, hout1, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
        obtain ⟨j1, hj1, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
        have e1 := ConRon.Refine.vec_push_val hout1
        have hj1v := ConRon.Refine.Nat.uadd_val hj1
        have := ih (w.val.length - j1.val) (by simp at hj1v; omega) j1 out1 o rfl h
        rw [this, e1, show j1.val = j.val + 1 by simp at hj1v; omega,
          List.drop_eq_getElem_cons hj', hn', hn1v]
        simp
      · rw [ite_eq_right hj] at h
        cases Result.ok_injective h
        rw [List.drop_eq_nil_of_le (by scalar_tac)]; simp
  -- the outer loop
  have hout : ∀ (k : Nat) (i : Std.Usize) out o, listed.val.length - i.val = k →
      frontend.export_c.flatten_listed_loop0 listed out (alloc.vec.Vec.len listed) i = ok o →
      absNIdxL o = absNIdxL out ++ ((listed.val.drop i.val).map absNIdxL).flatten := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro i out o hk h
      rw [frontend.export_c.flatten_listed_loop0.eq_def] at h
      by_cases hi : i < alloc.vec.Vec.len listed
      · rw [ite_eq_left hi] at h
        have hi' : i.val < listed.val.length := by scalar_tac
        obtain ⟨w, hw, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
        have hw' := vec_index_some hw
        obtain ⟨out1, hout1, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
        have e1 := hin i w hw' _ 0#usize out out1 rfl hout1
        obtain ⟨i1, hi1, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
        have hi1v := ConRon.Refine.Nat.uadd_val hi1
        have := ih (listed.val.length - i1.val) (by simp at hi1v; omega) i1 out1 o rfl h
        rw [this, show i1.val = i.val + 1 by simp at hi1v; omega,
          List.drop_eq_getElem_cons hi']
        have hw'' : listed.val[i.val]'hi' = w := by
          rw [List.getElem?_eq_getElem hi'] at hw'; exact Option.some_injective _ hw'
        rw [hw'']
        simp [absNIdxL, e1]
      · rw [ite_eq_right hi] at h
        cases Result.ok_injective h
        rw [List.drop_eq_nil_of_le (by scalar_tac)]; simp
  have := hout _ 0#usize _ v rfl h
  simpa [absNIdxL] using this

/-- **`names_have_dup`** — the twin's `flat.Nodup`, complemented.  The port's
algorithm is a handle-keyed SET PASS and not the quadratic scan, because
Aeneas answers *"Returns inside of nested loops are not supported yet"* to the
obvious spelling (extraction rule 4); the two decide the same predicate, which
is what this says. -/
theorem names_have_dup_refines {flat v}
    (h : frontend.export_c.names_have_dup flat = ok v) :
    v = !(absNIdxL flat).Nodup := by
  rw [frontend.export_c.names_have_dup] at h
  obtain ⟨seen, hseen, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
  obtain ⟨i0, -, n0⟩ := ConRon.Refine.HashMap2.with_capacity_refines
    (HashableInst := arena.handle.NIdx.Insts.Con_ron_coreRonHashmapHashable) hseen
  have H : ∀ (k : Nat) (i : Std.Usize) (seen : ron.hashmap2.HashMap2 arena.handle.NIdx Bool) v,
      flat.val.length - i.val = k →
      ConRon.Refine.HashMap2.Inv arena.handle.NIdx.Insts.Con_ron_coreRonHashmapHashable seen →
      (∀ x, (ConRon.Refine.HashMap2.toFun seen x).isSome = decide (absNIdx x ∈ (absNIdxL flat).take i.val)) →
      ((absNIdxL flat).take i.val).Nodup →
      frontend.export_c.names_have_dup_loop flat seen (alloc.vec.Vec.len flat) i = ok v →
      v = !(absNIdxL flat).Nodup := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro i seen v hk hinv hS hnd h
      rw [frontend.export_c.names_have_dup_loop.eq_def] at h
      by_cases hi : i < alloc.vec.Vec.len flat
      · rw [ite_eq_left hi] at h
        have hi' : i.val < flat.val.length := by scalar_tac
        have hiL : i.val < (absNIdxL flat).length := by simpa [absNIdxL] using hi'
        obtain ⟨n1, hn1, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
        have hn1' := vec_index_eq hi' hn1
        have hL : (absNIdxL flat)[i.val]'hiL = absNIdx n1 := by simp [absNIdxL, hn1']
        obtain ⟨b, hb, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
        have hbv := ConRon.Refine.HashMap2.contains_key_refines_wf nidx_eq2 hinv
          (anyNKeysOk _) trivial hb
        rw [hS n1] at hbv
        have hsplit : absNIdxL flat = (absNIdxL flat).take i.val ++
            (absNIdx n1 :: (absNIdxL flat).drop (i.val + 1)) := by
          rw [← hL, ← List.drop_eq_getElem_cons hiL, List.take_append_drop]
        by_cases hbt : b = true
        · rw [ite_eq_left hbt] at h
          cases Result.ok_injective h
          have hmem : absNIdx n1 ∈ (absNIdxL flat).take i.val := by
            rw [hbt] at hbv; exact of_decide_eq_true hbv.symm
          have : ¬ (absNIdxL flat).Nodup := by
            rw [hsplit, List.nodup_append]
            rintro ⟨-, -, hd⟩
            exact hd _ hmem _ List.mem_cons_self rfl
          rw [decide_eq_false this]; rfl
        · rw [ite_eq_right hbt] at h
          have hnm : absNIdx n1 ∉ (absNIdxL flat).take i.val := by
            intro hm; apply hbt; rw [hbv]; exact decide_eq_true hm
          obtain ⟨n2, hn2, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
          have hn2v : n2 = n1 := dupId_nidx _ _ hn2
          rw [hn2v] at h
          obtain ⟨⟨old, seen1⟩, hins, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
          obtain ⟨hinv1, -, hupd, -⟩ := ConRon.Refine.HashMap2.insert_refines_gen nidx_eq2
            hinv (anyNKeysOk _) trivial hins
          obtain ⟨i1, hi1, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
          have hi1v := ConRon.Refine.Nat.uadd_val hi1
          have htake : (absNIdxL flat).take i1.val = (absNIdxL flat).take i.val ++ [absNIdx n1] := by
            rw [show i1.val = i.val + 1 by simp at hi1v; omega, List.take_add_one,
              List.getElem?_eq_getElem hiL, hL]; rfl
          refine ih (flat.val.length - i1.val) (by simp at hi1v; omega) i1 seen1 v rfl hinv1
            (fun x => ?_) ?_ h
          · rw [hupd, htake]
            by_cases hx : x = n1
            · rw [hx]; simp
            · rw [Function.update_of_ne hx, hS x]
              have : absNIdx x ≠ absNIdx n1 := fun e => hx (absNIdx_inj e)
              rw [decide_eq_decide]
              simp [this]
          · rw [htake, List.nodup_append]
            refine ⟨hnd, List.nodup_singleton _, ?_⟩
            intro a ha b hb' hab
            simp only [List.mem_singleton] at hb'
            subst hb'; subst hab; exact hnm ha
      · rw [ite_eq_right hi] at h
        cases Result.ok_injective h
        rw [List.take_of_length_le (by simp [absNIdxL]; scalar_tac)] at hnd
        rw [decide_eq_true hnd]; rfl
  exact H _ 0#usize seen v rfl i0 (fun x => by simp [n0 x]) (by simp) h

/-- **`ctor_index_of`** — the twin's `ctorNames.foldl` into `ctorIx`.  Task
#87 §20's port bug — *"`ctor_index_of` was first-wins"* — is a fact about the
`Expr`-tree port that this statement is what would catch again: the twin's
fold is LAST-wins, because `Std.HashMap.insert` overwrites. -/
theorem ctor_index_of_refines {ns m}
    (h : frontend.export_c.ctor_index_of ns = ok m) :
    NameIdxRel m
      ((((absNIdxL ns).foldl (fun (mi : Std.HashMap NIdx Nat × Nat) n =>
        (mi.1.insert n mi.2, mi.2 + 1)) ({}, 0))).1) := by
  rw [frontend.export_c.ctor_index_of] at h
  obtain ⟨m0, hm0, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
  obtain ⟨i0, -, n0⟩ := ConRon.Refine.HashMap2.with_capacity_refines
    (HashableInst := arena.handle.NIdx.Insts.Con_ron_coreRonHashmapHashable) hm0
  have hrel0 : NameIdxRel m0 ∅ := ⟨ConRon.Refine.HashMap2.RelOn_empty n0, i0⟩
  have H : ∀ (k : Nat) (i : Std.Usize) (m1 : ron.hashmap2.HashMap2 arena.handle.NIdx Std.U64)
      lm o, ns.val.length - i.val = k → NameIdxRel m1 lm →
      frontend.export_c.ctor_index_of_loop ns m1 (alloc.vec.Vec.len ns) i = ok o →
      NameIdxRel o (((absNIdxL ns).drop i.val).foldl
        (fun (mi : Std.HashMap NIdx Nat × Nat) n => (mi.1.insert n mi.2, mi.2 + 1))
        (lm, i.val)).1 := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro i m1 lm o hk hr h
      rw [frontend.export_c.ctor_index_of_loop.eq_def] at h
      by_cases hi : i < alloc.vec.Vec.len ns
      · rw [ite_eq_left hi] at h
        have hi' : i.val < ns.val.length := by scalar_tac
        obtain ⟨n1, hn1, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
        have hn1' := vec_index_eq hi' hn1
        obtain ⟨n2, hn2, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
        have hn2v : n2 = n1 := dupId_nidx _ _ hn2
        rw [hn2v] at h
        obtain ⟨c, hc, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
        have hcv : c.val = i.val := by
          simp only [lift, Result.ok.injEq] at hc; subst hc; exact usize_cast_u64_val' i
        obtain ⟨⟨old, m2⟩, hins, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
        obtain ⟨hR, -⟩ := ConRon.Refine.HashMap2.Rel_insert_wf nidx_eq2
          (fun a b _ _ e => absNIdx_inj e) hr.2 (anyNKeysOk _) hr.1 trivial hins
        obtain ⟨hI, -⟩ := ConRon.Refine.HashMap2.insert_refines_gen nidx_eq2 hr.2
          (anyNKeysOk _) trivial hins
        obtain ⟨i2, hi2, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
        have hi2v := ConRon.Refine.Nat.uadd_val hi2
        have := ih (ns.val.length - i2.val) (by simp at hi2v; omega) i2 m2 _ o rfl ⟨hR, hI⟩ h
        rw [show i2.val = i.val + 1 by simp at hi2v; omega] at this
        rw [show (absNIdxL ns).drop i.val = absNIdx n1 :: (absNIdxL ns).drop (i.val + 1) by
          simp only [absNIdxL, ← List.map_drop, List.drop_eq_getElem_cons hi', hn1',
            List.map_cons], List.foldl_cons]
        have hcu : absU c = i.val := hcv
        rw [hcu] at this
        exact this
      · rw [ite_eq_right hi] at h
        cases Result.ok_injective h
        rw [List.drop_eq_nil_of_le (by simp [absNIdxL]; scalar_tac)]
        exact hr
  have := H _ 0#usize m0 ∅ m rfl hrel0 h
  simpa using this

/-- `ctorIx`'s range: every index it holds is a position of the names it was
folded from. -/
theorem ctorIx_lt : ∀ (L : List NIdx) (m : Std.HashMap NIdx Nat) (c : Nat),
    (∀ (x : NIdx) k, m[x]? = some k → k < c) →
    ∀ (x : NIdx) k, (L.foldl (fun (mi : Std.HashMap NIdx Nat × Nat) n =>
        (mi.1.insert n mi.2, mi.2 + 1)) (m, c)).1[x]? = some k → k < c + L.length
  | [], m, c, hm, x, k, hx => by simpa using hm x k hx
  | n :: L, m, c, hm, x, k, hx => by
    have := ctorIx_lt L (m.insert n c) (c + 1) (fun y k' hy => by
      rw [Std.HashMap.getElem?_insert] at hy
      split at hy
      · cases hy; omega
      · have := hm y k' hy; omega) x k hx
    simp only [List.length_cons]; omega

/-- **`show_name`** — a handle read back for a message.  The port's readback
is `denoteN`'s (`env::read_name`); messages are never compared, so what is
claimed is that it succeeds, and fails, exactly where the twin's `readName`
does — at the state it started in. -/
theorem show_name_refines {pers rst lst h' o}
    (hrel : AStateRel₀ pers rst lst) (_hinv : AStateInv pers rst)
    (h : frontend.export_c.show_name pers rst.store h' = ok o) :
    SimLR (fun _ => ()) lst o ((fun _ => ()) <$> readName (absNIdx h')) := by
  rw [frontend.export_c.show_name] at h
  obtain ⟨r, hr, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
  have hR := env_read_name_abs hrel.store hr
  have hrun : ∀ x, denoteN lst.store.ns (absNIdx h') = x →
      (((fun _ => ()) <$> readName (absNIdx h')) : AM Unit).run lst =
        match x with
        | some _ => .ok ((), lst)
        | none => .error (.internal "arena: dangling name handle") := by
    rintro x rfl
    unfold readName
    show StateT.run ((fun _ => ()) <$> ((match denoteN lst.store.ns (absNIdx h') with
      | some x => pure x
      | none => Arena.fail (.internal "arena: dangling name handle")) : AM ConLeche.Name)) lst = _
    cases denoteN lst.store.ns (absNIdx h') <;> rfl
  cases hdn : denoteN lst.store.ns (absNIdx h') with
  | none =>
    rw [hdn] at hR
    obtain ⟨e, rfl, hek⟩ := hR
    obtain ⟨e', rfl, hk'⟩ := fail_refines h
    exact AErrSim.mk (hrun _ hdn) (by rw [hk', hek]; rfl)
  | some x =>
    rw [hdn] at hR
    obtain ⟨y, rfl, -⟩ := hR
    obtain ⟨v, -, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
    cases Result.ok_injective h
    exact hrun _ hdn

/-! ## The verdict-carrying pieces (ruling F12)

`validateIndD`'s loop bodies can `return` a verdict; the port's return it
through `LineErr::Verdict`.  `SimLV A V` is `SimLR` with that third arm: a
port verdict is a twin run that answers, at the state it started in, with a
value `V` classifies as a verdict of the same kind.  Its twin sides are
`Refine2/Frontend/SpecInd.lean`'s transcriptions, and `validateIndD_unfold`
(definitional) composes them into `validateIndD`. -/

/-- `validateIndD`'s answer's verdict, if it is one. -/
def vOfSum : VRes → Option RecordVerdict
  | .inl v => some v
  | _ => none

/-- A loop state's verdict, if it carries one. -/
def vOfOpt : Option VRes → Option RecordVerdict
  | some (.inl v) => some v
  | _ => none

/-- **A verdict-carrying port reader against its twin.** -/
def SimLV {α β : Type} (A : α → β) (V : β → Option RecordVerdict) (lst : AState)
    (o : core.result.Result α frontend.export_c.LineErr) (x : AM β) : Prop :=
  match o with
  | .Ok r => x.run lst = .ok (A r, lst)
  | .Err (.Err ce) => AErrSim ce (x.run lst)
  | .Err (.Verdict vd) => ∃ b lv, x.run lst = .ok (b, lst) ∧ V b = some lv ∧
      lVerdictKind lv = absVerdictKind vd

theorem SimLV.bind {α β γ δ : Type} {A : α → β} {V : β → Option RecordVerdict}
    {B : δ → γ} {lst : AState} {r : core.result.Result δ frontend.export_c.LineErr}
    {x : AM γ} {f : γ → AM β} {o}
    (hx : SimLR B lst r x) (hk : ∀ v, r = .Ok v → SimLV A V lst o (f (B v)))
    (herr : ∀ e, r = .Err e → o = .Err e) : SimLV A V lst o (x >>= f) := by
  cases r with
  | Ok v =>
    have h1 := hk v rfl
    simp only [SimLR] at hx
    have e : (x >>= f).run lst = (f (B v)).run lst := by rw [am_run_bind', hx]; rfl
    unfold SimLV at h1 ⊢
    rw [e]; exact h1
  | Err e =>
    obtain rfl := herr e rfl
    simp only [SimLR] at hx
    cases e with
    | Verdict _ => exact hx.elim
    | Err ce =>
      show AErrSim ce _
      rw [am_run_bind']; exact AErrSim.bind hx _

/-- A message's name read: `show_name` against the twin's `readName`, whose
value the verdict's text only uses. -/
theorem SimLV.bind_name {α β γ : Type} {A : α → β} {V : β → Option RecordVerdict}
    {lst : AState} {r : core.result.Result (alloc.vec.Vec Std.U32) frontend.export_c.LineErr}
    {m : AM γ} {f : γ → AM β} {o}
    (hx : SimLR (fun _ => ()) lst r ((fun _ => ()) <$> m))
    (hk : ∀ v, r = .Ok v → ∀ a, SimLV A V lst o (f a))
    (herr : ∀ e, r = .Err e → o = .Err e) : SimLV A V lst o (m >>= f) := by
  have hmap : ((fun _ => ()) <$> m).run lst = (m.run lst) >>= fun p => pure ((), p.2) := rfl
  cases r with
  | Ok v =>
    simp only [SimLR] at hx
    rw [hmap] at hx
    cases hm : m.run lst with
    | error le => rw [hm] at hx; cases hx
    | ok p =>
      rw [hm] at hx
      obtain ⟨a, s⟩ := p
      have hs : s = lst := by
        have : (Except.ok ((), s) : Except Arena.CheckError _) = .ok ((), lst) := hx
        cases this; rfl
      subst hs
      have h1 := hk v rfl a
      have e : (m >>= f).run s = (f a).run s := by rw [am_run_bind', hm]; rfl
      unfold SimLV at h1 ⊢
      rw [e]; exact h1
  | Err e =>
    obtain rfl := herr e rfl
    simp only [SimLR] at hx
    cases e with
    | Verdict _ => exact hx.elim
    | Err ce =>
      show AErrSim ce _
      refine AErrSim.trans hx fun le hle => ?_
      rw [hmap] at hle
      rw [am_run_bind']
      cases hm : m.run lst with
      | error le' => rw [hm] at hle; cases hle; rfl
      | ok p => rw [hm] at hle; cases hle

/-- `export_c::invalid` is an `invalid` verdict. -/
theorem invalid_ok {T : Type} {v o} (h : frontend.export_c.invalid T v = ok o) :
    o = .Err (.Verdict (.Invalid v)) := by
  rw [frontend.export_c.invalid] at h
  exact (Result.ok_injective h).symm

/-- A message builder, then `invalid`: an `invalid` verdict. -/
theorem msg_invalid_ok {T X : Type} {m : Result X} {k : X → alloc.vec.Vec Std.U32} {o}
    (h : (do let v ← m; frontend.export_c.invalid T (k v)) = ok o) :
    ∃ v, o = .Err (.Verdict (.Invalid v)) := by
  obtain ⟨v, -, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
  exact ⟨_, invalid_ok h⟩

/-- The twin answering with an `invalid` verdict. -/
theorem SimLV.invalid {α β : Type} {A : α → β} {V : β → Option RecordVerdict}
    {lst : AState} {b : β} {s : String} (hV : V b = some (.invalid s)) (w) :
    SimLV A V lst (.Err (.Verdict (.Invalid w))) (pure b) :=
  ⟨b, _, rfl, hV, rfl⟩

/-! ## The first `for` loop: the constructors in the block's own order -/

/-- A verdict-carrying check, then its continuation: the check passing runs
the continuation at `none`; a verdict `b` is handed on as one. -/
theorem SimLV.bind_check {β : Type} {A : α → β} {V : β → Option RecordVerdict}
    {lst : AState} {r : core.result.Result Unit frontend.export_c.LineErr}
    {x : AM (Option VRes)} {f : Option VRes → AM β} {o}
    (hx : SimLV (fun _ => none) vOfOpt lst r x)
    (hok : r = .Ok () → SimLV A V lst o (f none))
    (hv : ∀ b lv, vOfOpt b = some lv → ∃ b', (f b).run lst = .ok (b', lst) ∧ V b' = some lv)
    (herr : ∀ e, r = .Err e → o = .Err e) :
    SimLV A V lst o (x >>= f) := by
  cases r with
  | Ok u =>
    have h1 := hok rfl
    have hx' : x.run lst = .ok (none, lst) := hx
    have e : (x >>= f).run lst = (f none).run lst := by rw [am_run_bind', hx']; rfl
    unfold SimLV at h1 ⊢
    rw [e]; exact h1
  | Err e =>
    obtain rfl := herr e rfl
    cases e with
    | Err ce =>
      have hx' : AErrSim ce (x.run lst) := hx
      show AErrSim ce _
      rw [am_run_bind']; exact AErrSim.bind hx' _
    | Verdict vd =>
      obtain ⟨b, lv, hb, hV, hk⟩ := hx
      obtain ⟨b', hb', hV'⟩ := hv b lv hV
      refine ⟨b', lv, ?_, hV', hk⟩
      rw [am_run_bind', hb]; exact hb'

/-- A verdict-carrying piece, then its continuation, at any result shape. -/
theorem SimLV.bind_lv {α β γ δ : Type} {A : α → β} {V : β → Option RecordVerdict}
    {A1 : δ → γ} {V1 : γ → Option RecordVerdict}
    {lst : AState} {r : core.result.Result δ frontend.export_c.LineErr}
    {x : AM γ} {f : γ → AM β} {o}
    (hx : SimLV A1 V1 lst r x)
    (hok : ∀ w, r = .Ok w → SimLV A V lst o (f (A1 w)))
    (hv : ∀ b lv, V1 b = some lv → ∃ b', (f b).run lst = .ok (b', lst) ∧ V b' = some lv)
    (herr : ∀ e, r = .Err e → o = .Err e) :
    SimLV A V lst o (x >>= f) := by
  cases r with
  | Ok w =>
    have h1 := hok w rfl
    have hx' : x.run lst = .ok (A1 w, lst) := hx
    have e : (x >>= f).run lst = (f (A1 w)).run lst := by rw [am_run_bind', hx']; rfl
    unfold SimLV at h1 ⊢
    rw [e]; exact h1
  | Err e =>
    obtain rfl := herr e rfl
    cases e with
    | Err ce =>
      have hx' : AErrSim ce (x.run lst) := hx
      show AErrSim ce _
      rw [am_run_bind']; exact AErrSim.bind hx' _
    | Verdict vd =>
      obtain ⟨b, lv, hb, hV, hk⟩ := hx
      obtain ⟨b', hb', hV'⟩ := hv b lv hV
      refine ⟨b', lv, ?_, hV', hk⟩
      rw [am_run_bind', hb]; exact hb'

/-- A zipped cursor at a live position. -/
theorem zip_drop_cons {X Y : Type} {l1 : List X} {l2 : List Y} {i : Nat}
    (h1 : i < l1.length) (h2 : i < l2.length) :
    (l1.zip l2).drop i = (l1[i], l2[i]) :: (l1.zip l2).drop (i + 1) := by
  rw [List.drop_eq_getElem_cons (by simp; omega)]
  simp [List.getElem_zip]

/-- `(absNIdxL ns).drop i` at a live cursor. -/
theorem absNIdxL_drop_cons {ns : alloc.vec.Vec arena.handle.NIdx} {i : Nat}
    (hi : i < ns.val.length) :
    (absNIdxL ns).drop i = absNIdx (ns.val[i]'hi) :: (absNIdxL ns).drop (i + 1) := by
  simp only [absNIdxL, ← List.map_drop, List.drop_eq_getElem_cons hi, List.map_cons]

/-- A Rust `CheckError` reader, then a verdict-carrying continuation. -/
theorem SimLV.bind_re {α β γ δ : Type} {A : α → β} {V : β → Option RecordVerdict}
    {B : δ → γ} {lst : AState} {r : core.result.Result δ kernel.core_types.CheckError}
    {x : AM γ} {f : γ → AM β} {o}
    (hx : SimRE B lst r x) (hk : ∀ v, r = .Ok v → SimLV A V lst o (f (B v)))
    (herr : ∀ e, r = .Err e → ∃ e', o = .Err (.Err e') ∧ absAErrKind e' = absAErrKind e) :
    SimLV A V lst o (x >>= f) := by
  cases r with
  | Ok v =>
    have h1 := hk v rfl
    have hx' : x.run lst = .ok (B v, lst) := hx
    have e : (x >>= f).run lst = (f (B v)).run lst := by rw [am_run_bind', hx']; rfl
    unfold SimLV at h1 ⊢
    rw [e]; exact h1
  | Err e =>
    obtain ⟨e', rfl, hk'⟩ := herr e rfl
    have hx' : AErrSim e (x.run lst) := hx
    show AErrSim e' _
    rw [am_run_bind']
    exact AErrSim.bind (fun k hk2 => hx' k (by rw [← hk', hk2])) _

-- `check_one_ctor`'s `numFields` tail, which Aeneas copies into each of its
-- four `cidx`/`induct` arms.
set_option hygiene false in
local macro "ctor_fields_tail" : tactic => `(tactic| (
  obtain ⟨r, hr, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
  refine SimLV.bind (get_decl_d_refines hd hr) (fun v hv => ?_)
    (fun e he => by subst he; exact (Result.ok_injective h).symm)
  subst hv
  obtain ⟨r1, hr1, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
  refine SimLV.bind (ind_pi_tele_len_refines hrel hinv hr1) (fun v1 hv1 => ?_)
    (fun e he => by subst he; exact (Result.ok_injective h).symm)
  subst hv1
  obtain ⟨i, hi', h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
  refine SimLV.bind_re (add_word_re (lst := lst) hi') (fun i hiv => ?_)
    (fun e he => by
      subst he
      simp only [frontend.export_c.fail] at h
      exact ⟨e, (Result.ok_injective h).symm, rfl⟩)
  subst hiv
  dsimp only at h
  by_cases hne : (i != v1) = true
  · rw [ite_eq_left hne] at h
    have hne' : ¬ (absU i == absU v1) = true := by
      simp only [bne_iff_ne, ne_eq, UScalar.eq_equiv] at hne
      simp only [absU, beq_iff_eq]; omega
    rw [ite_eq_right hne']
    obtain ⟨r2, hr2, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
    refine SimLV.bind_name (show_name_refines hrel hinv hr2) (fun v2 hv2 a => ?_)
      (fun e he => by subst he; exact (Result.ok_injective h).symm)
    subst hv2
    obtain ⟨_, rfl⟩ := msg_invalid_ok h
    exact SimLV.invalid (by rfl) _
  · rw [ite_eq_right hne] at h
    cases Result.ok_injective h
    have heq : (absU i == absU v1) = true := by
      simp only [bne_iff_ne, ne_eq, UScalar.eq_equiv, Classical.not_not] at hne
      simp only [absU, beq_iff_eq]; omega
    rw [ite_eq_left heq]
    rfl))

-- `check_one_ctor`'s `induct` check, ending in its `numFields` tail.
set_option hygiene false in
local macro "ctor_induct" : tactic => `(tactic| (
  obtain ⟨r, hr, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
  refine SimLV.bind (st_name_refines hd hr) (fun v hv => ?_)
    (fun e he => by subst he; exact (Result.ok_injective h).symm)
  subst hv
  obtain ⟨b, hb, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
  rw [nidx_eq2_abs hb] at h
  by_cases hbt : (absNIdx v == absNIdx t) = true
  · rw [ite_eq_left hbt] at h
    rw [ite_eq_left hbt]
    try simp only [pure_bind]
    ctor_fields_tail
  · rw [ite_eq_right hbt] at h
    rw [ite_eq_right hbt]
    obtain ⟨r1, hr1, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
    refine SimLV.bind_name (show_name_refines hrel hinv hr1) (fun v1 hv1 a1 => ?_)
      (fun e he => by subst he; exact (Result.ok_injective h).symm)
    subst hv1
    obtain ⟨r2, hr2, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
    refine SimLV.bind_name (show_name_refines hrel hinv hr2) (fun v2 hv2 a2 => ?_)
      (fun e he => by subst he; exact (Result.ok_injective h).symm)
    subst hv2
    obtain ⟨r3, hr3, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
    refine SimLV.bind_name (show_name_refines hrel hinv hr3) (fun v3 hv3 a3 => ?_)
      (fun e he => by subst he; exact (Result.ok_injective h).symm)
    subst hv3
    obtain ⟨_, rfl⟩ := msg_invalid_ok h
    exact SimLV.invalid (by rfl) _))

-- `check_one_ctor`'s `cidx` check; leaves the passing arm.
set_option hygiene false in
local macro "ctor_cidx" : tactic => `(tactic| (
  by_cases hcj : (ci != j) = true
  case pos =>
    rw [ite_eq_left hcj] at h
    have hne : ¬ (absU64 ci == absU j) = true := by
      simp only [bne_iff_ne, ne_eq, UScalar.eq_equiv] at hcj
      simpa [absU64, absU] using hcj
    rw [ite_eq_right hne]
    obtain ⟨r, hr, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
    refine SimLV.bind_name (show_name_refines hrel hinv hr) (fun v hv a => ?_)
      (fun e he => by subst he; exact (Result.ok_injective h).symm)
    subst hv
    obtain ⟨r1, hr1, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
    refine SimLV.bind_name (show_name_refines hrel hinv hr1) (fun v1 hv1 a1 => ?_)
      (fun e he => by subst he; exact (Result.ok_injective h).symm)
    subst hv1
    obtain ⟨_, rfl⟩ := msg_invalid_ok h
    exact SimLV.invalid (by rfl) _
  rw [ite_eq_right hcj] at h
  have heq : (absU64 ci == absU j) = true := by
    simp only [bne_iff_ne, ne_eq, UScalar.eq_equiv, Classical.not_not] at hcj
    simpa [absU64, absU] using hcj
  rw [ite_eq_left heq]
  try simp only [pure_bind]))

/-- **`check_one_ctor`** — the three redundant-field checks at one
constructor, against `checkOneCtorD`: `cidx` names its position, `induct`
names its type former, and `numParams + numFields` is the constructor type's
own Π-telescope length.  Each failing check is an `invalid` verdict on both
sides. -/
theorem check_one_ctor_refines {pers rst lst rsd lsd fuel n t c j n_pd o}
    (hrel : AStateRel₀ pers rst lst) (hinv : AStateInv pers rst)
    (hd : StateDRel rsd lsd)
    (h : frontend.export_c.check_one_ctor pers rst.store fuel rsd n t c j n_pd
      = ok o) :
    SimLV (fun _ => none) vOfOpt lst o
      (checkOneCtorD lsd (absU fuel) (absNIdx t) (absNIdx n) (absIndCtorRec c)
        (absU j) (absU n_pd)) := by
  rw [frontend.export_c.check_one_ctor] at h
  unfold checkOneCtorD
  cases hc : c.cidx with
  | none =>
    cases hi : c.induct with
    | none =>
      simp only [hc, hi, absIndCtorRec, Option.map] at h ⊢
      ctor_fields_tail
    | some iw =>
      simp only [hc, hi, absIndCtorRec, Option.map] at h ⊢
      ctor_induct
  | some ci =>
    cases hi : c.induct with
    | none =>
      simp only [hc, hi, absIndCtorRec, Option.map] at h ⊢
      ctor_cidx
      ctor_fields_tail
    | some iw =>
      simp only [hc, hi, absIndCtorRec, Option.map] at h ⊢
      ctor_cidx
      ctor_induct

/-- **`order_type_ctors`** — the inner `for n in ns` loop at one type former,
against `orderTypeCtorsD` from position `0`.  `hix` is `ctor_index_of`'s
range: every index the table holds is a constructor record's. -/
theorem order_type_ctors_refines
    {pers rst lst rsd lsd fuel t ns cts ctor_ix lm n_pd out o}
    (hrel : AStateRel₀ pers rst lst) (hinv : AStateInv pers rst)
    (hd : StateDRel rsd lsd) (hx : NameIdxRel ctor_ix lm)
    (hix : ∀ (x : NIdx) k, lm[x]? = some k → k < cts.val.length)
    (h : frontend.export_c.order_type_ctors pers rst.store fuel rsd t ns cts
      ctor_ix n_pd out = ok o) :
    SimLV (fun v => (none, (absIndCtorRecTs v).toArray, (absNIdxL ns).length))
      (fun b => vOfOpt b.1) lst o
      (orderTypeCtorsD lsd (absU fuel) (absNIdx t) lm (absIndCtorRecs cts).toArray
        (absU n_pd) (absNIdxL ns) 0 (absIndCtorRecTs out).toArray) := by
  rw [frontend.export_c.order_type_ctors] at h
  have H : ∀ (k : Nat) out (j : Std.U64) (i : Std.Usize) o, ns.val.length - i.val = k →
      i.val ≤ ns.val.length → j.val = i.val →
      frontend.export_c.order_type_ctors_loop pers rst.store fuel rsd t ns cts ctor_ix n_pd
        out (alloc.vec.Vec.len ns) j i = ok o →
      SimLV (fun v => (none, (absIndCtorRecTs v).toArray, (absNIdxL ns).length))
        (fun b => vOfOpt b.1) lst o
        (forIn ((absNIdxL ns).drop i.val)
          ((none, (absIndCtorRecTs out).toArray, j.val) :
            Option VRes × Array (IndCtorRec × NIdx) × Nat)
          fun n r => orderCtorStepD lsd (absU fuel) (absNIdx t) lm
            (absIndCtorRecs cts).toArray (absU n_pd) n r.2.2 r.2.1) := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro out j i o hk hil hj h
      rw [frontend.export_c.order_type_ctors_loop.eq_def] at h
      by_cases hi : i < alloc.vec.Vec.len ns
      · rw [ite_eq_left hi] at h
        have hi' : i.val < ns.val.length := by scalar_tac
        obtain ⟨nm, hnm, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
        have hnm' := vec_index_eq hi' hnm
        obtain ⟨og, hog, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
        have hget : og.map absU = lm[absNIdx nm]? := by
          have hr' := nidx_get hx.2 hog
          rw [← hx.1 nm trivial, ← hr']
        rw [absNIdxL_drop_cons hi', List.forIn_cons, orderCtorStepD_eq, hnm']
        cases og with
        | none =>
          rw [← hget]
          simp only [Option.map, bind_assoc, pure_bind]
          obtain ⟨r, hr, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
          refine SimLV.bind_name (show_name_refines hrel hinv hr) (fun v hv a => ?_)
            (fun e he => by subst he; exact (Result.ok_injective h).symm)
          subst hv
          obtain ⟨_, rfl⟩ := msg_invalid_ok h
          exact SimLV.invalid (by rfl) _
        | some kk =>
          rw [← hget]
          simp only [Option.map]
          have hkk : kk.val < cts.val.length := hix _ _ hget.symm
          obtain ⟨k1, hk1, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
          have hk1v : k1.val = kk.val := by
            simp only [lift, Result.ok.injEq] at hk1
            subst hk1
            exact u64_cast_usize_val' cts.property hkk
          have hk1l : ¬ k1 ≥ alloc.vec.Vec.len cts := by scalar_tac
          rw [ite_eq_right hk1l] at h
          have hA : (absIndCtorRecs cts).toArray[absU kk]? =
              some (absIndCtorRec (cts.val[k1.val]'(by omega))) := by
            simp only [absIndCtorRecs, List.getElem?_toArray, List.getElem?_map, absU,
              ← hk1v, List.getElem?_eq_getElem (show k1.val < cts.val.length by omega),
              Option.map]
          rw [hA]
          simp only [bind_assoc]
          obtain ⟨icr, hicr, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
          have hicr' := vec_index_eq (show k1.val < cts.val.length by omega) hicr
          rw [hicr']
          obtain ⟨rc, hrc, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
          refine SimLV.bind_check (check_one_ctor_refines hrel hinv hd hrc)
            (fun hok => ?_) (fun b lv hb => ?_)
            (fun e he => by subst he; exact (Result.ok_injective h).symm)
          · subst hok
            simp only [pure_bind]
            obtain ⟨icr1, hicr1, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
            obtain ⟨n1, hn1, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
            obtain ⟨out1, hout1, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
            obtain ⟨j1, hj1, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
            obtain ⟨i2, hi2, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
            obtain ⟨e1, e2⟩ := cursor_push hout1 hi2
            have hj1v := ConRon.Refine.Nat.uadd_val hj1
            have hR := ih (ns.val.length - i2.val) (by omega) out1 j1 i2 o rfl (by omega)
              (by simp at hj1v; omega) h
            rw [e2] at hR
            have ea : (absIndCtorRecTs out1).toArray =
                (absIndCtorRecTs out).toArray.push (absIndCtorRec icr, absNIdx t) := by
              simp only [absIndCtorRecTs, e1, List.map_append, List.map_cons, List.map_nil,
                ind_ctor_rec_dup_refines hicr1, dupId_nidx _ _ hn1, List.push_toArray]
            rw [ea, show j1.val = j.val + 1 by simp at hj1v; omega] at hR
            exact hR
          · rcases b with _ | (lv' | _) <;> simp only [vOfOpt, reduceCtorEq, Option.some.injEq] at hb
            subst hb
            exact ⟨_, rfl, rfl⟩
      · rw [ite_eq_right hi] at h
        cases Result.ok_injective h
        have hlen : i.val = ns.val.length := by scalar_tac
        rw [hlen, List.drop_eq_nil_of_le (by simp [absNIdxL]), List.forIn_nil]
        show Except.ok _ = _
        rw [hj, hlen]; simp [absNIdxL]
  have := H _ out 0#u64 0#usize o rfl (by simp) rfl h
  rw [show ((0#usize : Std.Usize)).val = 0 from rfl, List.drop_zero] at this
  exact this

/-- **`order_block_ctors`** — the outer `for tn in tyNames.zip listed` loop,
against `orderBlockCtorsD`: the constructors in the block's own order. -/
theorem order_block_ctors_refines
    {pers rst lst rsd lsd fuel ty_names listed cts ctor_ix lm n_pd o}
    (hrel : AStateRel₀ pers rst lst) (hinv : AStateInv pers rst)
    (hd : StateDRel rsd lsd) (hx : NameIdxRel ctor_ix lm)
    (hix : ∀ (x : NIdx) k, lm[x]? = some k → k < cts.val.length)
    (h : frontend.export_c.order_block_ctors pers rst.store fuel rsd ty_names
      listed cts ctor_ix n_pd = ok o) :
    SimLV (fun v => (none, (absIndCtorRecTs v).toArray)) (fun b => vOfOpt b.1) lst o
      (orderBlockCtorsD lsd (absU fuel) lm (absIndCtorRecs cts).toArray (absU n_pd)
        ((absNIdxL ty_names).zip (listed.val.map absNIdxL)) #[]) := by
  rw [frontend.export_c.order_block_ctors] at h
  have H : ∀ (k : Nat) out (i : Std.Usize) o, ty_names.val.length - i.val = k →
      frontend.export_c.order_block_ctors_loop pers rst.store fuel rsd ty_names listed cts
        ctor_ix n_pd out (alloc.vec.Vec.len ty_names) i = ok o →
      SimLV (fun v => (none, (absIndCtorRecTs v).toArray)) (fun b => vOfOpt b.1) lst o
        (forIn (((absNIdxL ty_names).zip (listed.val.map absNIdxL)).drop i.val)
          ((none, (absIndCtorRecTs out).toArray) : Option VRes × Array (IndCtorRec × NIdx))
          fun tn r => orderBlockStepD lsd (absU fuel) lm (absIndCtorRecs cts).toArray
            (absU n_pd) tn r.2) := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro out i o hk h
      rw [frontend.export_c.order_block_ctors_loop.eq_def] at h
      by_cases hi : i < alloc.vec.Vec.len ty_names
      · rw [ite_eq_left hi] at h
        have hi' : i.val < ty_names.val.length := by scalar_tac
        obtain ⟨n1, hn1, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
        have hn1' := vec_index_eq hi' hn1
        obtain ⟨v, hv, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
        have hl' : i.val < listed.val.length := by
          have := vec_index_some hv
          by_contra hc
          rw [List.getElem?_eq_none (by omega)] at this
          cases this
        have hv' := vec_index_eq hl' hv
        rw [zip_drop_cons (by simp [absNIdxL]; omega) (by simp; omega), List.forIn_cons]
        simp only [absNIdxL, List.getElem_map, hn1', hv', orderBlockStepD, bind_assoc]
        obtain ⟨r, hr, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
        refine SimLV.bind_lv (order_type_ctors_refines hrel hinv hd hx hix hr)
          (fun w hw => ?_) (fun b lv hb => ?_) (fun e he => by
            subst he; exact (Result.ok_injective h).symm)
        · subst hw
          obtain ⟨i1, hi1, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
          have hi1v := ConRon.Refine.Nat.uadd_val hi1
          have hR := ih (ty_names.val.length - i1.val) (by simp at hi1v; omega) w i1 o rfl h
          rw [show i1.val = i.val + 1 by simp at hi1v; omega] at hR
          simp only [pure_bind]
          exact hR
        · obtain ⟨b1, ord, j'⟩ := b
          rcases b1 with _ | (lv' | _) <;> simp only [vOfOpt, reduceCtorEq, Option.some.injEq] at hb
          subst hb
          exact ⟨_, rfl, rfl⟩
      · rw [ite_eq_right hi] at h
        cases Result.ok_injective h
        rw [List.drop_eq_nil_of_le (by simp [absNIdxL]; scalar_tac), List.forIn_nil]
        rfl
  have := H _ (alloc.vec.Vec.new _) 0#usize o rfl h
  rw [show ((0#usize : Std.Usize)).val = 0 from rfl, List.drop_zero] at this
  exact this

/-! ## The recursor records -/
/-- `env::view_n` — the store's name view, `denoteN`'s one step. -/
theorem env_view_n_run {pers rst lst} (hrel : AStateRel₀ pers rst lst)
    {h : arena.handle.NIdx} {o}
    (hrun : arena.env.view_n pers rst.store h = ok o) :
    SimRE absNNodeView lst o (viewN (absNIdx h)) := by
  rw [arena.env.view_n] at hrun
  obtain ⟨n, hn, hrun⟩ := ConRon.Refine.bind_eq_ok_iff.mp hrun
  rw [arena.store.EStore.ns] at hn
  have hn2 : n = rst.store.lss.ls.ns := (Result.ok_injective hn).symm
  subst hn2
  obtain ⟨v, hv, hrun⟩ := ConRon.Refine.bind_eq_ok_iff.mp hrun
  have hview := nstore_view_abs hrel.store.lss.lvl.ns hv
  have hrunl : (viewN (absNIdx h)).run lst
      = match lst.store.ns.view (absNIdx h) with
        | some x => Except.ok (x, lst)
        | none => Except.error (.internal "arena: dangling name handle") := by
    show (match lst.store.ns.view (absNIdx h) with
          | some v => (pure v : AM _)
          | none => Arena.fail (.internal "arena: dangling name handle")).run lst = _
    cases lst.store.ns.view (absNIdx h) <;> rfl
  cases hvc : v with
  | none =>
    rw [hvc] at hrun
    obtain ⟨ce, hce, hrun⟩ := ConRon.Refine.bind_eq_ok_iff.mp hrun
    cases Result.ok_injective hrun
    rw [hvc] at hview
    show AErrSim ce _
    rw [hrunl, EStore.ns, hview]
    exact AErrSim.mk rfl (by rw [env_dangling_name_kind hce]; rfl)
  | some w =>
    rw [hvc] at hrun
    cases Result.ok_injective hrun
    rw [hvc] at hview
    show _ = _
    rw [hrunl, EStore.ns, hview]
    rfl

theorem char_ofNat_eq_of_ne {n : Nat} {c : Char} (h : Char.ofNat n = c) (hc : c.toNat ≠ 0) :
    n = c.toNat := by
  unfold Char.ofNat at h
  split at h
  · subst h; rfl
  · subst h; simp at hc

/-- A spelling reads back as `"rec"` exactly when it IS `rec`: `absString`
sends an invalid code point to `'\0'`, which is none of the three, so no
well-formedness is needed here. -/
theorem absString_eq_rec {s : alloc.vec.Vec Std.U32} :
    ConRon.Refine.absString s = "rec" ↔ s.val = [114#u32, 101#u32, 99#u32] := by
  constructor
  · intro h
    have h2 := congrArg String.toList h
    have hr : "rec".toList = ['r', 'e', 'c'] := by decide
    simp only [ConRon.Refine.absString, String.toList_ofList, hr] at h2
    generalize s.val = l at h2 ⊢
    rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, t⟩⟩⟩⟩ <;>
      simp only [List.map_cons, List.map_nil, List.cons.injEq, reduceCtorEq, and_false,
        List.nil_eq] at h2
    obtain ⟨ha, hb, hc, -⟩ := h2
    have ea := char_ofNat_eq_of_ne ha (by decide)
    have eb := char_ofNat_eq_of_ne hb (by decide)
    have ec := char_ofNat_eq_of_ne hc (by decide)
    simp only [List.cons.injEq, and_true, UScalar.eq_equiv]
    exact ⟨ea, eb, ec⟩
  · intro h
    simp only [ConRon.Refine.absString, h]
    decide

/-- `check_one_rec`'s `last == "rec"`. -/
theorem cps_beq_rec {last : alloc.vec.Vec Std.U32} {sl b}
    (hs : lift (Array.to_slice frontend.export_c.check_one_rec.R_REC) = ok sl)
    (h : frontend.text.cps_beq last sl = ok b) :
    (b = true ↔ ConRon.Refine.absString last = "rec") := by
  rw [cps_beq_val h, absString_eq_rec]
  simp only [lift, Result.ok.injEq] at hs
  subst hs
  unfold frontend.export_c.check_one_rec.R_REC
  rfl

/-- **`check_rec_indices`** — `numIndices` of `T.rec` is what is left of `T`'s
own telescope once the parameters are peeled; against `checkRecIndicesD`.
`hlen`: the two per-type lists are `tys`'s own, of one length. -/
theorem check_rec_indices_refines
    {pers rst lst fuel rn t_pre num_indices ty_names ty_types n_pd o}
    (hrel : AStateRel₀ pers rst lst) (hinv : AStateInv pers rst)
    (hlen : ty_names.val.length = ty_types.val.length)
    (h : frontend.export_c.check_rec_indices pers rst.store fuel rn t_pre
      num_indices ty_names ty_types n_pd = ok o) :
    SimLV (fun _ => (none, ())) (fun b => vOfOpt b.1) lst o
      (checkRecIndicesD (absU fuel) (absNIdx rn) (absNIdx t_pre) (absU num_indices)
        (absU n_pd) ((absNIdxL ty_names).zip (absEIdxL ty_types))) := by
  rw [frontend.export_c.check_rec_indices] at h
  have H : ∀ (k : Nat) (i : Std.Usize) o, ty_names.val.length - i.val = k →
      frontend.export_c.check_rec_indices_loop pers rst.store fuel rn t_pre num_indices
        ty_names ty_types n_pd (alloc.vec.Vec.len ty_names) i = ok o →
      SimLV (fun _ => (none, ())) (fun b => vOfOpt b.1) lst o
        (forIn (((absNIdxL ty_names).zip (absEIdxL ty_types)).drop i.val)
          ((none, ()) : Option VRes × Unit)
          fun tt _ => recIndexStepD (absU fuel) (absNIdx rn) (absNIdx t_pre)
            (absU num_indices) (absU n_pd) tt) := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro i o hk h
      rw [frontend.export_c.check_rec_indices_loop.eq_def] at h
      by_cases hi : i < alloc.vec.Vec.len ty_names
      · rw [ite_eq_left hi] at h
        have hi' : i.val < ty_names.val.length := by scalar_tac
        have hnext : ∀ i1 : Std.Usize, i + 1#usize = ok i1 →
            frontend.export_c.check_rec_indices_loop pers rst.store fuel rn t_pre num_indices
              ty_names ty_types n_pd (alloc.vec.Vec.len ty_names) i1 = ok o →
            SimLV (fun _ => (none, ())) (fun b => vOfOpt b.1) lst o
              (forIn (((absNIdxL ty_names).zip (absEIdxL ty_types)).drop (i.val + 1))
                ((none, ()) : Option VRes × Unit)
                fun tt _ => recIndexStepD (absU fuel) (absNIdx rn) (absNIdx t_pre)
                  (absU num_indices) (absU n_pd) tt) := by
          intro i1 hi1 h
          have hi1v := ConRon.Refine.Nat.uadd_val hi1
          have hR := ih (ty_names.val.length - i1.val) (by simp at hi1v; omega) i1 o rfl h
          rwa [show i1.val = i.val + 1 by simp at hi1v; omega] at hR
        obtain ⟨n1, hn1, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
        have hn1' := vec_index_eq hi' hn1
        rw [zip_drop_cons (by simp [absNIdxL]; omega) (by simp [absEIdxL]; omega),
          List.forIn_cons]
        simp only [absNIdxL, absEIdxL, List.getElem_map, hn1', recIndexStepD]
        obtain ⟨b, hb, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
        rw [nidx_eq2_abs hb] at h
        by_cases hbt : (absNIdx n1 == absNIdx t_pre) = true
        · rw [ite_eq_left hbt] at h
          rw [ite_eq_left hbt]
          obtain ⟨e, he, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
          have he' := vec_index_eq (by omega) he
          rw [he']
          simp only [bind_assoc]
          obtain ⟨r, hr, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
          refine SimLV.bind_re (env_pi_sort_tele_len_run hrel hinv hr) (fun v hv => ?_)
            (fun e he => by subst he; exact fail_refines h)
          subst hv
          cases v with
          | none =>
            simp only [Option.map, pure_bind]
            obtain ⟨i1, hi1, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
            exact hnext i1 hi1 h
          | some kk =>
            simp only [Option.map]
            obtain ⟨i1, hi1, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
            simp only [bind_assoc]
            refine SimLV.bind_re (add_word_re (lst := lst) hi1) (fun i1 hi1v => ?_)
              (fun e he => by subst he; exact fail_refines h)
            subst hi1v
            dsimp only at h
            by_cases hne : (i1 != kk) = true
            · rw [ite_eq_left hne] at h
              have hne' : ¬ (absU i1 == absU kk) = true := by
                simp only [bne_iff_ne, ne_eq, UScalar.eq_equiv] at hne
                simp only [absU, beq_iff_eq]; omega
              rw [ite_eq_right hne']
              simp only [bind_assoc, pure_bind]
              obtain ⟨r1, hr1, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
              refine SimLV.bind_name (show_name_refines hrel hinv hr1) (fun v1 hv1 a1 => ?_)
                (fun e he => by subst he; exact (Result.ok_injective h).symm)
              subst hv1
              obtain ⟨r2, hr2, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
              refine SimLV.bind_name (show_name_refines hrel hinv hr2) (fun v2 hv2 a2 => ?_)
                (fun e he => by subst he; exact (Result.ok_injective h).symm)
              subst hv2
              obtain ⟨i2, -, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
              obtain ⟨_, rfl⟩ := msg_invalid_ok h
              exact SimLV.invalid (by rfl) _
            · rw [ite_eq_right hne] at h
              have heq : (absU i1 == absU kk) = true := by
                simp only [bne_iff_ne, ne_eq, UScalar.eq_equiv, Classical.not_not] at hne
                simp only [absU, beq_iff_eq]; omega
              rw [ite_eq_left heq]
              simp only [pure_bind]
              obtain ⟨i2, hi2, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
              exact hnext i2 hi2 h
        · rw [ite_eq_right hbt] at h
          rw [ite_eq_right hbt]
          simp only [pure_bind]
          obtain ⟨i1, hi1, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
          exact hnext i1 hi1 h
      · rw [ite_eq_right hi] at h
        cases Result.ok_injective h
        rw [List.drop_eq_nil_of_le (by simp [absNIdxL, absEIdxL]; scalar_tac), List.forIn_nil]
        rfl
  have := H _ 0#usize o rfl h
  rw [show ((0#usize : Std.Usize)).val = 0 from rfl, List.drop_zero] at this
  exact this

-- One of `check_one_rec`'s count checks, at the Rust field `X` against `Y`;
-- leaves the passing arm.
set_option hygiene false in
local macro "rec_count" x:term "," y:term : tactic => `(tactic| (
  by_cases hne : ($x != $y) = true
  case pos =>
    rw [ite_eq_left hne] at h
    have hne' : ¬ (absU64 $x == absU $y) = true := by
      simp only [bne_iff_ne, ne_eq, UScalar.eq_equiv] at hne
      simpa [absU64, absU] using hne
    rw [ite_eq_right hne']
    obtain ⟨r2, hr2, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
    refine SimLV.bind_name (show_name_refines hrel hinv hr2) (fun v2 hv2 a2 => ?_)
      (fun e he => by subst he; exact (Result.ok_injective h).symm)
    subst hv2
    obtain ⟨_, rfl⟩ := msg_invalid_ok h
    exact SimLV.invalid (by rfl) _
  rw [ite_eq_right hne] at h
  have heq : (absU64 $x == absU $y) = true := by
    simp only [bne_iff_ne, ne_eq, UScalar.eq_equiv, Classical.not_not] at hne
    simpa [absU64, absU] using hne
  rw [ite_eq_left heq]))

-- `check_one_rec`'s `T.rec` tail: the name's view, then `check_rec_indices`.
set_option hygiene false in
local macro "rec_view_tail" : tactic => `(tactic| (
  obtain ⟨r2, hr2, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
  refine SimLV.bind_re (env_view_n_run hrel hr2) (fun nv hnv => ?_)
    (fun e he => by subst he; exact fail_refines h)
  subst hnv
  cases nv with
  | Anonymous => cases Result.ok_injective h; rfl
  | Num a b => cases Result.ok_injective h; rfl
  | Str tp last =>
    obtain ⟨sl, hsl, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
    obtain ⟨b, hb, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
    have hbr := cps_beq_rec hsl hb
    simp only [absNNodeView]
    split
    · rename_i T heq
      injection heq with hT hs
      subst hT
      rw [ite_eq_left (hbr.mpr hs)] at h
      refine SimLV.bind_lv (check_rec_indices_refines hrel hinv hlen h)
        (fun w hw => by subst hw; rfl) (fun b lv hb => ⟨_, rfl, hb⟩) (fun e he => he)
    · rename_i hnot
      have hbf : ¬ b = true := fun hbt => hnot _ (by rw [hbr.mp hbt])
      rw [ite_eq_right hbf] at h
      cases Result.ok_injective h
      rfl))

/-- **`check_one_rec`** — the three count checks and the indices
at one recursor record, against `checkOneRecD`. -/
theorem check_one_rec_refines
    {pers rst lst rsd lsd fuel r ty_names ty_types n_pd n_types n_ctors o}
    (hrel : AStateRel₀ pers rst lst) (hinv : AStateInv pers rst)
    (hd : StateDRel rsd lsd) (hlen : ty_names.val.length = ty_types.val.length)
    (h : frontend.export_c.check_one_rec pers rst.store fuel rsd r ty_names
      ty_types n_pd n_types n_ctors = ok o) :
    SimLV (fun _ => none) vOfOpt lst o
      (checkOneRecD lsd (absU fuel) (absNIdxL ty_names) (absEIdxL ty_types) (absU n_pd)
        (absU n_types) (absU n_ctors) (absIndRecRec r)) := by
  rw [frontend.export_c.check_one_rec] at h
  unfold checkOneRecD
  dsimp +instances only [absIndRecRec]
  obtain ⟨r1, hr1, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
  refine SimLV.bind (st_name_refines hd hr1) (fun v hv => ?_)
    (fun e he => by subst he; exact (Result.ok_injective h).symm)
  subst hv
  dsimp only at h
  rec_count r.num_params, n_pd
  rec_count r.num_motives, n_types
  rec_count r.num_minors, n_ctors
  rec_view_tail

/-- **`check_rec_records`** — the `for r in rcs` loop, against
`checkRecRecordsD` (the caller skips it at a nested block, as the twin's
`if nested then [] else rcs` does). -/
theorem check_rec_records_refines
    {pers rst lst rsd lsd fuel rcs ty_names ty_types n_pd n_types n_ctors o}
    (hrel : AStateRel₀ pers rst lst) (hinv : AStateInv pers rst)
    (hd : StateDRel rsd lsd) (hlen : ty_names.val.length = ty_types.val.length)
    (h : frontend.export_c.check_rec_records pers rst.store fuel rsd rcs ty_names
      ty_types n_pd n_types n_ctors = ok o) :
    SimLV (fun _ => (none, ())) (fun b => vOfOpt b.1) lst o
      (checkRecRecordsD lsd (absU fuel) (absNIdxL ty_names) (absEIdxL ty_types) (absU n_pd)
        (absU n_types) (absU n_ctors) (absIndRecRecs rcs)) := by
  rw [frontend.export_c.check_rec_records] at h
  have H : ∀ (k : Nat) (i : Std.Usize) o, rcs.val.length - i.val = k →
      frontend.export_c.check_rec_records_loop pers rst.store fuel rsd rcs ty_names ty_types
        n_pd n_types n_ctors (alloc.vec.Vec.len rcs) i = ok o →
      SimLV (fun _ => (none, ())) (fun b => vOfOpt b.1) lst o
        (forIn ((absIndRecRecs rcs).drop i.val)
          ((none, ()) : Option VRes × Unit)
          fun r _ => recStepD lsd (absU fuel) (absNIdxL ty_names) (absEIdxL ty_types)
            (absU n_pd) (absU n_types) (absU n_ctors) r) := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro i o hk h
      rw [frontend.export_c.check_rec_records_loop.eq_def] at h
      by_cases hi : i < alloc.vec.Vec.len rcs
      · rw [ite_eq_left hi] at h
        have hi' : i.val < rcs.val.length := by scalar_tac
        obtain ⟨irr, hirr, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
        have hirr' := vec_index_eq hi' hirr
        rw [show (absIndRecRecs rcs).drop i.val =
            absIndRecRec (rcs.val[i.val]'hi') :: (absIndRecRecs rcs).drop (i.val + 1) by
          simp only [absIndRecRecs, ← List.map_drop, List.drop_eq_getElem_cons hi',
            List.map_cons],
          List.forIn_cons, recStepD_eq, hirr']
        simp only [bind_assoc]
        obtain ⟨rc, hrc, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
        refine SimLV.bind_check (check_one_rec_refines hrel hinv hd hlen hrc)
          (fun hok => ?_) (fun b lv hb => ?_)
          (fun e he => by subst he; exact (Result.ok_injective h).symm)
        · subst hok
          simp only [pure_bind]
          obtain ⟨i1, hi1, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
          have hi1v := ConRon.Refine.Nat.uadd_val hi1
          have hR := ih (rcs.val.length - i1.val) (by simp at hi1v; omega) i1 o rfl h
          rwa [show i1.val = i.val + 1 by simp at hi1v; omega] at hR
        · rcases b with _ | (lv' | _) <;> simp only [vOfOpt, reduceCtorEq, Option.some.injEq] at hb
          subst hb
          exact ⟨_, rfl, rfl⟩
      · rw [ite_eq_right hi] at h
        cases Result.ok_injective h
        rw [List.drop_eq_nil_of_le (by simp [absIndRecRecs]; scalar_tac), List.forIn_nil]
        rfl
  have := H _ 0#usize o rfl h
  rw [show ((0#usize : Std.Usize)).val = 0 from rfl, List.drop_zero] at this
  exact this

/-! ## The block's `all` lists (con-leche #640) -/

/-- **`names_eq`** — the twin's `an == tyNames` on handle lists. -/
theorem names_eq_refines {a b : alloc.vec.Vec arena.handle.NIdx} {v : Bool}
    (h : frontend.export_c.names_eq a b = ok v) : v = (absNIdxL a == absNIdxL b) := by
  rw [frontend.export_c.names_eq] at h
  by_cases hl : (alloc.vec.Vec.len a != alloc.vec.Vec.len b) = true
  · rw [ite_eq_left hl] at h
    cases Result.ok_injective h
    symm
    rw [Bool.eq_false_iff]
    intro he
    have := congrArg List.length (beq_iff_eq.mp he)
    simp only [absNIdxL, List.length_map] at this
    simp only [bne_iff_ne, ne_eq] at hl
    exact hl (by scalar_tac)
  rw [ite_eq_right hl] at h
  have hlen : a.val.length = b.val.length := by
    simp only [bne_iff_ne, ne_eq, Classical.not_not] at hl; scalar_tac
  have H : ∀ (k : Nat) (i : Std.Usize), a.val.length - i.val = k →
      frontend.export_c.names_eq_loop a b (alloc.vec.Vec.len a) i = ok v →
      v = ((absNIdxL a).drop i.val == (absNIdxL b).drop i.val) := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
    intro i hk h
    rw [frontend.export_c.names_eq_loop.eq_def] at h
    by_cases hi : i < alloc.vec.Vec.len a
    · rw [ite_eq_left hi] at h
      have hi' : i.val < a.val.length := by scalar_tac
      have hib : i.val < b.val.length := by omega
      obtain ⟨n1, hn1, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
      obtain ⟨n2, hn2, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
      obtain ⟨e, he, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
      rw [absNIdxL_drop_cons hi', absNIdxL_drop_cons hib, List.cons_beq_cons,
        vec_index_eq hi' hn1, vec_index_eq hib hn2, ← nidx_eq2_abs he]
      by_cases hb : e = true
      · rw [ite_eq_left hb] at h
        obtain ⟨i1, hi1, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
        have hi1v := ConRon.Refine.Nat.uadd_val hi1
        have := ih (a.val.length - i1.val) (by simp at hi1v; omega) i1 rfl h
        rw [this, hb, show i1.val = i.val + 1 by simp at hi1v; omega]
        rfl
      · rw [ite_eq_right hb] at h
        cases Result.ok_injective h
        simp only [Bool.not_eq_true] at hb
        simp [hb]
    · rw [ite_eq_right hi] at h
      cases Result.ok_injective h
      rw [List.drop_eq_nil_of_le (by simp [absNIdxL]; scalar_tac),
        List.drop_eq_nil_of_le (by simp [absNIdxL]; scalar_tac)]
      rfl
  simpa using H _ 0#usize rfl h

/-- `readNames` at a cons, run: the head's readback, then the tail's. -/
theorem readNames_cons_run (x : NIdx) (xs : List NIdx) (lst : AState) :
    (((fun _ => ()) <$> readNames (x :: xs)) : AM Unit).run lst =
      (((fun _ => ()) <$> readName x : AM Unit).run lst) >>= fun p =>
        (((fun _ => ()) <$> readNames xs) : AM Unit).run p.2 := by
  simp only [readNames, StateT.run_map, StateT.run_bind]
  cases (readName x).run lst with
  | error e => rfl
  | ok p => (cases StateT.run (readNames xs) p.2 <;> simp) <;> rfl

/-- **`show_names`** — a handle list read back for a message: it succeeds and
fails where the twin's `readNames` does, at the state it started in. -/
theorem show_names_refines {pers rst lst ns o}
    (hrel : AStateRel₀ pers rst lst) (hinv : AStateInv pers rst)
    (h : frontend.export_c.show_names pers rst.store ns = ok o) :
    SimLR (fun _ => ()) lst o ((fun _ => ()) <$> readNames (absNIdxL ns)) := by
  rw [frontend.export_c.show_names] at h
  obtain ⟨s0, -, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
  obtain ⟨out, -, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
  have H : ∀ (k : Nat) (i : Std.Usize) (out : alloc.vec.Vec Std.U32) o,
      ns.val.length - i.val = k →
      frontend.export_c.show_names_loop pers rst.store ns out (alloc.vec.Vec.len ns) i = ok o →
      SimLR (fun _ => ()) lst o ((fun _ => ()) <$> readNames ((absNIdxL ns).drop i.val)) := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
    intro i out o hk h
    rw [frontend.export_c.show_names_loop.eq_def] at h
    by_cases hi : i < alloc.vec.Vec.len ns
    · rw [ite_eq_left hi] at h
      have hi' : i.val < ns.val.length := by scalar_tac
      obtain ⟨n1, hn1, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
      obtain ⟨r, hr, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
      have hS := show_name_refines hrel hinv hr
      rw [absNIdxL_drop_cons hi', vec_index_eq hi' hn1]
      unfold SimLR
      rw [readNames_cons_run]
      cases r with
      | Err e =>
        cases Result.ok_injective h
        cases e with
        | Verdict _ => exact hS.elim
        | Err ce =>
          show AErrSim ce _
          exact AErrSim.bind hS _
      | Ok v =>
        have hS' : (((fun _ => ()) <$> readName (absNIdx n1)) : AM Unit).run lst = .ok ((), lst) :=
          hS
        rw [hS']
        simp only at h
        obtain ⟨out1, -, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
        obtain ⟨out2, -, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
        obtain ⟨i1, hi1, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
        have hi1v := ConRon.Refine.Nat.uadd_val hi1
        have hR := ih (ns.val.length - i1.val) (by simp at hi1v; omega) i1 out2 o rfl h
        rw [show i1.val = i.val + 1 by simp at hi1v; omega] at hR
        exact hR
    · rw [ite_eq_right hi] at h
      obtain ⟨s1, -, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
      obtain ⟨v1, -, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
      obtain ⟨v2, -, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
      cases Result.ok_injective h
      rw [List.drop_eq_nil_of_le (by simp [absNIdxL]; scalar_tac)]
      rfl
  simpa using H _ 0#usize out o rfl h

/-- **`check_ty_all`** — `allMismatchD`'s first loop body at one type record. -/
theorem check_ty_all_refines {pers rst lst rsd lsd ty_names t o}
    (hrel : AStateRel₀ pers rst lst) (hinv : AStateInv pers rst) (hd : StateDRel rsd lsd)
    (h : frontend.export_c.check_ty_all pers rst.store rsd ty_names t = ok o) :
    SimLV (fun _ => none) (fun m => m.map RecordVerdict.invalid) lst o
      (checkTyAllD lsd (absNIdxL ty_names) (absIndTypeRec t)) := by
  rw [frontend.export_c.check_ty_all] at h
  unfold checkTyAllD
  simp only [absIndTypeRec, absU64s]
  obtain ⟨r, hr, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
  refine SimLV.bind (st_names_refines hd hr) (fun v hv => ?_)
    (fun e he => by subst he; exact (Result.ok_injective h).symm)
  subst hv
  dsimp only at h
  obtain ⟨b, hb, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
  rw [← names_eq_refines hb]
  by_cases hbt : b = true
  · rw [ite_eq_left hbt] at h; rw [ite_eq_left hbt]
    cases Result.ok_injective h
    rfl
  rw [ite_eq_right hbt] at h; rw [ite_eq_right hbt]
  obtain ⟨r1, hr1, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
  refine SimLV.bind (st_name_refines hd hr1) (fun v1 hv1 => ?_)
    (fun e he => by subst he; exact (Result.ok_injective h).symm)
  subst hv1
  dsimp only at h
  obtain ⟨r2, hr2, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
  refine SimLV.bind_name (show_name_refines hrel hinv hr2) (fun v2 hv2 a2 => ?_)
    (fun e he => by subst he; exact (Result.ok_injective h).symm)
  subst hv2
  dsimp only at h
  obtain ⟨r3, hr3, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
  refine SimLV.bind_name (show_names_refines hrel hinv hr3) (fun v3 hv3 a3 => ?_)
    (fun e he => by subst he; exact (Result.ok_injective h).symm)
  subst hv3
  dsimp only at h
  obtain ⟨r4, hr4, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
  refine SimLV.bind_name (show_names_refines hrel hinv hr4) (fun v4 hv4 a4 => ?_)
    (fun e he => by subst he; exact (Result.ok_injective h).symm)
  subst hv4
  dsimp only at h
  obtain ⟨_, -, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
  cases invalid_ok h
  exact ⟨_, _, rfl, rfl, rfl⟩

/-- **`check_rec_all`** — the second loop's body at one recursor record. -/
theorem check_rec_all_refines {pers rst lst rsd lsd ty_names r o}
    (hrel : AStateRel₀ pers rst lst) (hinv : AStateInv pers rst) (hd : StateDRel rsd lsd)
    (h : frontend.export_c.check_rec_all pers rst.store rsd ty_names r = ok o) :
    SimLV (fun _ => none) (fun m => m.map RecordVerdict.invalid) lst o
      (checkRecAllD lsd (absNIdxL ty_names) (absIndRecRec r)) := by
  rw [frontend.export_c.check_rec_all] at h
  unfold checkRecAllD
  simp only [absIndRecRec, absU64s]
  obtain ⟨r0, hr, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
  refine SimLV.bind (st_names_refines hd hr) (fun v hv => ?_)
    (fun e he => by subst he; exact (Result.ok_injective h).symm)
  subst hv
  dsimp only at h
  obtain ⟨b, hb, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
  rw [← names_eq_refines hb]
  by_cases hbt : b = true
  · rw [ite_eq_left hbt] at h; rw [ite_eq_left hbt]
    cases Result.ok_injective h
    rfl
  rw [ite_eq_right hbt] at h; rw [ite_eq_right hbt]
  obtain ⟨r1, hr1, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
  refine SimLV.bind (st_name_refines hd hr1) (fun v1 hv1 => ?_)
    (fun e he => by subst he; exact (Result.ok_injective h).symm)
  subst hv1
  dsimp only at h
  obtain ⟨r2, hr2, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
  refine SimLV.bind_name (show_name_refines hrel hinv hr2) (fun v2 hv2 a2 => ?_)
    (fun e he => by subst he; exact (Result.ok_injective h).symm)
  subst hv2
  dsimp only at h
  obtain ⟨r3, hr3, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
  refine SimLV.bind_name (show_names_refines hrel hinv hr3) (fun v3 hv3 a3 => ?_)
    (fun e he => by subst he; exact (Result.ok_injective h).symm)
  subst hv3
  dsimp only at h
  obtain ⟨r4, hr4, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
  refine SimLV.bind_name (show_names_refines hrel hinv hr4) (fun v4 hv4 a4 => ?_)
    (fun e he => by subst he; exact (Result.ok_injective h).symm)
  subst hv4
  dsimp only at h
  obtain ⟨_, -, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
  cases invalid_ok h
  exact ⟨_, _, rfl, rfl, rfl⟩

/-- A loop state's message, as a verdict. -/
def vOfAll (b : Option (Option String) × Unit) : Option RecordVerdict :=
  match b.1 with
  | some (some m) => some (.invalid m)
  | _ => none

/-- `allStepD` of a check, then the loop's continuation: the check passing
yields, a message stops the loop with it. -/
theorem SimLV.allStep {β : Type} {A : Unit → β} {V : β → Option RecordVerdict}
    {lst : AState} {r : core.result.Result Unit frontend.export_c.LineErr}
    {x : AM (Option String)} {f : ForInStep (Option (Option String) × Unit) → AM β} {o}
    (hx : SimLV (fun _ => none) (fun m => m.map RecordVerdict.invalid) lst r x)
    (hok : r = .Ok () → SimLV A V lst o (f (.yield (none, ()))))
    (hv : ∀ m, ∃ b', (f (.done (some (some m), ()))).run lst = .ok (b', lst) ∧
      V b' = some (.invalid m))
    (herr : ∀ e, r = .Err e → o = .Err e) :
    SimLV A V lst o (allStepD x >>= f) := by
  unfold allStepD
  rw [bind_assoc]
  refine SimLV.bind_lv (A1 := fun _ => none) (V1 := fun m => m.map RecordVerdict.invalid)
    hx (fun w hw => ?_) (fun b lv hb => ?_) herr
  · subst hw; simp only [pure_bind]; exact hok rfl
  · rcases b with _ | m
    · simp at hb
    · simp only [Option.map_some, Option.some.injEq] at hb
      subst hb
      simp only [pure_bind]
      exact hv m

/-- **`all_mismatch_tys`** — the `for t in tys` loop. -/
theorem all_mismatch_tys_refines {pers rst lst rsd lsd ty_names tys o}
    (hrel : AStateRel₀ pers rst lst) (hinv : AStateInv pers rst) (hd : StateDRel rsd lsd)
    (h : frontend.export_c.all_mismatch_tys pers rst.store rsd ty_names tys = ok o) :
    SimLV (fun _ => (none, ())) vOfAll lst o
      (allMismatchTysD lsd (absNIdxL ty_names) (absIndTypeRecs tys)) := by
  rw [frontend.export_c.all_mismatch_tys] at h
  have H : ∀ (k : Nat) (i : Std.Usize) o, tys.val.length - i.val = k →
      frontend.export_c.all_mismatch_tys_loop pers rst.store rsd ty_names tys
        (alloc.vec.Vec.len tys) i = ok o →
      SimLV (fun _ => (none, ())) vOfAll lst o
        (forIn ((absIndTypeRecs tys).drop i.val)
          ((none, ()) : Option (Option String) × Unit)
          fun t _ => allStepD (checkTyAllD lsd (absNIdxL ty_names) t)) := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro i o hk h
      rw [frontend.export_c.all_mismatch_tys_loop.eq_def] at h
      by_cases hi : i < alloc.vec.Vec.len tys
      · rw [ite_eq_left hi] at h
        have hi' : i.val < tys.val.length := by scalar_tac
        obtain ⟨itr, hitr, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
        have hitr' := vec_index_eq hi' hitr
        rw [show (absIndTypeRecs tys).drop i.val =
            absIndTypeRec (tys.val[i.val]'hi') :: (absIndTypeRecs tys).drop (i.val + 1) by
          simp only [absIndTypeRecs, ← List.map_drop, List.drop_eq_getElem_cons hi',
            List.map_cons],
          List.forIn_cons, hitr']
        obtain ⟨rc, hrc, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
        refine SimLV.allStep (check_ty_all_refines hrel hinv hd hrc) (fun hok => ?_)
          (fun m => ⟨_, rfl, rfl⟩)
          (fun e he => by subst he; exact (Result.ok_injective h).symm)
        subst hok
        obtain ⟨i1, hi1, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
        have hi1v := ConRon.Refine.Nat.uadd_val hi1
        have hR := ih (tys.val.length - i1.val) (by simp at hi1v; omega) i1 o rfl h
        rwa [show i1.val = i.val + 1 by simp at hi1v; omega] at hR
      · rw [ite_eq_right hi] at h
        cases Result.ok_injective h
        rw [List.drop_eq_nil_of_le (by simp [absIndTypeRecs]; scalar_tac), List.forIn_nil]
        rfl
  have := H _ 0#usize o rfl h
  rw [show ((0#usize : Std.Usize)).val = 0 from rfl, List.drop_zero] at this
  exact this

/-- **`all_mismatch_recs`** — the `for r in rcs` loop. -/
theorem all_mismatch_recs_refines {pers rst lst rsd lsd ty_names rcs o}
    (hrel : AStateRel₀ pers rst lst) (hinv : AStateInv pers rst) (hd : StateDRel rsd lsd)
    (h : frontend.export_c.all_mismatch_recs pers rst.store rsd ty_names rcs = ok o) :
    SimLV (fun _ => (none, ())) vOfAll lst o
      (allMismatchRecsD lsd (absNIdxL ty_names) (absIndRecRecs rcs)) := by
  rw [frontend.export_c.all_mismatch_recs] at h
  have H : ∀ (k : Nat) (i : Std.Usize) o, rcs.val.length - i.val = k →
      frontend.export_c.all_mismatch_recs_loop pers rst.store rsd ty_names rcs
        (alloc.vec.Vec.len rcs) i = ok o →
      SimLV (fun _ => (none, ())) vOfAll lst o
        (forIn ((absIndRecRecs rcs).drop i.val)
          ((none, ()) : Option (Option String) × Unit)
          fun r _ => allStepD (checkRecAllD lsd (absNIdxL ty_names) r)) := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro i o hk h
      rw [frontend.export_c.all_mismatch_recs_loop.eq_def] at h
      by_cases hi : i < alloc.vec.Vec.len rcs
      · rw [ite_eq_left hi] at h
        have hi' : i.val < rcs.val.length := by scalar_tac
        obtain ⟨irr, hirr, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
        have hirr' := vec_index_eq hi' hirr
        rw [show (absIndRecRecs rcs).drop i.val =
            absIndRecRec (rcs.val[i.val]'hi') :: (absIndRecRecs rcs).drop (i.val + 1) by
          simp only [absIndRecRecs, ← List.map_drop, List.drop_eq_getElem_cons hi',
            List.map_cons],
          List.forIn_cons, hirr']
        obtain ⟨rc, hrc, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
        refine SimLV.allStep (check_rec_all_refines hrel hinv hd hrc) (fun hok => ?_)
          (fun m => ⟨_, rfl, rfl⟩)
          (fun e he => by subst he; exact (Result.ok_injective h).symm)
        subst hok
        obtain ⟨i1, hi1, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
        have hi1v := ConRon.Refine.Nat.uadd_val hi1
        have hR := ih (rcs.val.length - i1.val) (by simp at hi1v; omega) i1 o rfl h
        rwa [show i1.val = i.val + 1 by simp at hi1v; omega] at hR
      · rw [ite_eq_right hi] at h
        cases Result.ok_injective h
        rw [List.drop_eq_nil_of_le (by simp [absIndRecRecs]; scalar_tac), List.forIn_nil]
        rfl
  have := H _ 0#usize o rfl h
  rw [show ((0#usize : Std.Usize)).val = 0 from rfl, List.drop_zero] at this
  exact this

/-- **`all_mismatch`** refines `allMismatchD` (`Arena/Frontend/ExportC.lean`,
con-leche's `allMismatchF`): the two loops, a message as an `invalid` verdict. -/
theorem all_mismatch_refines {pers rst lst rsd lsd ty_names tys rcs o}
    (hrel : AStateRel₀ pers rst lst) (hinv : AStateInv pers rst) (hd : StateDRel rsd lsd)
    (h : frontend.export_c.all_mismatch pers rst.store rsd ty_names tys rcs = ok o) :
    SimLV (fun _ => none) (fun m => m.map RecordVerdict.invalid) lst o
      (allMismatchD lsd (absNIdxL ty_names) (absIndTypeRecs tys) (absIndRecRecs rcs)) := by
  rw [allMismatchD_unfold]
  rw [frontend.export_c.all_mismatch] at h
  obtain ⟨r, hr, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
  refine SimLV.bind_lv (all_mismatch_tys_refines hrel hinv hd hr) (fun w hw => ?_)
    (fun b lv hb => ?_) (fun e he => by subst he; exact (Result.ok_injective h).symm)
  · subst hw
    dsimp only at h
    refine SimLV.bind_lv (all_mismatch_recs_refines hrel hinv hd h) (fun w2 hw2 => ?_)
      (fun b lv hb => ?_) (fun e he => he)
    · subst hw2; rfl
    · obtain ⟨b1, b2⟩ := b
      rcases b1 with _ | (_ | m) <;> simp only [vOfAll, reduceCtorEq] at hb
      cases hb
      exact ⟨_, rfl, rfl⟩
  · obtain ⟨b1, b2⟩ := b
    rcases b1 with _ | (_ | m) <;> simp only [vOfAll, reduceCtorEq] at hb
    cases hb
    exact ⟨_, rfl, rfl⟩

/-- An `AM` `mapM` that answers keeps the length. -/
theorem am_mapM_length {X Y : Type} {f : X → AM Y} :
    ∀ (l : List X) (s s' : AState) (r : List Y), (l.mapM f).run s = .ok (r, s') →
      r.length = l.length
  | [], s, s', r, h => by
    have : (Except.ok ([], s) : Except Arena.CheckError _) = .ok (r, s') := h
    cases this; rfl
  | x :: l, s, s', r, h => by
    rw [List.mapM_cons] at h
    simp only [am_run_bind'] at h
    cases hx : (f x).run s with
    | error e => rw [hx] at h; cases h
    | ok p =>
      rw [hx] at h
      cases hl : (l.mapM f).run p.2 with
      | error e =>
        have : ((l.mapM f >>= fun ys => pure (p.1 :: ys)) : AM _).run p.2 = .ok (r, s') := h
        rw [am_run_bind', hl] at this; cases this
      | ok q =>
        have : ((l.mapM f >>= fun ys => pure (p.1 :: ys)) : AM _).run p.2 = .ok (r, s') := h
        rw [am_run_bind', hl] at this
        have e : (Except.ok (p.1 :: q.1, q.2) : Except Arena.CheckError _) = .ok (r, s') := this
        cases e
        simp [am_mapM_length l p.2 q.2 q.1 (by rw [hl])]

/-- **`validate_ind_d` refines `validateIndD`** (`ExportC.lean:442-539`) — the
load-bearing statement of this file: the eleven verdicts, at the same kind and
in the same order.

A READER on both sides: the port takes the store by shared reference and
returns no state, and every twin call it makes (`st.name`, `getDeclD`,
`storeFuel`, `view`, `viewN`, `readName`, `readLevel`, `indPiTeleLen`,
`piResult`, `piSortTeleLen?`) reads.  So the two answering arms end at the
state they started in — task #97-P5-Front round 2 strengthened them from
`∃ lst'`, which left `process_line_core_d`'s `ind` arm no `AStateRel` for
`install_ind_d` and no `Ext` for its verdict. -/
theorem validate_ind_d_refines {pers rst lst rsd lsd tys cts rcs o}
    (hrel : AStateRel₀ pers rst lst) (hinv : AStateInv pers rst)
    (hd : StateDRel rsd lsd) (_hi : StateDInv rsd)
    (h : frontend.export_c.validate_ind_d pers rst.store rsd tys cts rcs = ok o) :
    SimLV (fun v => .inr (absIndCtorRecTs v.1, absU v.2)) vOfSum lst o
      (validateIndD lsd (absIndTypeRecs tys) (absIndCtorRecs cts) (absIndRecRecs rcs)) := by
  rw [validateIndD_unfold]
  rw [frontend.export_c.validate_ind_d] at h
  obtain ⟨b, hb, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
  rw [any_ty_unsafe_refines hb] at h
  by_cases hu : (absIndTypeRecs tys).any (·.isUnsafe) = true
  · rw [ite_eq_left hu] at h
    rw [ite_eq_left hu]
    obtain ⟨_, -, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
    obtain ⟨_, -, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
    rw [frontend.export_c.declined] at h
    cases Result.ok_injective h
    exact ⟨_, _, rfl, rfl, rfl⟩
  rw [ite_eq_right hu] at h
  rw [ite_eq_right hu]
  obtain ⟨fe, hfe, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
  have hfs := block_flags_err_isSome hfe
  cases fe with
  | some msg =>
    obtain ⟨m', hm'⟩ : ∃ m', blockFlagsErrD (absIndTypeRecs tys) = some m' :=
      Option.isSome_iff_exists.mp (by simpa using hfs.symm)
    rw [hm']
    simp only at h
    cases invalid_ok h
    exact ⟨_, _, rfl, rfl, rfl⟩
  | none =>
  have hm' : blockFlagsErrD (absIndTypeRecs tys) = none := by
    simpa using hfs.symm
  rw [hm']
  simp only at h
  simp only
  obtain ⟨n_pd, hnpd, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
  have hnpd' : ((absIndTypeRecs tys).map (·.numParams)).head?.getD 0 = absU n_pd := by
    split at hnpd
    · rename_i h0
      cases Result.ok_injective hnpd
      have : tys.val = [] := by
        rw [← List.length_eq_zero_iff]; have := congrArg (·.val) h0; simpa using this
      simp [absIndTypeRecs, this]
    · rename_i h0
      obtain ⟨itr, hitr, hnpd⟩ := ConRon.Refine.bind_eq_ok_iff.mp hnpd
      cases Result.ok_injective hnpd
      have h0' : 0 < tys.val.length := by
        rcases Nat.eq_zero_or_pos tys.val.length with e | e
        · exact absurd (by scalar_tac) h0
        · exact e
      have := vec_index_eq (i := 0#usize) h0' hitr
      simp only [show (0#usize : Std.Usize).val = 0 from rfl] at this
      rw [← this]
      simp [absIndTypeRecs, List.head?_eq_getElem?, List.getElem?_eq_getElem h0', absIndTypeRec]
  rw [hnpd']
  obtain ⟨b1, hb1, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
  rw [all_num_params_refines hb1] at h
  by_cases hall : ((absIndTypeRecs tys).map (·.numParams)).all (· == absU n_pd) = true
  swap
  · rw [ite_eq_right hall] at h
    rw [ite_eq_right hall]
    obtain ⟨_, -, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
    obtain ⟨_, -, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
    rw [frontend.export_c.declined] at h
    cases Result.ok_injective h
    exact ⟨_, _, rfl, rfl, rfl⟩
  rw [ite_eq_left hall] at h
  rw [ite_eq_left hall]
  -- the four name/type readers
  obtain ⟨r, hr, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
  have hN := ty_names_of_refines (lst := lst) hd hr
  refine SimLV.bind hN (fun v hv => ?_)
    (fun e he => by subst he; exact (Result.ok_injective h).symm)
  subst hv
  obtain ⟨ra, hra, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
  refine SimLV.bind_lv (all_mismatch_refines hrel hinv hd hra) (fun w hw => ?_)
    (fun b lv hb => ?_) (fun e he => by subst he; exact (Result.ok_injective h).symm)
  rotate_left
  · rcases b with _ | m <;> simp only [Option.map_none, Option.map_some, reduceCtorEq,
      Option.some.injEq] at hb
    subst hb
    exact ⟨_, rfl, rfl⟩
  subst hw
  dsimp only at h
  obtain ⟨r1, hr1, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
  have hT := ty_types_of_refines (lst := lst) hd hr1
  refine SimLV.bind hT (fun v1 hv1 => ?_)
    (fun e he => by subst he; exact (Result.ok_injective h).symm)
  subst hv1
  obtain ⟨r2, hr2, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
  have hL := listed_ctors_of_refines (lst := lst) hd hr2
  refine SimLV.bind hL (fun v2 hv2 => ?_)
    (fun e he => by subst he; exact (Result.ok_injective h).symm)
  subst hv2
  obtain ⟨r3, hr3, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
  have hC := ctor_names_of_refines (lst := lst) hd hr3
  refine SimLV.bind hC (fun v3 hv3 => ?_)
    (fun e he => by subst he; exact (Result.ok_injective h).symm)
  subst hv3
  have hlenNT : v.val.length = v1.val.length := by
    have e1 := am_mapM_length _ _ _ _ (SimLR.apply hN)
    have e2 := am_mapM_length _ _ _ _ (SimLR.apply hT)
    simp [absNIdxL, absEIdxL] at e1 e2; omega
  have hlenC : (absNIdxL v3).length = cts.val.length := by
    have := am_mapM_length _ _ _ _ (SimLR.apply hC)
    simpa [absIndCtorRecs] using this
  -- the flattened listing: no duplicate, one per record
  obtain ⟨flat, hflat, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
  have hfl := flatten_listed_refines hflat
  obtain ⟨b2, hb2, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
  rw [names_have_dup_refines hb2, hfl] at h
  by_cases hnd : ((v2.val.map absNIdxL).flatten).Nodup
  swap
  · rw [ite_eq_left (by simp [hnd])] at h
    rw [ite_eq_right hnd]
    obtain ⟨_, -, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
    obtain ⟨_, -, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
    cases invalid_ok h
    exact ⟨_, _, rfl, rfl, rfl⟩
  rw [ite_eq_right (by simp [hnd])] at h
  rw [ite_eq_left hnd]
  have hflen : flat.val.length = ((v2.val.map absNIdxL).flatten).length := by
    rw [← hfl]; simp [absNIdxL]
  by_cases hne : (alloc.vec.Vec.len flat != alloc.vec.Vec.len cts) = true
  · rw [ite_eq_left hne] at h
    have hne' : ¬ (((v2.val.map absNIdxL).flatten).length == (absIndCtorRecs cts).length) = true := by
      simp only [bne_iff_ne, ne_eq, UScalar.eq_equiv] at hne
      simp only [beq_iff_eq, absIndCtorRecs, List.length_map, ← hflen]
      simpa using hne
    rw [ite_eq_right hne']
    obtain ⟨_, -, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
    obtain ⟨_, -, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
    obtain ⟨_, -, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
    cases invalid_ok h
    exact ⟨_, _, rfl, rfl, rfl⟩
  rw [ite_eq_right hne] at h
  have heq : (((v2.val.map absNIdxL).flatten).length == (absIndCtorRecs cts).length) = true := by
    simp only [bne_iff_ne, ne_eq, UScalar.eq_equiv, Classical.not_not] at hne
    simp only [beq_iff_eq, absIndCtorRecs, List.length_map, ← hflen]
    simpa using hne
  rw [ite_eq_left heq]
  -- the constructor index, the fuel, the block's own order
  obtain ⟨ctor_ix, hix, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
  have hX := ctor_index_of_refines hix
  have hrange := ctorIx_lt (absNIdxL v3) ∅ 0 (by simp) 
  obtain ⟨fuel, hfuel, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
  have hF : SimLR absU lst (.Ok fuel) storeFuel := store_fuel_refines hrel hinv hfuel
  refine SimLV.bind hF (fun fuel' hf => ?_) (fun e he => by cases he)
  cases hf
  obtain ⟨r4, hr4, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
  have hO := order_block_ctors_refines hrel hinv hd hX
    (fun x k hk => by have := hrange x k hk; omega) hr4
  refine SimLV.bind_lv hO (fun v4 hv4 => ?_) (fun b lv hb => ?_)
    (fun e he => by subst he; exact (Result.ok_injective h).symm)
  swap
  · obtain ⟨b1, b2⟩ := b
    rcases b1 with _ | (lv' | _) <;> simp only [vOfOpt, reduceCtorEq, Option.some.injEq] at hb
    subst hb
    exact ⟨_, rfl, rfl⟩
  subst hv4
  dsimp only at h
  -- the recursor records
  obtain ⟨nested, hnest, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
  rw [any_ty_nested_refines hnest] at h
  obtain ⟨n_types, hnt, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
  have hntv : absU n_types = (absIndTypeRecs tys).length := by
    simp only [lift, Result.ok.injEq] at hnt; subst hnt
    simp [absU, absIndTypeRecs]
  obtain ⟨n_ctors, hnc, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
  have hncv : absU n_ctors = (absIndCtorRecTs v4).length := by
    simp only [lift, Result.ok.injEq] at hnc; subst hnc
    simp [absU, absIndCtorRecTs]
  by_cases hns : (absIndTypeRecs tys).any (·.numNested != 0) = true
  · rw [ite_eq_left hns] at h
    cases Result.ok_injective h
    rw [ite_eq_left hns]
    rfl
  rw [ite_eq_right hns] at h
  rw [ite_eq_right hns]
  obtain ⟨r6, hr6, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
  have hR := check_rec_records_refines hrel hinv hd hlenNT hr6
  rw [hntv, hncv] at hR
  refine SimLV.bind_lv hR (fun w hw => ?_) (fun b lv hb => ?_)
    (fun e he => by subst he; exact (Result.ok_injective h).symm)
  swap
  · obtain ⟨b1, b2⟩ := b
    rcases b1 with _ | (lv' | _) <;> simp only [vOfOpt, reduceCtorEq, Option.some.injEq] at hb
    subst hb
    exact ⟨_, rfl, rfl⟩
  subst hw
  cases Result.ok_injective h
  rfl

/-! ## The block's constants -/

/-- **`ind_block_types`** — the twin's `tys.mapM` into `IConstantInfo.indInfo`. -/
theorem ind_block_types_refines {rsd lsd lst tys out o} (hd : StateDRel rsd lsd)
    (h : frontend.export_c.ind_block_types rsd tys out = ok o) :
    SimLR absICIL lst o
      (do
        let ts ← (absIndTypeRecs tys).mapM fun t => do
          pure (IConstantInfo.indInfo (← parseCVD lsd t.cv) { flags := indTypeRecFlags t })
        pure (absICIL out ++ ts)) := by
  rw [frontend.export_c.ind_block_types] at h
  have H := simLR_cursor (absY := absIConstantInfo) (absX := absIndTypeRec) (xs := tys)
    (lst := lst) (G := fun t => do pure (IConstantInfo.indInfo (← parseCVD lsd t.cv) { flags := indTypeRecFlags t }))
    (loop := fun out i =>
      frontend.export_c.ind_block_types_loop rsd tys out (alloc.vec.Vec.len tys) i)
    (fun out i o hn h => by
      rw [frontend.export_c.ind_block_types_loop.eq_def] at h
      rw [ite_eq_right (show ¬ i < alloc.vec.Vec.len tys by scalar_tac)] at h
      exact (Result.ok_injective h).symm)
    (fun out i o hi h => by
      rw [frontend.export_c.ind_block_types_loop.eq_def] at h
      rw [ite_eq_left (show i < alloc.vec.Vec.len tys by scalar_tac)] at h
      obtain ⟨x, hx, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
      obtain ⟨r, hr, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
      rw [vec_index_eq hi hx]
      have hC := parse_cv_d_refines (lst := lst) hd hr
      cases r with
      | Err e =>
        exact ⟨.Err e, SimLR.bind_err hC, Or.inl ⟨e, rfl, (Result.ok_injective h).symm⟩⟩
      | Ok cv =>
        obtain ⟨ic, hic, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
        obtain ⟨fo, hfo, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
        have hfa : fo.map ConRon.Refine.absIndFlags = indTypeRecFlags (absIndTypeRec x) := by
          rw [ind_type_rec_flags_eq] at hfo
          rw [← Result.ok_injective hfo]
          exact ind_type_rec_flags_abs x
        obtain ⟨out1, hout1, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
        obtain ⟨i1, hi1, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
        obtain ⟨e1, e2⟩ := cursor_push hout1 hi1
        refine ⟨.Ok _, SimLR.bind_ok hC ?_, Or.inr ⟨_, out1, i1, rfl, e1, e2, h⟩⟩
        show Except.ok _ = _
        rw [arena.env.i_ind_caps_default] at hic
        cases Result.ok_injective hic
        simp only [absIConstantInfo, absIIndCaps, hfa]
        rfl)
    out 0#usize o h
  rw [show absICIL = fun v : alloc.vec.Vec arena.env.IConstantInfo =>
    v.val.map absIConstantInfo from rfl]
  simpa [show ((0#usize : Std.Usize)).val = 0 by rfl, absIndTypeRecs, absIndCtorRecs,
    absIndRecRecs] using H

/-- **`ind_block_ctors`** — the twin's `cts.mapM` into
`IConstantInfo.ctorInfo`. -/
theorem ind_block_ctors_refines {rsd lsd lst cts out o} (hd : StateDRel rsd lsd)
    (h : frontend.export_c.ind_block_ctors rsd cts out = ok o) :
    SimLR absICIL lst o
      (do
        let cs ← (absIndCtorRecTs cts).mapM fun (c, T) => do
          pure (IConstantInfo.ctorInfo (← parseCVD lsd c.cv) c.numParams c.numFields T)
        pure (absICIL out ++ cs)) := by
  rw [frontend.export_c.ind_block_ctors] at h
  have H := simLR_cursor (absY := absIConstantInfo)
    (absX := fun p => (absIndCtorRec p.1, absNIdx p.2)) (xs := cts)
    (lst := lst)
    (G := fun (c, T) => do
      pure (IConstantInfo.ctorInfo (← parseCVD lsd c.cv) c.numParams c.numFields T))
    (loop := fun out i =>
      frontend.export_c.ind_block_ctors_loop rsd cts out (alloc.vec.Vec.len cts) i)
    (fun out i o hn h => by
      rw [frontend.export_c.ind_block_ctors_loop.eq_def] at h
      rw [ite_eq_right (show ¬ i < alloc.vec.Vec.len cts by scalar_tac)] at h
      exact (Result.ok_injective h).symm)
    (fun out i o hi h => by
      rw [frontend.export_c.ind_block_ctors_loop.eq_def] at h
      rw [ite_eq_left (show i < alloc.vec.Vec.len cts by scalar_tac)] at h
      obtain ⟨x, hx, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
      obtain ⟨r, hr, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
      rw [vec_index_eq hi hx]
      have hC := parse_cv_d_refines (lst := lst) hd hr
      cases r with
      | Err e =>
        exact ⟨.Err e, SimLR.bind_err hC, Or.inl ⟨e, rfl, (Result.ok_injective h).symm⟩⟩
      | Ok cv =>
        obtain ⟨n2, hn2, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
        have hn2' := dupId_nidx _ _ hn2
        subst hn2'
        obtain ⟨out1, hout1, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
        obtain ⟨i1, hi1, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
        obtain ⟨e1, e2⟩ := cursor_push hout1 hi1
        refine ⟨.Ok _, ?_, Or.inr ⟨_, out1, i1, rfl, e1, e2, h⟩⟩
        exact SimLR.bind_ok hC rfl)
    out 0#usize o h
  rw [show absICIL = fun v : alloc.vec.Vec arena.env.IConstantInfo =>
    v.val.map absIConstantInfo from rfl]
  simpa [show ((0#usize : Std.Usize)).val = 0 by rfl, absIndTypeRecs, absIndCtorRecTs,
    absIndRecRecs] using H

/-- A Rust `CheckError` reader in a `LineErr`-channelled reader: its `Err` is
the line's `Err` (`frontend.export_c.fail`). -/
theorem SimLR.bind_re {α β γ δ : Type} {A : α → β} {B : δ → γ} {lst : AState}
    {r : core.result.Result δ kernel.core_types.CheckError} {x : AM γ} {f : γ → AM β} {o}
    (hx : SimRE B lst r x) (hk : ∀ v, r = .Ok v → SimLR A lst o (f (B v)))
    (herr : ∀ e, r = .Err e → o = .Err (.Err e)) : SimLR A lst o (x >>= f) := by
  cases r with
  | Ok v => exact SimLR.bind_ok (B := B) (r := v) hx (hk v rfl)
  | Err e =>
    obtain rfl := herr e rfl
    show ALineErrSim (.Err e) _
    rw [am_run_bind']
    exact AErrSim.bind hx _

/-- **`ind_block_recs`** — the twin's `rcs.mapM` into `IConstantInfo.recInfo`. -/
theorem ind_block_recs_refines {rsd lsd lst rcs out o} (hd : StateDRel rsd lsd)
    (h : frontend.export_c.ind_block_recs rsd rcs out = ok o) :
    SimLR absICIL lst o
      (do
        let rs ← (absIndRecRecs rcs).mapM fun r => do
          let rules ← r.rules.mapM (parseRuleD lsd)
          let cv ← parseCVD lsd r.cv
          let s3 ← addWord (← addWord r.numParams r.numMotives) r.numMinors
          let s4 ← addWord s3 r.numIndices
          pure (IConstantInfo.recInfo cv s4 s3 r.k rules)
        pure (absICIL out ++ rs)) := by
  rw [frontend.export_c.ind_block_recs] at h
  have H := simLR_cursor (absY := absIConstantInfo) (absX := absIndRecRec) (xs := rcs)
    (lst := lst)
    (G := fun r => do
          let rules ← r.rules.mapM (parseRuleD lsd)
          let cv ← parseCVD lsd r.cv
          let s3 ← addWord (← addWord r.numParams r.numMotives) r.numMinors
          let s4 ← addWord s3 r.numIndices
          pure (IConstantInfo.recInfo cv s4 s3 r.k rules))
    (loop := fun out i =>
      frontend.export_c.ind_block_recs_loop rsd rcs out (alloc.vec.Vec.len rcs) i)
    (fun out i o hn h => by
      rw [frontend.export_c.ind_block_recs_loop.eq_def] at h
      rw [ite_eq_right (show ¬ i < alloc.vec.Vec.len rcs by scalar_tac)] at h
      exact (Result.ok_injective h).symm)
    (fun out i o hi h => by
      rw [frontend.export_c.ind_block_recs_loop.eq_def] at h
      rw [ite_eq_left (show i < alloc.vec.Vec.len rcs by scalar_tac)] at h
      obtain ⟨x, hx, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
      obtain ⟨r, hr, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
      rw [vec_index_eq hi hx]
      have hN := parse_rules_d_refines (lst := lst) hd hr
      cases r with
      | Err e =>
        exact ⟨.Err e, SimLR.bind_err hN, Or.inl ⟨e, rfl, (Result.ok_injective h).symm⟩⟩
      | Ok v =>
        obtain ⟨r1, hr1, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
        have hC := parse_cv_d_refines (lst := lst) hd hr1
        cases r1 with
        | Err e =>
          exact ⟨.Err e, SimLR.bind_ok hN (SimLR.bind_err hC),
            Or.inl ⟨e, rfl, (Result.ok_injective h).symm⟩⟩
        | Ok cv =>
          obtain ⟨i1, hi1, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
          cases i1 with
          | Err e =>
            simp only [frontend.export_c.fail] at h
            exact ⟨.Err (.Err e), SimLR.bind_ok hN (SimLR.bind_ok hC
              (SimLR.bind_re (add_word_re hi1) (fun _ hv => by cases hv) (fun _ he => by cases he; rfl))),
              Or.inl ⟨_, rfl, (Result.ok_injective h).symm⟩⟩
          | Ok w1 =>
          dsimp only at h
          obtain ⟨i2, hi2, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
          cases i2 with
          | Err e =>
            simp only [frontend.export_c.fail] at h
            exact ⟨.Err (.Err e), SimLR.bind_ok hN (SimLR.bind_ok hC
              (SimLR.bind_re (add_word_re hi1) (fun _ hv => by
                cases hv
                exact SimLR.bind_re (add_word_re hi2) (fun _ hv => by cases hv)
                  (fun _ he => by cases he; rfl)) (fun _ he => by cases he))),
              Or.inl ⟨_, rfl, (Result.ok_injective h).symm⟩⟩
          | Ok w2 =>
          dsimp only at h
          obtain ⟨i3, hi3, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
          cases i3 with
          | Err e =>
            simp only [frontend.export_c.fail] at h
            exact ⟨.Err (.Err e), SimLR.bind_ok hN (SimLR.bind_ok hC
              (SimLR.bind_re (add_word_re hi1) (fun _ hv => by
                cases hv
                exact SimLR.bind_re (add_word_re hi2) (fun _ hv => by
                  cases hv
                  exact SimLR.bind_re (add_word_re hi3) (fun _ hv => by cases hv)
                    (fun _ he => by cases he; rfl)) (fun _ he => by cases he))
                (fun _ he => by cases he))),
              Or.inl ⟨_, rfl, (Result.ok_injective h).symm⟩⟩
          | Ok w3 =>
          dsimp only at h
          obtain ⟨out1, hout1, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
          obtain ⟨i5, hi5, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
          obtain ⟨e1, e2⟩ := cursor_push hout1 hi5
          refine ⟨.Ok _, SimLR.bind_ok hN (SimLR.bind_ok hC
            (SimLR.bind_re (add_word_re hi1) (fun _ hv => ?_) (fun _ he => by cases he))),
            Or.inr ⟨_, out1, i5, rfl, e1, e2, h⟩⟩
          cases hv
          refine SimLR.bind_re (add_word_re hi2) (fun _ hv => ?_) (fun _ he => by cases he)
          cases hv
          refine SimLR.bind_re (add_word_re hi3) (fun _ hv => ?_) (fun _ he => by cases he)
          cases hv
          show Except.ok _ = _
          simp only [absIConstantInfo, absIndRecRec, absU, absU64]
          rfl)
    out 0#usize o h
  rw [show absICIL = fun v : alloc.vec.Vec arena.env.IConstantInfo =>
    v.val.map absIConstantInfo from rfl]
  simpa [show ((0#usize : Std.Usize)).val = 0 by rfl, absIndTypeRecs, absIndCtorRecs,
    absIndRecRecs] using H

/-- An accumulating reader, then another: the twin's `pre ++ cs ++ rs` from the
two halves' own `SimLR`s (the second stated at the first's answer). -/
theorem SimLR.seq_append {Y β : Type} {A : alloc.vec.Vec Y → List β} {lst : AState}
    {r1 o : core.result.Result (alloc.vec.Vec Y) frontend.export_c.LineErr}
    {pre : List β} {M N : AM (List β)}
    (h1 : SimLR A lst r1 (do let cs ← M; pure (pre ++ cs)))
    (h2 : ∀ b2, r1 = .Ok b2 → SimLR A lst o (do let rs ← N; pure (A b2 ++ rs)))
    (herr : ∀ e, r1 = .Err e → o = .Err e) :
    SimLR A lst o (do let cs ← M; let rs ← N; pure (pre ++ cs ++ rs)) := by
  cases r1 with
  | Err e =>
    obtain rfl := herr e rfl
    simp only [SimLR] at h1 ⊢
    rw [am_run_bind'] at h1 ⊢
    cases hM : M.run lst with
    | error le => rw [hM] at h1; exact h1
    | ok p =>
      rw [hM] at h1
      cases e with
      | Verdict v => exact h1.elim
      | Err ce =>
        intro k hk
        obtain ⟨le, hle, -⟩ := h1 k hk
        cases hle
  | Ok b2 =>
    have h2' := h2 b2 rfl
    simp only [SimLR] at h1
    rw [am_run_bind'] at h1
    cases hM : M.run lst with
    | error le => rw [hM] at h1; cases h1
    | ok p =>
      rw [hM] at h1
      obtain ⟨cs, lst1⟩ := p
      have h1' : (Except.ok (pre ++ cs, lst1) : Except Arena.CheckError _) =
          Except.ok (A b2, lst) := h1
      simp only [Except.ok.injEq, Prod.mk.injEq] at h1'
      obtain ⟨hA, rfl⟩ := h1'
      have hrun : ((do let cs ← M; let rs ← N; pure (pre ++ cs ++ rs)) : AM _).run lst1
          = ((do let rs ← N; pure (A b2 ++ rs)) : AM _).run lst1 := by
        rw [am_run_bind', hM]
        show ((do let rs ← N; pure (pre ++ cs ++ rs)) : AM _).run lst1 = _
        rw [← hA]
      cases o with
      | Ok w => show _ = _; rw [hrun]; exact h2'
      | Err e => show ALineErrSim e _; rw [hrun]; exact h2'

/-- **`ind_block_of`** — the twin's `types ++ ctors ++ recs`. -/
theorem ind_block_of_refines {rsd lsd lst tys cts rcs o} (hd : StateDRel rsd lsd)
    (h : frontend.export_c.ind_block_of rsd tys cts rcs = ok o) :
    SimLR absICIL lst o
      (do
        let ts ← (absIndTypeRecs tys).mapM fun t => do
          pure (IConstantInfo.indInfo (← parseCVD lsd t.cv) { flags := indTypeRecFlags t })
        let cs ← (absIndCtorRecTs cts).mapM fun (c, T) => do
          pure (IConstantInfo.ctorInfo (← parseCVD lsd c.cv) c.numParams c.numFields T)
        let rs ← (absIndRecRecs rcs).mapM fun r => do
          let rules ← r.rules.mapM (parseRuleD lsd)
          let cv ← parseCVD lsd r.cv
          let s3 ← addWord (← addWord r.numParams r.numMotives) r.numMinors
          let s4 ← addWord s3 r.numIndices
          pure (IConstantInfo.recInfo cv s4 s3 r.k rules)
        pure (ts ++ cs ++ rs)) := by
  rw [frontend.export_c.ind_block_of] at h
  obtain ⟨r, hr, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
  have h1 := ind_block_types_refines (lst := lst) hd hr
  have e0 : absICIL (alloc.vec.Vec.new arena.env.IConstantInfo) = [] := rfl
  rw [e0] at h1
  simp only [List.nil_append, bind_pure] at h1
  cases r with
  | Err e => cases Result.ok_injective h; exact SimLR.bind_err h1
  | Ok b =>
    refine SimLR.bind_ok h1 ?_
    obtain ⟨r1, hr1, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
    have h2 := ind_block_ctors_refines (lst := lst) hd hr1
    refine SimLR.seq_append h2 (fun b2 hb2 => ?_) (fun e he => ?_)
    · subst hb2
      exact ind_block_recs_refines hd h
    · subst he
      exact (Result.ok_injective h).symm

/-! ## The install

Task #105 deletes `note_ind_blocks`, `install_gen`/`Modeller` and the
`install_ind_tail` gate between them: every block installs through the
kernel's uniform installer now, so `install_ind_d` has nothing left to do but
build the block and push it (`installIndD_unfold`, `Spec.lean`). -/

/-- **`quot_kind_of`** — the quotient record's `kind` spelling, against the
twin's four-way `match`.  Needs `StrWF`: `absString` sends an invalid code
point to `'\0'`, so without it the port's `text::cps_beq` against `"type"` can
disagree with the twin's `String` match IN THE REJECTING DIRECTION (task #87
§8's `DeclRecStrWF` finding). -/
theorem quot_kind_of_refines {k o} (hs : ConRon.Refine.StrWF k)
    (h : frontend.export_c.quot_kind_of k = ok o) :
    o.map ConRon.Refine.absQuotKind =
      (match ConRon.Refine.absString k with
       | "type" => some ConLeche.QuotKind.type
       | "ctor" => some ConLeche.QuotKind.ctor
       | "lift" => some ConLeche.QuotKind.lift
       | "ind" => some ConLeche.QuotKind.ind
       | _ => none) := by
  rw [frontend.export_c.quot_kind_of] at h
  simp only [lift, bind_ok] at h
  have tst : ∀ {n : Std.Usize} (K : Std.Array Std.U32 n) (L : List Std.U32) (w : String),
      K.to_slice.val = L → (∀ c ∈ L, Nat.isValidChar c.val) →
      String.ofList (L.map fun c => Char.ofNat c.val) = w →
      ∀ b, frontend.text.cps_beq k K.to_slice = ok b →
        (b = true ↔ ConRon.Refine.absString k = w) := by
    intro n K L w hK hL hw b hb
    rw [cps_beq_str hs (by rw [hK]; exact hL) hb, hK, hw]
  have eT := tst frontend.export_c.quot_kind_of.K_TYPE [116#u32, 121#u32, 112#u32, 101#u32]
    "type" (by unfold frontend.export_c.quot_kind_of.K_TYPE; rfl) (by decide) rfl
  have eC := tst frontend.export_c.quot_kind_of.K_CTOR [99#u32, 116#u32, 111#u32, 114#u32]
    "ctor" (by unfold frontend.export_c.quot_kind_of.K_CTOR; rfl) (by decide) rfl
  have eL := tst frontend.export_c.quot_kind_of.K_LIFT [108#u32, 105#u32, 102#u32, 116#u32]
    "lift" (by unfold frontend.export_c.quot_kind_of.K_LIFT; rfl) (by decide) rfl
  have eI := tst frontend.export_c.quot_kind_of.K_IND [105#u32, 110#u32, 100#u32]
    "ind" (by unfold frontend.export_c.quot_kind_of.K_IND; rfl) (by decide) rfl
  obtain ⟨b, hb, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
  have hT := eT _ hb
  split at h
  · rename_i hb1
    cases Result.ok_injective h
    rw [hT.mp hb1]; rfl
  · rename_i hb1
    have nT : ConRon.Refine.absString k ≠ "type" := fun e => hb1 (hT.mpr e)
    obtain ⟨b1, hb1', h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
    have hC := eC _ hb1'
    split at h
    · rename_i hc
      cases Result.ok_injective h
      rw [hC.mp hc]; rfl
    · rename_i hc
      have nC : ConRon.Refine.absString k ≠ "ctor" := fun e => hc (hC.mpr e)
      obtain ⟨b2, hb2, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
      have hL := eL _ hb2
      split at h
      · rename_i hl
        cases Result.ok_injective h
        rw [hL.mp hl]; rfl
      · rename_i hl
        have nL : ConRon.Refine.absString k ≠ "lift" := fun e => hl (hL.mpr e)
        obtain ⟨b3, hb3, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
        have hI := eI _ hb3
        split at h
        · rename_i hi
          cases Result.ok_injective h
          rw [hI.mp hi]; rfl
        · rename_i hi
          have nI : ConRon.Refine.absString k ≠ "ind" := fun e => hi (hI.mpr e)
          cases Result.ok_injective h
          split <;> simp_all

/-- **`install_ind_d` refines `installIndD`** (`Arena/Frontend/ExportC.lean`)
— every change to the state a validated inductive record makes.  Task #105
deletes the projection-owner table, the block record and the modeller gate
that used to follow `ind_block_of` here (the module note above): the port no
longer touches `pers`/`ar` at all, and the twin's `installIndD` is `AM StateD`
(no verdict arm — `SimD`, not `SimDV`), so the ambient `pers`/`rst`/`lst` a
caller has in hand pass straight through unchanged. -/
theorem install_ind_d_refines {pers rst lst rsd lsd tys cts rcs n_pd o}
    (hrel : AStateRel₀ pers rst lst) (hinv : AStateInv pers rst)
    (hd : StateDRel rsd lsd) (_hi : StateDInv rsd)
    (h : frontend.export_c.install_ind_d rsd tys cts rcs n_pd = ok o) :
    SimD pers lst (o.1, rst, o.2)
      (installIndD lsd (absIndTypeRecs tys) (absIndCtorRecTs cts)
        (absIndRecRecs rcs) (absU n_pd)) := by
  rw [installIndD_unfold]
  rw [frontend.export_c.install_ind_d] at h
  obtain ⟨r, hr, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
  have hB := ind_block_of_refines (lst := lst) hd hr
  cases r with
  | Err e =>
    cases Result.ok_injective h
    show ALineErrSim e _
    rw [am_run_bind']
    exact ALineErrSim.bind hB _
  | Ok v =>
    obtain ⟨st1, hst1, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
    cases Result.ok_injective h
    have hPD := push_decl_refines hd hst1
    refine SimD.mk (pers := pers) ?_ hPD ⟨⟩ hrel hinv
    rw [am_run_bind', show (indBlockOf lsd (absIndTypeRecs tys) (absIndCtorRecTs cts)
        (absIndRecRecs rcs)).run lst = _ from hB, except_ok_bind]
    simp only [absICIL, absIDeclaration]; rfl

end ConRon.Refine2.Frontend
