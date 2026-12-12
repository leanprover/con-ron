/-
# `ConRon.Refine2.Checker.Canon` — Theorem 2 for `arena::canon`

**Task #97-P5-Checker**, deliverable 2 (DESIGN.md §8.2).
`crates/con-ron-core/src/arena/canon.rs`: the ten `*_beq`, con-leche's
pointer-first `beqP` comparisons (`ConLeche/Kernel/Canon.lean`).  They are
**pure**, and each is the twin's derived `DecidableEq` at the abstraction —
`o = decide (abs a = abs b)`, which is the `Eq2Fwd` shape of task #97-P5-0's
rule 4 met at the declaration layer instead of at a cons key.  They are
DESIGN §3.4's "no `deriving DecidableEq` in code Aeneas must translate", so
they are hand-written comparisons against a derived instance.  (The
level-parameter canonical form this file also covered went with the `And`
pin, con-leche task #669.)

**Two templates carry them:**

* `*_vec_beq_aux` — the cursor recursion at a handle vector, measure
  `|a| - i`, leaf `Eq2` + `abs*_inj`.  Written once for `eidx` and cloned
  verbatim to `lidx`, `nidx` and `i_rec_rules` (whose leaf is
  `i_rec_rule_beq` instead of an `Eq2`).
* `beq_chain` / `beq_chain'` — ONE link of the port's short-circuit
  conjunction, `if b then <rest> else false` against the twin's `∧`.  A
  record comparison is that folded over the fields, with `mk.injEq` turning
  the twin's `DecidableEq` into the conjunction.  `beq_chain` takes a `Bool`
  test with its abstraction equation; `beq_chain'` takes a decidable
  PROPOSITION with an `Iff` to the twin's form (`absU_iff` for a scalar
  field).

The one place the two conjunctions are not in the same ORDER is
`i_rec_rule_beq`: the port compares `rhs` LAST (it is `i_rec_rule_eq_but_rhs`
and then the right-hand side) where the twin's record has it fifth, so that
proof ends in `decide_eq_decide` and `tauto` over the same set of conjuncts.
-/
import ConRon.Refine2.Checker.Pins

open Aeneas Aeneas.Std Result
open ConRon.Generated

attribute [-grind] U32.bv_eq_imp_eq UScalar.val_eq_imp

namespace ConRon.Refine2

open ConRon.Arena

/-! ### The three handle-vector comparisons, and the one induction they share

`eidx_vec_beq` / `lidx_vec_beq` / `nidx_vec_beq` are the same function at
three handle types: a cursor recursion whose leaf is the handle's `Eq2` and
whose measure is `|a| - i`.  The Rust tests `i >= a.len()` and `i >= b.len()`
in both branches — the nested repeat of the first test is dead, and `ite_eq_left`
at the branch's own hypothesis is what kills it — so the four outcomes are
*both past the end* (`true`), *one past* (`false` twice) and *both live*
(the leaf, then the recursion).

`abs*_inj` (`Refine2/AbsStore.lean`) is what turns the `Eq2`'s word
comparison into the twin's `DecidableEq` at the abstraction: `Eq2Fwd` one way
and injectivity the other, which is task #97-P5-0's rule 4 met at a handle
rather than at a cons key.

`nidx_eq2_abs_decide` / `eidx_eq2_abs_decide` are `Refine2/Checker/Shape.lean`'s
(task #97-P5-Checker round 4 merged this file's private copies with
`Refine2/Inductives/Shape.lean`'s public ones there); `lidx_eq2_abs` is this
file's own, having no twin elsewhere. -/

private theorem eidx_vec_beq_aux (n : Nat) :
    ∀ {a b : alloc.vec.Vec arena.handle.EIdx} {i : Std.Usize} {o : Bool},
      a.val.length - i.val = n →
      arena.canon.eidx_vec_beq a b i = ok o →
      o = decide (absEIdxLFrom a i = absEIdxLFrom b i) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro a b i o hn hrun
    rw [arena.canon.eidx_vec_beq.eq_def] at hrun
    dsimp only at hrun
    have hla := alloc.vec.Vec.len_val a
    have hlb := alloc.vec.Vec.len_val b
    by_cases ha : i ≥ a.len
    · have hae : a.val.length ≤ i.val := by scalar_tac
      rw [ite_eq_left ha] at hrun
      by_cases hb : i ≥ b.len
      · have hbe : b.val.length ≤ i.val := by scalar_tac
        rw [ite_eq_left hb] at hrun
        rw [← Result.ok_injective hrun]
        simp [absEIdxLFrom, List.drop_eq_nil_of_le hae, List.drop_eq_nil_of_le hbe]
      · have hbl : i.val < b.val.length := by scalar_tac
        rw [ite_eq_right hb, ite_eq_left ha] at hrun
        rw [← Result.ok_injective hrun]
        simp only [absEIdxLFrom, List.drop_eq_nil_of_le hae,
          List.drop_eq_getElem_cons hbl, List.map_nil, List.map_cons]
        simp
    · have hal : i.val < a.val.length := by scalar_tac
      rw [ite_eq_right ha, ite_eq_right ha] at hrun
      by_cases hb : i ≥ b.len
      · have hbe : b.val.length ≤ i.val := by scalar_tac
        rw [ite_eq_left hb] at hrun
        rw [← Result.ok_injective hrun]
        simp only [absEIdxLFrom, List.drop_eq_nil_of_le hbe,
          List.drop_eq_getElem_cons hal, List.map_nil, List.map_cons]
        simp
      · have hbl : i.val < b.val.length := by scalar_tac
        rw [ite_eq_right hb] at hrun
        obtain ⟨e, he, hrun⟩ := ConRon.Refine.bind_eq_ok_iff.mp hrun
        obtain ⟨e1, he1, hrun⟩ := ConRon.Refine.bind_eq_ok_iff.mp hrun
        obtain ⟨b1, hb1, hrun⟩ := ConRon.Refine.bind_eq_ok_iff.mp hrun
        obtain ⟨hlt, hev⟩ := ConRon.Refine.ExprOps.vec_index_val he
        obtain ⟨hlt1, hev1⟩ := ConRon.Refine.ExprOps.vec_index_val he1
        have hb1v := eidx_eq2_abs_decide hb1
        by_cases hc : b1 = true
        · rw [ite_eq_left hc] at hrun
          obtain ⟨i5, hi5, hrun⟩ := ConRon.Refine.bind_eq_ok_iff.mp hrun
          have hi5v : i5.val = i.val + 1 := ConRon.Refine.HashMap.uscalar_add_eq hi5
          have hrec := ih (a.val.length - i5.val) (by omega) (i := i5) rfl hrun
          rw [hc] at hb1v
          have heq : absEIdx a.val[i.val] = absEIdx b.val[i.val] := by
            rw [← hev, ← hev1]; exact of_decide_eq_true hb1v.symm
          rw [hrec]
          simp only [absEIdxLFrom, hi5v, List.drop_eq_getElem_cons hal,
            List.drop_eq_getElem_cons hbl, List.map_cons, List.cons.injEq,
            heq, true_and]
        · simp only [Bool.not_eq_true] at hc
          rw [hc] at hrun hb1v
          rw [ite_eq_right (by simp)] at hrun
          rw [← Result.ok_injective hrun]
          have hne : ¬ (absEIdx a.val[i.val] = absEIdx b.val[i.val]) := by
            rw [← hev, ← hev1]; exact of_decide_eq_false hb1v.symm
          simp only [absEIdxLFrom, List.drop_eq_getElem_cons hal,
            List.drop_eq_getElem_cons hbl, List.map_cons, List.cons.injEq]
          simp [hne]

private theorem lidx_eq2_abs {e e1 : arena.handle.LIdx} {b1 : Bool}
    (h : arena.handle.LIdx.Insts.Con_ron_coreRonHashmapEq2.eq2 e e1 = ok b1) :
    b1 = decide (absLIdx e = absLIdx e1) := by
  rw [arena.handle.LIdx.Insts.Con_ron_coreRonHashmapEq2.eq2] at h
  rw [← Result.ok_injective h]
  obtain ⟨w⟩ := e; obtain ⟨w'⟩ := e1
  by_cases hw : w = w'
  · subst hw; simp
  · simp only [hw, decide_false]
    refine (decide_eq_false ?_).symm
    intro hc
    exact hw (arena.handle.LIdx.mk.injEq .. ▸ absLIdx_inj hc)

private theorem lidx_vec_beq_aux (n : Nat) :
    ∀ {a b : alloc.vec.Vec arena.handle.LIdx} {i : Std.Usize} {o : Bool},
      a.val.length - i.val = n →
      arena.canon.lidx_vec_beq a b i = ok o →
      o = decide (absLIdxLFrom a i = absLIdxLFrom b i) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro a b i o hn hrun
    rw [arena.canon.lidx_vec_beq.eq_def] at hrun
    dsimp only at hrun
    have hla := alloc.vec.Vec.len_val a
    have hlb := alloc.vec.Vec.len_val b
    by_cases ha : i ≥ a.len
    · have hae : a.val.length ≤ i.val := by scalar_tac
      rw [ite_eq_left ha] at hrun
      by_cases hb : i ≥ b.len
      · have hbe : b.val.length ≤ i.val := by scalar_tac
        rw [ite_eq_left hb] at hrun
        rw [← Result.ok_injective hrun]
        simp [absLIdxLFrom, List.drop_eq_nil_of_le hae, List.drop_eq_nil_of_le hbe]
      · have hbl : i.val < b.val.length := by scalar_tac
        rw [ite_eq_right hb, ite_eq_left ha] at hrun
        rw [← Result.ok_injective hrun]
        simp only [absLIdxLFrom, List.drop_eq_nil_of_le hae,
          List.drop_eq_getElem_cons hbl, List.map_nil, List.map_cons]
        simp
    · have hal : i.val < a.val.length := by scalar_tac
      rw [ite_eq_right ha, ite_eq_right ha] at hrun
      by_cases hb : i ≥ b.len
      · have hbe : b.val.length ≤ i.val := by scalar_tac
        rw [ite_eq_left hb] at hrun
        rw [← Result.ok_injective hrun]
        simp only [absLIdxLFrom, List.drop_eq_nil_of_le hbe,
          List.drop_eq_getElem_cons hal, List.map_nil, List.map_cons]
        simp
      · have hbl : i.val < b.val.length := by scalar_tac
        rw [ite_eq_right hb] at hrun
        obtain ⟨e, he, hrun⟩ := ConRon.Refine.bind_eq_ok_iff.mp hrun
        obtain ⟨e1, he1, hrun⟩ := ConRon.Refine.bind_eq_ok_iff.mp hrun
        obtain ⟨b1, hb1, hrun⟩ := ConRon.Refine.bind_eq_ok_iff.mp hrun
        obtain ⟨hlt, hev⟩ := ConRon.Refine.ExprOps.vec_index_val he
        obtain ⟨hlt1, hev1⟩ := ConRon.Refine.ExprOps.vec_index_val he1
        have hb1v := lidx_eq2_abs hb1
        by_cases hc : b1 = true
        · rw [ite_eq_left hc] at hrun
          obtain ⟨i5, hi5, hrun⟩ := ConRon.Refine.bind_eq_ok_iff.mp hrun
          have hi5v : i5.val = i.val + 1 := ConRon.Refine.HashMap.uscalar_add_eq hi5
          have hrec := ih (a.val.length - i5.val) (by omega) (i := i5) rfl hrun
          rw [hc] at hb1v
          have heq : absLIdx a.val[i.val] = absLIdx b.val[i.val] := by
            rw [← hev, ← hev1]; exact of_decide_eq_true hb1v.symm
          rw [hrec]
          simp only [absLIdxLFrom, hi5v, List.drop_eq_getElem_cons hal,
            List.drop_eq_getElem_cons hbl, List.map_cons, List.cons.injEq,
            heq, true_and]
        · simp only [Bool.not_eq_true] at hc
          rw [hc] at hrun hb1v
          rw [ite_eq_right (by simp)] at hrun
          rw [← Result.ok_injective hrun]
          have hne : ¬ (absLIdx a.val[i.val] = absLIdx b.val[i.val]) := by
            rw [← hev, ← hev1]; exact of_decide_eq_false hb1v.symm
          simp only [absLIdxLFrom, List.drop_eq_getElem_cons hal,
            List.drop_eq_getElem_cons hbl, List.map_cons, List.cons.injEq]
          simp [hne]

private theorem nidx_vec_beq_aux (n : Nat) :
    ∀ {a b : alloc.vec.Vec arena.handle.NIdx} {i : Std.Usize} {o : Bool},
      a.val.length - i.val = n →
      arena.canon.nidx_vec_beq a b i = ok o →
      o = decide (absNIdxLFrom a i = absNIdxLFrom b i) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro a b i o hn hrun
    rw [arena.canon.nidx_vec_beq.eq_def] at hrun
    dsimp only at hrun
    have hla := alloc.vec.Vec.len_val a
    have hlb := alloc.vec.Vec.len_val b
    by_cases ha : i ≥ a.len
    · have hae : a.val.length ≤ i.val := by scalar_tac
      rw [ite_eq_left ha] at hrun
      by_cases hb : i ≥ b.len
      · have hbe : b.val.length ≤ i.val := by scalar_tac
        rw [ite_eq_left hb] at hrun
        rw [← Result.ok_injective hrun]
        simp [absNIdxLFrom, List.drop_eq_nil_of_le hae, List.drop_eq_nil_of_le hbe]
      · have hbl : i.val < b.val.length := by scalar_tac
        rw [ite_eq_right hb, ite_eq_left ha] at hrun
        rw [← Result.ok_injective hrun]
        simp only [absNIdxLFrom, List.drop_eq_nil_of_le hae,
          List.drop_eq_getElem_cons hbl, List.map_nil, List.map_cons]
        simp
    · have hal : i.val < a.val.length := by scalar_tac
      rw [ite_eq_right ha, ite_eq_right ha] at hrun
      by_cases hb : i ≥ b.len
      · have hbe : b.val.length ≤ i.val := by scalar_tac
        rw [ite_eq_left hb] at hrun
        rw [← Result.ok_injective hrun]
        simp only [absNIdxLFrom, List.drop_eq_nil_of_le hbe,
          List.drop_eq_getElem_cons hal, List.map_nil, List.map_cons]
        simp
      · have hbl : i.val < b.val.length := by scalar_tac
        rw [ite_eq_right hb] at hrun
        obtain ⟨e, he, hrun⟩ := ConRon.Refine.bind_eq_ok_iff.mp hrun
        obtain ⟨e1, he1, hrun⟩ := ConRon.Refine.bind_eq_ok_iff.mp hrun
        obtain ⟨b1, hb1, hrun⟩ := ConRon.Refine.bind_eq_ok_iff.mp hrun
        obtain ⟨hlt, hev⟩ := ConRon.Refine.ExprOps.vec_index_val he
        obtain ⟨hlt1, hev1⟩ := ConRon.Refine.ExprOps.vec_index_val he1
        have hb1v := nidx_eq2_abs_decide hb1
        by_cases hc : b1 = true
        · rw [ite_eq_left hc] at hrun
          obtain ⟨i5, hi5, hrun⟩ := ConRon.Refine.bind_eq_ok_iff.mp hrun
          have hi5v : i5.val = i.val + 1 := ConRon.Refine.HashMap.uscalar_add_eq hi5
          have hrec := ih (a.val.length - i5.val) (by omega) (i := i5) rfl hrun
          rw [hc] at hb1v
          have heq : absNIdx a.val[i.val] = absNIdx b.val[i.val] := by
            rw [← hev, ← hev1]; exact of_decide_eq_true hb1v.symm
          rw [hrec]
          simp only [absNIdxLFrom, hi5v, List.drop_eq_getElem_cons hal,
            List.drop_eq_getElem_cons hbl, List.map_cons, List.cons.injEq,
            heq, true_and]
        · simp only [Bool.not_eq_true] at hc
          rw [hc] at hrun hb1v
          rw [ite_eq_right (by simp)] at hrun
          rw [← Result.ok_injective hrun]
          have hne : ¬ (absNIdx a.val[i.val] = absNIdx b.val[i.val]) := by
            rw [← hev, ← hev1]; exact of_decide_eq_false hb1v.symm
          simp only [absNIdxLFrom, List.drop_eq_getElem_cons hal,
            List.drop_eq_getElem_cons hbl, List.map_cons, List.cons.injEq]
          simp [hne]
/-- `eidx_vec_beq` at the cursor is `==` on the two remaining handle lists. -/
theorem eidx_vec_beq_refines {a b : alloc.vec.Vec arena.handle.EIdx}
    {i : Std.Usize} {o : Bool}
    (hrun : arena.canon.eidx_vec_beq a b i = ok o) :
    o = decide (absEIdxLFrom a i = absEIdxLFrom b i) :=
  eidx_vec_beq_aux _ rfl hrun
/-- `lidx_vec_beq` at the cursor. -/
theorem lidx_vec_beq_refines {a b : alloc.vec.Vec arena.handle.LIdx}
    {i : Std.Usize} {o : Bool}
    (hrun : arena.canon.lidx_vec_beq a b i = ok o) :
    o = decide (absLIdxLFrom a i = absLIdxLFrom b i) :=
  lidx_vec_beq_aux _ rfl hrun

/-- `nidx_vec_beq` at the cursor. -/
theorem nidx_vec_beq_refines {a b : alloc.vec.Vec arena.handle.NIdx}
    {i : Std.Usize} {o : Bool}
    (hrun : arena.canon.nidx_vec_beq a b i = ok o) :
    o = decide (absNIdxLFrom a i = absNIdxLFrom b i) :=
  nidx_vec_beq_aux _ rfl hrun

/-- `i_rec_rule_fire_beq` ⊑ `==` on `IRecRuleFire`.  Nine cases, eight of them
the constructor tags; the ninth is the two handle vectors, in the twin's
order. -/
theorem i_rec_rule_fire_beq_refines {a b : arena.env.IRecRuleFire} {o : Bool}
    (hrun : arena.canon.i_rec_rule_fire_beq a b = ok o) :
    o = decide (absIRecRuleFire a = absIRecRuleFire b) := by
  rw [arena.canon.i_rec_rule_fire_beq.eq_def] at hrun
  cases a
  case Nested l1 p1 =>
    cases b
    case Nested l2 p2 =>
      obtain ⟨b1, hb1, hrun⟩ := ConRon.Refine.bind_eq_ok_iff.mp hrun
      have h1 := lidx_vec_beq_refines hb1
      by_cases hc : b1 = true
      · rw [ite_eq_left hc] at hrun
        rw [hc] at h1
        have hl : absLIdxLFrom l1 0#usize = absLIdxLFrom l2 0#usize :=
          of_decide_eq_true h1.symm
        have hl' : List.map absLIdx l1.val = List.map absLIdx l2.val := by
          simpa [absLIdxLFrom] using hl
        rw [eidx_vec_beq_refines hrun]
        simp [absIRecRuleFire, absEIdxLFrom, hl']
      · simp only [Bool.not_eq_true] at hc
        rw [hc] at hrun h1
        rw [ite_eq_right (by simp)] at hrun
        rw [← Result.ok_injective hrun]
        have hl : ¬ (absLIdxLFrom l1 0#usize = absLIdxLFrom l2 0#usize) :=
          of_decide_eq_false h1.symm
        have hl' : ¬ (List.map absLIdx l1.val = List.map absLIdx l2.val) := by
          simpa [absLIdxLFrom] using hl
        simp [absIRecRuleFire, hl']
    all_goals (rw [← Result.ok_injective hrun]; simp [absIRecRuleFire])
  case Levels l1 =>
    cases b
    case Levels l2 =>
      have h1 := lidx_vec_beq_refines hrun
      rw [h1]
      simp [absIRecRuleFire, absLIdxLFrom]
    all_goals (rw [← Result.ok_injective hrun]; simp [absIRecRuleFire])
  (cases b <;> (rw [← Result.ok_injective hrun]; simp [absIRecRuleFire]))

/-! ### The short-circuit conjunction, once

`i_constant_val_beq` and the four record comparisons below are a chain of
`if b then <rest> else false` over the record's fields, where the twin's
`DecidableEq` is the conjunction of the same tests.  `beq_chain` is that one
link, and each comparison is it folded over the fields with `mk.injEq`
turning the twin's record equality into the conjunction. -/

private theorem beq_chain {b1 : Bool} {P Q : Prop} [Decidable P] [Decidable Q]
    {x : Result Bool} {o : Bool}
    (h1 : b1 = decide P)
    (hrun : (if b1 = true then x else ok false) = ok o)
    (hx : ∀ o', x = ok o' → o' = decide Q) :
    o = decide (P ∧ Q) := by
  by_cases hb : b1 = true
  · rw [ite_eq_left hb] at hrun
    rw [hx o hrun]
    rw [hb] at h1
    have hP : P := of_decide_eq_true h1.symm
    simp [hP]
  · simp only [Bool.not_eq_true] at hb
    rw [hb] at hrun h1
    rw [ite_eq_right (by simp)] at hrun
    rw [← Result.ok_injective hrun]
    have hP : ¬ P := of_decide_eq_false h1.symm
    simp [hP]

/-- The same link where the Rust's test is a decidable PROPOSITION rather than
a `Bool` — a scalar or flag field compared directly — and the twin's conjunct
is that proposition through the abstraction. -/
private theorem beq_chain' {P P' Q : Prop} [Decidable P] [Decidable P']
    [Decidable Q] {x : Result Bool} {o : Bool} (hPP : P ↔ P')
    (hrun : (if P then x else ok false) = ok o)
    (hx : ∀ o', x = ok o' → o' = decide Q) :
    o = decide (P' ∧ Q) := by
  by_cases hP : P
  · rw [ite_eq_left hP] at hrun
    rw [hx o hrun]
    simp [hPP.mp hP]
  · rw [ite_eq_right hP] at hrun
    rw [← Result.ok_injective hrun]
    have hP' : ¬ P' := fun h => hP (hPP.mpr h)
    simp [hP']

/-- `absU` is injective on `u64`, as an `Iff` for `beq_chain'`. -/
private theorem absU_iff {x y : Std.U64} : (x = y) ↔ (absU x = absU y) :=
  ⟨fun h => by rw [h], fun h => absU_inj_u64 h⟩

/-- `i_constant_val_beq` ⊑ `==` on `IConstantVal`. -/
theorem i_constant_val_beq_refines {a b : arena.env.IConstantVal} {o : Bool}
    (hrun : arena.canon.i_constant_val_beq a b = ok o) :
    o = decide (absIConstantVal a = absIConstantVal b) := by
  rw [arena.canon.i_constant_val_beq] at hrun
  obtain ⟨b1, hb1, hrun⟩ := ConRon.Refine.bind_eq_ok_iff.mp hrun
  simp only [absIConstantVal, IConstantVal.mk.injEq]
  refine beq_chain (nidx_eq2_abs_decide hb1) hrun ?_
  intro o1 h
  obtain ⟨b2, hb2, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
  have h2 := nidx_vec_beq_refines hb2
  simp only [absNIdxLFrom] at h2
  refine beq_chain (by simpa using h2) h ?_
  intro o2 h'
  exact eidx_eq2_abs_decide h'

/-- `i_rec_rule_eq_but_rhs_refines`, stated HERE because `i_rec_rule_beq`
consumes it and the file keeps the port's declaration order for its public
statements. -/
private theorem i_rec_rule_eq_but_rhs_aux {r r2 : arena.env.IRecRule} {o : Bool}
    (hrun : arena.canon.i_rec_rule_eq_but_rhs r r2 = ok o) :
    o = decide ({ absIRecRule r with rhs := default } =
      { absIRecRule r2 with rhs := default }) := by
  rw [arena.canon.i_rec_rule_eq_but_rhs] at hrun
  obtain ⟨b, hb, hrun⟩ := ConRon.Refine.bind_eq_ok_iff.mp hrun
  simp only [absIRecRule, IRecRule.mk.injEq, and_true]
  refine beq_chain (nidx_eq2_abs_decide hb) hrun ?_
  intro o1 h
  refine beq_chain' absU_iff h ?_
  intro o2 h
  exact i_rec_rule_fire_beq_refines h

/-- `i_rec_rule_beq` ⊑ `==` on `IRecRule`. -/
theorem i_rec_rule_beq_refines {a b : arena.env.IRecRule} {o : Bool}
    (hrun : arena.canon.i_rec_rule_beq a b = ok o) :
    o = decide (absIRecRule a = absIRecRule b) := by
  rw [arena.canon.i_rec_rule_beq] at hrun
  obtain ⟨b1, hb1, hrun⟩ := ConRon.Refine.bind_eq_ok_iff.mp hrun
  have key : o = decide (({ absIRecRule a with rhs := default } =
      { absIRecRule b with rhs := default }) ∧ absEIdx a.rhs = absEIdx b.rhs) :=
    beq_chain (i_rec_rule_eq_but_rhs_aux hb1) hrun
      (fun _ h => eidx_eq2_abs_decide h)
  rw [key, decide_eq_decide]
  simp only [absIRecRule, IRecRule.mk.injEq, and_true, and_assoc]

private theorem i_rec_rules_beq_aux (n : Nat) :
    ∀ {a b : alloc.vec.Vec arena.env.IRecRule} {i : Std.Usize} {o : Bool},
      a.val.length - i.val = n →
      arena.canon.i_rec_rules_beq a b i = ok o →
      o = decide (absIRecRuleLFrom a i = absIRecRuleLFrom b i) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro a b i o hn hrun
    rw [arena.canon.i_rec_rules_beq.eq_def] at hrun
    dsimp only at hrun
    have hla := alloc.vec.Vec.len_val a
    have hlb := alloc.vec.Vec.len_val b
    by_cases ha : i ≥ a.len
    · have hae : a.val.length ≤ i.val := by scalar_tac
      rw [ite_eq_left ha] at hrun
      by_cases hb : i ≥ b.len
      · have hbe : b.val.length ≤ i.val := by scalar_tac
        rw [ite_eq_left hb] at hrun
        rw [← Result.ok_injective hrun]
        simp [absIRecRuleLFrom, List.drop_eq_nil_of_le hae, List.drop_eq_nil_of_le hbe]
      · have hbl : i.val < b.val.length := by scalar_tac
        rw [ite_eq_right hb, ite_eq_left ha] at hrun
        rw [← Result.ok_injective hrun]
        simp only [absIRecRuleLFrom, List.drop_eq_nil_of_le hae,
          List.drop_eq_getElem_cons hbl, List.map_nil, List.map_cons]
        simp
    · have hal : i.val < a.val.length := by scalar_tac
      rw [ite_eq_right ha, ite_eq_right ha] at hrun
      by_cases hb : i ≥ b.len
      · have hbe : b.val.length ≤ i.val := by scalar_tac
        rw [ite_eq_left hb] at hrun
        rw [← Result.ok_injective hrun]
        simp only [absIRecRuleLFrom, List.drop_eq_nil_of_le hbe,
          List.drop_eq_getElem_cons hal, List.map_nil, List.map_cons]
        simp
      · have hbl : i.val < b.val.length := by scalar_tac
        rw [ite_eq_right hb] at hrun
        obtain ⟨e, he, hrun⟩ := ConRon.Refine.bind_eq_ok_iff.mp hrun
        obtain ⟨e1, he1, hrun⟩ := ConRon.Refine.bind_eq_ok_iff.mp hrun
        obtain ⟨b1, hb1, hrun⟩ := ConRon.Refine.bind_eq_ok_iff.mp hrun
        obtain ⟨hlt, hev⟩ := ConRon.Refine.ExprOps.vec_index_val he
        obtain ⟨hlt1, hev1⟩ := ConRon.Refine.ExprOps.vec_index_val he1
        have hb1v := i_rec_rule_beq_refines hb1
        by_cases hc : b1 = true
        · rw [ite_eq_left hc] at hrun
          obtain ⟨i5, hi5, hrun⟩ := ConRon.Refine.bind_eq_ok_iff.mp hrun
          have hi5v : i5.val = i.val + 1 := ConRon.Refine.HashMap.uscalar_add_eq hi5
          have hrec := ih (a.val.length - i5.val) (by omega) (i := i5) rfl hrun
          rw [hc] at hb1v
          have heq : absIRecRule a.val[i.val] = absIRecRule b.val[i.val] := by
            rw [← hev, ← hev1]; exact of_decide_eq_true hb1v.symm
          rw [hrec]
          simp only [absIRecRuleLFrom, hi5v, List.drop_eq_getElem_cons hal,
            List.drop_eq_getElem_cons hbl, List.map_cons, List.cons.injEq,
            heq, true_and]
        · simp only [Bool.not_eq_true] at hc
          rw [hc] at hrun hb1v
          rw [ite_eq_right (by simp)] at hrun
          rw [← Result.ok_injective hrun]
          have hne : ¬ (absIRecRule a.val[i.val] = absIRecRule b.val[i.val]) := by
            rw [← hev, ← hev1]; exact of_decide_eq_false hb1v.symm
          simp only [absIRecRuleLFrom, List.drop_eq_getElem_cons hal,
            List.drop_eq_getElem_cons hbl, List.map_cons, List.cons.injEq]
          simp [hne]

/-- `i_rec_rules_beq` at the cursor. -/
theorem i_rec_rules_beq_refines {a b : alloc.vec.Vec arena.env.IRecRule}
    {i : Std.Usize} {o : Bool}
    (hrun : arena.canon.i_rec_rules_beq a b i = ok o) :
    o = decide (absIRecRuleLFrom a i = absIRecRuleLFrom b i) :=
  i_rec_rules_beq_aux _ rfl hrun

/-- `i_ind_caps_beq` ⊑ `==` on `IIndCaps`: the cited derived equality, field by
field. -/
theorem i_ind_caps_beq_refines {a b : arena.env.IIndCaps} {o : Bool}
    (hrun : arena.canon.i_ind_caps_beq a b = ok o) :
    o = decide (absIIndCaps a = absIIndCaps b) := by
  rw [arena.canon.i_ind_caps_beq] at hrun
  simp only [absIIndCaps, IIndCaps.mk.injEq]
  refine beq_chain' Iff.rfl hrun ?_
  intro o1 h
  obtain ⟨b1, hb1, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
  have h1 := nidx_vec_beq_refines hb1
  simp only [absNIdxLFrom] at h1
  refine beq_chain (by simpa using h1) h ?_
  intro o2 h
  refine beq_chain' absU_iff h ?_
  intro o3 h
  refine beq_chain' absU_iff h ?_
  intro o4 h
  obtain ⟨b5, hb5, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
  have h4 := nidx_vec_beq_refines hb5
  simp only [absNIdxLFrom] at h4
  refine beq_chain (by simpa using h4) h ?_
  intro o5 h
  refine beq_chain' Iff.rfl h ?_
  intro o6 h
  rw [ConRon.Refine.Env.ind_flags_opt_beq_eq, Result.ok.injEq] at h
  exact h.symm

/-- `PartialEq` on `u64`, lifted, is `decide` of the abstracted equation. -/
private theorem u64_eq_lift {x y : Std.U64} {b : Bool}
    (h : lift (core.cmp.impls.PartialEqU64.eq x y) = ok b) : b = decide (x = y) := by
  simp only [lift, core.cmp.impls.PartialEqU64.eq, Result.ok.injEq] at h
  exact h.symm

/-- `i_constant_info_beq` ⊑ `==` on `IConstantInfo`. -/
theorem i_constant_info_beq_refines {a b : arena.env.IConstantInfo} {o : Bool}
    (hrun : arena.canon.i_constant_info_beq a b = ok o) :
    o = decide (absIConstantInfo a = absIConstantInfo b) := by
  cases a <;> cases b <;> simp only [arena.canon.i_constant_info_beq, Result.ok.injEq] at hrun <;>
    (try (subst hrun; simp [absIConstantInfo]))
  case AxiomInfo.AxiomInfo x y =>
    rw [i_constant_val_beq_refines hrun]
    simp [absIConstantInfo]
  case DefnInfo.DefnInfo x v hh y w hh2 =>
    simp only [absIConstantInfo, IConstantInfo.defnInfo.injEq]
    obtain ⟨b1, hb1, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp hrun
    refine beq_chain (i_constant_val_beq_refines hb1) h ?_
    intro o1 h
    obtain ⟨b2, hb2, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
    refine beq_chain (eidx_eq2_abs_decide hb2) h ?_
    intro o2 h
    exact ConRon.Refine.Env.reducibility_hint_beq_refines h
  case ThmInfo.ThmInfo x y =>
    rw [i_constant_val_beq_refines hrun]
    simp [absIConstantInfo]
  case IndInfo.IndInfo x c y d =>
    simp only [absIConstantInfo, IConstantInfo.indInfo.injEq]
    obtain ⟨b1, hb1, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp hrun
    refine beq_chain (i_constant_val_beq_refines hb1) h ?_
    intro o1 h
    exact i_ind_caps_beq_refines h
  case CtorInfo.CtorInfo x p f t y q g u =>
    simp only [absIConstantInfo, IConstantInfo.ctorInfo.injEq]
    obtain ⟨b1, hb1, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp hrun
    refine beq_chain (i_constant_val_beq_refines hb1) h ?_
    intro o1 h
    obtain ⟨b2, hb2, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
    refine beq_chain ((u64_eq_lift hb2).trans (decide_eq_decide.mpr absU_iff)) h ?_
    intro o2 h
    obtain ⟨b3, hb3, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
    refine beq_chain ((u64_eq_lift hb3).trans (decide_eq_decide.mpr absU_iff)) h ?_
    intro o3 h
    exact nidx_eq2_abs_decide h
  case RecInfo.RecInfo x m p k rs y n q k2 ss =>
    simp only [absIConstantInfo, IConstantInfo.recInfo.injEq]
    obtain ⟨b1, hb1, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp hrun
    refine beq_chain (i_constant_val_beq_refines hb1) h ?_
    intro o1 h
    obtain ⟨b2, hb2, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
    refine beq_chain ((u64_eq_lift hb2).trans (decide_eq_decide.mpr absU_iff)) h ?_
    intro o2 h
    obtain ⟨b3, hb3, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
    refine beq_chain ((u64_eq_lift hb3).trans (decide_eq_decide.mpr absU_iff)) h ?_
    intro o3 h
    obtain ⟨b4, hb4, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
    refine beq_chain (by simp only [core.cmp.impls.PartialEqBool.eq, Result.ok.injEq] at hb4
                         exact hb4.symm) h ?_
    intro o4 h
    have h4 := i_rec_rules_beq_refines h
    simpa [absIRecRuleLFrom] using h4

/-- `i_rec_rule_eq_but_rhs` is the twin's `{ r with rhs := default } == { r'
with rhs := default }` — the record comparison at a common right-hand side,
which is how `canonRulesEq` compares the other fields without interning
anything. -/
theorem i_rec_rule_eq_but_rhs_refines {r r2 : arena.env.IRecRule} {o : Bool}
    (hrun : arena.canon.i_rec_rule_eq_but_rhs r r2 = ok o) :
    o = decide ({ absIRecRule r with rhs := default } =
      { absIRecRule r2 with rhs := default }) :=
  i_rec_rule_eq_but_rhs_aux hrun

end ConRon.Refine2
