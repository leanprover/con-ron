/-
# `ConRon.Refine2.Core.Arms.Delta` — the environment index's reader and the delta step's seams

**Task #97-P5-Core-2**, what is left of it since task #230: the delta step
itself (`unfold_definition`, with its β steps, and its memos) is proved in
lockstep (`Core/LS/Unfold.lean`, `Core/LS/Leaves.lean`); this file keeps the
facts that proof and the rest of the tier read.

## 1. The environment index's reader

`arena::env::ifenv_find` is where the port's shape differs from the twin's:
task #97-P6-5's lever 1 split the index's value in two, so the Rust's index
answers `(counter, position)` and reads the constant out of `env.consts` at
that position, where the twin's index answers `(counter, constant)`.
`Refine2/AbsState.lean`'s `rowOf` composes the probe with the array
read, and `ifenv_find_abs` below is that clause spent: **one equation,
`o.map absIConstantInfo = lfe.find? (absNIdx n)`**, and the visibility test is
`CoreCtx.vis` on both sides.

It wants two clauses `CoreCtx` did not carry — the index's `HashMap2.Inv`
(without which a probe specifies nothing) and "a stored position fits a
`usize`" (the `pos as usize` cast).  Both are `IFEnvInv`'s and P3's; see
`Core/KnotRel.lean`'s note.

## 2. The level-list length

The port reads `view_ls_len` where the twin reads `viewLs` and takes
`.length`, and `LsStore_viewLen_eq` is the projection's exactness lemma at the
level-list store.

## 3. What is a HYPOTHESIS and why

`ExprOpsHyp` below: the interning walks the tier borrows, stated at the
LOCKSTEP shape the Core tier is stated at since task #97-P5-Core round 4
(`AStateRel₀`, `Sim₀`).
-/
import ConRon.Refine2.Core.Arms.Sort
import ConRon.Refine.ExprOpsSubst
import ConRon.Refine2.Dup
import ConRon.Refine2.ExprOps.Mut

open Aeneas Aeneas.Std Result
open ConRon.Generated

attribute [-grind] U32.bv_eq_imp_eq UScalar.val_eq_imp

set_option maxRecDepth 4000

namespace ConRon.Refine2

open ConRon.Arena
open ConRon.Refine2.ExprOps (absEIdxList)

/-! ## The level-list length, as a projection of the view -/

/-- `LsStore.viewLen` IS the length of `LsStore.view` — task #97-P6-10's
length projection, exactly. -/
theorem LsStore_viewLen_eq (st : LsStore) (i : LsIdx) :
    st.viewLen i = (st.view i).map List.length := by
  have key : ∀ t : LsTables, t.getLen i = (t.get i).map List.length := by
    intro t
    rw [LsTables.getLen, LsTables.get]
    by_cases h : i.tag == LsTag.list
    · rw [ite_eq_left h, ite_eq_left h]; cases t.lists.node? i.idxNat <;> rfl
    · rw [ite_eq_right h, ite_eq_right h]; rfl
  rw [LsStore.viewLen, LsStore.view]
  by_cases hp : i.isPersistent
  · rw [ite_eq_left hp, ite_eq_left hp, LsStore.persGetLen]; exact key _
  · rw [ite_eq_right hp, ite_eq_right hp]
    by_cases hs : st.scratchOn
    · rw [ite_eq_left hs, ite_eq_left hs]; exact key _
    · rw [ite_eq_right hs, ite_eq_right hs]; rfl

/-- `CORE_WALK_FUEL = coreWalkFuel = 4 000 000 000` on both sides — the
`check_fuel_abs` of the walks, so the two leaves need no fuel hypothesis. -/
theorem core_walk_fuel_abs : absU arena.core.CORE_WALK_FUEL = coreWalkFuel := by
  rw [arena.core.CORE_WALK_FUEL, Arena.coreWalkFuel]
  rfl

/-! ## The environment index's one reader -/

/-- **The twin's lookup is the own row, else the base's**: `IFEnv.lookup`'s
emptiness test is a fast path, since an empty own map has no row. -/
theorem IFEnv.find?_eq_or (lf : IFEnv) (n : NIdx) :
    lf.find? n = (lf.idx[n]?).or (lf.base.find? n) := by
  rw [IFEnv.find?, IFEnv.lookup]
  split
  · rename_i he
    rw [_root_.Std.HashMap.getElem?_of_isEmpty he]; rfl
  · cases lf.idx[n]? <;> rfl

/-- A stored position in range is read: the cast is the identity, the test passes. -/
private theorem read_slot {cs : alloc.vec.Vec arena.env.IConstantInfo} {pos : Std.U64} {o}
    (hlt : pos.val < cs.val.length)
    (hrun : (do
        let i2 ← lift (Std.UScalar.cast .Usize pos)
        if i2 < alloc.vec.Vec.len cs then
          (do
            let i4 ← lift (Std.UScalar.cast .Usize pos)
            let ii ← alloc.vec.Vec.index
              (core.slice.index.SliceIndexUsizeSlice arena.env.IConstantInfo) cs i4
            ok (some ii))
        else ok none : Result (Option arena.env.IConstantInfo)) = ok o) :
    ∃ ci, cs.val[pos.val]? = some ci ∧ o = some ci := by
  have hfit : pos.val ≤ Std.Usize.max := le_of_lt (lt_of_lt_of_le hlt cs.property)
  obtain ⟨i2, hi2, hrun⟩ := ConRon.Refine.bind_eq_ok_iff.mp hrun
  have hi2v : i2.val = pos.val := by
    rw [← ConRon.Refine.ExprOps.u64_cast_usize_val hfit]
    exact congrArg Aeneas.Std.UScalar.val (Result.ok_injective hi2).symm
  have hb : i2 < alloc.vec.Vec.len cs := by
    apply (Std.UScalar.lt_equiv _ _).mpr
    rw [hi2v, alloc.vec.Vec.len_val]
    exact hlt
  rw [ite_eq_left hb] at hrun
  obtain ⟨i4, hi4, hrun⟩ := ConRon.Refine.bind_eq_ok_iff.mp hrun
  obtain ⟨ii, hii, hrun⟩ := ConRon.Refine.bind_eq_ok_iff.mp hrun
  have hi4v : i4.val = pos.val := by
    rw [← ConRon.Refine.ExprOps.u64_cast_usize_val hfit]
    exact congrArg Aeneas.Std.UScalar.val (Result.ok_injective hi4).symm
  obtain ⟨hl, hne⟩ := ConRon.Refine.ExprOps.vec_index_val hii
  simp only [hi4v] at hl hne
  refine ⟨ii, ?_, (Result.ok_injective hrun).symm⟩
  rw [List.getElem?_eq_getElem hl, hne]

/-- **The base layer's lookup**: `ifenv_find_base` at the layer's bound is the
stream index's entry (`ixRow`), visible below the bound. -/
theorem ifenv_find_base_abs {pers : arena.store.PersTier} {below : Std.U64}
    (hb : BaseOK pers) {n : arena.handle.NIdx} {o : Option arena.env.IConstantInfo}
    (hrun : arena.env.ifenv_find_base pers below n = ok o) :
    o.map absIConstantInfo =
      (ixRow pers.env n).bind fun r => if r.1 < absU below then some r.2 else none := by
  rw [arena.env.ifenv_find_base] at hrun
  obtain ⟨r, hr, hrun⟩ := ConRon.Refine.bind_eq_ok_iff.mp hrun
  have hto := ConRon.Refine.HashMap2.get_refines_wf nidx_eq2 hb.idx
    ConRon.Refine.HashMap2.KeysOk_true trivial hr
  unfold ixRow
  rw [← hto]
  cases r with
  | none =>
    cases Result.ok_injective hrun
    rfl
  | some c =>
    simp only [Option.bind_some] at hrun ⊢
    by_cases hd : c < below
    · rw [ite_eq_left hd] at hrun
      have hd' : absU c < absU below := (Std.UScalar.lt_equiv c below).mp hd
      have hlt : c.val < pers.env.consts.val.length := hb.idxRange n c hto.symm
      obtain ⟨ci, hci, rfl⟩ := read_slot hlt hrun
      simp [hci, hd']
    · rw [ite_eq_right hd] at hrun
      cases Result.ok_injective hrun
      have hd' : ¬ absU c < absU below := fun h => hd ((Std.UScalar.lt_equiv c below).mpr h)
      cases hci : pers.env.consts.val[c.val]? <;> simp [hd']

/-- The twin's base lookup, as `BaseRel` and the layer's bound read it. -/
theorem IFBase_find?_of_rel {ix : arena.stream_index.IStreamIndex} {b : IFBase}
    (hb : BaseRel ix b) (n : arena.handle.NIdx) :
    b.find? (absNIdx n) =
      (ixRow ix n).bind fun r => if r.1 < b.below then some r.2 else none := by
  rw [IFBase.find?, ← hb.idx n]
  cases ixRow ix n with
  | none => rfl
  | some r => obtain ⟨c, ci⟩ := r; rfl

/-- **`arena::env::ifenv_find` against `IFEnv.find?`**: the one lemma every reader of
the tiers above consumes.  The own layer's row (`CoreCtx.idx`, the slot in range by
`IFEnvInv`), else the base at the layer's bound; an own map with no entry is the
fast path to the base on both sides. -/
theorem ifenv_find_abs {pers : arena.store.PersTier} {fe : arena.env.IFEnv}
    {lfe : IFEnv} (hctx : CoreCtx pers fe lfe) {n : arena.handle.NIdx}
    {o : Option arena.env.IConstantInfo}
    (hrun : arena.env.ifenv_find pers fe n = ok o) :
    o.map absIConstantInfo = lfe.find? (absNIdx n) := by
  rw [IFEnv.find?_eq_or, ← hctx.idx n, IFBase_find?_of_rel hctx.base n, hctx.below]
  have hmiss : ConRon.Refine.HashMap2.toFun fe.idx n = none →
      arena.env.ifenv_find_base pers fe.base_below n = ok o →
      o.map absIConstantInfo = (ownRow fe n).or
        ((ixRow pers.env n).bind fun r => if r.1 < absU fe.base_below then some r.2 else none) := by
    intro hn hb
    rw [ownRow, hn]
    exact ifenv_find_base_abs hctx.baseOK hb
  rw [arena.env.ifenv_find] at hrun
  obtain ⟨len, hlen, hrun⟩ := ConRon.Refine.bind_eq_ok_iff.mp hrun
  split at hrun
  · rename_i hz
    refine hmiss ?_ hrun
    have hl := (ConRon.Refine.HashMap2.len_refines hctx.inv.1 hlen).1
    rw [hz] at hl
    have hnil : ConRon.Refine.HashMap2.sl_v fe.idx = [] :=
      List.eq_nil_of_length_eq_zero (by simpa using hl.symm)
    exact ConRon.Refine.HashMap2.toFun_eq_none_iff.mpr hnil n
  · obtain ⟨r, hr, hrun⟩ := ConRon.Refine.bind_eq_ok_iff.mp hrun
    have hto := ConRon.Refine.HashMap2.get_refines_wf nidx_eq2 hctx.inv.1
      ConRon.Refine.HashMap2.KeysOk_true trivial hr
    cases r with
    | none => exact hmiss hto.symm hrun
    | some sl =>
      have hlt : sl.val < fe.env.consts.val.length := hctx.inv.2.1 n sl hto.symm
      rw [ownRow, ← hto]
      simp only [Option.bind_some] at hrun ⊢
      obtain ⟨ci, hci, rfl⟩ := read_slot hlt hrun
      simp [hci]

/-- **`lits_stored` ⊑ `IFEnv.litsStored`**: the frozen index's literal names from cursor
`i` to `stop`, each probed with `ifenv_find`. -/
theorem lits_stored_abs {pers : arena.store.PersTier} {rf : arena.env.IFEnv} {lf : IFEnv}
    (hctx : CoreCtx pers rf lf) (stop : Std.Usize) :
    ∀ (k : Nat) (i : Std.Usize) {b : Bool}, stop.val - i.val = k →
      arena.env.lits_stored pers rf i stop = ok b → b = lf.litsStored i.val stop.val := by
  have hl : lf.base.lits = pers.env.lits.val.map absNIdx := hctx.base.lits
  intro k
  induction k with
  | zero =>
    intro i b hk h
    rw [arena.env.lits_stored.eq_def] at h
    rw [ite_eq_left (show i ≥ stop by scalar_tac)] at h
    obtain rfl := (Result.ok_injective h).symm
    rw [IFEnv.litsStored.eq_1, ite_eq_left (by omega)]
  | succ k ih =>
    intro i b hk h
    rw [arena.env.lits_stored.eq_def] at h
    rw [ite_eq_right (show ¬ i ≥ stop by scalar_tac)] at h
    rw [IFEnv.litsStored.eq_1, ite_eq_right (by omega)]
    by_cases hlen : i.val < pers.env.lits.val.length
    · rw [ite_eq_right (show ¬ i ≥ alloc.vec.Vec.len pers.env.lits by scalar_tac)] at h
      have hlen' : i.val < lf.base.lits.length := by rw [hl]; simpa using hlen
      rw [dite_eq_left hlen']
      obtain ⟨n, hn, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
      have hnv := vec_index_some hn
      have hget : lf.base.lits[i.val] = absNIdx n := by
        have h1 : lf.base.lits[i.val]? = some (absNIdx n) := by
          rw [hl, List.getElem?_map, hnv]; rfl
        rw [List.getElem?_eq_getElem hlen'] at h1
        exact Option.some.inj h1
      obtain ⟨o, ho, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
      have hf := ifenv_find_abs hctx ho
      rw [hget, ← hf]
      cases o with
      | none => exact (Result.ok_injective h).symm
      | some c =>
        simp only [Option.map_some]
        obtain ⟨i2, hi2, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
        have hi2v : i2.val = i.val + 1 := ConRon.Refine.HashMap.uscalar_add_eq hi2
        rw [← hi2v]
        exact ih i2 (by omega) h
    · rw [ite_eq_left (show i ≥ alloc.vec.Vec.len pers.env.lits by scalar_tac)] at h
      have hlen' : ¬ i.val < lf.base.lits.length := by rw [hl]; simpa using hlen
      rw [dite_eq_right hlen']
      exact (Result.ok_injective h).symm

theorem nat_lit_count_val : arena.env.NAT_LIT_COUNT.val = NAT_LIT_COUNT := by
  unfold arena.env.NAT_LIT_COUNT; rfl

theorem str_lit_count_val : arena.env.STR_LIT_COUNT.val = STR_LIT_COUNT := by
  unfold arena.env.STR_LIT_COUNT; rfl

theorem byte_lit_count_val : arena.env.BYTE_LIT_COUNT.val = BYTE_LIT_COUNT := by
  unfold arena.env.BYTE_LIT_COUNT; rfl

/-- **`nat_lit_stored_by` ⊑ `IFEnv.natLitStoredBy`.** -/
theorem nat_lit_stored_by_abs {pers : arena.store.PersTier} {rf : arena.env.IFEnv} {lf : IFEnv}
    (hctx : CoreCtx pers rf lf) {b : Bool}
    (h : arena.env.nat_lit_stored_by pers rf = ok b) : b = lf.natLitStoredBy := by
  rw [arena.env.nat_lit_stored_by] at h
  have := lits_stored_abs hctx _ _ 0#usize rfl h
  rw [nat_lit_count_val] at this
  exact this

/-- **`byte_lit_stored_by` ⊑ `IFEnv.byteLitStoredBy`.** -/
theorem byte_lit_stored_by_abs {pers : arena.store.PersTier} {rf : arena.env.IFEnv} {lf : IFEnv}
    (hctx : CoreCtx pers rf lf) {b : Bool}
    (h : arena.env.byte_lit_stored_by pers rf = ok b) : b = lf.byteLitStoredBy := by
  rw [arena.env.byte_lit_stored_by] at h
  obtain ⟨b0, hb0, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
  have h0 := nat_lit_stored_by_abs hctx hb0
  rw [IFEnv.byteLitStoredBy, ← h0]
  cases b0 with
  | false => exact (Result.ok_injective h).symm
  | true =>
    simp only [Bool.true_and]
    have := lits_stored_abs hctx _ _ _ rfl h
    rw [nat_lit_count_val, byte_lit_count_val] at this
    exact this

/-- **`str_lit_stored_by` ⊑ `IFEnv.strLitStoredBy`.** -/
theorem str_lit_stored_by_abs {pers : arena.store.PersTier} {rf : arena.env.IFEnv} {lf : IFEnv}
    (hctx : CoreCtx pers rf lf) {b : Bool}
    (h : arena.env.str_lit_stored_by pers rf = ok b) : b = lf.strLitStoredBy := by
  rw [arena.env.str_lit_stored_by] at h
  obtain ⟨b0, hb0, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
  have h0 := byte_lit_stored_by_abs hctx hb0
  rw [IFEnv.strLitStoredBy, ← h0]
  cases b0 with
  | false => exact (Result.ok_injective h).symm
  | true =>
    simp only [Bool.true_and]
    have := lits_stored_abs hctx _ _ _ rfl h
    rw [byte_lit_count_val, str_lit_count_val] at this
    exact this

-- `nidx_vec_dup_val` moved down to `Refine2/Dup.lean` (task #97-P5-Front
-- round 2), beside the other `arena::env` copies.

/-! ## The two interning walks this tier consumes, stated by name

**`ExprOpsHyp` is the delta leaf's bundle, restated at the lockstep shape**
(task #97-P5-Core round 4).  Round 3 found its four fields false or
unsuppliable as written: `headRes` and `mkAppNRes` were resolution claims
with no premise on the input (a dangling non-`app` handle, an empty argument
vector over a dangling head), and `instLPFast`/`mkAppN` were STRONGER than
`ExprOps/Mut.lean`'s closed lemmas, which take `EResolves` of their inputs.
Ruling 2 asked for the fields to be restated to what `Mut.lean` proves and the
bundle filled from it; the coordinator's later ruling (i) moved `KnotRel`
and `BodyRel` — and with them this leaf — to `AStateRel₀`, where `Mut.lean`'s
lemmas (over `AStateRel`, and needing `StoreWF` for their interns) do not
apply, so:

* `headRes` and `mkAppNRes` are GONE: the twin's `unfoldDefinition` now tests
  the head's TAG where the port does (round 4's audit), so no resolution fact
  is consumed, and the `AnswerResolvesOpt` conjunct they fed is gone with the
  `Sim₀` conclusion;
* `instLPFast` and `mkAppN` are the lockstep statements the `ExprOps` tier's
  migration to `AStateRel₀` owes — no premise beyond the relation and the
  invariant.  Round 4's audit found `inst_lp_fast` and `mk_app_n` in lockstep
  with their twins (neither reads a view where the port reads a tag), so they
  are expected TRUE; they are not yet proved at this shape, and this bundle is
  the named seam until they are. -/
structure ExprOpsHyp (pers : arena.store.PersTier) : Prop where
  /-- `Refine2/ExprOps/Mut.lean`'s `inst_lp_fast_refines`, at the lockstep
  relation. -/
  instLPFast : ∀ {st lst} {fuel : Std.U64}
    {lps : alloc.vec.Vec arena.handle.NIdx} {us : arena.handle.LsIdx}
    {value : arena.handle.EIdx} {o},
    AStateRel₀ pers st lst → AStateInv pers st →
    arena.expr_ops.inst_lp_fast pers st fuel lps us value = ok o →
    Sim₀ absEIdx pers lst o
      (instLPFast (absU fuel) (lps.val.map absNIdx) (absLsIdx us)
        (absEIdx value))
  /-- `Refine2/ExprOps/Mut.lean`'s `mk_app_n_refines`, at the lockstep
  relation. -/
  mkAppN : ∀ {st lst} {f : arena.handle.EIdx}
    {args : alloc.vec.Vec arena.handle.EIdx} {o},
    AStateRel₀ pers st lst → AStateInv pers st →
    arena.expr_ops.mk_app_n pers st f args = ok o →
    Sim₀ absEIdx pers lst o
      (Arena.mkAppN (absEIdx f) (absEIdxList args))
  -- The fields below are round 5's (task #97-P5-Core round 5): every other
  -- `arena::expr_ops` walk the six bodies call, at the lockstep shape of its
  -- `Refine2/ExprOps/*.lean` lemma with the `EResolves`/`StoreWF` premises and
  -- the `Ext` conclusion dropped.
  /-- `mk_app_n_from_refines`. -/
  mkAppNFrom : ∀ {st lst} {f : arena.handle.EIdx}
    {args : alloc.vec.Vec arena.handle.EIdx} {i : Std.Usize} {o},
    AStateRel₀ pers st lst → AStateInv pers st →
    arena.expr_ops.mk_app_n_from pers st f args i = ok o →
    Sim₀ absEIdx pers lst o (mkAppNFrom (absEIdx f) (absEIdxArr args) (absSz i))
  /-- `instantiate1_fast_refines`. -/
  instantiate1Fast : ∀ {st lst} {fuel : Std.U64} {e v : arena.handle.EIdx}
    {d : Std.U64} {o},
    AStateRel₀ pers st lst → AStateInv pers st →
    arena.expr_ops.instantiate1_fast pers st fuel e v d = ok o →
    Sim₀ absEIdx pers lst o
      (instantiate1Fast (absU fuel) (absEIdx e) (absEIdx v) (absU d))
  /-- `instantiate_list_fast_refines`. -/
  instantiateListFast : ∀ {st lst} {fuel : Std.U64} {e : arena.handle.EIdx}
    {vs : alloc.vec.Vec arena.handle.EIdx} {d : Std.U64} {o},
    AStateRel₀ pers st lst → AStateInv pers st →
    arena.expr_ops.instantiate_list_fast pers st fuel e vs d = ok o →
    Sim₀ absEIdx pers lst o
      (instantiateListFast (absU fuel) (absEIdx e) (absEIdxArr vs) (absU d))
  /-- `abstract1_fast_refines`. -/
  abstract1Fast : ∀ {st lst} {fuel : Std.U64} {e : arena.handle.EIdx}
    {d k : Std.U64} {o},
    AStateRel₀ pers st lst → AStateInv pers st →
    arena.expr_ops.abstract1_fast pers st fuel e d k = ok o →
    Sim₀ absEIdx pers lst o
      (abstract1Fast (absU fuel) (absEIdx e) (absU d) (absU k))
  /-- `abstract_range_fast_refines` (its walk `abstract_range_go` is on task
  #97-T2-AUDIT's D1 list: TRUE once the `ExprOps` lane makes it tag-first). -/
  abstractRangeFast : ∀ {st lst} {fuel : Std.U64} {e : arena.handle.EIdx}
    {d k c : Std.U64} {o},
    AStateRel₀ pers st lst → AStateInv pers st →
    arena.expr_ops.abstract_range_fast pers st fuel e d k c = ok o →
    Sim₀ absEIdx pers lst o
      (abstractRangeFast (absU fuel) (absEIdx e) (absU d) (absU k) (absU c))
  /-- `inst_spine_refines`. -/
  instSpine : ∀ {st lst} {fuel : Std.U64} {args : alloc.vec.Vec arena.handle.EIdx}
    {t : Std.U64} {e : arena.handle.EIdx} {o},
    AStateRel₀ pers st lst → AStateInv pers st →
    arena.expr_ops.inst_spine pers st fuel args t e = ok o →
    Sim₀ absEIdx pers lst o
      (instSpine (absU fuel) (absEIdxList args) (absU t) (absEIdx e))
  /-- `intern_rebuilt_app_refines`. -/
  internRebuiltApp : ∀ {st lst} {h : arena.handle.EIdx} {same : Bool}
    {f a : arena.handle.EIdx} {o},
    AStateRel₀ pers st lst → AStateInv pers st →
    arena.expr_ops.intern_rebuilt_app pers st h same f a = ok o →
    Sim₀ absEIdx pers lst o
      (internRebuiltApp (absEIdx h) same (absEIdx f) (absEIdx a))
  /-- `bvar_b_refines`. -/
  bvarB : ∀ {st lst} {fuel : Std.U64} {e : arena.handle.EIdx} {o},
    AStateRel₀ pers st lst → AStateInv pers st →
    arena.expr_ops.bvar_b pers st fuel e = ok o →
    Sim₀ absU pers lst o (bvarB (absU fuel) (absEIdx e))
  /-- `has_fvar_fast_refines`. -/
  hasFvarFast : ∀ {st lst} {fuel : Std.U64} {e : arena.handle.EIdx} {o},
    AStateRel₀ pers st lst → AStateInv pers st →
    arena.expr_ops.has_fvar_fast pers st fuel e = ok o →
    Sim₀ id pers lst o (hasFvarFast (absU fuel) (absEIdx e))
  /-- `loose_bvars_bounded_fast_refines`. -/
  looseBVarsBoundedFast : ∀ {st lst} {fuel k : Std.U64} {e : arena.handle.EIdx} {o},
    AStateRel₀ pers st lst → AStateInv pers st →
    arena.expr_ops.loose_bvars_bounded_fast pers st fuel k e = ok o →
    Sim₀ id pers lst o (looseBVarsBoundedFast (absU fuel) (absU k) (absEIdx e))
  /-- `pi_result_refines`. -/
  piResult : ∀ {st lst} {fuel : Std.U64} {h : arena.handle.EIdx} {o},
    AStateRel₀ pers st lst → AStateInv pers st →
    arena.expr_ops.pi_result pers st fuel h = ok o →
    AOut₀ absEIdx pers o st ((piResult (absU fuel) (absEIdx h)).run lst)
  /-- `strip_pis_refines`. -/
  stripPis : ∀ {st lst} {k : Std.U64} {h : arena.handle.EIdx} {o},
    AStateRel₀ pers st lst → AStateInv pers st →
    arena.expr_ops.strip_pis pers st k h = ok o →
    AOut₀ ExprOps.absStrip pers o st ((stripPis (absU k) (absEIdx h)).run lst)
  /-- `wscoped_b_fast_refines`. -/
  wscopedBFast : ∀ {st lst} {fuel d : Std.U64} {h : arena.handle.EIdx} {o},
    AStateRel₀ pers st lst → AStateInv pers st →
    arena.expr_ops.wscoped_b_fast pers st fuel d h = ok o →
    AOut₀ id pers o st ((wscopedBFast (absU fuel) (absU d) (absEIdx h)).run lst)
  /-- `leaf_guard_refines`. -/
  leafGuard : ∀ {st lst} {fuel : Std.U64} {fab base : arena.handle.EIdx} {o},
    AStateRel₀ pers st lst → AStateInv pers st →
    arena.expr_ops.leaf_guard pers st fuel fab base = ok o →
    AOut₀ id pers o st ((leafGuard (absU fuel) (absEIdx fab) (absEIdx base)).run lst)
  -- `arena::prop_read`'s four entries (no `Refine2` lemma yet; every walk
  -- under them is on task #97-T2-AUDIT's D1 list, so these are TRUE once that
  -- lane makes `Arena/PropRead.lean` tag-first).
  proofPW : ∀ {st lst fe lfe} {fuel : Std.U64} {a : arena.handle.EIdx} {o},
    AStateRel₀ pers st lst → AStateInv pers st → CoreCtx pers fe lfe →
    arena.prop_read.proof_pw pers st fe fuel a = ok o →
    Sim₀ ExprOps.absPwOpt pers lst o (proofPW lfe (absU fuel) (absEIdx a))
  typeSortPW : ∀ {st lst fe lfe} {fuel : Std.U64} {t : arena.handle.EIdx} {o},
    AStateRel₀ pers st lst → AStateInv pers st → CoreCtx pers fe lfe →
    arena.prop_read.type_sort_pw pers st fe fuel t = ok o →
    Sim₀ ExprOps.absPwOpt pers lst o (typeSortPW lfe (absU fuel) (absEIdx t))
  isProofFast : ∀ {st lst fe lfe} {fuel : Std.U64} {a : arena.handle.EIdx} {o},
    AStateRel₀ pers st lst → AStateInv pers st → CoreCtx pers fe lfe →
    arena.prop_read.is_proof_fast pers st fe fuel a = ok o →
    Sim₀ id pers lst o (isProofFast lfe (absU fuel) (absEIdx a))
  notProofFast : ∀ {st lst fe lfe} {fuel : Std.U64} {a : arena.handle.EIdx} {o},
    AStateRel₀ pers st lst → AStateInv pers st → CoreCtx pers fe lfe →
    arena.prop_read.not_proof_fast pers st fe fuel a = ok o →
    Sim₀ id pers lst o (notProofFast lfe (absU fuel) (absEIdx a))

section Axioms

/-- info: 'ConRon.Refine2.ifenv_find_abs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ifenv_find_abs

/-- info: 'ConRon.Refine2.LsStore_viewLen_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms LsStore_viewLen_eq

/-- info: 'ConRon.Refine2.nidx_vec_dup_val' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms nidx_vec_dup_val

/-- info: 'ConRon.Refine2.core_walk_fuel_abs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms core_walk_fuel_abs

end Axioms

end ConRon.Refine2
