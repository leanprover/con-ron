/-
# `ConRon.Refine2.Core.Bracket` — the per-declaration bracket, for Theorem 2

**Task #97-P5-Bracket** (DESIGN.md §8.2).  `arena::core::{flush_caches,
enter_scratch, drop_scratch}` against `Arena/Core.lean`'s `flushCaches` /
`enterScratch` / `dropScratch`, and the ONE composite lemma the checker tier's
three bracketed steps — `check_decl_step`, `install_step` (the install fold's,
`annot_step` before task #119), `check_pending` —
consume.

## Why this is one bracket lemma and not three `SimS`s

`Refine2/Shape.lean`'s module note lists the three primitives under `SimS`,
the total state-threading shape.  **`drop_scratch` cannot be a `SimS`**, and
neither can `enter_scratch`: `SimS` demands `Ext lst.store lst'.store` —
denotation preservation — and both ends of the bracket *un-decode* handles.
`enterScratch` replaces the scratch tier by the empty one, so a handle that
decoded through a live scratch tier stops decoding; `dropScratch` does the
same and turns the flag off as well.

What IS true is the bracket as a whole, and the side condition is the one
sentence of DESIGN §8.3's tier discipline:

> a bracket is entered at a declaration BOUNDARY — a store whose scratch tier
> is closed — and it leaves one behind.

`ScratchClosed st` below is that boundary, spelled as *`dropScratch` is a
fixpoint of the store*; `ext_bracket` is the lemma, and the shape is

    ScratchClosed a → StoreWF b → Ext a.enableScratch b → Ext a b.dropScratch

— the `Ext` the bracketed step owes, produced from the `Ext` its BODY
delivers.  `Ext` alone does not compose across the drop and cannot: a
persistent node whose child is a scratch handle denotes before the drop and
not after, and only the tier discipline rules that out.  That is why
`StoreWF b` — **the TWIN store's well-formedness, Theorem 1's invariant** —
is a hypothesis here.  Task #97-P5-Bracket's §1 in DESIGN.md is the finding
that goes with it; in one line: *Theorem 2's `Ext` conjunct is not a free
rider at the bracket, and the three bracketed statements are false without
this hypothesis.*

## What each primitive really claims

| primitive | relation and invariant | `Ext` |
|---|---|---|
| `flush_caches` | transported, caches empty on both sides | `Ext.refl` — the store is untouched |
| `enter_scratch` | transported, memos and scratch tier empty on both sides | only `Ext a a.enableScratch`, and only at a CLOSED `a` |
| `drop_scratch` | transported, caches and scratch tier empty on both sides | **none** — this is the un-decoding step |

So the three lemmas below hand back the twin's post-state EXPLICITLY rather
than existentially (`SimS` quantifies it), because the bracket has to name it
to chain the three store facts across it.

**Superseded (task #97-T2-LOCKSTEP).**  The paragraphs above describe the old
shape, where Theorem 2 carried `Ext`.  Theorem 2 is lockstep now: the three
primitives are the plain `SimS₀` lemmas at the end of this file, and
`ScratchClosed`/`ext_bracket` remain only as twin-store facts.
-/
import ConRon.Refine2.Specs
import ConRon.Arena.Core
import ConRon.Arena.WFProofs

open Aeneas Aeneas.Std Result
open ConRon.Generated

attribute [-grind] U32.bv_eq_imp_eq UScalar.val_eq_imp

namespace ConRon.Refine2

open ConRon.Arena
open ConRon.Refine.HashMap2 (Inv KeysOk RelOn toFun sl_v)

/-! ## The tier reset, once

`arena::store::Tbl::reset` is `rows := Vec::new()` and `cons := reset_map`, so
a reset table is the twin's `Tbl.empty` at every clause of `TblRel` and
`TblInv`: two `rfl`s for the node and derived columns,
`Refine/ConsMap.lean`'s `clear_fit_spec` and `RelOn_empty` / `KeysOk_of_nil`
for the cons table,
and a vacuous `nodesP`.  Once here, twenty times below. -/

theorem tbl_reset_inv {A I D : Type} [DecidableEq A] [hCH : arena.cons_map.ConsHandle I]
    {P P0 : A → Prop}
    {hA : ron.hashmap.Hashable A} {eq2 : ron.hashmap.Eq2 A}
    {dupA : ron.hashmap.Dup A} {dupI : ron.hashmap.Dup I}
    {dupD : ron.hashmap.Dup D} {derDef : arena.store.DerDefault D}
    {rt rt' : arena.store.Tbl A I D} (hinv : TblInv hA P0 rt)
    (h : arena.store.Tbl.reset hA eq2 dupA dupI hCH dupD derDef rt = ok rt') :
    TblInv hA P rt' := by
  rw [arena.store.Tbl.reset] at h
  obtain ⟨hm, hhm, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
  have hst : rt' = ⟨alloc.vec.Vec.new (A × D), hm⟩ := (Result.ok_injective h).symm
  subst hst
  obtain ⟨hinv', hnil, -, hk⟩ :=
    ConRon.Refine.ConsMap.clear_fit_spec rt.rows hinv.inv hinv.kinv hhm _
  exact ⟨hinv', ConRon.Refine.HashMap2.KeysOk_of_nil hnil, hk, by simp⟩

theorem tbl_reset_rel {A I D α ι δ ω : Type} [DecidableEq A] [BEq α] [Hashable α]
    [hCH : arena.cons_map.ConsHandle I]
    {P P0 : A → Prop} {absA : A → α} {absI : I → ι} {absD : D → δ} {obsD : δ → ω}
    {hA : ron.hashmap.Hashable A} {eq2 : ron.hashmap.Eq2 A}
    {dupA : ron.hashmap.Dup A} {dupI : ron.hashmap.Dup I}
    {dupD : ron.hashmap.Dup D} {derDef : arena.store.DerDefault D}
    {rt rt' : arena.store.Tbl A I D} (hinv : TblInv hA P0 rt)
    (h : arena.store.Tbl.reset hA eq2 dupA dupI hCH dupD derDef rt = ok rt') :
    TblRel P absA absI absD obsD rt' Tbl.empty := by
  rw [arena.store.Tbl.reset] at h
  obtain ⟨hm, hhm, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
  have hst : rt' = ⟨alloc.vec.Vec.new (A × D), hm⟩ := (Result.ok_injective h).symm
  subst hst
  obtain ⟨-, -, hnone, -⟩ :=
    ConRon.Refine.ConsMap.clear_fit_spec rt.rows hinv.inv hinv.kinv hhm _
  exact ⟨rfl, rfl, ConRon.Refine.HashMap2.RelOn_empty hnone⟩

/-! ## The four tiers reset

`ETables::reset` and its three siblings are `Tbl::reset` at each constructor,
so each is `tbl_reset` per field and a record instance — the shape
`Refine2/Specs.lean`'s memo writes already use, and the reason the relations
are RECORDS. -/

theorem ntables_reset {rt rt' : arena.store.NTables}
    (hinv : NTablesInv rt) (h : arena.store.NTables.reset rt = ok rt') :
    NTablesRel rt' NTables.empty ∧ NTablesInv rt' := by
  rw [arena.store.NTables.reset] at h
  obtain ⟨t0, e0, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
  obtain ⟨t1, e1, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
  obtain ⟨t2, e2, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
  have hst : rt' = ⟨t0, t1, t2⟩ :=
    (Result.ok_injective h).symm
  subst hst
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
  exacts [tbl_reset_rel hinv.anons e0,
    tbl_reset_rel hinv.strs e1,
    tbl_reset_rel hinv.nums e2,
    tbl_reset_inv hinv.anons e0,
    tbl_reset_inv hinv.strs e1,
    tbl_reset_inv hinv.nums e2]

theorem ltables_reset {rt rt' : arena.store.LTables}
    (hinv : LTablesInv rt) (h : arena.store.LTables.reset rt = ok rt') :
    LTablesRel rt' LTables.empty ∧ LTablesInv rt' := by
  rw [arena.store.LTables.reset] at h
  obtain ⟨t0, e0, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
  obtain ⟨t1, e1, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
  obtain ⟨t2, e2, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
  obtain ⟨t3, e3, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
  obtain ⟨t4, e4, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
  have hst : rt' = ⟨t0, t1, t2, t3, t4⟩ :=
    (Result.ok_injective h).symm
  subst hst
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩⟩
  exacts [tbl_reset_rel hinv.zeros e0,
    tbl_reset_rel hinv.succs e1,
    tbl_reset_rel hinv.maxs e2,
    tbl_reset_rel hinv.imaxs e3,
    tbl_reset_rel hinv.params e4,
    tbl_reset_inv hinv.zeros e0,
    tbl_reset_inv hinv.succs e1,
    tbl_reset_inv hinv.maxs e2,
    tbl_reset_inv hinv.imaxs e3,
    tbl_reset_inv hinv.params e4]

theorem lstables_reset {rt rt' : arena.store.LsTables}
    (hinv : LsTablesInv rt) (h : arena.store.LsTables.reset rt = ok rt') :
    LsTablesRel rt' LsTables.empty ∧ LsTablesInv rt' := by
  rw [arena.store.LsTables.reset] at h
  obtain ⟨t0, e0, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
  have hst : rt' = ⟨t0⟩ :=
    (Result.ok_injective h).symm
  subst hst
  refine ⟨⟨?_⟩, ⟨?_⟩⟩
  exacts [tbl_reset_rel hinv.lists e0,
    tbl_reset_inv hinv.lists e0]

theorem etables_reset {rt rt' : arena.store.ETables}
    (hinv : ETablesInv rt) (h : arena.store.ETables.reset rt = ok rt') :
    ETablesRel rt' ETables.empty ∧ ETablesInv rt' := by
  rw [arena.store.ETables.reset] at h
  obtain ⟨t0, e0, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
  obtain ⟨t1, e1, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
  obtain ⟨t2, e2, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
  obtain ⟨t3, e3, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
  obtain ⟨t4, e4, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
  obtain ⟨t5, e5, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
  obtain ⟨t6, e6, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
  obtain ⟨t7, e7, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
  obtain ⟨t8, e8, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
  obtain ⟨t9, e9, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
  have hst : rt' = ⟨t0, t1, t2, t3, t4, t5, t6, t7, t8, t9⟩ :=
    (Result.ok_injective h).symm
  subst hst
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  exacts [tbl_reset_rel hinv.bvars e0,
    tbl_reset_rel hinv.fvars e1,
    tbl_reset_rel hinv.sorts e2,
    tbl_reset_rel hinv.consts e3,
    tbl_reset_rel hinv.apps e4,
    tbl_reset_rel hinv.lams e5,
    tbl_reset_rel hinv.foralls e6,
    tbl_reset_rel hinv.lets e7,
    tbl_reset_rel hinv.lits e8,
    tbl_reset_rel hinv.projs e9,
    tbl_reset_inv hinv.bvars e0,
    tbl_reset_inv hinv.fvars e1,
    tbl_reset_inv hinv.sorts e2,
    tbl_reset_inv hinv.consts e3,
    tbl_reset_inv hinv.apps e4,
    tbl_reset_inv hinv.lams e5,
    tbl_reset_inv hinv.foralls e6,
    tbl_reset_inv hinv.lets e7,
    tbl_reset_inv hinv.lits e8,
    tbl_reset_inv hinv.projs e9]


/-! ## The two store states (task #98-FREEZE)

A Rust store is OWNED (scratch off, read through the empty stand-in tier,
which is not `frozen`: the parse, the setup, the index build) or FROZEN
(scratch on, its persistent tables moved into a `frozen` `PersTier` that every
read of it goes through: a check-phase worker for its whole life).
`clear_scratch` empties the scratch tiers and touches nothing else, and both
halves of a job's bracket are it.  The twin has one store and no tier: its
`enableScratch`/`dropScratch` are the scratch halves alone. -/

/-- `ifenv_layer(0, 0, false, false)`: the empty environment layer of every tier that
holds no frozen base. -/
def layer00 : arena.env.IFEnv :=
  { env := { consts := alloc.vec.Vec.new _, tables := alloc.vec.Vec.new _ },
    idx := { num_entries := 0#usize, max_load := 0#usize, epoch := 1#u32, fit_hw := 0#usize,
             slots := alloc.vec.Vec.new _ },
    tbls := { num_entries := 0#usize, max_load := 0#usize, epoch := 1#u32, fit_hw := 0#usize,
              slots := alloc.vec.Vec.new _ },
    base_below := 0#u64, base_below_rec := 0#u64, «nat_lit» := false, str_lit := false }

/-- `stream_index_empty()`: the empty stream index, the environment of every tier
that holds no frozen index. -/
def ixEmpty : arena.stream_index.IStreamIndex :=
  { consts := alloc.vec.Vec.new _,
    idx := { num_entries := 0#usize, max_load := 0#usize, epoch := 1#u32, fit_hw := 0#usize,
             slots := alloc.vec.Vec.new _ },
    tables := alloc.vec.Vec.new _,
    tbls := { num_entries := 0#usize, max_load := 0#usize, epoch := 1#u32, fit_hw := 0#usize,
              slots := alloc.vec.Vec.new _ },
    firsts := alloc.vec.Vec.new _, next := 0#u64, lits := alloc.vec.Vec.new _,
    nat_from := none, str_from := none }

theorem stream_index_empty_eq : arena.stream_index.stream_index_empty = ok ixEmpty := by
  simp only [arena.stream_index.stream_index_empty, ron.hashmap2.HashMap2.new, bind_ok]
  rfl

theorem nstore_freeze_eq {rs : arena.store.NStore} {t rs'}
    (h : arena.store.NStore.freeze rs = ok (t, rs')) :
    ∃ e s, arena.store.NTables.reset rs.scr = ok s ∧ t = rs.pers ∧
      rs' = { pers := e, scr := s, scratch_on := true } := by
  rw [arena.store.NStore.freeze] at h
  obtain ⟨e, -, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
  simp only [core.mem.replace] at h
  obtain ⟨s, hs, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
  have h' := Result.ok_injective h
  simp only [Prod.mk.injEq] at h'
  exact ⟨e, s, hs, h'.1.symm, h'.2.symm⟩

theorem lstore_freeze_eq {rs : arena.store.LStore} {t rs'}
    (h : arena.store.LStore.freeze rs = ok (t, rs')) :
    ∃ e s, arena.store.LTables.reset rs.scr = ok s ∧ t = rs.pers ∧
      rs' = { rs with pers := e, scr := s, scratch_on := true } := by
  rw [arena.store.LStore.freeze] at h
  obtain ⟨e, -, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
  simp only [core.mem.replace] at h
  obtain ⟨s, hs, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
  have h' := Result.ok_injective h
  simp only [Prod.mk.injEq] at h'
  exact ⟨e, s, hs, h'.1.symm, h'.2.symm⟩

theorem lsstore_freeze_eq {rs : arena.store.LsStore} {t rs'}
    (h : arena.store.LsStore.freeze rs = ok (t, rs')) :
    ∃ e s, arena.store.LsTables.reset rs.scr = ok s ∧ t = rs.pers ∧
      rs' = { rs with pers := e, scr := s, scratch_on := true } := by
  rw [arena.store.LsStore.freeze] at h
  obtain ⟨e, -, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
  simp only [core.mem.replace] at h
  obtain ⟨s, hs, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
  have h' := Result.ok_injective h
  simp only [Prod.mk.injEq] at h'
  exact ⟨e, s, hs, h'.1.symm, h'.2.symm⟩

/-- **`EStore::clear_scratch`**: the four scratch tiers emptied, the flags and
the persistent arm untouched — so, through the same tier, the store is related
to ANY twin store with the same persistent tables whose scratch tier is empty
and whose flags are the port's.  Both the record bracket's halves are this
lemma: opening against the twin's `enableScratch`, closing against its
`dropScratch` read with its scratch tier re-opened. -/
theorem estore_clear {tier} {rs : arena.store.EStore} {ls ls' : EStore} {rs'}
    (hrel : StoreRel tier rs ls) (hinv : StoreInv tier rs)
    (hpN : ls'.lss.ls.ns.pers = ls.lss.ls.ns.pers) (hpL : ls'.lss.ls.pers = ls.lss.ls.pers)
    (hpLs : ls'.lss.pers = ls.lss.pers) (hpE : ls'.pers = ls.pers)
    (hsN : ls'.lss.ls.ns.scr = NTables.empty) (hsL : ls'.lss.ls.scr = LTables.empty)
    (hsLs : ls'.lss.scr = LsTables.empty) (hsE : ls'.scr = ETables.empty)
    (hoN : ls'.lss.ls.ns.scratchOn = rs.lss.ls.ns.scratch_on)
    (hoL : ls'.lss.ls.scratchOn = rs.lss.ls.scratch_on)
    (hoLs : ls'.lss.scratchOn = rs.lss.scratch_on) (hoE : ls'.scratchOn = rs.scratch_on)
    (h : arena.store.EStore.clear_scratch rs = ok rs') :
    StoreRel tier rs' ls' ∧ StoreInv tier rs' := by
  rw [arena.store.EStore.clear_scratch] at h
  obtain ⟨n, hn, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
  obtain ⟨l, hl, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
  obtain ⟨lt, hls, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
  obtain ⟨es, hes, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
  obtain rfl := (Result.ok_injective h).symm
  rw [arena.store.NStore.clear_scratch] at hn
  obtain ⟨ns, hns, hn⟩ := ConRon.Refine.bind_eq_ok_iff.mp hn
  obtain rfl := (Result.ok_injective hn).symm
  rw [arena.store.LStore.clear_scratch] at hl
  obtain ⟨lsc, hlsc, hl⟩ := ConRon.Refine.bind_eq_ok_iff.mp hl
  obtain rfl := (Result.ok_injective hl).symm
  rw [arena.store.LsStore.clear_scratch] at hls
  obtain ⟨lssc, hlssc, hls⟩ := ConRon.Refine.bind_eq_ok_iff.mp hls
  obtain rfl := (Result.ok_injective hls).symm
  obtain ⟨rN, iN⟩ := ntables_reset hinv.lss.lvl.ns.scrt hns
  obtain ⟨rL, iL⟩ := ltables_reset hinv.lss.lvl.scrt hlsc
  obtain ⟨rLs, iLs⟩ := lstables_reset hinv.lss.scrt hlssc
  obtain ⟨rE, iE⟩ := etables_reset hinv.scrt hes
  refine ⟨⟨⟨⟨⟨?_, ?_, hoN⟩, ?_, ?_, hoL⟩, ?_, ?_, hoLs⟩, ?_, ?_, hoE⟩,
    ⟨⟨⟨⟨hinv.lss.lvl.ns.perst, iN, hinv.lss.lvl.ns.frz⟩, hinv.lss.lvl.perst, iL,
      hinv.lss.lvl.frz⟩, hinv.lss.perst, iLs, hinv.lss.frz⟩, hinv.perst, iE, hinv.frz⟩⟩
  · rw [hpN]; exact hrel.lss.lvl.ns.perst
  · rw [hsN]; exact rN
  · rw [hpL]; exact hrel.lss.lvl.perst
  · rw [hsL]; exact rL
  · rw [hpLs]; exact hrel.lss.perst
  · rw [hsLs]; exact rLs
  · rw [hpE]; exact hrel.perst
  · rw [hsE]; exact rE

/-! ## The per-call memos and the per-declaration caches, reset

`arena::core_state::reset_map` is `HashMap2::clear_fit` (task #97-P6-1: the
bucket array is kept, the entries are not), so a reset table is `∅` for
`RelOn`, keeps `Inv` and has an empty slot list — the third is what the three
readback memos' value-well-formedness clauses of `CachesInv` need, and it is
why this is not simply `Refine2/Specs.lean`'s `memo_clear_step`. -/

theorem reset_map_rel {K K' V V' : Type} [DecidableEq K] [BEq K'] [Hashable K']
    {HashableInst : ron.hashmap.Hashable K} {m m' : ron.hashmap2.HashMap2 K V}
    {absK : K → K'} {absV : V → V'} (hinv : Inv HashableInst m)
    (h : arena.core_state.reset_map m = ok m') :
    RelOn (fun _ => True) m' (∅ : _root_.Std.HashMap K' V') absK absV := by
  rw [arena.core_state.reset_map] at h
  exact ConRon.Refine.HashMap2.RelOn_empty
    (ConRon.Refine.HashMap2.clear_fit_refines hinv h).2.2

theorem reset_map_inv {K V : Type} [DecidableEq K]
    {HashableInst : ron.hashmap.Hashable K} {m m' : ron.hashmap2.HashMap2 K V}
    (hinv : Inv HashableInst m) (h : arena.core_state.reset_map m = ok m') :
    Inv HashableInst m' := by
  rw [arena.core_state.reset_map] at h
  exact (ConRon.Refine.HashMap2.clear_fit_refines hinv h).1

theorem reset_map_nil {K V : Type} [DecidableEq K]
    {HashableInst : ron.hashmap.Hashable K} {m m' : ron.hashmap2.HashMap2 K V}
    (hinv : Inv HashableInst m) (h : arena.core_state.reset_map m = ok m') :
    sl_v m' = [] := by
  rw [arena.core_state.reset_map] at h
  exact (ConRon.Refine.HashMap2.clear_fit_refines hinv h).2.1

/-- `arena::core_state::LoopState::reset`: every table emptied. -/
theorem loop_state_reset {rl rl' : arena.core_state.LoopState} (hinv : LoopStateInv rl)
    (h : arena.core_state.LoopState.reset rl = ok rl') :
    LoopStateRel rl' ILoopState.empty ∧ LoopStateInv rl' := by
  rw [arena.core_state.LoopState.reset] at h
  obtain ⟨t0, e0, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
  obtain ⟨t1, e1, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
  obtain ⟨t2, e2, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
  obtain ⟨t3, e3, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
  obtain ⟨t4, e4, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
  obtain ⟨t5, e5, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
  obtain ⟨t6, e6, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
  obtain ⟨t7, e7, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
  obtain ⟨t8, e8, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
  obtain ⟨t9, e9, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
  obtain ⟨t10, e10, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
  obtain ⟨t11, e11, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
  obtain ⟨t12, e12, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
  obtain rfl := (Result.ok_injective h).symm
  exact ⟨⟨reset_map_rel hinv.hyps e0, rfl, rfl,
      reset_map_rel hinv.specIx e1,
      reset_map_rel hinv.projIx e2,
      reset_map_rel hinv.markIx e3,
      reset_map_rel hinv.markC e4,
      reset_map_rel hinv.ruleC e5,
      reset_map_rel hinv.fired e6,
      reset_map_rel hinv.coreC e7,
      reset_map_rel hinv.whnfC e8,
      reset_map_rel hinv.openCoreC e9,
      reset_map_rel hinv.openWhnfC e10, rfl,
      reset_map_rel hinv.outC e11,
      reset_map_rel hinv.inC e12⟩,
    ⟨reset_map_inv hinv.hyps e0,
      reset_map_inv hinv.specIx e1,
      reset_map_inv hinv.projIx e2,
      reset_map_inv hinv.markIx e3,
      reset_map_inv hinv.markC e4,
      reset_map_inv hinv.ruleC e5,
      reset_map_inv hinv.fired e6,
      reset_map_inv hinv.coreC e7,
      reset_map_inv hinv.whnfC e8,
      reset_map_inv hinv.openCoreC e9,
      reset_map_inv hinv.openWhnfC e10,
      reset_map_inv hinv.outC e11,
      reset_map_inv hinv.inC e12⟩⟩

theorem mode_memos_reset {rm rm' : arena.core_state.ModeMemos} (hinv : ModeMemosInv rm)
    (h : arena.core_state.ModeMemos.reset rm = ok rm') :
    ModeMemosRel rm' ModeMemos.empty ∧ ModeMemosInv rm' := by
  rw [arena.core_state.ModeMemos.reset] at h
  obtain ⟨t0, e0, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
  obtain ⟨t1, e1, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
  obtain ⟨t2, e2, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
  obtain ⟨t3, e3, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
  obtain ⟨t4, e4, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
  obtain ⟨t5, e5, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
  obtain ⟨t6, e6, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
  obtain rfl := (Result.ok_injective h).symm
  obtain ⟨r6, i6⟩ := loop_state_reset hinv.loops e6
  exact ⟨⟨reset_map_rel hinv.whnfCoreC e0, reset_map_rel hinv.whnfCoreCheapC e1,
      reset_map_rel hinv.whnfC e2, reset_map_rel hinv.inferC e3,
      reset_map_rel hinv.inferIOC e4, reset_map_rel hinv.defeqC e5, r6⟩,
    ⟨reset_map_inv hinv.whnfCoreC e0, reset_map_inv hinv.whnfCoreCheapC e1,
      reset_map_inv hinv.whnfC e2, reset_map_inv hinv.inferC e3,
      reset_map_inv hinv.inferIOC e4, reset_map_inv hinv.defeqC e5, i6⟩⟩

theorem caches_reset {rm rm' : arena.core_state.Caches} (hinv : CachesInv rm)
    (h : arena.core_state.Caches.reset rm = ok rm') :
    CachesRel rm' Caches.empty ∧ CachesInv rm' := by
  rw [arena.core_state.Caches.reset] at h
  obtain ⟨t0, e0, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
  obtain ⟨t1, e1, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
  obtain ⟨t2, e2, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
  obtain ⟨t3, e3, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
  obtain ⟨t4, e4, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
  obtain ⟨t5, e5, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
  obtain ⟨t6, e6, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
  obtain ⟨t7, e7, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
  obtain ⟨t8, e8, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
  obtain ⟨t9, e9, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
  obtain ⟨t10, e10, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
  obtain ⟨t11, e11, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
  obtain ⟨t12, e12, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
  obtain ⟨t13, e13, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
  obtain ⟨t14, e14, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
  obtain ⟨t15, e15, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
  obtain ⟨t16, e16, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
  obtain rfl := (Result.ok_injective h).symm
  obtain ⟨r16, i16⟩ := loop_state_reset hinv.loops e16
  obtain ⟨r15, i15⟩ := mode_memos_reset hinv.eagerMemos e15
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, r15, r16⟩,
    ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, i15, i16⟩⟩
  exacts [reset_map_rel hinv.whnfCoreC e0,
    reset_map_rel hinv.whnfCoreCheapC e1,
    reset_map_rel hinv.whnfC e2,
    reset_map_rel hinv.inferC e3,
    reset_map_rel hinv.inferIOC e4,
    reset_map_rel hinv.defeqC e5,
    reset_map_rel hinv.lvlEqC e6,
    reset_map_rel hinv.lvlsEqC e7,
    reset_map_rel hinv.constTyC e8,
    reset_map_rel hinv.constValC e9,
    reset_map_rel hinv.constBodyC e10,
    reset_map_rel hinv.ruleBodyC e11,
    reset_map_rel hinv.readLC e12,
    reset_map_rel hinv.readNC e13,
    reset_map_rel hinv.readLsC e14,
    reset_map_inv hinv.whnfCoreC e0,
    reset_map_inv hinv.whnfCoreCheapC e1,
    reset_map_inv hinv.whnfC e2,
    reset_map_inv hinv.inferC e3,
    reset_map_inv hinv.inferIOC e4,
    reset_map_inv hinv.defeqC e5,
    reset_map_inv hinv.lvlEqC e6,
    reset_map_inv hinv.lvlsEqC e7,
    reset_map_inv hinv.constTyC e8,
    reset_map_inv hinv.constValC e9,
    reset_map_inv hinv.constBodyC e10,
    reset_map_inv hinv.ruleBodyC e11,
    reset_map_inv hinv.readLC e12,
    reset_map_inv hinv.readNC e13,
    reset_map_inv hinv.readLsC e14,
    by intro p hp; rw [reset_map_nil hinv.readLC e12] at hp; simp at hp,
    by intro p hp; rw [reset_map_nil hinv.readNC e13] at hp; simp at hp,
    by intro p hp; rw [reset_map_nil hinv.readLsC e14] at hp; simp at hp]

theorem memos_reset {rm rm' : arena.monad.Memos} (hinv : MemosInv rm)
    (h : arena.monad.Memos.reset rm = ok rm') :
    MemosRel rm' Memos.empty ∧ MemosInv rm' := by
  rw [arena.monad.Memos.reset] at h
  obtain ⟨t0, e0, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
  obtain ⟨t1, e1, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
  obtain ⟨t2, e2, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
  obtain ⟨t3, e3, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
  obtain ⟨t4, e4, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
  obtain ⟨t5, e5, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
  obtain ⟨t6, e6, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
  obtain ⟨t7, e7, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
  obtain ⟨t8, e8, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
  obtain ⟨t9, e9, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
  have hst : rm' = { rm with
    inst1_c := t0,
    inst_l_c := t1,
    lift_c := t2,
    abs1_c := t3,
    inst1_l_c := t4,
    inst_lp_c := t5,
    bvar_b_c := t6,
    fvar_b_c := t7,
    inst_lp_l_c := t8,
    inst_lp_ls_c := t9
  } := (Result.ok_injective h).symm
  subst hst
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
    ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hinv.lpDefC, hinv.crfC, hinv.hlbiC⟩⟩
  exacts [reset_map_rel hinv.inst1C e0,
    reset_map_rel hinv.instLC e1,
    reset_map_rel hinv.liftC e2,
    reset_map_rel hinv.abs1C e3,
    reset_map_rel hinv.inst1LC e4,
    reset_map_rel hinv.instLPC e5,
    reset_map_rel hinv.bvarBC e6,
    reset_map_rel hinv.fvarBC e7,
    reset_map_rel hinv.instLPLC e8,
    reset_map_rel hinv.instLPLsC e9,
    reset_map_inv hinv.inst1C e0,
    reset_map_inv hinv.instLC e1,
    reset_map_inv hinv.liftC e2,
    reset_map_inv hinv.abs1C e3,
    reset_map_inv hinv.inst1LC e4,
    reset_map_inv hinv.instLPC e5,
    reset_map_inv hinv.bvarBC e6,
    reset_map_inv hinv.fvarBC e7,
    reset_map_inv hinv.instLPLC e8,
    reset_map_inv hinv.instLPLsC e9]


/-! ## The bracket in the lockstep shape (task #97-T2-LOCKSTEP step 1)

Theorem 2 is a lockstep refinement: the Rust and the twin run the same
operations — `flush_caches` and a job's two bracket halves — from related
states, and each is a plain `SimS₀`.  Nothing about the twin's store is
carried: `ScratchClosed`, `BrOK`, `TwinWF` and `ext_bracket` existed only to
move `Ext`/`StoreWF` across the bracket, and those are Theorem 1's
(`Arena.checkDecl_bridge` concludes `StateOK`).  The checker lane moved to
these (task #97-T2-LOCKSTEP lane Checker), and the old explicit `_refines`
statements, `BrOK`, `TwinWF` and the two halves `bracket_open` /
`bracket_close` are deleted. -/

/-- **`flush_caches` ⊑ `flushCaches`**, lockstep. -/
theorem flush_caches_sim₀ {pers st lst st'}
    (hrel : AStateRel₀ pers st lst) (hinv : AStateInv pers st)
    (hrun : arena.core.flush_caches st = ok st') :
    SimS₀ pers lst st' flushCaches := by
  rw [arena.core.flush_caches] at hrun
  obtain ⟨c, hc, hrun⟩ := ConRon.Refine.bind_eq_ok_iff.mp hrun
  have hst : st' = { st with caches := c } := (Result.ok_injective hrun).symm
  subst hst
  obtain ⟨hr, hi⟩ := caches_reset hinv.caches hc
  exact SimS₀.mk (lst' := { lst with caches := Caches.empty }) rfl
    { hrel with caches := hr } { hinv with caches := hi }

/-- **The representation clause between two phase-B records** (task
#98-FREEZE): a worker's store stays frozen with an EMPTY scratch tier between
records, where the twin's is scratch-off; the Rust state is related to the
twin state with its scratch tier re-opened.  Nothing is interned there — the
next record opens with `enter_record`/`enterScratch` — so this is the same
data in two representations, not a fact about a run. -/
def AIdle (tier : arena.store.PersTier) (st : arena.monad.AState) (lst : AState) : Prop :=
  AStateRel₀ tier st { lst with store := lst.store.enableScratch }

/-- **`enter_record` ⊑ `enterScratch`** — a phase-B record's bracket, opened
on the frozen worker. -/
theorem enter_record_sim {tier st lst st'}
    (hidle : AIdle tier st lst) (hinv : AStateInv tier st)
    (hrun : arena.core.enter_record st = ok st') :
    SimS₀ tier lst st' enterScratch := by
  rw [arena.core.enter_record] at hrun
  obtain ⟨m, hm, hrun⟩ := ConRon.Refine.bind_eq_ok_iff.mp hrun
  obtain ⟨e, he, hrun⟩ := ConRon.Refine.bind_eq_ok_iff.mp hrun
  have hst : st' = { st with store := e, memos := m } := (Result.ok_injective hrun).symm
  subst hst
  obtain ⟨hmr, hmi⟩ := memos_reset hinv.memos hm
  have hS := hidle.store
  obtain ⟨hsr, hsi⟩ := estore_clear (ls' := lst.store.enableScratch) hS hinv.store
    rfl rfl rfl rfl rfl rfl rfl rfl
    hS.lss.lvl.ns.scratchOn hS.lss.lvl.scratchOn hS.lss.scratchOn hS.scratchOn he
  exact SimS₀.mk
    (lst' := { lst with store := lst.store.enableScratch, memos := Memos.empty }) rfl
    ⟨hsr, hmr, hidle.caches, hidle.pins⟩ ⟨hsi, hmi, hinv.caches⟩

/-- **`leave_record` ⊑ `dropScratch`** — a phase-B record's bracket, closed
on the frozen worker, which stays frozen: the result is the idle clause. -/
theorem leave_record_rel {tier st lst st'}
    (hrel : AStateRel₀ tier st lst) (hinv : AStateInv tier st)
    (htf : tier.frozen = true)
    (hrun : arena.core.leave_record st = ok st') :
    ∃ lst', (dropScratch : AM Unit).run lst = .ok ((), lst') ∧ AIdle tier st' lst' ∧
      AStateInv tier st' := by
  rw [arena.core.leave_record] at hrun
  obtain ⟨s1, h1, hrun⟩ := ConRon.Refine.bind_eq_ok_iff.mp hrun
  obtain ⟨e, he, hrun⟩ := ConRon.Refine.bind_eq_ok_iff.mp hrun
  have hst : st' = { s1 with store := e } := (Result.ok_injective hrun).symm
  subst hst
  obtain ⟨lf, hf, hr1, hi1⟩ := (flush_caches_sim₀ hrel hinv h1).apply
  have hlf : lf = { lst with caches := Caches.empty } := by
    have : (flushCaches : AM Unit).run lst = .ok ((), { lst with caches := Caches.empty }) := rfl
    rw [this] at hf; cases hf; rfl
  subst hlf
  -- the worker's scratch flags are up: its reader is the frozen tier
  have hN := hi1.store.lss.lvl.ns.frz htf
  have hL := hi1.store.lss.lvl.frz htf
  have hLs := hi1.store.lss.frz htf
  have hE := hi1.store.frz htf
  obtain ⟨hsr, hsi⟩ := estore_clear (ls' := lst.store.enableScratch) hr1.store hi1.store
    rfl rfl rfl rfl rfl rfl rfl rfl hN.symm hL.symm hLs.symm hE.symm he
  refine ⟨{ lst with store := lst.store.dropScratch, caches := Caches.empty }, rfl, ?_,
    ⟨hsi, hi1.memos, hi1.caches⟩⟩
  have hdd : (lst.store.dropScratch).enableScratch = lst.store.enableScratch := rfl
  exact ⟨by rw [hdd]; exact hsr, hr1.memos, hr1.caches, hr1.pins⟩

/-! ## The axiom census -/


/-- info: 'ConRon.Refine2.flush_caches_sim₀' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms flush_caches_sim₀

/-- info: 'ConRon.Refine2.enter_record_sim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms enter_record_sim

/-- info: 'ConRon.Refine2.leave_record_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms leave_record_rel

end ConRon.Refine2
