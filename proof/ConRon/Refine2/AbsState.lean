/-
# `ConRon.Refine2.AbsState` — the rest of `AState`, and the environment

**Deliverable 1 of task #97 P5, part 3.**  `Refine2/AbsStore.lean` relates the
arena; this file relates the other three fields of `arena::monad::AState` —
the eleven-plus-two per-call `Memos`, the fourteen per-declaration `Caches`
(the readback memo among them) and the `Pins` record — and the declaration
layer `arena::env` puts over it: `IConstantVal`, `IRecRule`, `IIndCaps`,
`IProjTable`, `IProjEntry`, `IConstantInfo`, `IDeclaration`, `IEnv` and the
indexed `IFEnv`.

## Three representation differences, and where each is absorbed

1. **`Vec` against `List` or `Array`.**  `IConstantVal.level_params` is a
   `Vec<NIdx>` against the twin's `List NIdx`, `IProjTable.bodies` a
   `Vec<EIdx>` against an `Array EIdx`, `Pins.reserved` a `Vec` against a
   `List`.  One `map` each; the twin's own choice of container per field is
   con-leche's (`Arena/Env.lean` follows `ConLeche/Kernel/Env.lean` field for
   field), so there is nothing to decide here.
2. **`IEnv.consts` and `IEnv.tables` run the other way.**  The twin's are
   con-leche's newest-first `List`s and the Rust's are oldest-first `Vec`s
   (its indexes store POSITIONS into them), so the abstraction reverses — exactly as
   `RefineOld/Abs.lean`'s `absEnv` did for the `Expr`-tree checker.
3. **The Rust's maps store a SLOT where the twin's store the CONSTANT**
   (task #97-P6-5's lever 1).  A layer's index is `HashMap<NIdx, u64>`, a
   position into `env.consts`; the twin's is `HashMap NIdx IConstantInfo`.  The
   stream index (`PersTier.env`) maps a name to its counter, which is its slot
   in `consts`; the twin's base maps it to `(counter, constant)`.  The relations
   therefore compose the probe with the array read (`ownRow`, `ixRow`); the
   table maps are the same design (`ownTbl`, `ixTbl`).
4. **The base is shared**: the Rust's frozen index lives in the `PersTier` every
   worker reads, the twin's in its `IFEnv.base`; a layer carries its two bounds
   (`base_below`, `base_below_rec`) where the twin's base carries them.
-/
import ConLeche.Cached.Config
import ConRon.Refine2.Inv
import ConRon.Arena.Env
import ConRon.Arena.WFProofs

open Aeneas Aeneas.Std Result
open ConRon.Generated

attribute [-grind] U32.bv_eq_imp_eq UScalar.val_eq_imp

namespace ConRon.Refine2

open ConRon.Arena
open ConRon.Refine.HashMap (Eq2Fwd DupId)
open ConRon.Refine.HashMap2 (Inv KeysOk RelOn sl_v)

/-! ## Decidable equality of the memo and cache key types -/

noncomputable instance : DecidableEq arena.monad.EIdxNat := Classical.decEq _
noncomputable instance : DecidableEq arena.core_state.EIdxPair := Classical.decEq _
noncomputable instance : DecidableEq arena.core_state.LIdxPair := Classical.decEq _
noncomputable instance : DecidableEq arena.core_state.LsIdxPair := Classical.decEq _
noncomputable instance : DecidableEq arena.core_state.NLsKey := Classical.decEq _
noncomputable instance : DecidableEq arena.core_state.NNLsKey := Classical.decEq _
noncomputable instance : DecidableEq arena.core_state.NLsNKey := Classical.decEq _
noncomputable instance : DecidableEq arena.core_state.SpecKey := Classical.decEq _
noncomputable instance : DecidableEq arena.core_state.FiredKey := Classical.decEq _
noncomputable instance : DecidableEq arena.handle.EIdx := Classical.decEq _
noncomputable instance : DecidableEq arena.handle.NIdx := Classical.decEq _
noncomputable instance : DecidableEq arena.handle.LIdx := Classical.decEq _
noncomputable instance : DecidableEq arena.handle.LsIdx := Classical.decEq _

/-! ## The memo and cache KEYS

Every one is a record of handles and one `u64` cursor, so every abstraction
is a tuple and every `Eq2Fwd` is `grind`. -/

def absEIdxNat (k : arena.monad.EIdxNat) : EIdx × Nat := (absEIdx k.h, absU k.d)
def absEIdxPair (k : arena.core_state.EIdxPair) : EIdx × EIdx :=
  (absEIdx k.a, absEIdx k.b)
def absLIdxPair (k : arena.core_state.LIdxPair) : LIdx × LIdx :=
  (absLIdx k.a, absLIdx k.b)
def absLsIdxPair (k : arena.core_state.LsIdxPair) : LsIdx × LsIdx :=
  (absLsIdx k.a, absLsIdx k.b)
def absNLsKey (k : arena.core_state.NLsKey) : NIdx × LsIdx :=
  (absNIdx k.n, absLsIdx k.us)
def absNNLsKey (k : arena.core_state.NNLsKey) : NIdx × NIdx × LsIdx :=
  (absNIdx k.rec_name, absNIdx k.ctor, absLsIdx k.us)
def absNLsNKey (k : arena.core_state.NLsNKey) : NIdx × LsIdx × Nat :=
  (absNIdx k.n, absLsIdx k.us, absU k.j)

def absSpecKey (k : arena.core_state.SpecKey) : Nat × NIdx × Nat :=
  (absU k.i, absNIdx k.n, absU k.j)
def absFiredKey (k : arena.core_state.FiredKey) : Nat × NIdx := (absU k.i, absNIdx k.n)

attribute [simp] absEIdxNat absEIdxPair absLIdxPair absLsIdxPair absNLsKey
  absNNLsKey absNLsNKey absSpecKey absFiredKey

theorem eidxNat_eq2 :
    Eq2Fwd arena.monad.EIdxNat.Insts.Con_ron_coreRonHashmapEq2
      (fun _ : arena.monad.EIdxNat => True) := by
  apply eq2Fwd_of_iff
  intro a b c _ _ h
  obtain ⟨⟨w⟩, d⟩ := a; obtain ⟨⟨w'⟩, d'⟩ := b
  simp only [arena.monad.EIdxNat.Insts.Con_ron_coreRonHashmapEq2.eq2,
    arena.handle.EIdx.Insts.Con_ron_coreRonHashmapEq2.eq2, bind_ok] at h
  grind

theorem eidxPair_eq2 :
    Eq2Fwd arena.core_state.EIdxPair.Insts.Con_ron_coreRonHashmapEq2
      (fun _ : arena.core_state.EIdxPair => True) := by
  apply eq2Fwd_of_iff
  intro a b c _ _ h
  obtain ⟨⟨w1⟩, ⟨w2⟩⟩ := a; obtain ⟨⟨w3⟩, ⟨w4⟩⟩ := b
  simp only [arena.core_state.EIdxPair.Insts.Con_ron_coreRonHashmapEq2.eq2,
    arena.handle.EIdx.Insts.Con_ron_coreRonHashmapEq2.eq2, bind_ok] at h
  grind

theorem lidxPair_eq2 :
    Eq2Fwd arena.core_state.LIdxPair.Insts.Con_ron_coreRonHashmapEq2
      (fun _ : arena.core_state.LIdxPair => True) := by
  apply eq2Fwd_of_iff
  intro a b c _ _ h
  obtain ⟨⟨w1⟩, ⟨w2⟩⟩ := a; obtain ⟨⟨w3⟩, ⟨w4⟩⟩ := b
  simp only [arena.core_state.LIdxPair.Insts.Con_ron_coreRonHashmapEq2.eq2,
    arena.handle.LIdx.Insts.Con_ron_coreRonHashmapEq2.eq2, bind_ok] at h
  grind

theorem lsidxPair_eq2 :
    Eq2Fwd arena.core_state.LsIdxPair.Insts.Con_ron_coreRonHashmapEq2
      (fun _ : arena.core_state.LsIdxPair => True) := by
  apply eq2Fwd_of_iff
  intro a b c _ _ h
  obtain ⟨⟨w1⟩, ⟨w2⟩⟩ := a; obtain ⟨⟨w3⟩, ⟨w4⟩⟩ := b
  simp only [arena.core_state.LsIdxPair.Insts.Con_ron_coreRonHashmapEq2.eq2,
    arena.handle.LsIdx.Insts.Con_ron_coreRonHashmapEq2.eq2, bind_ok] at h
  grind

theorem nlsKey_eq2 :
    Eq2Fwd arena.core_state.NLsKey.Insts.Con_ron_coreRonHashmapEq2
      (fun _ : arena.core_state.NLsKey => True) := by
  apply eq2Fwd_of_iff
  intro a b c _ _ h
  obtain ⟨⟨w1⟩, ⟨w2⟩⟩ := a; obtain ⟨⟨w3⟩, ⟨w4⟩⟩ := b
  simp only [arena.core_state.NLsKey.Insts.Con_ron_coreRonHashmapEq2.eq2,
    arena.handle.NIdx.Insts.Con_ron_coreRonHashmapEq2.eq2,
    arena.handle.LsIdx.Insts.Con_ron_coreRonHashmapEq2.eq2, bind_ok] at h
  grind

theorem nnlsKey_eq2 :
    Eq2Fwd arena.core_state.NNLsKey.Insts.Con_ron_coreRonHashmapEq2
      (fun _ : arena.core_state.NNLsKey => True) := by
  apply eq2Fwd_of_iff
  intro a b c _ _ h
  obtain ⟨⟨w1⟩, ⟨w2⟩, ⟨w3⟩⟩ := a; obtain ⟨⟨w4⟩, ⟨w5⟩, ⟨w6⟩⟩ := b
  simp only [arena.core_state.NNLsKey.Insts.Con_ron_coreRonHashmapEq2.eq2,
    arena.handle.NIdx.Insts.Con_ron_coreRonHashmapEq2.eq2,
    arena.handle.LsIdx.Insts.Con_ron_coreRonHashmapEq2.eq2, bind_ok] at h
  grind

theorem nlsnKey_eq2 :
    Eq2Fwd arena.core_state.NLsNKey.Insts.Con_ron_coreRonHashmapEq2
      (fun _ : arena.core_state.NLsNKey => True) := by
  apply eq2Fwd_of_iff
  intro a b c _ _ h
  obtain ⟨⟨w1⟩, ⟨w2⟩, j⟩ := a; obtain ⟨⟨w3⟩, ⟨w4⟩, j'⟩ := b
  simp only [arena.core_state.NLsNKey.Insts.Con_ron_coreRonHashmapEq2.eq2,
    arena.handle.NIdx.Insts.Con_ron_coreRonHashmapEq2.eq2,
    arena.handle.LsIdx.Insts.Con_ron_coreRonHashmapEq2.eq2, bind_ok] at h
  grind

theorem specKey_eq2 :
    Eq2Fwd arena.core_state.SpecKey.Insts.Con_ron_coreRonHashmapEq2
      (fun _ : arena.core_state.SpecKey => True) := by
  apply eq2Fwd_of_iff
  intro a b c _ _ h
  obtain ⟨i, ⟨w⟩, j⟩ := a; obtain ⟨i', ⟨w'⟩, j'⟩ := b
  simp only [arena.core_state.SpecKey.Insts.Con_ron_coreRonHashmapEq2.eq2,
    arena.handle.NIdx.Insts.Con_ron_coreRonHashmapEq2.eq2, bind_ok] at h
  grind

theorem firedKey_eq2 :
    Eq2Fwd arena.core_state.FiredKey.Insts.Con_ron_coreRonHashmapEq2
      (fun _ : arena.core_state.FiredKey => True) := by
  apply eq2Fwd_of_iff
  intro a b c _ _ h
  obtain ⟨i, ⟨w⟩⟩ := a; obtain ⟨i', ⟨w'⟩⟩ := b
  simp only [arena.core_state.FiredKey.Insts.Con_ron_coreRonHashmapEq2.eq2,
    arena.handle.NIdx.Insts.Con_ron_coreRonHashmapEq2.eq2] at h
  grind

theorem eidx_eq2 :
    Eq2Fwd arena.handle.EIdx.Insts.Con_ron_coreRonHashmapEq2
      (fun _ : arena.handle.EIdx => True) := by
  apply eq2Fwd_of_iff
  intro a b c _ _ h
  obtain ⟨w⟩ := a; obtain ⟨w'⟩ := b
  simp only [arena.handle.EIdx.Insts.Con_ron_coreRonHashmapEq2.eq2] at h
  grind

theorem nidx_eq2 :
    Eq2Fwd arena.handle.NIdx.Insts.Con_ron_coreRonHashmapEq2
      (fun _ : arena.handle.NIdx => True) := by
  apply eq2Fwd_of_iff
  intro a b c _ _ h
  obtain ⟨w⟩ := a; obtain ⟨w'⟩ := b
  simp only [arena.handle.NIdx.Insts.Con_ron_coreRonHashmapEq2.eq2] at h
  grind

theorem lidx_eq2 :
    Eq2Fwd arena.handle.LIdx.Insts.Con_ron_coreRonHashmapEq2
      (fun _ : arena.handle.LIdx => True) := by
  apply eq2Fwd_of_iff
  intro a b c _ _ h
  obtain ⟨w⟩ := a; obtain ⟨w'⟩ := b
  simp only [arena.handle.LIdx.Insts.Con_ron_coreRonHashmapEq2.eq2] at h
  grind

theorem lsidx_eq2 :
    Eq2Fwd arena.handle.LsIdx.Insts.Con_ron_coreRonHashmapEq2
      (fun _ : arena.handle.LsIdx => True) := by
  apply eq2Fwd_of_iff
  intro a b c _ _ h
  obtain ⟨w⟩ := a; obtain ⟨w'⟩ := b
  simp only [arena.handle.LsIdx.Insts.Con_ron_coreRonHashmapEq2.eq2] at h
  grind

/-! ## The per-call memo tables

Twelve `RelOn` clauses at `P := True`: every key is handles and a cursor,
so the `Eq2` dictionaries above are unrestricted.  One structure rather than
eleven hypotheses, so that a spec theorem states what a call touched in ONE
equation (`Arena/Monad.lean`'s own reason for grouping them). -/

structure MemosRel (rm : arena.monad.Memos) (lm : Memos) : Prop where
  inst1C : RelOn (fun _ => True) rm.inst1_c lm.inst1C absEIdxNat absEIdx
  instLC : RelOn (fun _ => True) rm.inst_l_c lm.instLC absEIdxNat absEIdx
  liftC : RelOn (fun _ => True) rm.lift_c lm.liftC absEIdxNat absEIdx
  abs1C : RelOn (fun _ => True) rm.abs1_c lm.abs1C absEIdxNat absEIdx
  inst1LC : RelOn (fun _ => True) rm.inst1_l_c lm.inst1LC absEIdxNat absEIdx
  instLPC : RelOn (fun _ => True) rm.inst_lp_c lm.instLPC absEIdxNat absEIdx
  bvarBC : RelOn (fun _ => True) rm.bvar_b_c lm.bvarBC absEIdx absU
  fvarBC : RelOn (fun _ => True) rm.fvar_b_c lm.fvarBC absEIdx absU
  instLPLC : RelOn (fun _ => True) rm.inst_lp_l_c lm.instLPLC absLIdx absLIdx
  instLPLsC : RelOn (fun _ => True) rm.inst_lp_ls_c lm.instLPLsC absLsIdx absLsIdx

structure MemosInv (rm : arena.monad.Memos) : Prop where
  inst1C : Inv arena.monad.EIdxNat.Insts.Con_ron_coreRonHashmapHashable rm.inst1_c
  instLC : Inv arena.monad.EIdxNat.Insts.Con_ron_coreRonHashmapHashable rm.inst_l_c
  liftC : Inv arena.monad.EIdxNat.Insts.Con_ron_coreRonHashmapHashable rm.lift_c
  abs1C : Inv arena.monad.EIdxNat.Insts.Con_ron_coreRonHashmapHashable rm.abs1_c
  inst1LC : Inv arena.monad.EIdxNat.Insts.Con_ron_coreRonHashmapHashable rm.inst1_l_c
  instLPC : Inv arena.monad.EIdxNat.Insts.Con_ron_coreRonHashmapHashable rm.inst_lp_c
  bvarBC : Inv arena.handle.EIdx.Insts.Con_ron_coreRonHashmapHashable rm.bvar_b_c
  fvarBC : Inv arena.handle.EIdx.Insts.Con_ron_coreRonHashmapHashable rm.fvar_b_c
  instLPLC : Inv arena.handle.LIdx.Insts.Con_ron_coreRonHashmapHashable rm.inst_lp_l_c
  instLPLsC :
    Inv arena.handle.LsIdx.Insts.Con_ron_coreRonHashmapHashable rm.inst_lp_ls_c
  /-- The three parked walk memos (task #97-PERF-WALKMEMO): an `Inv`
  clause and NO `MemosRel` clause.  The twin threads these memos as an
  argument from `∅` and has no field for them; the port keeps the table for
  its allocation only and empties it at every entry
  (`arena::core_state::take_walk_memo`), so between calls its contents are
  nobody's business — and its `Inv` is what the entry's reset needs. -/
  lpDefC : Inv arena.handle.EIdx.Insts.Con_ron_coreRonHashmapHashable rm.lp_def_c
  crfC : Inv arena.handle.EIdx.Insts.Con_ron_coreRonHashmapHashable rm.crf_c
  hlbiC : Inv arena.monad.EIdxNat.Insts.Con_ron_coreRonHashmapHashable rm.hlbi_c

/-! ## The per-declaration caches

Eleven handle-valued tables plus the three readback memos of task #97-P6-13,
whose VALUES are transient `ConLeche.Level` / `Name` / `List Level` trees —
so those three carry a value-well-formedness clause in `CachesInv`, which is
what makes a memo HIT hand its caller a `LevelWF` answer (the same clause
`RefineOld/State.lean`'s `StateWF` carried for the same reason). -/

def absIRecRuleFire : arena.env.IRecRuleFire → IRecRuleFire
  | .Plain => .plain
  | .Nested lvls pins =>
    .nested (lvls.val.map absLIdx) (pins.val.map absEIdx)
  | .Levels lvls => .levels (lvls.val.map absLIdx)

def absIRecRule (r : arena.env.IRecRule) : IRecRule :=
  ⟨absNIdx r.ctor, absU r.nfields, absIRecRuleFire r.fire, absEIdx r.rhs⟩

/-- A specialised recursor's record, field for field. -/
def absSpecRec (r : arena.core_state.SpecRec) : ISpecRec where
  recN := absNIdx r.rec_n
  us := absLsIdx r.us
  k := absU r.k
  pre := (r.pre.val.map absEIdx).toArray
  out := absEIdx r.out
  mI := absU r.m_i
  rP := absU r.r_p
  isK := r.is_k
  rules := r.rules.val.map absIRecRule
  nP := absU r.n_p
  isNat := r.is_nat
  projs := r.projs.val.map fun p => (absNIdx p.1, absU p.2)
  root := absU r.root
  mark := r.mark.map absEIdx

/-- The loops of a declaration, table for table. -/
structure LoopStateRel (rl : arena.core_state.LoopState) (ll : ILoopState) : Prop where
  hyps : RelOn (fun _ => True) rl.hyps ll.hyps absEIdx absNIdx
  hasHyps : ll.hasHyps = rl.has_hyps
  specs : ll.specs.toList = rl.specs.val.map absSpecRec
  specIx : RelOn (fun _ => True) rl.spec_ix ll.specIx absEIdxNat absU
  projIx : RelOn (fun _ => True) rl.proj_ix ll.projIx absSpecKey absU
  markIx : RelOn (fun _ => True) rl.mark_ix ll.markIx absEIdxNat absU
  markC : RelOn (fun _ => True) rl.mark_c ll.markC absEIdx absEIdx
  ruleC : RelOn (fun _ => True) rl.rule_c ll.ruleC absSpecKey absEIdx
  fired : RelOn (fun _ => True) rl.fired ll.fired absFiredKey id
  coreC : RelOn (fun _ => True) rl.core_c ll.coreC absEIdx absEIdx
  whnfC : RelOn (fun _ => True) rl.whnf_c ll.whnfC absEIdx absEIdx
  openCoreC : RelOn (fun _ => True) rl.open_core_c ll.openCoreC absEIdx absEIdx
  openWhnfC : RelOn (fun _ => True) rl.open_whnf_c ll.openWhnfC absEIdx absEIdx
  natVar : ll.natVar = rl.nat_var.map absU
  outC : RelOn (fun _ => True) rl.out_c ll.outC absEIdx (Option.map absEIdx)
  inC : RelOn (fun _ => True) rl.in_c ll.inC absEIdx absEIdx

/-- The loops' tables are well-formed. -/
structure LoopStateInv (rl : arena.core_state.LoopState) : Prop where
  hyps : Inv arena.handle.EIdx.Insts.Con_ron_coreRonHashmapHashable rl.hyps
  specIx : Inv arena.monad.EIdxNat.Insts.Con_ron_coreRonHashmapHashable rl.spec_ix
  projIx : Inv arena.core_state.SpecKey.Insts.Con_ron_coreRonHashmapHashable rl.proj_ix
  markIx : Inv arena.monad.EIdxNat.Insts.Con_ron_coreRonHashmapHashable rl.mark_ix
  markC : Inv arena.handle.EIdx.Insts.Con_ron_coreRonHashmapHashable rl.mark_c
  ruleC : Inv arena.core_state.SpecKey.Insts.Con_ron_coreRonHashmapHashable rl.rule_c
  fired : Inv arena.core_state.FiredKey.Insts.Con_ron_coreRonHashmapHashable rl.fired
  coreC : Inv arena.handle.EIdx.Insts.Con_ron_coreRonHashmapHashable rl.core_c
  whnfC : Inv arena.handle.EIdx.Insts.Con_ron_coreRonHashmapHashable rl.whnf_c
  openCoreC : Inv arena.handle.EIdx.Insts.Con_ron_coreRonHashmapHashable rl.open_core_c
  openWhnfC : Inv arena.handle.EIdx.Insts.Con_ron_coreRonHashmapHashable rl.open_whnf_c
  outC : Inv arena.handle.EIdx.Insts.Con_ron_coreRonHashmapHashable rl.out_c
  inC : Inv arena.handle.EIdx.Insts.Con_ron_coreRonHashmapHashable rl.in_c

/-- A `ModeMemos` set, table for table — `CachesRel`'s first six clauses
(the eager tower's stored set, `CachesRel.eagerMemos`, and the plain set the
eager slot saves). -/
structure ModeMemosRel (rm : arena.core_state.ModeMemos) (lm : ModeMemos) : Prop where
  whnfCoreC : RelOn (fun _ => True) rm.whnf_core_c lm.whnfCoreC absEIdx absEIdx
  whnfCoreCheapC : RelOn (fun _ => True) rm.whnf_core_cheap_c lm.whnfCoreCheapC
    absEIdx absEIdx
  whnfC : RelOn (fun _ => True) rm.whnf_c lm.whnfC absEIdx absEIdx
  inferC : RelOn (fun _ => True) rm.infer_c lm.inferC absEIdx absEIdx
  inferIOC : RelOn (fun _ => True) rm.infer_io_c lm.inferIOC absEIdx absEIdx
  defeqC : RelOn (fun _ => True) rm.defeq_c lm.defeqC absEIdxPair id
  loops : LoopStateRel rm.loops lm.loops

/-- A `ModeMemos` set's tables are well-formed — `CachesInv`'s first six. -/
structure ModeMemosInv (rm : arena.core_state.ModeMemos) : Prop where
  whnfCoreC : Inv arena.handle.EIdx.Insts.Con_ron_coreRonHashmapHashable rm.whnf_core_c
  whnfCoreCheapC : Inv arena.handle.EIdx.Insts.Con_ron_coreRonHashmapHashable
    rm.whnf_core_cheap_c
  whnfC : Inv arena.handle.EIdx.Insts.Con_ron_coreRonHashmapHashable rm.whnf_c
  inferC : Inv arena.handle.EIdx.Insts.Con_ron_coreRonHashmapHashable rm.infer_c
  inferIOC : Inv arena.handle.EIdx.Insts.Con_ron_coreRonHashmapHashable rm.infer_io_c
  defeqC : Inv arena.core_state.EIdxPair.Insts.Con_ron_coreRonHashmapHashable rm.defeq_c
  loops : LoopStateInv rm.loops

structure CachesRel (rc : arena.core_state.Caches) (lc : Caches) : Prop where
  whnfCoreC : RelOn (fun _ => True) rc.whnf_core_c lc.whnfCoreC absEIdx absEIdx
  whnfCoreCheapC : RelOn (fun _ => True) rc.whnf_core_cheap_c lc.whnfCoreCheapC
    absEIdx absEIdx
  whnfC : RelOn (fun _ => True) rc.whnf_c lc.whnfC absEIdx absEIdx
  inferC : RelOn (fun _ => True) rc.infer_c lc.inferC absEIdx absEIdx
  inferIOC : RelOn (fun _ => True) rc.infer_io_c lc.inferIOC absEIdx absEIdx
  defeqC : RelOn (fun _ => True) rc.defeq_c lc.defeqC absEIdxPair id
  lvlEqC : RelOn (fun _ => True) rc.lvl_eq_c lc.lvlEqC absLIdxPair id
  lvlsEqC : RelOn (fun _ => True) rc.lvls_eq_c lc.lvlsEqC absLsIdxPair id
  constTyC : RelOn (fun _ => True) rc.const_ty_c lc.constTyC absNLsKey absEIdx
  constValC : RelOn (fun _ => True) rc.const_val_c lc.constValC absNLsKey absEIdx
  constBodyC : RelOn (fun _ => True) rc.const_body_c lc.constBodyC absNLsNKey absEIdx
  ruleBodyC : RelOn (fun _ => True) rc.rule_body_c lc.ruleBodyC absNNLsKey absEIdx
  readLC : RelOn (fun _ => True) rc.read_l_c lc.readLC absLIdx
    ConRon.Refine.absLevel
  readNC : RelOn (fun _ => True) rc.read_n_c lc.readNC absNIdx
    ConRon.Refine.absName
  readLsC : RelOn (fun _ => True) rc.read_ls_c lc.readLsC absLsIdx
    ConRon.Refine.absLevels
  /-- The eager tower's stored mode memos, table for table. -/
  eagerMemos : ModeMemosRel rc.eager_memos lc.eagerMemos
  /-- The plain tower's loops. -/
  loops : LoopStateRel rc.loops lc.loops

structure CachesInv (rc : arena.core_state.Caches) : Prop where
  whnfCoreC : Inv arena.handle.EIdx.Insts.Con_ron_coreRonHashmapHashable
    rc.whnf_core_c
  whnfCoreCheapC : Inv arena.handle.EIdx.Insts.Con_ron_coreRonHashmapHashable
    rc.whnf_core_cheap_c
  whnfC : Inv arena.handle.EIdx.Insts.Con_ron_coreRonHashmapHashable rc.whnf_c
  inferC : Inv arena.handle.EIdx.Insts.Con_ron_coreRonHashmapHashable rc.infer_c
  inferIOC : Inv arena.handle.EIdx.Insts.Con_ron_coreRonHashmapHashable rc.infer_io_c
  defeqC : Inv arena.core_state.EIdxPair.Insts.Con_ron_coreRonHashmapHashable
    rc.defeq_c
  lvlEqC : Inv arena.core_state.LIdxPair.Insts.Con_ron_coreRonHashmapHashable
    rc.lvl_eq_c
  lvlsEqC : Inv arena.core_state.LsIdxPair.Insts.Con_ron_coreRonHashmapHashable
    rc.lvls_eq_c
  constTyC : Inv arena.core_state.NLsKey.Insts.Con_ron_coreRonHashmapHashable
    rc.const_ty_c
  constValC : Inv arena.core_state.NLsKey.Insts.Con_ron_coreRonHashmapHashable
    rc.const_val_c
  constBodyC : Inv arena.core_state.NLsNKey.Insts.Con_ron_coreRonHashmapHashable
    rc.const_body_c
  ruleBodyC : Inv arena.core_state.NNLsKey.Insts.Con_ron_coreRonHashmapHashable
    rc.rule_body_c
  readLC : Inv arena.handle.LIdx.Insts.Con_ron_coreRonHashmapHashable rc.read_l_c
  readNC : Inv arena.handle.NIdx.Insts.Con_ron_coreRonHashmapHashable rc.read_n_c
  readLsC : Inv arena.handle.LsIdx.Insts.Con_ron_coreRonHashmapHashable rc.read_ls_c
  /-- The readback memos' values are well-formed trees: what makes a HIT hand
  its caller the `LevelWF` / `NameWF` a miss would have handed it. -/
  readLVals : ∀ p ∈ sl_v rc.read_l_c, ConRon.Refine.LevelWF p.2
  readNVals : ∀ p ∈ sl_v rc.read_n_c, ConRon.Refine.NameWF p.2
  readLsVals : ∀ p ∈ sl_v rc.read_ls_c, ConRon.Refine.LevelsWF p.2
  /-- The eager tower's stored mode memos are well-formed. -/
  eagerMemos : ModeMemosInv rc.eager_memos
  loops : LoopStateInv rc.loops

/-! ## The pin table -/

structure PinsRel (rp : arena.pins.Pins) (lp : Pins) : Prop where
  names : lp.names.toList = rp.names.val.map absNIdx
  reserved : lp.reserved = rp.reserved.val.map absNIdx
  emptyLevels : lp.emptyLevels = absLsIdx rp.empty_levels
  zeroLevel : lp.zeroLevel = absLIdx rp.zero_level
  sortOne : lp.sortOne = absEIdx rp.sort_one
  /-- The run's maximum `Nat` size, a bignum on the Rust side: its value, and
  the representation fact every comparison against it reads (`NatWF`: no
  leading zero limb), which `checker::intern_all_pins` establishes by
  normalising whatever it is handed. -/
  maxNatSize : lp.maxNatSize = ConRon.Refine.Nat.toNat rp.max_nat_size
  maxNatSizeWF : ConRon.Refine.Nat.NatWF rp.max_nat_size
  allowAxioms : lp.allowAxioms = rp.allow_axioms
  loopPartialEval : lp.loopPartialEval = rp.loop_partial_eval

/-- **The Rust's configuration as con-leche's**. -/
def absConfig (c : arena.config.Config) : ConLeche.Cached.Config where
  mode := ConRon.Refine.absMode c.mode
  maxNatSize := ConRon.Refine.Nat.toNat c.max_nat_size
  loopPartialEval := c.loop_partial_eval
  allowAxioms := c.allow_axioms

/-! ## The whole state -/

/-- **Deprecated shim** (task #97-T2-LOCKSTEP): Theorem 2's relation is
`AStateRel₀` below; `storeWF` is Theorem 1's invariant and leaves Theorem 2
lane by lane.  **`absState`**, as a relation: `(pers, st)` against the twin's
`AState`.

**`storeWF` — finding 16's clause, task #97-P5-Specs.**  Task #97-P5-3 round 3
measured that an interning walk's every step needs `StoreWF` at the store it
stands on: `EStore.intern`'s own `intern_wf` is stated against it, and round 3
§2's `hchild_*` derive finding 14's child condition from it.  `AOut` said
nothing about well-formedness, so 81 % of the inductives tier and 43 of the 44
interning walks of `Refine2/ExprOps/Mut.lean` could not travel.  Task
#97-P5-Bracket then met the same gap from the other end: `AOutRel`'s `Ext`
conjunct is FALSE across a declaration bracket without it, because a
persistent node whose child is a scratch handle denotes before the drop and
not after.

The clause lives HERE, on the relation, rather than as a conditional conjunct
`StoreWF lst.store → StoreWF lst'.store` on `AOut`'s success arm, and that is
the cheaper of the two by a wide margin:

* `AOut`'s success arm already delivers `AStateRel pers st' lst'`, so the STEP
  form falls out of the STATE form — no new conjunct, and no implication to
  thread through the tier's 185 `AOut.ok` sites and 31 `SimS.mk` sites;
* it is proved once per PRODUCER — twelve sites, all in `Refine2/Specs.lean`
  — instead of once per consumer;
* and the Theorem-2 capstones keep `AStateRel`/`AStateInv` and nothing else,
  instead of growing a universally quantified `TwinWF` side condition.

`Arena/WFProofs.lean`'s `EStore.intern_wf` is what discharges it at an intern,
with `ECapAt` (round 3 §1, from the port's own `Tbl::full`) for its `capOK`
and an explicit `ViewOK` hypothesis for its children. -/
structure AStateRel (pers : arena.store.PersTier) (rs : arena.monad.AState)
    (ls : AState) : Prop where
  store : StoreRel pers rs.store ls.store
  memos : MemosRel rs.memos ls.memos
  caches : CachesRel rs.caches ls.caches
  pins : PinsRel rs.pins ls.pins
  /-- **Finding 16**: the TWIN store is well formed — Theorem 1's invariant,
  carried by Theorem 2's relation. -/
  storeWF : StoreWF ls.store

/-- **The lockstep relation**: `AStateRel` without `storeWF` (task
#97-P5-Core round 4, the coordinator's ruling (i) on its finding).  `storeWF`
is a statement about the TWIN's term DAG — Theorem 1 content — and it is what
made a knot statement false at a state both programs handle alike: the port
and the twin both intern `app d a` over a dangling `d` without looking at it,
their stores stay equal field for field, and only `StoreWF` fails.  The Core
tier's `KnotRel`/`BodyRel` are stated over this; the rest of the tier moves to
it later (tier-wide migration, scheduled separately), and until then
`AStateRel` keeps its five fields and these two lemmas convert. -/
structure AStateRel₀ (pers : arena.store.PersTier) (rs : arena.monad.AState)
    (ls : AState) : Prop where
  store : StoreRel pers rs.store ls.store
  memos : MemosRel rs.memos ls.memos
  caches : CachesRel rs.caches ls.caches
  pins : PinsRel rs.pins ls.pins

/-- Back again, given the twin's own invariant. -/
theorem AStateRel₀.of₀ {pers : arena.store.PersTier} {rs : arena.monad.AState}
    {ls : AState} (h : AStateRel₀ pers rs ls) (hwf : StoreWF ls.store) :
    AStateRel pers rs ls :=
  ⟨h.store, h.memos, h.caches, h.pins, hwf⟩


/-- The Rust-side invariant of the whole state. -/
structure AStateInv (pers : arena.store.PersTier) (rs : arena.monad.AState) :
    Prop where
  store : StoreInv pers rs.store
  memos : MemosInv rs.memos
  caches : CachesInv rs.caches

/-! ## The declaration layer (`arena::env`)

Field-for-field, `Vec` to the container the twin has; the places the shape
genuinely moves are the order of `IEnv`'s two lists and the values of
`IFEnv`'s maps, and the module note says why. -/

def absIConstantVal (cv : arena.env.IConstantVal) : IConstantVal :=
  ⟨absNIdx cv.name, cv.level_params.val.map absNIdx, absEIdx cv.ty⟩

def absIIndCaps (c : arena.env.IIndCaps) : IIndCaps :=
  ⟨c.eta, c.all.val.map absNIdx, absU c.nparams, absU c.n_idx, c.ctors.val.map absNIdx,
    c.never_zero, c.flags.map ConRon.Refine.absIndFlags⟩

def absIProjTable (t : arena.env.IProjTable) : IProjTable :=
  ⟨absNIdx t.struct_name, t.level_params.val.map absNIdx,
    absU t.num_params, absNIdx t.ctor, absU t.num_fields,
    (t.bodies.val.map absEIdx).toArray⟩

def absIConstantInfo : arena.env.IConstantInfo → IConstantInfo
  | .AxiomInfo cv => .axiomInfo (absIConstantVal cv)
  | .DefnInfo cv v hint =>
    .defnInfo (absIConstantVal cv) (absEIdx v) (ConRon.Refine.absHint hint)
  | .ThmInfo cv => .thmInfo (absIConstantVal cv)
  | .IndInfo cv caps => .indInfo (absIConstantVal cv) (absIIndCaps caps)
  | .CtorInfo cv np nf t => .ctorInfo (absIConstantVal cv) (absU np) (absU nf) (absNIdx t)
  | .RecInfo cv mi rp k rules =>
    .recInfo (absIConstantVal cv) (absU mi) (absU rp) k
      (rules.val.map absIRecRule)

def absIDeclaration : arena.env.IDeclaration → IDeclaration
  | .AxiomDecl cv => .axiomDecl (absIConstantVal cv)
  | .DefnDecl cv v hint =>
    .defnDecl (absIConstantVal cv) (absEIdx v) (ConRon.Refine.absHint hint)
  | .ThmDecl cv v => .thmDecl (absIConstantVal cv) (absEIdx v)
  | .OpaqueDecl cv v => .opaqueDecl (absIConstantVal cv) (absEIdx v)
  | .IndDecl block np =>
    .indDecl (block.val.map absIConstantInfo) (absU np)
  | .QuotDecl k cv =>
    .quotDecl (ConRon.Refine.absQuotKind k) (absIConstantVal cv)

/-- `IEnv.consts` and `IEnv.tables` run the other way: con-leche's lists are
newest-first and the port's `Vec`s are oldest-first, its indexes storing
positions into them. -/
def absIEnv (e : arena.env.IEnv) : IEnv :=
  ⟨(e.consts.val.map absIConstantInfo).reverse,
    (e.tables.val.map absIProjTable).reverse⟩

/-- **A layer's own row of `n`**, read through its slot: the twin's own index
stores the constant.  An out-of-range slot, which `ifenv_find` declines, is
`none`. -/
noncomputable def ownRow (rf : arena.env.IFEnv) (n : arena.handle.NIdx) : Option IConstantInfo :=
  (ConRon.Refine.HashMap2.toFun rf.idx n).bind fun s =>
    (rf.env.consts.val[s.val]?).map absIConstantInfo

/-- **A layer's own table of `n`**, read through its slot. -/
noncomputable def ownTbl (rf : arena.env.IFEnv) (n : arena.handle.NIdx) : Option IProjTable :=
  (ConRon.Refine.HashMap2.toFun rf.tbls n).bind fun s =>
    (rf.env.tables.val[s.val]?).map absIProjTable

/-- **The stream index's entry of `n`**, as the twin's base stores it: the
counter and the constant at that slot (the Rust's slot IS the counter,
`arena::stream_index`'s note). -/
noncomputable def ixRow (ix : arena.stream_index.IStreamIndex) (n : arena.handle.NIdx) :
    Option (Nat × IConstantInfo) :=
  (ConRon.Refine.HashMap2.toFun ix.idx n).bind fun c =>
    (ix.consts.val[c.val]?).map fun ci => (absU c, absIConstantInfo ci)

/-- **The stream index's table of `n`**: the record position and the table at
its slot. -/
noncomputable def ixTbl (ix : arena.stream_index.IStreamIndex) (n : arena.handle.NIdx) :
    Option (Nat × IProjTable) :=
  (ConRon.Refine.HashMap2.toFun ix.tbls n).bind fun p =>
    (ix.tables.val[p.2.val]?).map fun t => (absU p.1, absIProjTable t)

/-- **The stream index's maps against the twin's frozen layer**, entry for
entry.  The bounds are the reading layer's, so they are not here. -/
structure BaseRel (ix : arena.stream_index.IStreamIndex) (b : IFBase) : Prop where
  idx : ∀ n, ixRow ix n = b.idx[absNIdx n]?
  tbls : ∀ n, ixTbl ix n = b.tbls[absNIdx n]?
  lits : b.lits = ix.lits.val.map absNIdx

/-- **What a reader needs of the frozen base** (`PersTier.env`): its two maps
well formed, since `HashMap2.get` specifies nothing otherwise, and every counter
and slot they store in range, so the `as usize` casts are the identity. -/
structure BaseOK (pers : arena.store.PersTier) : Prop where
  idx : Inv arena.handle.NIdx.Insts.Con_ron_coreRonHashmapHashable pers.env.idx
  tbls : Inv arena.handle.NIdx.Insts.Con_ron_coreRonHashmapHashable pers.env.tbls
  idxRange : ∀ n c, ConRon.Refine.HashMap2.toFun pers.env.idx n = some c →
    c.val < pers.env.consts.val.length
  tblRange : ∀ n p, ConRon.Refine.HashMap2.toFun pers.env.tbls n = some p →
    p.2.val < pers.env.tables.val.length

/-- **A layer's own invariant**: its maps are well formed and every slot they
store is in range (so a push at the end moves no row). -/
def IFEnvInv (rf : arena.env.IFEnv) : Prop :=
  Inv arena.handle.NIdx.Insts.Con_ron_coreRonHashmapHashable rf.idx ∧
    (∀ n s, ConRon.Refine.HashMap2.toFun rf.idx n = some s →
      s.val < rf.env.consts.val.length) ∧
    Inv arena.handle.NIdx.Insts.Con_ron_coreRonHashmapHashable rf.tbls ∧
    ∀ n s, ConRon.Refine.HashMap2.toFun rf.tbls n = some s →
      s.val < rf.env.tables.val.length

/-- **What a reader sees of a Rust layer, against the twin's `IFEnv`**: the own
rows and tables (`ownRow`, `ownTbl`) are the twin's own maps, and the frozen base
`pers.env`, at the layer's two bounds, is the twin's `base`. -/
structure IFEnvRead (pers : arena.store.PersTier) (rf : arena.env.IFEnv) (lf : IFEnv) :
    Prop where
  idx : ∀ n, ownRow rf n = lf.idx[absNIdx n]?
  tbls : ∀ n, ownTbl rf n = lf.tbls[absNIdx n]?
  base : BaseRel pers.env lf.base
  below : lf.base.below = absU rf.base_below
  belowRec : lf.base.belowRec = absU rf.base_below_rec
  baseOK : BaseOK pers
  natLit : lf.natLit = rf.nat_lit
  strLit : lf.strLit = rf.str_lit

/-- **A Rust environment layer against the twin's `IFEnv`**: what a reader sees
(`IFEnvRead`) and the pushed lists.  A job's layer starts empty on both sides
(`stream_index_view`, `IStreamIndex.view`), so the lists are field for field. -/
structure IFEnvRel (pers : arena.store.PersTier) (rf : arena.env.IFEnv) (lf : IFEnv) :
    Prop extends IFEnvRead pers rf lf where
  env : lf.env = absIEnv rf.env

end ConRon.Refine2
