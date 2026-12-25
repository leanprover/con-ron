/-
# `ConRon.Refine2.Core.LS.LoopTables` — the loops' tables: probes, writes and brackets

Theorem 2 of the elementary functions of `arena::loop_spec` over `Caches.loops`: each table's lookup and
insert, the two brackets (`take_loops`/`put_loops`, `enter_body`/`leave_body`), the numbers of the
specialised recursors.
-/
import ConRon.Refine2.Core.Probes
import ConRon.Refine2.Core.LS.PrimsC2
import ConRon.Arena.LoopSpec

open Aeneas Aeneas.Std Result
open ConRon.Generated

attribute [-grind] U32.bv_eq_imp_eq UScalar.val_eq_imp

namespace ConRon.Refine2.Lockstep

open ConRon.Arena ConRon.Refine2
open ConRon.Refine.HashMap2 (Inv KeysOk RelOn)

/-! ## The keys -/

theorem absEIdxNat_inj' : Function.Injective absEIdxNat := by
  rintro ⟨a, b⟩ ⟨c, d⟩ h
  simp only [absEIdxNat, Prod.mk.injEq] at h
  simp [absEIdx_inj h.1, UScalar.eq_of_val_eq h.2]

theorem absSpecKey_inj : Function.Injective absSpecKey := by
  rintro ⟨a, b, c⟩ ⟨a', b', c'⟩ h
  simp only [absSpecKey, Prod.mk.injEq] at h
  simp [absNIdx_inj h.2.1, UScalar.eq_of_val_eq h.1, UScalar.eq_of_val_eq h.2.2]

theorem absHotKey_inj : Function.Injective absHotKey := by
  rintro ⟨a, b, c⟩ ⟨a', b', c'⟩ h
  simp only [absHotKey, Prod.mk.injEq] at h
  simp [absNIdx_inj h.1, absLsIdx_inj h.2.1, UScalar.eq_of_val_eq h.2.2]

@[lockstep] theorem spec_key_ls (i : Std.U64) (n : arena.handle.NIdx) (j : Std.U64) :
    LSP (arena.core_state.spec_key i n j)
      (fun k => TwinEq (absU i, absNIdx n, absU j) (absSpecKey k)) := by
  intro k h
  rw [arena.core_state.spec_key] at h
  obtain ⟨n1, hn, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
  rw [← Result.ok_injective h, dupId_nidx _ _ hn]
  rfl

@[lockstep] theorem hot_key_ls (n : arena.handle.NIdx) (us : arena.handle.LsIdx) (k : Std.U64) :
    LSP (arena.core_state.hot_key n us k)
      (fun o => TwinEq (absNIdx n, absLsIdx us, absU k) (absHotKey o)) := by
  intro o h
  rw [arena.core_state.hot_key] at h
  obtain ⟨n1, hn, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
  obtain ⟨u1, hu, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
  rw [← Result.ok_injective h, dupId_nidx _ _ hn, dupId_lsidx _ _ hu]
  rfl

section Tables

variable {pers : arena.store.PersTier} {st : arena.monad.AState} {lst : AState}

/-! ## The lookups -/

@[lockstep] theorem rule_c_probe_ls (hrel : AStateRel₀ pers st lst) (hinv : AStateInv pers st)
    (k : arena.core_state.SpecKey) :
    LSV pers (fun a b => b = Option.map absEIdx a) (arena.loop_spec.rule_c_probe st k) st lst
      (ruleCProbe (absSpecKey k)) := by
  intro o hrun
  rw [arena.loop_spec.rule_c_probe] at hrun
  obtain ⟨r, hr, hrun⟩ := ConRon.Refine.bind_eq_ok_iff.mp hrun
  have hto := ConRon.Refine.HashMap2.get_refines_wf specKey_eq2 hinv.caches.loops.ruleC
    ConRon.Refine.HashMap2.KeysOk_true trivial hr
  have hk := hrel.caches.loops.ruleC k trivial
  refine ⟨_, lst, rfl, ?_, hrel, hinv⟩
  show lst.caches.loops.ruleC[absSpecKey k]? = _
  rw [← hk, ← hto]
  cases r with
  | none => cases Result.ok_injective hrun; rfl
  | some r =>
    obtain ⟨x, hx, hrun⟩ := ConRon.Refine.bind_eq_ok_iff.mp hrun
    cases Result.ok_injective hrun
    rw [dupId_eidx _ _ hx]

@[lockstep] theorem hot_c_probe_ls (hrel : AStateRel₀ pers st lst) (hinv : AStateInv pers st)
    (k : arena.core_state.HotKey) :
    LSV pers (fun a b => b = Option.map absEIdx a) (arena.loop_spec.hot_c_probe st k) st lst
      (hotCProbe (absHotKey k)) := by
  intro o hrun
  rw [arena.loop_spec.hot_c_probe] at hrun
  obtain ⟨r, hr, hrun⟩ := ConRon.Refine.bind_eq_ok_iff.mp hrun
  have hto := ConRon.Refine.HashMap2.get_refines_wf hotKey_eq2 hinv.caches.loops.hotC
    ConRon.Refine.HashMap2.KeysOk_true trivial hr
  have hk := hrel.caches.loops.hotC k trivial
  refine ⟨_, lst, rfl, ?_, hrel, hinv⟩
  show lst.caches.loops.hotC[absHotKey k]? = _
  rw [← hk, ← hto]
  cases r with
  | none => cases Result.ok_injective hrun; rfl
  | some r =>
    obtain ⟨x, hx, hrun⟩ := ConRon.Refine.bind_eq_ok_iff.mp hrun
    cases Result.ok_injective hrun
    rw [dupId_eidx _ _ hx]

@[lockstep] theorem in_c_probe_ls (hrel : AStateRel₀ pers st lst) (hinv : AStateInv pers st)
    (k : arena.handle.EIdx) :
    LSV pers (fun a b => b = Option.map absEIdx a) (arena.loop_spec.in_c_probe st k) st lst
      (inCProbe (absEIdx k)) := by
  intro o hrun
  rw [arena.loop_spec.in_c_probe] at hrun
  obtain ⟨r, hr, hrun⟩ := ConRon.Refine.bind_eq_ok_iff.mp hrun
  have hto := ConRon.Refine.HashMap2.get_refines_wf eidx_eq2 hinv.caches.loops.inC
    ConRon.Refine.HashMap2.KeysOk_true trivial hr
  have hk := hrel.caches.loops.inC k trivial
  refine ⟨_, lst, rfl, ?_, hrel, hinv⟩
  show lst.caches.loops.inC[absEIdx k]? = _
  rw [← hk, ← hto]
  cases r with
  | none => cases Result.ok_injective hrun; rfl
  | some r =>
    obtain ⟨x, hx, hrun⟩ := ConRon.Refine.bind_eq_ok_iff.mp hrun
    cases Result.ok_injective hrun
    rw [dupId_eidx _ _ hx]

@[lockstep] theorem core_c_probe_ls (hrel : AStateRel₀ pers st lst) (hinv : AStateInv pers st)
    (k : arena.handle.EIdx) :
    LSV pers (fun a b => b = Option.map absEIdx a) (arena.core.core_c_probe st k) st lst
      (coreCProbe (absEIdx k)) := by
  intro o hrun
  rw [arena.core.core_c_probe] at hrun
  obtain ⟨r, hr, hrun⟩ := ConRon.Refine.bind_eq_ok_iff.mp hrun
  have hto := ConRon.Refine.HashMap2.get_refines_wf eidx_eq2 hinv.caches.loops.coreC
    ConRon.Refine.HashMap2.KeysOk_true trivial hr
  have hk := hrel.caches.loops.coreC k trivial
  refine ⟨_, lst, rfl, ?_, hrel, hinv⟩
  show lst.caches.loops.coreC[absEIdx k]? = _
  rw [← hk, ← hto]
  cases r with
  | none => cases Result.ok_injective hrun; rfl
  | some r =>
    obtain ⟨x, hx, hrun⟩ := ConRon.Refine.bind_eq_ok_iff.mp hrun
    cases Result.ok_injective hrun
    rw [dupId_eidx _ _ hx]

@[lockstep] theorem loop_whnf_c_probe_ls (hrel : AStateRel₀ pers st lst) (hinv : AStateInv pers st)
    (k : arena.handle.EIdx) :
    LSV pers (fun a b => b = Option.map absEIdx a) (arena.core.loop_whnf_c_probe st k) st lst
      (loopWhnfCProbe (absEIdx k)) := by
  intro o hrun
  rw [arena.core.loop_whnf_c_probe] at hrun
  obtain ⟨r, hr, hrun⟩ := ConRon.Refine.bind_eq_ok_iff.mp hrun
  have hto := ConRon.Refine.HashMap2.get_refines_wf eidx_eq2 hinv.caches.loops.whnfC
    ConRon.Refine.HashMap2.KeysOk_true trivial hr
  have hk := hrel.caches.loops.whnfC k trivial
  refine ⟨_, lst, rfl, ?_, hrel, hinv⟩
  show lst.caches.loops.whnfC[absEIdx k]? = _
  rw [← hk, ← hto]
  cases r with
  | none => cases Result.ok_injective hrun; rfl
  | some r =>
    obtain ⟨x, hx, hrun⟩ := ConRon.Refine.bind_eq_ok_iff.mp hrun
    cases Result.ok_injective hrun
    rw [dupId_eidx _ _ hx]

@[lockstep] theorem open_core_c_probe_ls (hrel : AStateRel₀ pers st lst) (hinv : AStateInv pers st)
    (k : arena.handle.EIdx) :
    LSV pers (fun a b => b = Option.map absEIdx a) (arena.core.open_core_c_probe st k) st lst
      (openCoreCProbe (absEIdx k)) := by
  intro o hrun
  rw [arena.core.open_core_c_probe] at hrun
  obtain ⟨r, hr, hrun⟩ := ConRon.Refine.bind_eq_ok_iff.mp hrun
  have hto := ConRon.Refine.HashMap2.get_refines_wf eidx_eq2 hinv.caches.loops.openCoreC
    ConRon.Refine.HashMap2.KeysOk_true trivial hr
  have hk := hrel.caches.loops.openCoreC k trivial
  refine ⟨_, lst, rfl, ?_, hrel, hinv⟩
  show lst.caches.loops.openCoreC[absEIdx k]? = _
  rw [← hk, ← hto]
  cases r with
  | none => cases Result.ok_injective hrun; rfl
  | some r =>
    obtain ⟨x, hx, hrun⟩ := ConRon.Refine.bind_eq_ok_iff.mp hrun
    cases Result.ok_injective hrun
    rw [dupId_eidx _ _ hx]

@[lockstep] theorem open_whnf_c_probe_ls (hrel : AStateRel₀ pers st lst) (hinv : AStateInv pers st)
    (k : arena.handle.EIdx) :
    LSV pers (fun a b => b = Option.map absEIdx a) (arena.core.open_whnf_c_probe st k) st lst
      (openWhnfCProbe (absEIdx k)) := by
  intro o hrun
  rw [arena.core.open_whnf_c_probe] at hrun
  obtain ⟨r, hr, hrun⟩ := ConRon.Refine.bind_eq_ok_iff.mp hrun
  have hto := ConRon.Refine.HashMap2.get_refines_wf eidx_eq2 hinv.caches.loops.openWhnfC
    ConRon.Refine.HashMap2.KeysOk_true trivial hr
  have hk := hrel.caches.loops.openWhnfC k trivial
  refine ⟨_, lst, rfl, ?_, hrel, hinv⟩
  show lst.caches.loops.openWhnfC[absEIdx k]? = _
  rw [← hk, ← hto]
  cases r with
  | none => cases Result.ok_injective hrun; rfl
  | some r =>
    obtain ⟨x, hx, hrun⟩ := ConRon.Refine.bind_eq_ok_iff.mp hrun
    cases Result.ok_injective hrun
    rw [dupId_eidx _ _ hx]

@[lockstep] theorem spec_ix_probe_ls (hrel : AStateRel₀ pers st lst) (hinv : AStateInv pers st)
    (k : arena.monad.EIdxNat) :
    LSV pers (fun a b => b = Option.map absU a) (arena.loop_spec.spec_ix_probe st k) st lst
      (specIxProbe (absEIdxNat k)) := by
  intro o hrun
  rw [arena.loop_spec.spec_ix_probe] at hrun
  obtain ⟨r, hr, hrun⟩ := ConRon.Refine.bind_eq_ok_iff.mp hrun
  have hto := ConRon.Refine.HashMap2.get_refines_wf eidxNat_eq2 hinv.caches.loops.specIx
    ConRon.Refine.HashMap2.KeysOk_true trivial hr
  have hk := hrel.caches.loops.specIx k trivial
  refine ⟨_, lst, rfl, ?_, hrel, hinv⟩
  show lst.caches.loops.specIx[absEIdxNat k]? = _
  rw [← hk, ← hto]
  cases r <;> (cases Result.ok_injective hrun; rfl)

@[lockstep] theorem proj_ix_probe_ls (hrel : AStateRel₀ pers st lst) (hinv : AStateInv pers st)
    (k : arena.core_state.SpecKey) :
    LSV pers (fun a b => b = Option.map absU a) (arena.loop_spec.proj_ix_probe st k) st lst
      (projIxProbe (absSpecKey k)) := by
  intro o hrun
  rw [arena.loop_spec.proj_ix_probe] at hrun
  obtain ⟨r, hr, hrun⟩ := ConRon.Refine.bind_eq_ok_iff.mp hrun
  have hto := ConRon.Refine.HashMap2.get_refines_wf specKey_eq2 hinv.caches.loops.projIx
    ConRon.Refine.HashMap2.KeysOk_true trivial hr
  have hk := hrel.caches.loops.projIx k trivial
  refine ⟨_, lst, rfl, ?_, hrel, hinv⟩
  show lst.caches.loops.projIx[absSpecKey k]? = _
  rw [← hk, ← hto]
  cases r <;> (cases Result.ok_injective hrun; rfl)

@[lockstep] theorem is_hyp_ls (hrel : AStateRel₀ pers st lst) (hinv : AStateInv pers st)
    (k : arena.handle.EIdx) :
    LSV pers (fun a b => b = a) (arena.loop_spec.is_hyp st k) st lst (isHyp (absEIdx k)) := by
  intro o hrun
  rw [arena.loop_spec.is_hyp] at hrun
  obtain ⟨r, hr, hrun⟩ := ConRon.Refine.bind_eq_ok_iff.mp hrun
  have hto := ConRon.Refine.HashMap2.get_refines_wf eidx_eq2 hinv.caches.loops.hyps
    ConRon.Refine.HashMap2.KeysOk_true trivial hr
  have hk := hrel.caches.loops.hyps k trivial
  refine ⟨_, lst, rfl, ?_, hrel, hinv⟩
  show lst.caches.loops.hyps[absEIdx k]?.isSome = _
  rw [← hk, ← hto]
  cases r <;> (cases Result.ok_injective hrun; rfl)

@[lockstep] theorem is_hot_name_ls (hrel : AStateRel₀ pers st lst) (hinv : AStateInv pers st)
    (k : arena.handle.NIdx) :
    LSV pers (fun a b => b = a) (arena.loop_spec.is_hot_name st k) st lst (isHotName (absNIdx k)) := by
  intro o hrun
  rw [arena.loop_spec.is_hot_name] at hrun
  obtain ⟨r, hr, hrun⟩ := ConRon.Refine.bind_eq_ok_iff.mp hrun
  have hto := ConRon.Refine.HashMap2.get_refines_wf nidx_eq2 hinv.caches.loops.hot
    ConRon.Refine.HashMap2.KeysOk_true trivial hr
  have hk := hrel.caches.loops.hot k trivial
  refine ⟨_, lst, rfl, ?_, hrel, hinv⟩
  show lst.caches.loops.hot[absNIdx k]?.isSome = _
  rw [← hk, ← hto]
  cases r <;> (cases Result.ok_injective hrun; rfl)

theorem opt_eidx_dup_id {o o' : Option arena.handle.EIdx}
    (h : arena.loop_spec.opt_eidx_dup o = ok o') : o' = o := by
  rw [arena.loop_spec.opt_eidx_dup.eq_def] at h
  cases o with
  | none => exact (Result.ok_injective h).symm
  | some x =>
    obtain ⟨y, hy, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
    rw [← Result.ok_injective h, dupId_eidx _ _ hy]

@[lockstep] theorem opt_eidx_dup_ls (o : Option arena.handle.EIdx) :
    LSP (arena.loop_spec.opt_eidx_dup o) (fun r => r = o) := fun _ h => opt_eidx_dup_id h

@[lockstep] theorem out_c_probe_ls (hrel : AStateRel₀ pers st lst) (hinv : AStateInv pers st)
    (k : arena.handle.EIdx) :
    LSV pers (fun a b => b = Option.map (Option.map absEIdx) a) (arena.loop_spec.out_c_probe st k)
      st lst (outCProbe (absEIdx k)) := by
  intro o hrun
  rw [arena.loop_spec.out_c_probe] at hrun
  obtain ⟨r, hr, hrun⟩ := ConRon.Refine.bind_eq_ok_iff.mp hrun
  have hto := ConRon.Refine.HashMap2.get_refines_wf eidx_eq2 hinv.caches.loops.outC
    ConRon.Refine.HashMap2.KeysOk_true trivial hr
  have hk := hrel.caches.loops.outC k trivial
  refine ⟨_, lst, rfl, ?_, hrel, hinv⟩
  show lst.caches.loops.outC[absEIdx k]? = _
  rw [← hk, ← hto]
  cases r with
  | none => cases Result.ok_injective hrun; rfl
  | some r =>
    obtain ⟨x, hx, hrun⟩ := ConRon.Refine.bind_eq_ok_iff.mp hrun
    cases Result.ok_injective hrun
    rw [opt_eidx_dup_id hx]

@[lockstep] theorem has_specs_ls (hrel : AStateRel₀ pers st lst) (hinv : AStateInv pers st) :
    LSV pers (fun a b => b = a) (arena.loop_spec.has_specs st) st lst hasSpecs := by
  intro o hrun
  rw [arena.loop_spec.has_specs] at hrun
  cases Result.ok_injective hrun
  refine ⟨_, lst, rfl, ?_, hrel, hinv⟩
  show (lst.caches.loops.specs.size != 0) = _
  rw [← Array.length_toList, hrel.caches.loops.specs, List.length_map]
  rw [Bool.eq_iff_iff, bne_iff_ne, bne_iff_ne]
  constructor <;> (intro h h'; apply h; scalar_tac)

/-! ## The inserts -/

@[lockstep] theorem rule_c_set_ls (hrel : AStateRel₀ pers st lst) (hinv : AStateInv pers st)
    (k : arena.core_state.SpecKey) (v : arena.handle.EIdx) :
    LSW pers (arena.loop_spec.rule_c_set st k v) lst (ruleCSet (absSpecKey k) (absEIdx v)) := by
  intro st' hrun
  rw [arena.loop_spec.rule_c_set] at hrun
  obtain ⟨v1, hv1, hrun⟩ := ConRon.Refine.bind_eq_ok_iff.mp hrun
  obtain ⟨⟨old, m⟩, hm, hrun⟩ := ConRon.Refine.bind_eq_ok_iff.mp hrun
  rw [dupId_eidx _ _ hv1] at hm
  obtain rfl := (Result.ok_injective hrun).symm
  obtain ⟨h1, h2⟩ := memo_insert_step specKey_eq2 absSpecKey_inj hinv.caches.loops.ruleC
    hrel.caches.loops.ruleC hm
  exact ⟨(), _, rfl, trivial,
    { hrel with caches := { hrel.caches with loops := { hrel.caches.loops with ruleC := h1 } } },
    { hinv with caches := { hinv.caches with loops := { hinv.caches.loops with ruleC := h2 } } }⟩

@[lockstep] theorem hot_c_set_ls (hrel : AStateRel₀ pers st lst) (hinv : AStateInv pers st)
    (k : arena.core_state.HotKey) (v : arena.handle.EIdx) :
    LSW pers (arena.loop_spec.hot_c_set st k v) lst (hotCSet (absHotKey k) (absEIdx v)) := by
  intro st' hrun
  rw [arena.loop_spec.hot_c_set] at hrun
  obtain ⟨v1, hv1, hrun⟩ := ConRon.Refine.bind_eq_ok_iff.mp hrun
  obtain ⟨⟨old, m⟩, hm, hrun⟩ := ConRon.Refine.bind_eq_ok_iff.mp hrun
  rw [dupId_eidx _ _ hv1] at hm
  obtain rfl := (Result.ok_injective hrun).symm
  obtain ⟨h1, h2⟩ := memo_insert_step hotKey_eq2 absHotKey_inj hinv.caches.loops.hotC
    hrel.caches.loops.hotC hm
  exact ⟨(), _, rfl, trivial,
    { hrel with caches := { hrel.caches with loops := { hrel.caches.loops with hotC := h1 } } },
    { hinv with caches := { hinv.caches with loops := { hinv.caches.loops with hotC := h2 } } }⟩

@[lockstep] theorem core_c_set_ls (hrel : AStateRel₀ pers st lst) (hinv : AStateInv pers st)
    (k : arena.handle.EIdx) (v : arena.handle.EIdx) :
    LSW pers (arena.core.core_c_set st k v) lst (coreCSet (absEIdx k) (absEIdx v)) := by
  intro st' hrun
  rw [arena.core.core_c_set] at hrun
  obtain ⟨k1, hk1, hrun⟩ := ConRon.Refine.bind_eq_ok_iff.mp hrun
  obtain ⟨v1, hv1, hrun⟩ := ConRon.Refine.bind_eq_ok_iff.mp hrun
  obtain ⟨⟨old, m⟩, hm, hrun⟩ := ConRon.Refine.bind_eq_ok_iff.mp hrun
  rw [dupId_eidx _ _ hk1, dupId_eidx _ _ hv1] at hm
  obtain rfl := (Result.ok_injective hrun).symm
  obtain ⟨h1, h2⟩ := memo_insert_step eidx_eq2 absEIdx_inj hinv.caches.loops.coreC
    hrel.caches.loops.coreC hm
  exact ⟨(), _, rfl, trivial,
    { hrel with caches := { hrel.caches with loops := { hrel.caches.loops with coreC := h1 } } },
    { hinv with caches := { hinv.caches with loops := { hinv.caches.loops with coreC := h2 } } }⟩

@[lockstep] theorem loop_whnf_c_set_ls (hrel : AStateRel₀ pers st lst) (hinv : AStateInv pers st)
    (k : arena.handle.EIdx) (v : arena.handle.EIdx) :
    LSW pers (arena.core.loop_whnf_c_set st k v) lst (loopWhnfCSet (absEIdx k) (absEIdx v)) := by
  intro st' hrun
  rw [arena.core.loop_whnf_c_set] at hrun
  obtain ⟨k1, hk1, hrun⟩ := ConRon.Refine.bind_eq_ok_iff.mp hrun
  obtain ⟨v1, hv1, hrun⟩ := ConRon.Refine.bind_eq_ok_iff.mp hrun
  obtain ⟨⟨old, m⟩, hm, hrun⟩ := ConRon.Refine.bind_eq_ok_iff.mp hrun
  rw [dupId_eidx _ _ hk1, dupId_eidx _ _ hv1] at hm
  obtain rfl := (Result.ok_injective hrun).symm
  obtain ⟨h1, h2⟩ := memo_insert_step eidx_eq2 absEIdx_inj hinv.caches.loops.whnfC
    hrel.caches.loops.whnfC hm
  exact ⟨(), _, rfl, trivial,
    { hrel with caches := { hrel.caches with loops := { hrel.caches.loops with whnfC := h1 } } },
    { hinv with caches := { hinv.caches with loops := { hinv.caches.loops with whnfC := h2 } } }⟩

@[lockstep] theorem open_core_c_set_ls (hrel : AStateRel₀ pers st lst) (hinv : AStateInv pers st)
    (k : arena.handle.EIdx) (v : arena.handle.EIdx) :
    LSW pers (arena.core.open_core_c_set st k v) lst (openCoreCSet (absEIdx k) (absEIdx v)) := by
  intro st' hrun
  rw [arena.core.open_core_c_set] at hrun
  obtain ⟨k1, hk1, hrun⟩ := ConRon.Refine.bind_eq_ok_iff.mp hrun
  obtain ⟨v1, hv1, hrun⟩ := ConRon.Refine.bind_eq_ok_iff.mp hrun
  obtain ⟨⟨old, m⟩, hm, hrun⟩ := ConRon.Refine.bind_eq_ok_iff.mp hrun
  rw [dupId_eidx _ _ hk1, dupId_eidx _ _ hv1] at hm
  obtain rfl := (Result.ok_injective hrun).symm
  obtain ⟨h1, h2⟩ := memo_insert_step eidx_eq2 absEIdx_inj hinv.caches.loops.openCoreC
    hrel.caches.loops.openCoreC hm
  exact ⟨(), _, rfl, trivial,
    { hrel with caches := { hrel.caches with loops := { hrel.caches.loops with openCoreC := h1 } } },
    { hinv with caches := { hinv.caches with loops := { hinv.caches.loops with openCoreC := h2 } } }⟩

@[lockstep] theorem open_whnf_c_set_ls (hrel : AStateRel₀ pers st lst) (hinv : AStateInv pers st)
    (k : arena.handle.EIdx) (v : arena.handle.EIdx) :
    LSW pers (arena.core.open_whnf_c_set st k v) lst (openWhnfCSet (absEIdx k) (absEIdx v)) := by
  intro st' hrun
  rw [arena.core.open_whnf_c_set] at hrun
  obtain ⟨k1, hk1, hrun⟩ := ConRon.Refine.bind_eq_ok_iff.mp hrun
  obtain ⟨v1, hv1, hrun⟩ := ConRon.Refine.bind_eq_ok_iff.mp hrun
  obtain ⟨⟨old, m⟩, hm, hrun⟩ := ConRon.Refine.bind_eq_ok_iff.mp hrun
  rw [dupId_eidx _ _ hk1, dupId_eidx _ _ hv1] at hm
  obtain rfl := (Result.ok_injective hrun).symm
  obtain ⟨h1, h2⟩ := memo_insert_step eidx_eq2 absEIdx_inj hinv.caches.loops.openWhnfC
    hrel.caches.loops.openWhnfC hm
  exact ⟨(), _, rfl, trivial,
    { hrel with caches := { hrel.caches with loops := { hrel.caches.loops with openWhnfC := h1 } } },
    { hinv with caches := { hinv.caches with loops := { hinv.caches.loops with openWhnfC := h2 } } }⟩

@[lockstep] theorem in_c_set_ls (hrel : AStateRel₀ pers st lst) (hinv : AStateInv pers st)
    (k : arena.handle.EIdx) (v : arena.handle.EIdx) :
    LSW pers (arena.loop_spec.in_c_set st k v) lst (inCSet (absEIdx k) (absEIdx v)) := by
  intro st' hrun
  rw [arena.loop_spec.in_c_set] at hrun
  obtain ⟨k1, hk1, hrun⟩ := ConRon.Refine.bind_eq_ok_iff.mp hrun
  obtain ⟨v1, hv1, hrun⟩ := ConRon.Refine.bind_eq_ok_iff.mp hrun
  obtain ⟨⟨old, m⟩, hm, hrun⟩ := ConRon.Refine.bind_eq_ok_iff.mp hrun
  rw [dupId_eidx _ _ hk1, dupId_eidx _ _ hv1] at hm
  obtain rfl := (Result.ok_injective hrun).symm
  obtain ⟨h1, h2⟩ := memo_insert_step eidx_eq2 absEIdx_inj hinv.caches.loops.inC
    hrel.caches.loops.inC hm
  exact ⟨(), _, rfl, trivial,
    { hrel with caches := { hrel.caches with loops := { hrel.caches.loops with inC := h1 } } },
    { hinv with caches := { hinv.caches with loops := { hinv.caches.loops with inC := h2 } } }⟩

@[lockstep] theorem spec_ix_set_ls (hrel : AStateRel₀ pers st lst) (hinv : AStateInv pers st)
    (k : arena.monad.EIdxNat) (v : Std.U64) :
    LSW pers (arena.loop_spec.spec_ix_set st k v) lst (specIxSet (absEIdxNat k) (absU v)) := by
  intro st' hrun
  rw [arena.loop_spec.spec_ix_set] at hrun
  obtain ⟨⟨old, m⟩, hm, hrun⟩ := ConRon.Refine.bind_eq_ok_iff.mp hrun
  obtain rfl := (Result.ok_injective hrun).symm
  obtain ⟨h1, h2⟩ := memo_insert_step eidxNat_eq2 absEIdxNat_inj' hinv.caches.loops.specIx
    hrel.caches.loops.specIx hm
  exact ⟨(), _, rfl, trivial,
    { hrel with caches := { hrel.caches with loops := { hrel.caches.loops with specIx := h1 } } },
    { hinv with caches := { hinv.caches with loops := { hinv.caches.loops with specIx := h2 } } }⟩

@[lockstep] theorem proj_ix_set_ls (hrel : AStateRel₀ pers st lst) (hinv : AStateInv pers st)
    (k : arena.core_state.SpecKey) (v : Std.U64) :
    LSW pers (arena.loop_spec.proj_ix_set st k v) lst (projIxSet (absSpecKey k) (absU v)) := by
  intro st' hrun
  rw [arena.loop_spec.proj_ix_set] at hrun
  obtain ⟨⟨old, m⟩, hm, hrun⟩ := ConRon.Refine.bind_eq_ok_iff.mp hrun
  obtain rfl := (Result.ok_injective hrun).symm
  obtain ⟨h1, h2⟩ := memo_insert_step specKey_eq2 absSpecKey_inj hinv.caches.loops.projIx
    hrel.caches.loops.projIx hm
  exact ⟨(), _, rfl, trivial,
    { hrel with caches := { hrel.caches with loops := { hrel.caches.loops with projIx := h1 } } },
    { hinv with caches := { hinv.caches with loops := { hinv.caches.loops with projIx := h2 } } }⟩

@[lockstep] theorem hyps_set_ls (hrel : AStateRel₀ pers st lst) (hinv : AStateInv pers st)
    (k : arena.handle.EIdx) :
    LSW pers (arena.loop_spec.hyps_set st k) lst (hypsSet (absEIdx k)) := by
  intro st' hrun
  rw [arena.loop_spec.hyps_set] at hrun
  obtain ⟨k1, hk1, hrun⟩ := ConRon.Refine.bind_eq_ok_iff.mp hrun
  obtain ⟨⟨old, m⟩, hm, hrun⟩ := ConRon.Refine.bind_eq_ok_iff.mp hrun
  rw [dupId_eidx _ _ hk1] at hm
  obtain rfl := (Result.ok_injective hrun).symm
  obtain ⟨h1, h2⟩ := memo_insert_step eidx_eq2 absEIdx_inj hinv.caches.loops.hyps
    hrel.caches.loops.hyps hm
  exact ⟨(), _, rfl, trivial,
    { hrel with caches := { hrel.caches with loops := { hrel.caches.loops with hyps := h1, hasHyps := rfl } } },
    { hinv with caches := { hinv.caches with loops := { hinv.caches.loops with hyps := h2 } } }⟩

@[lockstep] theorem hot_set_ls (hrel : AStateRel₀ pers st lst) (hinv : AStateInv pers st)
    (k : arena.handle.NIdx) :
    LSW pers (arena.loop_spec.hot_set st k) lst (hotSet (absNIdx k)) := by
  intro st' hrun
  rw [arena.loop_spec.hot_set] at hrun
  obtain ⟨k1, hk1, hrun⟩ := ConRon.Refine.bind_eq_ok_iff.mp hrun
  obtain ⟨⟨old, m⟩, hm, hrun⟩ := ConRon.Refine.bind_eq_ok_iff.mp hrun
  rw [dupId_nidx _ _ hk1] at hm
  obtain rfl := (Result.ok_injective hrun).symm
  obtain ⟨h1, h2⟩ := memo_insert_step nidx_eq2 absNIdx_inj hinv.caches.loops.hot
    hrel.caches.loops.hot hm
  exact ⟨(), _, rfl, trivial,
    { hrel with caches := { hrel.caches with loops := { hrel.caches.loops with hot := h1 } } },
    { hinv with caches := { hinv.caches with loops := { hinv.caches.loops with hot := h2 } } }⟩

@[lockstep] theorem out_c_set_ls (hrel : AStateRel₀ pers st lst) (hinv : AStateInv pers st)
    (k : arena.handle.EIdx) (v : Option arena.handle.EIdx) :
    LSW pers (arena.loop_spec.out_c_set st k v) lst (outCSet (absEIdx k) (Option.map absEIdx v)) := by
  intro st' hrun
  rw [arena.loop_spec.out_c_set] at hrun
  obtain ⟨k1, hk1, hrun⟩ := ConRon.Refine.bind_eq_ok_iff.mp hrun
  obtain ⟨v1, hv1, hrun⟩ := ConRon.Refine.bind_eq_ok_iff.mp hrun
  obtain ⟨⟨old, m⟩, hm, hrun⟩ := ConRon.Refine.bind_eq_ok_iff.mp hrun
  rw [dupId_eidx _ _ hk1, opt_eidx_dup_id hv1] at hm
  obtain rfl := (Result.ok_injective hrun).symm
  obtain ⟨h1, h2⟩ := memo_insert_step eidx_eq2 absEIdx_inj hinv.caches.loops.outC
    hrel.caches.loops.outC hm
  exact ⟨(), _, rfl, trivial,
    { hrel with caches := { hrel.caches with loops := { hrel.caches.loops with outC := h1 } } },
    { hinv with caches := { hinv.caches with loops := { hinv.caches.loops with outC := h2 } } }⟩

@[lockstep] theorem specs_push_ls (hrel : AStateRel₀ pers st lst) (hinv : AStateInv pers st)
    (sr : arena.core_state.SpecRec) :
    LSW pers (arena.loop_spec.specs_push st sr) lst (specsPush (absSpecRec sr)) := by
  intro st' hrun
  rw [arena.loop_spec.specs_push] at hrun
  obtain ⟨a, ha, hrun⟩ := ConRon.Refine.bind_eq_ok_iff.mp hrun
  obtain ⟨v, hv, hrun⟩ := ConRon.Refine.bind_eq_ok_iff.mp hrun
  obtain rfl := (Result.ok_injective hrun).symm
  obtain rfl : a = sr := (Result.ok_injective ha).symm
  refine ⟨(), _, rfl, trivial,
    { hrel with caches := { hrel.caches with loops := { hrel.caches.loops with specs := ?_ } } },
    { hinv with caches := { hinv.caches with loops := { hinv.caches.loops with } } }⟩
  rw [Array.toList_push, hrel.caches.loops.specs, ConRon.Refine.vec_push_val hv]
  simp

/-- `spec_at`: the record, at a number that is one. -/
@[lockstep] theorem spec_at_ls (hrel : AStateRel₀ pers st lst) (hinv : AStateInv pers st)
    (i : Std.U64) :
    LSV pers (fun a b => b = Option.map absSpecRec a) (arena.loop_spec.spec_at st i) st lst
      (specAt (absU i)) := by
  intro o hrun
  rw [arena.loop_spec.spec_at] at hrun
  refine ⟨_, lst, rfl, ?_, hrel, hinv⟩
  show lst.caches.loops.specs[absU i]? = _
  rw [← Array.getElem?_toList, hrel.caches.loops.specs, List.getElem?_map]
  obtain ⟨i2, h2, hrun⟩ := ConRon.Refine.bind_eq_ok_iff.mp hrun
  have h2v : i2.val = st.caches.loops.specs.val.length := by
    rw [← Result.ok_injective h2, usize_cast_u64_val']; simp [alloc.vec.Vec.len]
  by_cases hlt : i < i2
  · rw [ite_eq_left hlt] at hrun
    obtain ⟨i3, h3, hrun⟩ := ConRon.Refine.bind_eq_ok_iff.mp hrun
    have hltv : i.val < st.caches.loops.specs.val.length := by rw [← h2v]; exact hlt
    have h3v : i3.val = i.val := by
      rw [← Result.ok_injective h3]
      exact u64_cast_usize_val' (by scalar_tac) hltv
    obtain ⟨a, ha, hrun⟩ := ConRon.Refine.bind_eq_ok_iff.mp hrun
    obtain ⟨a1, ha1, hrun2⟩ := ConRon.Refine.bind_eq_ok_iff.mp hrun
    have h1 : a1 = a := (Result.ok_injective ha1).symm
    obtain ⟨_, hx⟩ := ExprOps.vecIndexAt ha
    rw [← Result.ok_injective hrun2, h1]
    simp only [absU, ← h3v, List.getElem?_eq_getElem (show i3.val < _ by omega), hx, Option.map_some]
  · rw [ite_eq_right hlt] at hrun
    rw [← Result.ok_injective hrun, List.getElem?_eq_none (by
      have : ¬ i.val < i2.val := hlt
      simp only [absU]; omega)]

/-! ## The brackets -/

theorem put_loops_ls (hrel : AStateRel₀ pers st lst) (hinv : AStateInv pers st)
    {l : arena.core_state.LoopState} {ll : ILoopState} (h : LoopStateRel l ll)
    (h' : LoopStateInv l) : LSW pers (arena.loop_spec.put_loops st l) lst (putLoops ll) := by
  intro st' hrun
  rw [arena.loop_spec.put_loops] at hrun
  obtain rfl := (Result.ok_injective hrun).symm
  exact ⟨(), _, rfl, trivial, { hrel with caches := { hrel.caches with loops := h } },
    { hinv with caches := { hinv.caches with loops := h' } }⟩

/-- What `take_loops` hands out: the loops' tables, related and well-formed. -/
def LoopsRel (l : arena.core_state.LoopState) (ll : ILoopState) : Prop :=
  LoopStateRel l ll ∧ LoopStateInv l

theorem take_loops_run (hrel : AStateRel₀ pers st lst) (hinv : AStateInv pers st)
    {l : arena.core_state.LoopState} {st' : arena.monad.AState}
    (hrun : arena.loop_spec.take_loops st = ok (l, st')) :
    ∃ ll lst', takeLoops.run lst = .ok (ll, lst') ∧ LoopsRel l ll ∧ AStateRel₀ pers st' lst' ∧
      AStateInv pers st' := by
  rw [arena.loop_spec.take_loops] at hrun
  obtain ⟨m, hm, hrun⟩ := ConRon.Refine.bind_eq_ok_iff.mp hrun
  obtain ⟨hr, hi⟩ := loop_state_empty hm
  have h := Result.ok_injective hrun
  simp only [Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  exact ⟨_, _, rfl, ⟨hrel.caches.loops, hinv.caches.loops⟩,
    { hrel with caches := { hrel.caches with loops := hr } },
    { hinv with caches := { hinv.caches with loops := hi } }⟩

/-- The step `take_loops`: a total Rust step that answers and writes. -/
theorem LS.take_loops {γ δ : Type} {R : γ → δ → Prop}
    {k : arena.core_state.LoopState × arena.monad.AState →
      Result (core.result.Result γ kernel.core_types.CheckError × arena.monad.AState)}
    {g : ILoopState → AM δ} (hrel : AStateRel₀ pers st lst) (hinv : AStateInv pers st)
    (hk : ∀ l ll st1 lst1, LoopsRel l ll → AStateRel₀ pers st1 lst1 → AStateInv pers st1 →
      LS pers R (k (l, st1)) lst1 (g ll)) :
    LS pers R (Std.bind (arena.loop_spec.take_loops st) k) lst (takeLoops >>= g) := by
  intro o st' hm
  obtain ⟨⟨l, st1⟩, h1, hm⟩ := ConRon.Refine.bind_eq_ok_iff.mp hm
  obtain ⟨ll, lst1, hx, hl, hrel1, hinv1⟩ := take_loops_run hrel hinv h1
  rw [run_bind_ok hx]
  exact hk l ll st1 lst1 hl hrel1 hinv1 o st' hm

/-- What `enter_body` hands out. -/
structure BodySaveRel (b : arena.loop_spec.BodySave) (lb : IBodySave) : Prop where
  openCoreC : RelOn (fun _ => True) b.open_core_c lb.openCoreC absEIdx absEIdx
  openWhnfC : RelOn (fun _ => True) b.open_whnf_c lb.openWhnfC absEIdx absEIdx
  natVar : lb.natVar = b.nat_var.map absU
  openCoreI : Inv arena.handle.EIdx.Insts.Con_ron_coreRonHashmapHashable b.open_core_c
  openWhnfI : Inv arena.handle.EIdx.Insts.Con_ron_coreRonHashmapHashable b.open_whnf_c

theorem enter_body_run (hrel : AStateRel₀ pers st lst) (hinv : AStateInv pers st)
    {v : Option Std.U64} {b : arena.loop_spec.BodySave} {st' : arena.monad.AState}
    (hrun : arena.loop_spec.enter_body st v = ok (b, st')) :
    ∃ lb lst', (enterBody (v.map absU)).run lst = .ok (lb, lst') ∧ BodySaveRel b lb ∧
      AStateRel₀ pers st' lst' ∧ AStateInv pers st' := by
  rw [arena.loop_spec.enter_body] at hrun
  obtain ⟨m, hm, hrun⟩ := ConRon.Refine.bind_eq_ok_iff.mp hrun
  obtain ⟨i0, -, n0⟩ := ConRon.Refine.HashMap2.new_refines
    (HashableInst := arena.handle.EIdx.Insts.Con_ron_coreRonHashmapHashable) hm
  have h := Result.ok_injective hrun
  simp only [Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  have hl := hrel.caches.loops
  have hi := hinv.caches.loops
  exact ⟨_, _, rfl, ⟨hl.openCoreC, hl.openWhnfC, hl.natVar, hi.openCoreC, hi.openWhnfC⟩,
    { hrel with caches := { hrel.caches with loops := { hl with
        openCoreC := ConRon.Refine.HashMap2.RelOn_empty n0
        openWhnfC := ConRon.Refine.HashMap2.RelOn_empty n0
        natVar := rfl } } },
    { hinv with caches := { hinv.caches with loops := { hi with
        openCoreC := i0, openWhnfC := i0 } } }⟩

/-- The step `enter_body`. -/
theorem LS.enter_body {γ δ : Type} {R : γ → δ → Prop} {v : Option Std.U64}
    {k : arena.loop_spec.BodySave × arena.monad.AState →
      Result (core.result.Result γ kernel.core_types.CheckError × arena.monad.AState)}
    {g : IBodySave → AM δ} (hrel : AStateRel₀ pers st lst) (hinv : AStateInv pers st)
    (hk : ∀ b lb st1 lst1, BodySaveRel b lb → AStateRel₀ pers st1 lst1 → AStateInv pers st1 →
      LS pers R (k (b, st1)) lst1 (g lb)) :
    LS pers R (Std.bind (arena.loop_spec.enter_body st v) k) lst
      (enterBody (Option.map absU v) >>= g) := by
  intro o st' hm
  obtain ⟨⟨b, st1⟩, h1, hm⟩ := ConRon.Refine.bind_eq_ok_iff.mp hm
  obtain ⟨lb, lst1, hx, hl, hrel1, hinv1⟩ := enter_body_run hrel hinv h1
  rw [run_bind_ok hx]
  exact hk b lb st1 lst1 hl hrel1 hinv1 o st' hm

@[lockstep] theorem leave_body_ls (hrel : AStateRel₀ pers st lst) (hinv : AStateInv pers st)
    {b : arena.loop_spec.BodySave} {lb : IBodySave} (h : BodySaveRel b lb) :
    LSW pers (arena.loop_spec.leave_body st b) lst (leaveBody lb) := by
  intro st' hrun
  rw [arena.loop_spec.leave_body] at hrun
  obtain rfl := (Result.ok_injective hrun).symm
  exact ⟨(), _, rfl, trivial,
    { hrel with caches := { hrel.caches with loops := { hrel.caches.loops with
        openCoreC := h.openCoreC, openWhnfC := h.openWhnfC, natVar := h.natVar } } },
    { hinv with caches := { hinv.caches with loops := { hinv.caches.loops with
        openCoreC := h.openCoreI, openWhnfC := h.openWhnfI } } }⟩

/-- `put_loops` at what `take_loops` handed out. -/
@[lockstep] theorem put_loops_ls' (hrel : AStateRel₀ pers st lst) (hinv : AStateInv pers st)
    {l : arena.core_state.LoopState} {ll : ILoopState} (h : LoopsRel l ll) :
    LSW pers (arena.loop_spec.put_loops st l) lst (putLoops ll) := put_loops_ls hrel hinv h.1 h.2

end Tables

end ConRon.Refine2.Lockstep
