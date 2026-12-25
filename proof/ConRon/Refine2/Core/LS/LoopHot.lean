/-
# `ConRon.Refine2.Core.LS.LoopHot` — the definitions a normalised body calls

Theorem 2 of `arena::loop_spec`, last part: the walk over a term's definitions (`callees`, a memoised
reader) and the closure of the hot ones (`hot_closure`).
-/
import ConRon.Refine2.Core.LS.LoopSpecialise

-- the Core regions' `lockstep_simp` rules (scoped, task #97-P5-Core round 5)
open scoped ConRon.Refine2.Lockstep.CoreLSReg ConRon.Refine2.Lockstep.PA1.CoreLSReg ConRon.Refine2.Lockstep.PB.CoreLSReg ConRon.Refine2.Lockstep.PC1.CoreLSReg ConRon.Refine2.Lockstep.PC2.CoreLSReg

open Aeneas Aeneas.Std Result
open ConRon.Generated

attribute [-grind] U32.bv_eq_imp_eq UScalar.val_eq_imp

namespace ConRon.Refine2.Lockstep

open ConRon.Arena ConRon.Refine2
open ConRon.Refine.HashMap2 (Inv KeysOk RelOn)

/-- A vector of names, as the twin's array. -/
def absNIdxArr (v : alloc.vec.Vec arena.handle.NIdx) : Array NIdx := (v.val.map absNIdx).toArray

theorem absNIdxArr_push {out out1 : alloc.vec.Vec arena.handle.NIdx} {x : arena.handle.NIdx}
    (h : alloc.vec.Vec.push out x = ok out1) :
    absNIdxArr out1 = (absNIdxArr out).push (absNIdx x) := by
  simp [absNIdxArr, ConRon.Refine.vec_push_val h]

/-- The walk's answer: the names, and the nodes seen. -/
abbrev CalleesR (p : alloc.vec.Vec arena.handle.NIdx × ron.hashmap2.HashMap2 arena.handle.EIdx Bool)
    (b : Std.HashMap EIdx Bool × Array NIdx) : Prop :=
  b.2 = absNIdxArr p.1 ∧ ExprOps.LMemoRel p.2 b.1

/-- What the walk of either function says, unpacked: a memoised reader, whose state stays. -/
abbrev CalleesLS (pers : arena.store.PersTier) (st : arena.monad.AState) (lst : AState)
    (m : Result (core.result.Result (alloc.vec.Vec arena.handle.NIdx) kernel.core_types.CheckError ×
      ron.hashmap2.HashMap2 arena.handle.EIdx Bool)) (x : AM (Std.HashMap EIdx Bool × Array NIdx)) :
    Prop := LSRM pers CalleesR m st lst x

theorem seen_get_abs {rm : ron.hashmap2.HashMap2 arena.handle.EIdx Bool} {lm : Std.HashMap EIdx Bool}
    (hm : ExprOps.LMemoRel rm lm) {e : arena.handle.EIdx} {b : Bool}
    (h : arena.loop_spec.seen_get rm e = ok b) : lm[absEIdx e]?.isSome = b := by
  rw [arena.loop_spec.seen_get] at h
  obtain ⟨r, hr, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
  have hto := ConRon.Refine.HashMap2.get_refines_wf eidx_eq2 hm.2
    ConRon.Refine.HashMap2.KeysOk_true trivial hr
  rw [← hm.1 e trivial, ← hto]
  cases r <;> (cases Result.ok_injective h; rfl)

theorem seen_insert_abs {rm rm' : ron.hashmap2.HashMap2 arena.handle.EIdx Bool}
    {lm : Std.HashMap EIdx Bool} (hm : ExprOps.LMemoRel rm lm) {e : arena.handle.EIdx}
    {old : Option Bool}
    (h : ron.hashmap2.HashMap2.insert arena.handle.EIdx.Insts.Con_ron_coreRonHashmapHashable
      arena.handle.EIdx.Insts.Con_ron_coreRonHashmapEq2 rm e true = ok (old, rm')) :
    ExprOps.LMemoRel rm' (lm.insert (absEIdx e) true) :=
  memo_insert_step eidx_eq2 absEIdx_inj hm.2 hm.1 h

@[lockstep] theorem seen_get_ls {rm : ron.hashmap2.HashMap2 arena.handle.EIdx Bool}
    {lm : Std.HashMap EIdx Bool} (hm : ExprOps.LMemoRel rm lm) (e : arena.handle.EIdx) :
    LSP (arena.loop_spec.seen_get rm e) (fun b => (lm[absEIdx e]?).isSome = b) :=
  fun _ h => seen_get_abs hm h

@[lockstep] theorem seen_insert_ls {rm : ron.hashmap2.HashMap2 arena.handle.EIdx Bool}
    {lm : Std.HashMap EIdx Bool} (hm : ExprOps.LMemoRel rm lm) (e : arena.handle.EIdx) :
    LSP (ron.hashmap2.HashMap2.insert arena.handle.EIdx.Insts.Con_ron_coreRonHashmapHashable
      arena.handle.EIdx.Insts.Con_ron_coreRonHashmapEq2 rm e true)
      (fun p => ExprOps.LMemoRel p.2 (lm.insert (absEIdx e) true)) :=
  fun p h => seen_insert_abs hm (old := p.1) (rm' := p.2) h

/-- Both walks, at a fuel. -/
structure CalleesAll (n : Nat) : Prop where
  go : ∀ {pers st fe lfe lst rm lm} (fuel : Std.U64) (e : arena.handle.EIdx)
    (out : alloc.vec.Vec arena.handle.NIdx), fuel.val = n → AStateRel₀ pers st lst →
    AStateInv pers st → CoreCtx pers fe lfe → ExprOps.LMemoRel rm lm →
    CalleesLS pers st lst (arena.loop_spec.callees_go pers st fe rm fuel e out)
      (calleesGo lfe n (absEIdx e) (lm, absNIdxArr out))
  node : ∀ {pers st fe lfe lst rm lm} (fuel : Std.U64) (e : arena.handle.EIdx)
    (out : alloc.vec.Vec arena.handle.NIdx), fuel.val = n → AStateRel₀ pers st lst →
    AStateInv pers st → CoreCtx pers fe lfe → ExprOps.LMemoRel rm lm →
    CalleesLS pers st lst (arena.loop_spec.callees_node pers st fe rm fuel e out)
      (calleesNode lfe n (absEIdx e) (lm, absNIdxArr out))

set_option maxHeartbeats 2000000 in
-- one zip over the ten views of a node, each with its own insert and up to three calls
theorem callees_all (n : Nat) : CalleesAll n := by
  induction n with
  | zero =>
    constructor
    · intro pers st fe lfe lst rm lm fuel e out hn hrel hinv hctx hm
      unfold CalleesLS
      rw [arena.loop_spec.callees_go, calleesGo, ite_eq_left (by scalar_tac)]
      lockstep
    · intro pers st fe lfe lst rm lm fuel e out hn hrel hinv hctx hm
      unfold CalleesLS
      rw [arena.loop_spec.callees_node, calleesNode, ite_eq_left (by scalar_tac)]
      lockstep
  | succ n ih =>
    obtain ⟨ih1', ih2⟩ := ih
    unfold CalleesLS at ih1' ih2
    -- at any accumulator that is related
    have ih1 : ∀ {pers st fe lfe lst rm} (acc : Std.HashMap EIdx Bool × Array NIdx) (fuel : Std.U64)
        (e : arena.handle.EIdx) (out : alloc.vec.Vec arena.handle.NIdx), fuel.val = n →
        AStateRel₀ pers st lst → AStateInv pers st → CoreCtx pers fe lfe →
        acc.2 = absNIdxArr out → ExprOps.LMemoRel rm acc.1 →
        LSRM pers CalleesR (arena.loop_spec.callees_go pers st fe rm fuel e out) st lst
          (calleesGo lfe n (absEIdx e) acc) := by
      rintro pers st fe lfe lst rm ⟨lm, o⟩ fuel e out hn hrel hinv hctx rfl hm
      exact ih1' fuel e out hn hrel hinv hctx hm
    clear ih1'
    constructor
    · intro pers st fe lfe lst rm lm fuel e out hn hrel hinv hctx hm
      unfold CalleesLS
      rw [arena.loop_spec.callees_go, calleesGo, ite_eq_right (by scalar_tac)]
      lockstep
      exact LS.pure ⟨by simp [absNIdxArr, hP], hm⟩ hrel hinv
    · intro pers st fe lfe lst rm lm fuel e out hn hrel hinv hctx hm
      unfold CalleesLS
      rw [arena.loop_spec.callees_node, calleesNode, ite_eq_right (by scalar_tac)]
      lockstep

/-- con-leche: ConLeche/Cached/LoopSpec.lean:503-526 calleesGo — from the empty table. -/
@[lockstep] theorem callees_ls {pers st fe lfe lst} (hrel : AStateRel₀ pers st lst)
    (hinv : AStateInv pers st) (hctx : CoreCtx pers fe lfe) (e : arena.handle.EIdx)
    (out : alloc.vec.Vec arena.handle.NIdx) :
    LSR pers (fun a b => b = absNIdxArr a) (arena.loop_spec.callees pers st fe e out) st lst
      (callees lfe (absEIdx e) (absNIdxArr out)) := by
  intro o h
  rw [arena.loop_spec.callees] at h
  obtain ⟨m, hm, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
  obtain ⟨⟨r, m1⟩, hgo, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
  obtain rfl := (Result.ok_injective h).symm
  obtain ⟨i0, -, n0⟩ := ConRon.Refine.HashMap2.new_refines
    (HashableInst := arena.handle.EIdx.Insts.Con_ron_coreRonHashmapHashable) hm
  have hm0 : ExprOps.LMemoRel m ∅ := ⟨ConRon.Refine.HashMap2.RelOn_empty n0, i0⟩
  have hw := LSRM.apply ((callees_all _).go arena.core.CORE_WALK_FUEL e out rfl hrel hinv hctx hm0) hgo
  unfold callees
  rw [show (arena.core.CORE_WALK_FUEL).val = coreWalkFuel from core_walk_fuel_abs] at hw
  rw [store_run_bind']
  cases o with
  | Ok a =>
    obtain ⟨b, lst', hx, hR, h3, h4⟩ := hw
    exact ⟨b.2, lst', by rw [hx]; rfl, hR.1, h3, h4⟩
  | Err err => exact AErrSim.bind hw _

theorem hot_closure_aux (n : Nat) : ∀ {pers st fe lfe lst} (fuel : Std.U64)
    (work : alloc.vec.Vec arena.handle.NIdx) (i : Std.Usize), fuel.val = n →
    AStateRel₀ pers st lst → AStateInv pers st → CoreCtx pers fe lfe →
    LS pers (fun _ _ => True) (arena.loop_spec.hot_closure pers st fe fuel work i) lst
      (hotClosure lfe n (absNIdxArr work) (absSz i)) := by
  induction n with
  | zero =>
    intro pers st fe lfe lst fuel work i hn hrel hinv hctx
    rw [arena.loop_spec.hot_closure, hotClosure, ite_eq_left (by scalar_tac)]
    lockstep
  | succ n ih =>
    intro pers st fe lfe lst fuel work i hn hrel hinv hctx
    rw [arena.loop_spec.hot_closure, hotClosure, ite_eq_right (by scalar_tac)]
    dsimp only
    by_cases hi : i.val < work.val.length
    · rw [ite_eq_right (by scalar_tac), dite_eq_left (by simp [absNIdxArr, absSz]; omega)]
      refine LS.bind_eq fun n0 hn0 => ?_
      obtain ⟨_, hx⟩ := ExprOps.vecIndexAt hn0
      refine LS.bind_eq fun c hc => ?_
      have hcL : (absNIdxArr work)[absSz i]'(by simp [absNIdxArr, absSz]; omega) = absNIdx c := by
        rw [dupId_nidx _ _ hc]; simp [absNIdxArr, absSz, hx]
      rw [hcL]
      lockstep
    · rw [ite_eq_left (by scalar_tac), dite_eq_right (by simp [absNIdxArr, absSz]; omega)]
      exact LS.pure trivial hrel hinv

@[lockstep] theorem mark_hot_ls {pers st fe lfe lst} (hrel : AStateRel₀ pers st lst)
    (hinv : AStateInv pers st) (hctx : CoreCtx pers fe lfe) (e : arena.handle.EIdx) :
    LS pers (fun _ _ => True) (arena.loop_spec.mark_hot pers st fe e) lst
      (markHot lfe (absEIdx e)) := by
  rw [arena.loop_spec.mark_hot, markHot]
  refine LSR.bind (callees_ls hrel hinv hctx e _) rfl (fun _ => errArm_ok) ?_
  rintro work _ lst1 rfl hrel hinv
  rw [← core_walk_fuel_abs]
  exact hot_closure_aux _ arena.core.CORE_WALK_FUEL work 0#usize rfl hrel hinv hctx

end ConRon.Refine2.Lockstep
