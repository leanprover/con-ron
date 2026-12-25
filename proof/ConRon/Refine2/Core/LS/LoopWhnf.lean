/-
# `ConRon.Refine2.Core.LS.LoopWhnf` — `whnf` through the loop

Theorem 2 of `arena::core`, the loops' part: δ through the normalised values of hot definitions, one
step of `whnf`'s loop, its two budgeted loops, and the way in and out (`whnf_top`).
-/
import ConRon.Refine2.Core.LS.LoopRule
import ConRon.Refine2.Core.Arms.Loops

-- the Core regions' `lockstep_simp` rules (scoped, task #97-P5-Core round 5)
open scoped ConRon.Refine2.Lockstep.CoreLSReg ConRon.Refine2.Lockstep.PA1.CoreLSReg ConRon.Refine2.Lockstep.PB.CoreLSReg ConRon.Refine2.Lockstep.PC1.CoreLSReg ConRon.Refine2.Lockstep.PC2.CoreLSReg ConRon.Refine2.Lockstep.PD.CoreLSReg

open Aeneas Aeneas.Std Result
open ConRon.Generated

attribute [-grind] U32.bv_eq_imp_eq UScalar.val_eq_imp

attribute [local lockstep_simp] ConRon.Refine2.absIConstantVal

namespace ConRon.Refine2.Lockstep

open ConRon.Arena ConRon.Refine2
open ConRon.Refine2.Lockstep.PC2

/-! The components of a rule record, as the twin reads them. -/
attribute [local lockstep_simp] absIRecRule_ctor absIRecRule_nfields absIRecRule_fire
  absIRecRule_rhs absFired absWhnfStep

/-- Every relation of the unit answer is the equation. -/
theorem LS.unit {γ : Type} {pers : arena.store.PersTier} {m} {lst : AState} {x : AM Unit}
    (h : LS (α := γ) pers (fun _ _ => True) m lst x) : LS pers (fun _ b => b = ()) m lst x := by
  intro o st' hm
  have := h o st' hm
  cases o with
  | Err e => exact this
  | Ok a =>
    obtain ⟨b, lst', hx, -, h1, h2⟩ := this
    exact ⟨b, lst', hx, rfl, h1, h2⟩

/-- A read at the end of a function: its answer, wrapped. -/
theorem LSV.tail {γ δ : Type} {pers : arena.store.PersTier} {R : γ → δ → Prop} {m : Result γ}
    {st : arena.monad.AState} {lst : AState} {x : AM δ} (h : LSV pers R m st lst x) :
    LS pers R (Std.bind m fun o => ok (core.result.Result.Ok o, st)) lst x := by
  intro o st' hm
  obtain ⟨a, ha, h2⟩ := ConRon.Refine.bind_eq_ok_iff.mp hm
  cases Result.ok_injective h2
  exact h a ha

@[lockstep] theorem const_val_at_ls {pers st lst} {n : arena.handle.NIdx}
    {lps : alloc.vec.Vec arena.handle.NIdx} {value : arena.handle.EIdx} {us : arena.handle.LsIdx}
    (hx : ExprOpsHyp pers) (hrel : AStateRel₀ pers st lst) (hinv : AStateInv pers st) :
    LS pers (fun a b => b = absEIdx a) (arena.core.const_val_at pers st n lps value us) lst
      (constValAt (absNIdx n) (lps.val.map absNIdx) (absEIdx value) (absLsIdx us)) :=
  LS.ofSim₀ fun _ h => const_val_at_refines hx hrel hinv h

/-! ## δ in the loop: hot definitions -/

@[lockstep] theorem hot_value_ls {f : Nat} (hk : KnotRel f)
    {pers st mode eager lane fu fe lfe depth n us v k nargs lst}
    (hx : ExprOpsHyp pers) (hrel : AStateRel₀ pers st lst) (hinv : AStateInv pers st)
    (hctx : CoreCtx pers fe lfe) (hf : absU fu = f) :
    LS pers (fun a b => b = absEIdx a)
      (arena.core.hot_value pers st mode eager lane fu fe depth n us v k nargs) lst
      (hotValue (laneKnot (ConRon.Refine.absMode mode) eager lfe lane f) lfe (absU depth) (absNIdx n) (absLsIdx us) (absEIdx v) (absU k) (absU nargs)) := by
  rw [arena.core.hot_value, hotValue]
  lockstep_c2

section
attribute [local lockstep_simp] List.size_toArray List.length_map

@[lockstep] theorem unfold_hot_at_ls {f : Nat} (hk : KnotRel f)
    {pers st mode eager lane fu fe lfe depth e n us opn v lst}
    (hx : ExprOpsHyp pers) (hrel : AStateRel₀ pers st lst) (hinv : AStateInv pers st)
    (hctx : CoreCtx pers fe lfe) (hf : absU fu = f) :
    LS pers (fun a b => b = Option.map absEIdx a)
      (arena.core.unfold_hot_at pers st mode eager lane fu fe depth e n us opn v) lst
      (unfoldHotAt (laneKnot (ConRon.Refine.absMode mode) eager lfe lane f) lfe (absU depth) (absEIdx e) (absNIdx n) (absLsIdx us) opn (absEIdx v)) := by
  rw [arena.core.unfold_hot_at, unfoldHotAt]
  lockstep_c2

end

@[lockstep] theorem unfold_hot_ls {f : Nat} (hk : KnotRel f)
    {pers st mode eager lane fu fe lfe depth e n us opn lst}
    (hx : ExprOpsHyp pers) (hrel : AStateRel₀ pers st lst) (hinv : AStateInv pers st)
    (hctx : CoreCtx pers fe lfe) (hf : absU fu = f) :
    LS pers (fun a b => b = Option.map absEIdx a)
      (arena.core.unfold_hot pers st mode eager lane fu fe depth e n us opn) lst
      (unfoldHot (laneKnot (ConRon.Refine.absMode mode) eager lfe lane f) lfe (absU depth) (absEIdx e) (absNIdx n) (absLsIdx us) opn) := by
  rw [arena.core.unfold_hot, unfoldHot]
  lockstep_c2

@[lockstep] theorem unfold_loop_ls {f : Nat} (hk : KnotRel f)
    {pers st mode eager lane fu fe lfe depth body e lst}
    (hx : ExprOpsHyp pers) (hrel : AStateRel₀ pers st lst) (hinv : AStateInv pers st)
    (hctx : CoreCtx pers fe lfe) (hf : absU fu = f) :
    LS pers (fun a b => b = Option.map absEIdx a)
      (arena.core.unfold_loop pers st mode eager lane fu fe depth body e) lst
      (unfoldLoop (laneKnot (ConRon.Refine.absMode mode) eager lfe lane f) lfe (absU depth) body (absEIdx e)) := by
  rw [arena.core.unfold_loop, unfoldLoop]
  lockstep_c2

/-! ## Spines in the loop -/

@[lockstep] theorem whnf_app_iota_in_ls {f : Nat} (hk : KnotRel f)
    {pers st mode eager lane fu fe lfe depth node hd vargs rest i lst}
    (hx : ExprOpsHyp pers) (hrel : AStateRel₀ pers st lst) (hinv : AStateInv pers st)
    (hctx : CoreCtx pers fe lfe) (hf : absU fu = f) :
    LS pers (fun a b => b = Option.map absEIdx a)
      (arena.core.whnf_app_iota_in pers st mode eager lane fu fe depth node hd vargs rest i) lst
      (whnfAppIotaIn (ConRon.Refine.absMode mode) (laneKnot (ConRon.Refine.absMode mode) eager lfe lane f) lfe (absU depth) (absEIdx node) (absEIdx hd) (absEIdxArr vargs) (absEIdxArr rest) (absSz i)) := by
  rw [arena.core.whnf_app_iota_in, whnfAppIotaIn]
  lockstep_c2

section spine
attribute [local lockstep_simp] absEIdxArr ExprOps.absEIdxL List.push_toArray
  List.map_append List.map_cons List.map_nil List.nil_append List.size_toArray
  List.length_map List.getElem_toArray List.getElem_map map_getElem!_absEIdx

theorem whnf_app_in_aux {f : Nat} (hk : KnotRel f) (n : Nat) :
    ∀ {pers st mode eager lane fu fe lfe depth opn v hd vargs same args nodes i lst},
      ExprOpsHyp pers → args.val.length - (i : Std.Usize).val = n →
      AStateRel₀ pers st lst → AStateInv pers st → CoreCtx pers fe lfe → absU fu = f →
      LS pers (fun a b => b = absWhnfStep a)
        (arena.core.whnf_app_in pers st mode eager lane fu fe depth opn v hd vargs same args nodes i)
        lst
        (whnfAppIn (ConRon.Refine.absMode mode)
          (laneKnot (ConRon.Refine.absMode mode) eager lfe lane f)
          lfe (absU depth) opn (absEIdx v) (absEIdx hd) (absEIdxArr vargs) same (absEIdxArr args)
          (absEIdxArr nodes) (absSz i)) := by
  induction n with
  | zero =>
    intro pers st mode eager lane fu fe lfe depth opn v hd vargs same args nodes i lst hx hn hrel
      hinv hctx hf
    rw [arena.core.whnf_app_in, whnfAppIn]
    rw [dite_eq_right (by simp [absEIdxArr, absSz]; omega), ite_eq_left (by scalar_tac)]
    lockstep_core
  | succ k ih =>
    intro pers st mode eager lane fu fe lfe depth opn v hd vargs same args nodes i lst hx hn hrel
      hinv hctx hf
    rw [arena.core.whnf_app_in, whnfAppIn]
    rw [dite_eq_left (by simp [absEIdxArr, absSz]; omega), ite_eq_right (by scalar_tac)]
    lockstep_core

@[lockstep] theorem whnf_app_in_ls {f : Nat} (hk : KnotRel f)
    {pers st mode eager lane fu fe lfe depth opn v hd vargs same args nodes i lst}
    (hx : ExprOpsHyp pers) (hrel : AStateRel₀ pers st lst) (hinv : AStateInv pers st)
    (hctx : CoreCtx pers fe lfe) (hf : absU fu = f) :
    LS pers (fun a b => b = absWhnfStep a)
      (arena.core.whnf_app_in pers st mode eager lane fu fe depth opn v hd vargs same args nodes i) lst
      (whnfAppIn (ConRon.Refine.absMode mode) (laneKnot (ConRon.Refine.absMode mode) eager lfe lane f) lfe (absU depth) opn (absEIdx v) (absEIdx hd) (absEIdxArr vargs) same (absEIdxArr args) (absEIdxArr nodes) (absSz i)) :=
  whnf_app_in_aux hk _ hx rfl hrel hinv hctx hf

end spine

@[lockstep] theorem whnf_stuck_spec_ls {f : Nat} (hk : KnotRel f)
    {pers st mode eager lane fu fe lfe depth h e lst}
    (hx : ExprOpsHyp pers) (hrel : AStateRel₀ pers st lst) (hinv : AStateInv pers st)
    (hctx : CoreCtx pers fe lfe) (hf : absU fu = f) :
    LS pers (fun a b => b = absWhnfStep a)
      (arena.core.whnf_stuck_spec pers st mode eager lane fu fe depth h e) lst
      (whnfStuckSpec (ConRon.Refine.absMode mode) (laneKnot (ConRon.Refine.absMode mode) eager lfe lane f) lfe (absU depth) (absEIdx h) (absEIdx e)) := by
  rw [arena.core.whnf_stuck_spec, whnfStuckSpec]
  lockstep_c2

@[lockstep] theorem whnf_stuck_rec_ls {f : Nat} (hk : KnotRel f)
    {pers st mode eager lane fu fe lfe depth c us cv m_i r_p is_k rules e lst}
    (hx : ExprOpsHyp pers) (hrel : AStateRel₀ pers st lst) (hinv : AStateInv pers st)
    (hctx : CoreCtx pers fe lfe) (hf : absU fu = f) :
    LS pers (fun a b => b = absWhnfStep a)
      (arena.core.whnf_stuck_rec pers st mode eager lane fu fe depth c us cv m_i r_p is_k rules e) lst
      (whnfStuckRec (ConRon.Refine.absMode mode) (laneKnot (ConRon.Refine.absMode mode) eager lfe lane f) lfe (absU depth) (absNIdx c) (absLsIdx us) (absIConstantVal cv) (absU m_i) (absU r_p) is_k (rules.val.map absIRecRule) (absEIdx e)) := by
  rw [arena.core.whnf_stuck_rec, whnfStuckRec]
  lockstep_c2

@[lockstep] theorem whnf_stuck_in_ls {f : Nat} (hk : KnotRel f)
    {pers st mode eager lane fu fe lfe depth h e lst}
    (hx : ExprOpsHyp pers) (hrel : AStateRel₀ pers st lst) (hinv : AStateInv pers st)
    (hctx : CoreCtx pers fe lfe) (hf : absU fu = f) :
    LS pers (fun a b => b = absWhnfStep a)
      (arena.core.whnf_stuck_in pers st mode eager lane fu fe depth h e) lst
      (whnfStuckIn (ConRon.Refine.absMode mode) (laneKnot (ConRon.Refine.absMode mode) eager lfe lane f) lfe (absU depth) (absEIdx h) (absEIdx e)) := by
  rw [arena.core.whnf_stuck_in, whnfStuckIn]
  lockstep_c2

/-! ## Projections in the loop -/

@[lockstep] theorem proj_open_in_ls {pers st mode fe lfe sn i c lst}
    (hrel : AStateRel₀ pers st lst) (hinv : AStateInv pers st)
    (hctx : CoreCtx pers fe lfe) :
    LS pers (fun a b => b = absWhnfStep a)
      (arena.core.proj_open_in pers st mode fe sn i c) lst
      (projOpenIn (ConRon.Refine.absMode mode) lfe (absNIdx sn) (absU i) (absEIdx c)) := by
  rw [arena.core.proj_open_in, projOpenIn]
  lockstep_c2

@[lockstep] theorem proj_closed_in_ls {pers st mode fe lfe e sn i c lst}
    (hrel : AStateRel₀ pers st lst) (hinv : AStateInv pers st)
    (hctx : CoreCtx pers fe lfe) :
    LS pers (fun a b => b = absWhnfStep a)
      (arena.core.proj_closed_in pers st mode fe e sn i c) lst
      (projClosedIn (ConRon.Refine.absMode mode) lfe (absEIdx e) (absNIdx sn) (absU i) (absEIdx c)) := by
  rw [arena.core.proj_closed_in, projClosedIn]
  lockstep_c2

@[lockstep] theorem proj_in_loop_ls {f : Nat} (hk : KnotRel f)
    {pers st mode eager lane fu fe lfe depth e sn i pe lst}
    (_hx : ExprOpsHyp pers) (hrel : AStateRel₀ pers st lst) (hinv : AStateInv pers st)
    (hctx : CoreCtx pers fe lfe) (hf : absU fu = f) :
    LS pers (fun a b => b = absWhnfStep a)
      (arena.core.proj_in_loop pers st mode eager lane fu fe depth e sn i pe) lst
      (projInLoop (ConRon.Refine.absMode mode) (laneKnot (ConRon.Refine.absMode mode) eager lfe lane f) lfe (absU depth) (absEIdx e) (absNIdx sn) (absU i) (absEIdx pe)) := by
  rw [arena.core.proj_in_loop, projInLoop]
  lockstep_c2

/-! ## One step -/

@[lockstep] theorem whnf_core_head_in_ls {f : Nat} (hk : KnotRel f)
    {pers st mode eager lane fu fe lfe depth hot e hd args nodes lst}
    (hx : ExprOpsHyp pers) (hrel : AStateRel₀ pers st lst) (hinv : AStateInv pers st)
    (hctx : CoreCtx pers fe lfe) (hf : absU fu = f) :
    LS pers (fun a b => b = absWhnfStep a)
      (arena.core.whnf_core_head_in pers st mode eager lane fu fe depth hot e hd args nodes) lst
      (whnfCoreHeadIn (ConRon.Refine.absMode mode) (laneKnot (ConRon.Refine.absMode mode) eager lfe lane f) lfe (absU depth) hot (absEIdx e) (absEIdx hd) (absEIdxArr args) (absEIdxArr nodes)) := by
  rw [arena.core.whnf_core_head_in, whnfCoreHeadIn]
  lockstep_c2

@[lockstep] theorem whnf_core_step_app_in_ls {f : Nat} (hk : KnotRel f)
    {pers st mode eager lane fu fe lfe depth e lst}
    (hx : ExprOpsHyp pers) (hrel : AStateRel₀ pers st lst) (hinv : AStateInv pers st)
    (hctx : CoreCtx pers fe lfe) (hf : absU fu = f) :
    LS pers (fun a b => b = absWhnfStep a)
      (arena.core.whnf_core_step_app_in pers st mode eager lane fu fe depth e) lst
      (whnfCoreStepAppIn (ConRon.Refine.absMode mode) (laneKnot (ConRon.Refine.absMode mode) eager lfe lane f) lfe (absU depth) (absEIdx e)) := by
  rw [arena.core.whnf_core_step_app_in, whnfCoreStepAppIn]
  lockstep_c2

@[lockstep] theorem whnf_core_step_let_in_ls {pers st e v b lst}
    (hrel : AStateRel₀ pers st lst) (hinv : AStateInv pers st)
    :
    LS pers (fun a b => b = absWhnfStep a)
      (arena.core.whnf_core_step_let_in pers st e v b) lst
      (whnfCoreStepLetIn (absEIdx e) (absEIdx v) (absEIdx b)) := by
  rw [arena.core.whnf_core_step_let_in, whnfCoreStepLetIn]
  lockstep_c2

section
attribute [local lockstep_simp] isStuckHead

@[lockstep] theorem whnf_core_step_in_ls {f : Nat} (hk : KnotRel f)
    {pers st mode eager lane fu fe lfe depth h e lst}
    (hx : ExprOpsHyp pers) (hrel : AStateRel₀ pers st lst) (hinv : AStateInv pers st)
    (hctx : CoreCtx pers fe lfe) (hf : absU fu = f) :
    LS pers (fun a b => b = absWhnfStep a)
      (arena.core.whnf_core_step_in pers st mode eager lane fu fe depth h e) lst
      (whnfCoreStepIn (ConRon.Refine.absMode mode) (laneKnot (ConRon.Refine.absMode mode) eager lfe lane f) lfe (absU depth) (absEIdx h) (absEIdx e)) := by
  rw [arena.core.whnf_core_step_in, whnfCoreStepIn]
  lockstep_c2

end

/-! ## The memos of the loop -/

@[lockstep] theorem store_core_in_ls {pers st e r lst}
    (hrel : AStateRel₀ pers st lst) (hinv : AStateInv pers st)
    :
    LS pers (fun _ _ => True)
      (arena.core.store_core_in pers st e r) lst
      (storeCoreIn (absEIdx e) (absEIdx r)) := by
  rw [arena.core.store_core_in, storeCoreIn]
  lockstep_c2

theorem store_keys_in_aux (n : Nat) : ∀ {pers st lst} (pend : alloc.vec.Vec arena.handle.EIdx)
    (i : Std.Usize) (v : arena.handle.EIdx), pend.val.length - i.val = n →
    AStateRel₀ pers st lst → AStateInv pers st →
    LS pers (fun _ _ => True) (arena.core.store_keys_in pers st pend i v) lst
      (storeKeysIn (absEIdxArr pend) (absSz i) (absEIdx v)) := by
  induction n with
  | zero =>
    intro pers st lst pend i v hn hrel hinv
    rw [arena.core.store_keys_in, storeKeysIn, dite_eq_right (by simp [absEIdxArr, absSz]; omega),
      ite_eq_left (by scalar_tac)]
    lockstep_c2
  | succ n ih =>
    intro pers st lst pend i v hn hrel hinv
    rw [arena.core.store_keys_in, storeKeysIn, dite_eq_left (by simp [absEIdxArr, absSz]; omega),
      ite_eq_right (by scalar_tac)]
    refine LS.bind_eq fun e he => ?_
    obtain ⟨_, hx⟩ := ExprOps.vecIndexAt he
    rw [show (absEIdxArr pend)[absSz i]'(by simp [absEIdxArr, absSz]; omega) = absEIdx e by
      simp [absEIdxArr, absSz, hx]]
    lockstep_c2

@[lockstep] theorem store_keys_in_ls {pers st pend i v lst}
    (hrel : AStateRel₀ pers st lst) (hinv : AStateInv pers st)
    :
    LS pers (fun _ _ => True)
      (arena.core.store_keys_in pers st pend i v) lst
      (storeKeysIn (absEIdxArr pend) (absSz i) (absEIdx v)) :=
  store_keys_in_aux _ pend i v rfl hrel hinv

@[lockstep] theorem store_chain_in_ls {pers st pend pend_c v lst}
    (hrel : AStateRel₀ pers st lst) (hinv : AStateInv pers st)
    :
    LS pers (fun _ _ => True)
      (arena.core.store_chain_in pers st pend pend_c v) lst
      (storeChainIn (absEIdxArr pend) (absEIdxArr pend_c) (absEIdx v)) := by
  rw [arena.core.store_chain_in, storeChainIn]
  lockstep_c2

@[lockstep] theorem store_answer_in_ls {pers st pend pend_c v lst}
    (hrel : AStateRel₀ pers st lst) (hinv : AStateInv pers st)
    :
    LS pers (fun a b => b = absEIdx a)
      (arena.core.store_answer_in pers st pend pend_c v) lst
      (storeAnswerIn (absEIdxArr pend) (absEIdxArr pend_c) (absEIdx v)) := by
  rw [arena.core.store_answer_in, storeAnswerIn]
  lockstep_c2

@[lockstep] theorem whnf_core_lookup_in_ls {pers st e lst}
    (hrel : AStateRel₀ pers st lst) (hinv : AStateInv pers st)
    :
    LS pers (fun a b => b = Option.map absEIdx a)
      (arena.core.whnf_core_lookup_in pers st e) lst
      (whnfCoreLookupIn (absEIdx e)) := by
  rw [arena.core.whnf_core_lookup_in, whnfCoreLookupIn]
  lockstep_c2
  · exact (open_core_c_probe_ls hrel hinv e).tail
  · exact LSV.tail fun _ h => ⟨_, _, rfl, (whnf_core_probe_abs hrel hinv h).symm, hrel, hinv⟩
  · exact LSV.tail fun _ h => ⟨_, _, rfl, (whnf_core_probe_abs hrel hinv h).symm, hrel, hinv⟩

@[lockstep] theorem whnf_core_lookup_in_at_ls {pers st key e lst}
    (hrel : AStateRel₀ pers st lst) (hinv : AStateInv pers st)
    :
    LS pers (fun a b => b = Option.map absEIdx a)
      (arena.core.whnf_core_lookup_in_at pers st key e) lst
      (whnfCoreLookupInAt key (absEIdx e)) := by
  rw [arena.core.whnf_core_lookup_in_at, whnfCoreLookupInAt]
  lockstep_c2

/-! ## The head normalisation of the loop -/

set_option maxHeartbeats 4000000 in
theorem whnf_core_loop_in_aux {f : Nat} (hk : KnotRel f) (n : Nat) :
    ∀ {pers st mode eager lane fu fe lfe depth k cur pend pend_c lst},
      ExprOpsHyp pers → (k : Std.U64).val = n →
      AStateRel₀ pers st lst → AStateInv pers st → CoreCtx pers fe lfe → absU fu = f →
      LS pers (fun a b => b = absEIdx a)
        (arena.core.whnf_core_loop_in_loop pers st mode eager lane fu fe depth k cur pend
          pend_c) lst
        (whnfCoreLoopIn (ConRon.Refine.absMode mode)
          (laneKnot (ConRon.Refine.absMode mode) eager lfe lane f) lfe (absU depth) n
          (absEIdx cur) (absEIdxArr pend) (absEIdxArr pend_c)) := by
  induction n with
  | zero =>
    intro pers st mode eager lane fu fe lfe depth k cur pend pend_c lst hx hn hrel hinv hctx hf
    rw [arena.core.whnf_core_loop_in_loop, whnfCoreLoopIn, ite_eq_left (by scalar_tac)]
    lockstep_core
  | succ m ih =>
    intro pers st mode eager lane fu fe lfe depth k cur pend pend_c lst hx hn hrel hinv hctx hf
    rw [arena.core.whnf_core_loop_in_loop, whnfCoreLoopIn, ite_eq_right (by scalar_tac)]
    -- the easy-case test, read off the tag by hand (`whnf_core_stuck_tag_abs`)
    refine LS.bind_bool (fun b hb => whnf_core_stuck_tag_abs hb) ?_
    by_cases hs : whnfCoreStuckTag (absEIdx cur) = true
    · rw [ite_eq_left hs, ite_eq_left hs]
      lockstep_core
    · rw [ite_eq_right hs, ite_eq_right hs]
      lockstep_core
      all_goals
        rw [push_key_eq ‹arena.core.push_key _ _ _ = ok _›,
          push_cheap_key_eq ‹arena.core.push_cheap_key _ _ _ _ = ok _›]
        lockstep_core

theorem whnf_core_loop_fuel_abs' : (arena.core.WHNF_CORE_LOOP_FUEL).val = whnfCoreLoopFuel := by
  rw [arena.core.WHNF_CORE_LOOP_FUEL, whnfCoreLoopFuel]; rfl

/-- **`BodyRel.whnfCoreIn`**, in lockstep. -/
theorem whnf_core_loop_in_ls {f : Nat} (hk : KnotRel f)
    {pers st mode eager lane fu fe lfe depth e lst}
    (hx : ExprOpsHyp pers) (hrel : AStateRel₀ pers st lst) (hinv : AStateInv pers st)
    (hctx : CoreCtx pers fe lfe) (hf : absU fu = f) :
    LS pers (fun a b => b = absEIdx a)
      (arena.core.whnf_core_loop_in pers st mode eager lane fu fe depth
        arena.core.WHNF_CORE_LOOP_FUEL e) lst
      (whnfCoreLoopIn (ConRon.Refine.absMode mode)
        (laneKnot (ConRon.Refine.absMode mode) eager lfe lane f) lfe (absU depth) whnfCoreLoopFuel
        (absEIdx e) #[] #[]) := by
  rw [arena.core.whnf_core_loop_in]
  refine LS.bind_eq fun cur hc => ?_
  rw [dupId_eidx _ _ hc]
  exact whnf_core_loop_in_aux hk _ hx whnf_core_loop_fuel_abs' hrel hinv hctx hf

/-! ## The reduction loop -/

@[lockstep] theorem delta_in_ls {f : Nat} (hk : KnotRel f)
    {pers st mode eager lane fu fe lfe depth e lst}
    (hx : ExprOpsHyp pers) (hrel : AStateRel₀ pers st lst) (hinv : AStateInv pers st)
    (hctx : CoreCtx pers fe lfe) (hf : absU fu = f) :
    LS pers (fun a b => b = Option.map absEIdx a)
      (arena.core.delta_in pers st mode eager lane fu fe depth e) lst
      (deltaIn (laneKnot (ConRon.Refine.absMode mode) eager lfe lane f) lfe (absU depth) (absEIdx e)) := by
  rw [arena.core.delta_in, deltaIn]
  lockstep_c2

@[lockstep] theorem whnf_step_in_ls {f : Nat} (hk : KnotRel f)
    {pers st mode eager lane fu fe lfe depth e lst}
    (hx : ExprOpsHyp pers) (hrel : AStateRel₀ pers st lst) (hinv : AStateInv pers st)
    (hctx : CoreCtx pers fe lfe) (hf : absU fu = f) :
    LS pers (fun a b => b = absWhnfStep a)
      (arena.core.whnf_step_in pers st mode eager lane fu fe depth e) lst
      (whnfStepIn (laneKnot (ConRon.Refine.absMode mode) eager lfe lane f) lfe (absU depth) (absEIdx e)) := by
  rw [arena.core.whnf_step_in, whnfStepIn]
  lockstep_c2

theorem whnf_loop_in_aux {f : Nat} (hk : KnotRel f) (n : Nat) :
    ∀ {pers st mode eager lane fu fe lfe depth k cur lst},
      ExprOpsHyp pers → (k : Std.U64).val = n →
      AStateRel₀ pers st lst → AStateInv pers st → CoreCtx pers fe lfe → absU fu = f →
      LS pers (fun a b => b = absEIdx a)
        (arena.core.whnf_loop_in_loop pers st mode eager lane fu fe depth k cur) lst
        (whnfLoopIn (laneKnot (ConRon.Refine.absMode mode) eager lfe lane f) lfe (absU depth) n
          (absEIdx cur)) := by
  induction n with
  | zero =>
    intro pers st mode eager lane fu fe lfe depth k cur lst hx hn hrel hinv hctx hf
    rw [arena.core.whnf_loop_in_loop, whnfLoopIn, ite_eq_left (by scalar_tac)]
    lockstep_c2
  | succ m ih =>
    intro pers st mode eager lane fu fe lfe depth k cur lst hx hn hrel hinv hctx hf
    rw [arena.core.whnf_loop_in_loop, whnfLoopIn, ite_eq_right (by scalar_tac)]
    lockstep_c2

theorem whnf_loop_fuel_abs' : (arena.core.WHNF_LOOP_FUEL).val = whnfLoopFuel := by
  rw [arena.core.WHNF_LOOP_FUEL, whnfLoopFuel]; rfl

/-- **`BodyRel.whnfBodyIn`**, in lockstep. -/
@[lockstep] theorem whnf_body_in_ls {f : Nat} (hk : KnotRel f)
    {pers st mode eager lane fu fe lfe depth e lst}
    (hx : ExprOpsHyp pers) (hrel : AStateRel₀ pers st lst) (hinv : AStateInv pers st)
    (hctx : CoreCtx pers fe lfe) (hf : absU fu = f) :
    LS pers (fun a b => b = absEIdx a)
      (arena.core.whnf_body_in pers st mode eager lane fu fe depth e) lst
      (whnfBodyIn (laneKnot (ConRon.Refine.absMode mode) eager lfe lane f) lfe (absU depth)
        (absEIdx e)) := by
  rw [arena.core.whnf_body_in, arena.core.whnf_loop_in, whnfBodyIn]
  refine LS.bind_eq fun cur hc => ?_
  rw [dupId_eidx _ _ hc]
  exact whnf_loop_in_aux hk _ hx whnf_loop_fuel_abs' hrel hinv hctx hf

theorem whnf_rule_loop_aux {f : Nat} (hk : KnotRel f) (n : Nat) :
    ∀ {pers st mode eager lane fu fe lfe depth k cur lst},
      ExprOpsHyp pers → (k : Std.U64).val = n →
      AStateRel₀ pers st lst → AStateInv pers st → CoreCtx pers fe lfe → absU fu = f →
      LS pers (fun a b => b = absEIdx a)
        (arena.core.whnf_rule_loop_loop pers st mode eager lane fu fe depth k cur) lst
        (whnfRuleLoop (laneKnot (ConRon.Refine.absMode mode) eager lfe lane f) lfe (absU depth) n
          (absEIdx cur)) := by
  induction n with
  | zero =>
    intro pers st mode eager lane fu fe lfe depth k cur lst hx hn hrel hinv hctx hf
    rw [arena.core.whnf_rule_loop_loop, whnfRuleLoop, ite_eq_left (by scalar_tac)]
    lockstep_c2
  | succ m ih =>
    intro pers st mode eager lane fu fe lfe depth k cur lst hx hn hrel hinv hctx hf
    rw [arena.core.whnf_rule_loop_loop, whnfRuleLoop, ite_eq_right (by scalar_tac)]
    lockstep_c2

/-- **`BodyRel.whnfRuleBody`**, in lockstep. -/
@[lockstep] theorem whnf_rule_body_ls {f : Nat} (hk : KnotRel f)
    {pers st mode eager lane fu fe lfe depth e lst}
    (hx : ExprOpsHyp pers) (hrel : AStateRel₀ pers st lst) (hinv : AStateInv pers st)
    (hctx : CoreCtx pers fe lfe) (hf : absU fu = f) :
    LS pers (fun a b => b = absEIdx a)
      (arena.core.whnf_rule_body pers st mode eager lane fu fe depth e) lst
      (whnfRuleBody (laneKnot (ConRon.Refine.absMode mode) eager lfe lane f) lfe (absU depth)
        (absEIdx e)) := by
  rw [arena.core.whnf_rule_body, arena.core.whnf_rule_loop, whnfRuleBody]
  refine LS.bind_eq fun cur hc => ?_
  rw [dupId_eidx _ _ hc]
  exact whnf_rule_loop_aux hk _ hx whnf_loop_fuel_abs' hrel hinv hctx hf

@[lockstep] theorem whnf_body_ls {f : Nat} (hk : KnotRel f)
    {pers st mode eager lane fu fe lfe depth e lst}
    (hx : ExprOpsHyp pers) (hrel : AStateRel₀ pers st lst) (hinv : AStateInv pers st)
    (hctx : CoreCtx pers fe lfe) (hf : absU fu = f) :
    LS pers (fun a b => b = absEIdx a)
      (arena.core.whnf_body pers st mode eager lane fu fe depth e) lst
      (whnfBody (laneKnot (ConRon.Refine.absMode mode) eager lfe lane f) lfe (absU depth)
        (absEIdx e)) := LS.ofSim₀ fun _ h => whnf_body_refines hk hx hrel hinv hctx hf h

@[lockstep] theorem whnf_enter_ls {f : Nat} (hk : KnotRel f)
    {pers st mode eager lane fu fe lfe depth e lst}
    (hx : ExprOpsHyp pers) (hrel : AStateRel₀ pers st lst) (hinv : AStateInv pers st)
    (hctx : CoreCtx pers fe lfe) (hf : absU fu = f) :
    LS pers (fun a b => b = absEIdx a)
      (arena.core.whnf_enter pers st mode eager lane fu fe depth e) lst
      (whnfEnter (laneKnot (ConRon.Refine.absMode mode) eager lfe lane f) lfe (absU depth) (absEIdx e)) := by
  rw [arena.core.whnf_enter, whnfEnter]
  lockstep_c2

@[lockstep] theorem whnf_through_ls {f : Nat} (hk : KnotRel f)
    {pers st mode eager lane fu fe lfe depth e lst}
    (hx : ExprOpsHyp pers) (hrel : AStateRel₀ pers st lst) (hinv : AStateInv pers st)
    (hctx : CoreCtx pers fe lfe) (hf : absU fu = f) :
    LS pers (fun a b => b = absEIdx a)
      (arena.core.whnf_through pers st mode eager lane fu fe depth e) lst
      (whnfThrough (laneKnot (ConRon.Refine.absMode mode) eager lfe lane f) lfe (absU depth) (absEIdx e)) := by
  rw [arena.core.whnf_through, whnfThrough]
  lockstep_c2

/-- **`BodyRel.whnf`**, in lockstep. -/
@[lockstep] theorem whnf_top_ls {f : Nat} (hk : KnotRel f)
    {pers st mode eager lane fu fe lfe depth e lst}
    (hx : ExprOpsHyp pers) (hrel : AStateRel₀ pers st lst) (hinv : AStateInv pers st)
    (hctx : CoreCtx pers fe lfe) (hf : absU fu = f) :
    LS pers (fun a b => b = absEIdx a)
      (arena.core.whnf_top pers st mode eager lane fu fe depth e) lst
      (whnfTop (laneKnot (ConRon.Refine.absMode mode) eager lfe lane f) lfe (absU depth) (absEIdx e)) := by
  rw [arena.core.whnf_top, whnfTop]
  refine LS.twin_get_bind ?_
  rw [hrel.pins.loopPartialEval]
  cases st.pins.loop_partial_eval <;> simp only [Bool.false_eq_true, ite_true, ite_false] <;>
    lockstep_c2

@[lockstep] theorem whnf_lookup_in_ls {pers st e lst}
    (hrel : AStateRel₀ pers st lst) (hinv : AStateInv pers st)
    :
    LS pers (fun a b => b = Option.map absEIdx a)
      (arena.core.whnf_lookup_in pers st e) lst
      (whnfLookupIn (absEIdx e)) := by
  rw [arena.core.whnf_lookup_in, whnfLookupIn]
  lockstep_c2
  · exact (open_whnf_c_probe_ls hrel hinv e).tail
  · exact LSV.tail fun _ h => ⟨_, _, rfl, (whnf_probe_abs hrel hinv h).symm, hrel, hinv⟩

@[lockstep] theorem whnf_store_in_ls {pers st e r lst}
    (hrel : AStateRel₀ pers st lst) (hinv : AStateInv pers st)
    :
    LS pers (fun _ _ => True)
      (arena.core.whnf_store_in pers st e r) lst
      (whnfStoreIn (absEIdx e) (absEIdx r)) := by
  rw [arena.core.whnf_store_in, whnfStoreIn]
  lockstep_c2

end ConRon.Refine2.Lockstep
