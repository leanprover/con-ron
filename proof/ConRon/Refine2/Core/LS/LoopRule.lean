/-
# `ConRon.Refine2.Core.LS.LoopRule` — the rules of a specialised recursor

Theorem 2 of `arena::core`, the loops' part: a rule normalised and stored (`spec_rule`), the rule that
a major premise fires (`loop_rule`), and the ι step of `whnf`'s loop (`iota_loops`).
-/
import ConRon.Refine2.Core.LS.LoopIota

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
  absIRecRule_rhs

/-- A fired rule and the constructor's arguments. -/
def absFired (p : arena.env.IRecRule × alloc.vec.Vec arena.handle.EIdx) : IRecRule × Array EIdx :=
  (absIRecRule p.1, absEIdxArr p.2)

attribute [local lockstep_simp] absFired

@[local lockstep_simp] theorem absProjsFrom_zero_length
    (ps : alloc.vec.Vec (arena.handle.NIdx × Std.U64)) :
    (absProjsFrom ps 0#usize).length = ps.val.length := by simp [absProjsFrom]

@[lockstep] theorem under_lam_ls (v : Option Std.U64) :
    LSP (arena.core.under_lam v) (fun r => TwinEq (underLam (Option.map absU v)) (Option.map absU r)) := by
  intro r h
  rw [arena.core.under_lam.eq_def] at h
  cases v with
  | none => cases Result.ok_injective h; rfl
  | some i =>
    obtain ⟨i1, h1, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
    cases Result.ok_injective h
    have := absU_add_one h1
    simp [TwinEq, underLam, this]

/-- A copied range of arguments, onto any accumulator. -/
@[lockstep] theorem eidx_copy_upto_onto_ls (xs out : alloc.vec.Vec arena.handle.EIdx)
    (k i : Std.Usize) :
    LSP (arena.expr_ops.eidx_copy_upto xs k i out)
      (fun r => TwinEq (eidxCopyUpto (absEIdxArr xs) (absSz k) (absSz i) (absEIdxArr out))
        (absEIdxArr r)) :=
  fun _ h => (eidx_copy_upto_abs h).symm

/-- The clamped successor of a stored count, in the twin's spelling. -/
theorem clamp_succ {m x : Std.U64} {n : Nat} {a : Std.Usize} (h : x.val = m.val + (1#u64).val)
    (hc : TwinEq (clampTo x.val n) (absSz a)) : clampTo (m.val + 1) n = absSz a := by
  rw [h] at hc; exact hc

/-! `ruleAtNat`, case by case. -/

theorem ruleAtNat_zero {sr : ISpecRec} {rz : IRecRule} {tl : List IRecRule} (h : sr.isNat = true)
    (hr : sr.rules = rz :: tl) : ruleAtNat sr 0 = pure (some (rz, #[])) := by
  unfold ruleAtNat; rw [h, hr]

theorem ruleAtNat_succ {sr : ISpecRec} {rz rs : IRecRule} {tl : List IRecRule} {k : Nat}
    (h : sr.isNat = true) (hr : sr.rules = rz :: rs :: tl) :
    ruleAtNat sr (k + 1) = (do let l ← internLitE (.natVal k); pure (some (rs, #[l]))) := by
  unfold ruleAtNat; rw [h, hr]

theorem ruleAtNat_other {sr : ISpecRec} {n : Nat}
    (h : sr.isNat = false ∨ sr.rules = [] ∨ (n ≠ 0 ∧ sr.rules.length = 1)) :
    ruleAtNat sr n = (do let m ← natLitToConstructor n; ruleAtMajor sr m) := by
  unfold ruleAtNat
  split
  · next h1 h2 => rcases h with h | h | h <;> simp_all
  · next h1 h2 => rcases h with h | h | h <;> simp_all
  · rfl

/-! ## A rule, normalised -/

@[lockstep] theorem norm_body_ls {f : Nat} (hk : KnotRel f)
    {pers st mode eager lane fu fe lfe depth v body lst}
    (_hx : ExprOpsHyp pers) (hrel : AStateRel₀ pers st lst) (hinv : AStateInv pers st)
    (hctx : CoreCtx pers fe lfe) (hf : absU fu = f) :
    LS pers (fun a b => b = absEIdx a)
      (arena.core.norm_body pers st mode eager lane fu fe depth v body) lst
      (normBody (laneKnot (ConRon.Refine.absMode mode) eager lfe lane f) lfe (absU depth) (Option.map absU v) (absEIdx body)) := by
  rw [arena.core.norm_body, normBody]
  refine LS.enter_body ‹_› ‹_› fun b lb st1 lst1 hb hrel hinv => ?_
  lockstep_c2

theorem norm_extra_aux {f : Nat} (hk : KnotRel f) (n : Nat) :
    ∀ {pers st mode eager lane fu fe lfe depth ex v b lst}, absU ex = n →
      ExprOpsHyp pers → AStateRel₀ pers st lst → AStateInv pers st → CoreCtx pers fe lfe →
      absU fu = f →
      LS pers (fun a b => b = absEIdx a)
        (arena.core.norm_extra pers st mode eager lane fu fe depth ex v b) lst
        (normExtra (laneKnot (ConRon.Refine.absMode mode) eager lfe lane f) lfe (absU depth) n
          (Option.map absU v) (absEIdx b)) := by
  induction n with
  | zero =>
    intro pers st mode eager lane fu fe lfe depth ex v b lst hn hx hrel hinv hctx hf
    rw [arena.core.norm_extra, normExtra, ite_eq_left (by scalar_tac)]
    lockstep_c2
  | succ n ih =>
    intro pers st mode eager lane fu fe lfe depth ex v b lst hn hx hrel hinv hctx hf
    rw [arena.core.norm_extra, normExtra, ite_eq_right (by scalar_tac)]
    lockstep_c2

@[lockstep] theorem norm_extra_ls {f : Nat} (hk : KnotRel f)
    {pers st mode eager lane fu fe lfe depth ex v b lst}
    (hx : ExprOpsHyp pers) (hrel : AStateRel₀ pers st lst) (hinv : AStateInv pers st)
    (hctx : CoreCtx pers fe lfe) (hf : absU fu = f) :
    LS pers (fun a b => b = absEIdx a)
      (arena.core.norm_extra pers st mode eager lane fu fe depth ex v b) lst
      (normExtra (laneKnot (ConRon.Refine.absMode mode) eager lfe lane f) lfe (absU depth) (absU ex) (Option.map absU v) (absEIdx b)) :=
  norm_extra_aux hk _ rfl hx hrel hinv hctx hf

theorem norm_under_lams_aux {f : Nat} (hk : KnotRel f) (n : Nat) :
    ∀ {pers st mode eager lane fu fe lfe depth v ex m b lst}, absU m = n →
      ExprOpsHyp pers → AStateRel₀ pers st lst → AStateInv pers st → CoreCtx pers fe lfe →
      absU fu = f →
      LS pers (fun a b => b = absEIdx a)
        (arena.core.norm_under_lams pers st mode eager lane fu fe depth v ex m b) lst
        (normUnderLams (laneKnot (ConRon.Refine.absMode mode) eager lfe lane f) lfe (absU depth)
          (Option.map absU v) (absU ex) n (absEIdx b)) := by
  induction n with
  | zero =>
    intro pers st mode eager lane fu fe lfe depth v ex m b lst hn hx hrel hinv hctx hf
    rw [arena.core.norm_under_lams, normUnderLams, ite_eq_left (by scalar_tac)]
    lockstep_c2
  | succ n ih =>
    intro pers st mode eager lane fu fe lfe depth v ex m b lst hn hx hrel hinv hctx hf
    rw [arena.core.norm_under_lams, normUnderLams, ite_eq_right (by scalar_tac)]
    lockstep_c2

@[lockstep] theorem norm_under_lams_ls {f : Nat} (hk : KnotRel f)
    {pers st mode eager lane fu fe lfe depth v ex n b lst}
    (hx : ExprOpsHyp pers) (hrel : AStateRel₀ pers st lst) (hinv : AStateInv pers st)
    (hctx : CoreCtx pers fe lfe) (hf : absU fu = f) :
    LS pers (fun a b => b = absEIdx a)
      (arena.core.norm_under_lams pers st mode eager lane fu fe depth v ex n b) lst
      (normUnderLams (laneKnot (ConRon.Refine.absMode mode) eager lfe lane f) lfe (absU depth) (Option.map absU v) (absU ex) (absU n) (absEIdx b)) :=
  norm_under_lams_aux hk _ rfl hx hrel hinv hctx hf

@[lockstep] theorem norm_rule_ls {f : Nat} (hk : KnotRel f)
    {pers st mode eager lane fu fe lfe depth i ctor ex v n body lst}
    (hx : ExprOpsHyp pers) (hrel : AStateRel₀ pers st lst) (hinv : AStateInv pers st)
    (hctx : CoreCtx pers fe lfe) (hf : absU fu = f) :
    LS pers (fun a b => b = absEIdx a)
      (arena.core.norm_rule pers st mode eager lane fu fe depth i ctor ex v n body) lst
      (normRule (laneKnot (ConRon.Refine.absMode mode) eager lfe lane f) lfe (absU depth) (absU i) (absNIdx ctor) (absU ex) (Option.map absU v) (absU n) (absEIdx body)) := by
  rw [arena.core.norm_rule, normRule]
  lockstep_c2

@[lockstep] theorem spec_rule_root_ls {f : Nat} (hk : KnotRel f)
    {pers st mode eager lane fu fe lfe depth i sr rl ex lst}
    (hx : ExprOpsHyp pers) (hrel : AStateRel₀ pers st lst) (hinv : AStateInv pers st)
    (hctx : CoreCtx pers fe lfe) (hf : absU fu = f) :
    LS pers (fun a b => b = absEIdx a)
      (arena.core.spec_rule_root pers st mode eager lane fu fe depth i sr rl ex) lst
      (specRuleRoot (laneKnot (ConRon.Refine.absMode mode) eager lfe lane f) lfe (absU depth) (absU i) (absSpecRec sr) (absIRecRule rl) (absU ex)) := by
  rw [arena.core.spec_rule_root, specRuleRoot]
  lockstep_c2

@[lockstep] theorem spec_rule_proj_ls {f : Nat} (hk : KnotRel f)
    {pers st mode eager lane fu fe lfe depth i sr root rl ex lst}
    (hx : ExprOpsHyp pers) (hrel : AStateRel₀ pers st lst) (hinv : AStateInv pers st)
    (hctx : CoreCtx pers fe lfe) (hf : absU fu = f) :
    LS pers (fun a b => b = absEIdx a)
      (arena.core.spec_rule_proj pers st mode eager lane fu fe depth i sr root rl ex) lst
      (specRuleProj (laneKnot (ConRon.Refine.absMode mode) eager lfe lane f) lfe (absU depth) (absU i) (absSpecRec sr) (absSpecRec root) (absIRecRule rl) (absU ex)) := by
  rw [arena.core.spec_rule_proj, specRuleProj]
  lockstep_c2

@[lockstep] theorem norm_spec_rule_ls {f : Nat} (hk : KnotRel f)
    {pers st mode eager lane fu fe lfe depth i sr rl ex lst}
    (hx : ExprOpsHyp pers) (hrel : AStateRel₀ pers st lst) (hinv : AStateInv pers st)
    (hctx : CoreCtx pers fe lfe) (hf : absU fu = f) :
    LS pers (fun a b => b = absEIdx a)
      (arena.core.norm_spec_rule pers st mode eager lane fu fe depth i sr rl ex) lst
      (normSpecRule (laneKnot (ConRon.Refine.absMode mode) eager lfe lane f) lfe (absU depth) (absU i) (absSpecRec sr) (absIRecRule rl) (absU ex)) := by
  rw [arena.core.norm_spec_rule, normSpecRule]
  lockstep_c2

@[lockstep] theorem spec_rule_stored_ls {pers st fe lfe sr rl lst}
    (hx : ExprOpsHyp pers) (hrel : AStateRel₀ pers st lst) (hinv : AStateInv pers st)
    (hctx : CoreCtx pers fe lfe) :
    LS pers (fun a b => b = absEIdx a)
      (arena.core.spec_rule_stored pers st fe sr rl) lst
      (specRuleStored lfe (absSpecRec sr) (absIRecRule rl)) := by
  rw [arena.core.spec_rule_stored, specRuleStored]
  lockstep_c2

@[lockstep] theorem spec_rule_ls{f : Nat} (hk : KnotRel f)
    {pers st mode eager lane fu fe lfe depth i sr rl ex lst}
    (hx : ExprOpsHyp pers) (hrel : AStateRel₀ pers st lst) (hinv : AStateInv pers st)
    (hctx : CoreCtx pers fe lfe) (hf : absU fu = f) :
    LS pers (fun a b => b = absEIdx a)
      (arena.core.spec_rule pers st mode eager lane fu fe depth i sr rl ex) lst
      (specRule (laneKnot (ConRon.Refine.absMode mode) eager lfe lane f) lfe (absU depth) (absU i) (absSpecRec sr) (absIRecRule rl) (absU ex)) := by
  rw [arena.core.spec_rule, specRule]
  lockstep_c2

/-! ## The rule that a major premise fires -/

@[lockstep] theorem rule_at_major_ls {pers st sr m lst}
    (hrel : AStateRel₀ pers st lst) (hinv : AStateInv pers st)
    :
    LSR pers (fun a b => b = Option.map absFired a)
      (arena.core.rule_at_major pers st sr m) st lst
      (ruleAtMajor (absSpecRec sr) (absEIdx m)) := by
  apply LSR.of_LS
  rw [arena.core.rule_at_major, ruleAtMajor]
  lockstep_c2

@[lockstep] theorem rule_at_nat_ls {pers st sr n lst}
    (hrel : AStateRel₀ pers st lst) (hinv : AStateInv pers st) (hn : ConRon.Refine.Nat.NatWF n)
    :
    LS pers (fun a b => b = Option.map absFired a)
      (arena.core.rule_at_nat pers st sr n) lst
      (ruleAtNat (absSpecRec sr) (ConRon.Refine.Nat.toNat n)) := by
  rw [arena.core.rule_at_nat]
  have hlit : LS pers (fun a b => b = Option.map absFired a)
      (do
        let (r, st1) ← arena.core.nat_lit_to_constructor pers st n
        match r with
        | core.result.Result.Ok m =>
          let r1 ← arena.core.rule_at_major pers st1 sr m
          ok (r1, st1)
        | core.result.Result.Err er => ok (core.result.Result.Err er, st1)) lst
      (do let m ← natLitToConstructor (ConRon.Refine.Nat.toNat n); ruleAtMajor (absSpecRec sr) m) := by
    lockstep_c2
  by_cases hs : sr.is_nat = true
  · simp only [hs, ite_true]
    refine LS.bind_eq fun b hb => ?_
    obtain rfl := ConRon.Refine.Nat.is_zero_refines hn hb
    by_cases h0 : ConRon.Refine.Nat.toNat n = 0
    · simp only [h0, decide_true, ite_true] at hlit ⊢
      rcases hr : sr.rules.val with _ | ⟨rz, tl⟩
      · rw [ite_eq_right (by scalar_tac)]
        rw [ruleAtNat_other (Or.inr (Or.inl (by simp [absSpecRec, hr])))]
        exact hlit
      · have hl := congrArg List.length hr
        simp only [List.length_cons] at hl
        rw [ite_eq_left (by scalar_tac), ruleAtNat_zero (rz := absIRecRule rz)
          (tl := tl.map absIRecRule) hs (by simp [absSpecRec, hr])]
        lockstep_c2
    · simp only [h0, decide_false, Bool.false_eq_true, ite_false]
      obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero h0
      rcases hr : sr.rules.val with _ | ⟨rz, _ | ⟨r1, tl⟩⟩
      · rw [ite_eq_right (by scalar_tac)]
        rw [ruleAtNat_other (Or.inr (Or.inl (by simp [absSpecRec, hr])))]
        exact hlit
      · have hl := congrArg List.length hr
        simp only [List.length_cons, List.length_nil] at hl
        rw [ite_eq_right (by scalar_tac)]
        rw [ruleAtNat_other (Or.inr (Or.inr ⟨h0, by simp [absSpecRec, hr]⟩))]
        exact hlit
      · have hl := congrArg List.length hr
        simp only [List.length_cons] at hl
        rw [ite_eq_left (by scalar_tac), hk, Nat.succ_eq_add_one, ruleAtNat_succ
          (rz := absIRecRule rz) (rs := absIRecRule r1) (tl := tl.map absIRecRule) hs
          (by simp [absSpecRec, hr])]
        simp only [ConRon.Refine.ptr_new_eq, bind_ok]
        lockstep_c2
        exact LS.pure (by simp [absFired, absEIdxArr, alloc.vec.Vec.with_capacity,
          ‹_ = _ ++ [_]›]) ‹_› ‹_›
  · simp only [hs, Bool.false_eq_true, ite_false]
    rw [ruleAtNat_other (Or.inl (by simpa [absSpecRec] using hs))]
    exact hlit

@[lockstep] theorem rule_at_answer_ls {pers st fe lfe sr w lst}
    (hrel : AStateRel₀ pers st lst) (hinv : AStateInv pers st)
    (hctx : CoreCtx pers fe lfe) :
    LS pers (fun a b => b = Option.map absFired a)
      (arena.core.rule_at_answer pers st fe sr w) lst
      (ruleAtAnswer lfe (absSpecRec sr) (absEIdx w)) := by
  rw [arena.core.rule_at_answer, ruleAtAnswer]
  simp only [hctx.natLit]
  lockstep_c2

@[lockstep] theorem loop_rule_whnf_ls {f : Nat} (hk : KnotRel f)
    {pers st mode eager lane fu fe lfe depth sr major lst}
    (_hx : ExprOpsHyp pers) (hrel : AStateRel₀ pers st lst) (hinv : AStateInv pers st)
    (hctx : CoreCtx pers fe lfe) (hf : absU fu = f) :
    LS pers (fun a b => b = Option.map absFired a)
      (arena.core.loop_rule_whnf pers st mode eager lane fu fe depth sr major) lst
      (loopRuleWhnf (laneKnot (ConRon.Refine.absMode mode) eager lfe lane f) lfe (absU depth) (absSpecRec sr) (absEIdx major)) := by
  rw [arena.core.loop_rule_whnf, loopRuleWhnf]
  lockstep_c2

@[lockstep] theorem loop_rule_two_ls {f : Nat} (hk : KnotRel f)
    {pers st mode eager lane fu fe lfe depth sr major lst}
    (hx : ExprOpsHyp pers) (hrel : AStateRel₀ pers st lst) (hinv : AStateInv pers st)
    (hctx : CoreCtx pers fe lfe) (hf : absU fu = f) :
    LS pers (fun a b => b = Option.map absFired a)
      (arena.core.loop_rule_two pers st mode eager lane fu fe depth sr major) lst
      (loopRuleTwo (laneKnot (ConRon.Refine.absMode mode) eager lfe lane f) lfe (absU depth) (absSpecRec sr) (absEIdx major)) := by
  rw [arena.core.loop_rule_two, loopRuleTwo]
  lockstep_c2

@[lockstep] theorem loop_rule_ls {f : Nat} (hk : KnotRel f)
    {pers st mode eager lane fu fe lfe depth sr major lst}
    (hx : ExprOpsHyp pers) (hrel : AStateRel₀ pers st lst) (hinv : AStateInv pers st)
    (hctx : CoreCtx pers fe lfe) (hf : absU fu = f) :
    LS pers (fun a b => b = Option.map absFired a)
      (arena.core.loop_rule pers st mode eager lane fu fe depth sr major) lst
      (loopRule (ConRon.Refine.absMode mode) (laneKnot (ConRon.Refine.absMode mode) eager lfe lane f) lfe (absU depth) (absSpecRec sr) (absEIdx major)) := by
  rw [arena.core.loop_rule, loopRule]
  lockstep_c2

/-! ## The ι step of a specialised recursor -/

@[lockstep] theorem spec_iota_fire_ls {f : Nat} (hk : KnotRel f)
    {pers st mode eager lane fu fe lfe depth i sr args p rl margs lst}
    (hx : ExprOpsHyp pers) (hrel : AStateRel₀ pers st lst) (hinv : AStateInv pers st)
    (hctx : CoreCtx pers fe lfe) (hf : absU fu = f) :
    LS pers (fun a b => b = absEIdx a)
      (arena.core.spec_iota_fire pers st mode eager lane fu fe depth i sr args p rl margs) lst
      (specIotaFire (laneKnot (ConRon.Refine.absMode mode) eager lfe lane f) lfe (absU depth) (absU i) (absSpecRec sr) (absEIdxArr args) (absSz p) (absIRecRule rl) (absEIdxArr margs)) := by
  rw [arena.core.spec_iota_fire, specIotaFire]
  lockstep_c2

@[lockstep] theorem spec_iota_ls {f : Nat} (hk : KnotRel f)
    {pers st mode eager lane fu fe lfe depth i args lst}
    (hx : ExprOpsHyp pers) (hrel : AStateRel₀ pers st lst) (hinv : AStateInv pers st)
    (hctx : CoreCtx pers fe lfe) (hf : absU fu = f) :
    LS pers (fun a b => b = Option.map absEIdx a)
      (arena.core.spec_iota pers st mode eager lane fu fe depth i args) lst
      (specIota (ConRon.Refine.absMode mode) (laneKnot (ConRon.Refine.absMode mode) eager lfe lane f) lfe (absU depth) (absU i) (absEIdxArr args)) := by
  rw [arena.core.spec_iota, specIota]
  lockstep_c2

@[lockstep] theorem loop_lits_ok_ls {pers st fe lfe lst}
    (hrel : AStateRel₀ pers st lst) (hinv : AStateInv pers st)
    (hctx : CoreCtx pers fe lfe) :
    LS pers (fun a b => b = a)
      (arena.core.loop_lits_ok pers st fe) lst
      (loopLitsOk lfe ) := by
  rw [arena.core.loop_lits_ok, loopLitsOk]
  lockstep_c2

@[lockstep] theorem loop_iota_new_ls {f : Nat} (hk : KnotRel f)
    {pers st mode eager lane fu fe lfe depth c us cv m_i r_p is_k rules e args tail lst}
    (hx : ExprOpsHyp pers) (hrel : AStateRel₀ pers st lst) (hinv : AStateInv pers st)
    (hctx : CoreCtx pers fe lfe) (hf : absU fu = f) :
    LS pers (fun a b => b = Option.map absEIdx a)
      (arena.core.loop_iota_new pers st mode eager lane fu fe depth c us cv m_i r_p is_k rules e args tail) lst
      (loopIotaNew (ConRon.Refine.absMode mode) (laneKnot (ConRon.Refine.absMode mode) eager lfe lane f) lfe (absU depth) (absNIdx c) (absLsIdx us) (absIConstantVal cv) (absU m_i) (absU r_p) is_k (rules.val.map absIRecRule) (absEIdx e) (absEIdxArr args) (absEIdxArr tail)) := by
  rw [arena.core.loop_iota_new, loopIotaNew]
  lockstep_c2

@[lockstep] theorem loop_iota_ls {f : Nat} (hk : KnotRel f)
    {pers st mode eager lane fu fe lfe depth c us cv m_i r_p is_k rules e args rest i lst}
    (hx : ExprOpsHyp pers) (hrel : AStateRel₀ pers st lst) (hinv : AStateInv pers st)
    (hctx : CoreCtx pers fe lfe) (hf : absU fu = f) :
    LS pers (fun a b => b = Option.map absEIdx a)
      (arena.core.loop_iota pers st mode eager lane fu fe depth c us cv m_i r_p is_k rules e args rest i) lst
      (loopIota (ConRon.Refine.absMode mode) (laneKnot (ConRon.Refine.absMode mode) eager lfe lane f) lfe (absU depth) (absNIdx c) (absLsIdx us) (absIConstantVal cv) (absU m_i) (absU r_p) is_k (rules.val.map absIRecRule) (absEIdx e) (absEIdxArr args) (absEIdxArr rest) (absSz i)) := by
  rw [arena.core.loop_iota, loopIota]
  lockstep_c2

@[lockstep] theorem iota_at_ls {f : Nat} (hk : KnotRel f)
    {pers st mode eager lane fu fe lfe depth c us cv m_i r_p is_k rules e args lst}
    (hx : ExprOpsHyp pers) (hrel : AStateRel₀ pers st lst) (hinv : AStateInv pers st)
    (hctx : CoreCtx pers fe lfe) (hf : absU fu = f) :
    LS pers (fun a b => b = Option.map absEIdx a)
      (arena.core.iota_at pers st mode eager lane fu fe depth c us cv m_i r_p is_k rules e args) lst
      (iotaAt (ConRon.Refine.absMode mode) (laneKnot (ConRon.Refine.absMode mode) eager lfe lane f) lfe (absU depth) (absNIdx c) (absLsIdx us) (absIConstantVal cv) (absU m_i) (absU r_p) is_k (rules.val.map absIRecRule) (absEIdx e) (absEIdxArr args)) := by
  rw [arena.core.iota_at, iotaAt]
  lockstep_c2
  rw [clamp_succ ‹_› ‹TwinEq (clampTo _ _) _›, show takeEidx (absEIdxArr args) _ = _ from
    take_eidx_twin ‹TwinEq (List.take _ _) _› rfl, show args.val.length = absU ‹UScalar .U64› by scalar_tac]
  lockstep_c2

@[lockstep] theorem iota_plain_in_ls {f : Nat} (hk : KnotRel f)
    {pers st mode eager lane fu fe lfe depth c us cv m_i r_p is_k rules e args rest i lst}
    (hx : ExprOpsHyp pers) (hrel : AStateRel₀ pers st lst) (hinv : AStateInv pers st)
    (hctx : CoreCtx pers fe lfe) (hf : absU fu = f) :
    LS pers (fun a b => b = Option.map absEIdx a)
      (arena.core.iota_plain_in pers st mode eager lane fu fe depth c us cv m_i r_p is_k rules e args rest i) lst
      (iotaPlainIn (ConRon.Refine.absMode mode) (laneKnot (ConRon.Refine.absMode mode) eager lfe lane f) lfe (absU depth) (absNIdx c) (absLsIdx us) (absIConstantVal cv) (absU m_i) (absU r_p) is_k (rules.val.map absIRecRule) (absEIdx e) (absEIdxArr args) (absEIdxArr rest) (absSz i)) := by
  rw [arena.core.iota_plain_in, iotaPlainIn]
  lockstep_c2
  rw [clamp_succ ‹_› ‹TwinEq (clampTo _ _) _›]
  lockstep_c2

@[lockstep] theorem iota_loops_ls {f : Nat} (hk : KnotRel f)
    {pers st mode eager lane fu fe lfe depth c us cv m_i r_p is_k rules e args rest i lst}
    (hx : ExprOpsHyp pers) (hrel : AStateRel₀ pers st lst) (hinv : AStateInv pers st)
    (hctx : CoreCtx pers fe lfe) (hf : absU fu = f) :
    LS pers (fun a b => b = Option.map absEIdx a)
      (arena.core.iota_loops pers st mode eager lane fu fe depth c us cv m_i r_p is_k rules e args rest i) lst
      (iotaLoops (ConRon.Refine.absMode mode) (laneKnot (ConRon.Refine.absMode mode) eager lfe lane f) lfe (absU depth) (absNIdx c) (absLsIdx us) (absIConstantVal cv) (absU m_i) (absU r_p) is_k (rules.val.map absIRecRule) (absEIdx e) (absEIdxArr args) (absEIdxArr rest) (absSz i)) := by
  rw [arena.core.iota_loops, iotaLoops]
  unfold hasHyps
  simp only [bind_assoc, pure_bind]
  refine LS.twin_get_bind ?_
  rw [hrel.caches.loops.hasHyps]
  cases st.caches.loops.has_hyps <;> simp only [Bool.false_eq_true, ite_true, ite_false] <;>
    lockstep_c2

end ConRon.Refine2.Lockstep
