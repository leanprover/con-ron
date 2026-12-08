/-
# `ConRon.Refine2.Core.LS.Iota` — region C2: the stuck-major rescue and the ι step

Task #97-P5-Core round 5, region C2.  The Theorem-2 lockstep lemmas of

* `majorToCtor` (Rust `major_to_ctor` and its fragments
  `major_to_ctor_{certs,k,eta,eta_sort,eta_build,and,and_build,at}`),
  `etaFabArgsE`;
* `litMajorToCtor`, `projLitToCtor`, `prepareMajor` (`prepare_major_whnf`);
* `iotaRecAt` (Rust `iota_rec_at` and the fragments
  `iota_rec_{major,fire,cert,case3,fam,reduct}`, `get_d_eidx`), the case
  split's `iotaCase3` / `iotaCtorNeverProp`;
* `teleArityOk`, `projCert`, `projCertAt`.

Each is one `lockstep_c2` run (the shared `lockstep` plus this file's local moves) over the Rust body with its fragments inlined
(`@[lockstep_inline]`) against the twin's body.
-/
import ConRon.Refine2.Core.LS.PrimsC2
import ConRon.Refine2.Core.LS.Leaves
import ConRon.Refine2.Core.LS.Shapes
import ConRon.Refine2.Core.LS.Lits
import ConRon.Refine2.Core.LS.Certs
import ConRon.Refine2.Core.LS.PropRead
import ConRon.Refine2.Core.LS.ProjGuard

-- the Core regions' `lockstep_simp` rules (scoped, task #97-P5-Core round 5)
open scoped ConRon.Refine2.Lockstep.CoreLSReg ConRon.Refine2.Lockstep.PA1.CoreLSReg ConRon.Refine2.Lockstep.PB.CoreLSReg ConRon.Refine2.Lockstep.PC1.CoreLSReg ConRon.Refine2.Lockstep.PC2.CoreLSReg

open Aeneas Aeneas.Std Result
open ConRon.Generated

attribute [-grind] U32.bv_eq_imp_eq UScalar.val_eq_imp

-- `PrimsB`/`PrimsE` unfold the record abstraction only locally now (the
-- Checker lane reads it folded); the Core region files read it unfolded
attribute [local lockstep_simp] ConRon.Refine2.absIConstantVal

namespace ConRon.Refine2.Lockstep

open ConRon.Arena ConRon.Refine2
-- the region's own pairs first (the candidate order's region priority): its
-- `take_eidx_n` is the list `take` the twin reads, where the shared one of
-- `Tactic/Prims` states an `Arr` prefix
open ConRon.Refine2.Lockstep.PC2

/-! ## Local moves

The shared `lockstep` (task #97-P5-Core round 5's central fix) steps `ok v >>= k`
soundly and closes error arms through `ok`-bind chains.  Four moves remain
local to this region:

* an error arm through a `(b >>= g) >>= k` chain (`ErrArm.of_assoc`; the
  central `errArmChain` handles only `ok v >>= k` links) — `c2_bind_state`;
* the level-list length read (`c2_lslen`), the bounds-checked list read
  (`c2_getelem`), the split-match equations (`c2_heq`) and the `u64 as
  usize` cast (`c2_cast`), each documented at its definition. -/

theorem ErrArm.of_assoc {γ δ ε : Type} {b : Result ε} {g : ε → Result δ}
    {k : δ → Result (core.result.Result γ kernel.core_types.CheckError × arena.monad.AState)}
    {e : kernel.core_types.CheckError} (h : ErrArm (Std.bind b fun y => Std.bind (g y) k) e) :
    ErrArm (Std.bind (Std.bind b g) k) e := by
  rw [Std.bind_assoc]; exact h

open Lean Meta Elab Tactic in
/-- `ErrArm` through a chain of `ok v >>= k` links and `(b >>= g) >>= k`
re-associations (an inlined fragment's result re-matched by the caller). -/
partial def c2ErrArmChain (g : MVarId) : TacticM Unit := g.withContext do
  let ty ← instantiateMVars (← g.getType)
  let m ← headNorm (ty.getArg! 1)
  let g ← g.replaceTargetDefEq (mkAppN ty.getAppFn (ty.getAppArgs.set! 1 m))
  if isRBind m then
    let f ← headNorm (m.getArg! 2)
    if f.isAppOfArity ``Result.ok 2 then
      let gs ← applyRule g ``ErrArm.of_ok_bind
      return ← c2ErrArmChain (← pick gs `h)
    if isRBind f then
      let gs ← applyRule g ``ErrArm.of_assoc
      return ← c2ErrArmChain (← pick gs `h)
  runClosed g (evalT `(tactic| lockstep_errarm))

open Lean Meta Elab Tactic in
/-- `rustStep`'s state-threading bind, with `errArmChain` for the error arm. -/
elab "c2_bind_state" : tactic => do
  let g ← getMainGoal
  let others := (← getGoals).tail
  g.withContext do
    let ty ← instantiateMVars (← g.getType)
    unless ty.isAppOfArity ``LS 7 do throwError "c2_bind_state: not LS"
    let m := (ty.getArg! 4).headBeta
    unless isRBind m do throwError "c2_bind_state: not a bind"
    let gs ← applyRule g ``LS.bind
    specCore (← pick gs `hf)
    runClosed (← pick gs `hx) (evalT `(tactic| lockstep_congr))
    let (_, ge) ← (← pick gs `he).introN 2 [`e, `st1]
    c2ErrArmChain ge
    let rest ← cont (← pick gs `hk) [`a, `b, `st1, `lst1, `hR, `hrel, `hinv] (some `hR)
    setGoals ((← normAll rest) ++ others)

open Lean Meta Elab Tactic in
/-- A `u64 as usize` cast whose value is known to fit: turn `CastFits x r`
into `r.val = x.val` (by `scalar_tac` from the context) and rewrite the
`TwinEq` facts with it. -/
elab "c2_cast" : tactic => do
  let g ← getMainGoal
  g.withContext do
    let mut found := none
    for d in (← getLCtx) do
      if d.isImplementationDetail then continue
      let t ← instantiateMVars d.type
      if t.isAppOfArity ``PC2.CastFits 2 then found := some d
    let some d := found | throwError "c2_cast: no CastFits"
    let h := mkIdent d.userName
    let hs ← (← getLCtx).foldlM (init := #[]) fun acc d' => do
      if d'.isImplementationDetail then return acc
      let t ← instantiateMVars d'.type
      return if t.isAppOfArity ``TwinEq 3 then acc.push d'.fvarId else acc
    let hv ← mkFreshUserName `hv
    let hvI := mkIdent hv
    evalTactic (← `(tactic| have $hvI:ident := PC2.CastFits.val (by assumption) (by scalar_tac)))
    let g ← getMainGoal
    let g ← g.clear d.fvarId
    setGoals [g]
    for fv in hs do
      let n := mkIdent ((← g.getDecl).lctx.get! fv).userName
      try evalTactic (← `(tactic| simp only [$hvI:ident] at $n:ident)) catch _ => pure ()
    let g ← getMainGoal
    let g ← g.replaceTargetDefEq ((← instantiateMVars (← g.getType)).consumeMData)
    setGoals (← normAll [g])
    let _ := h

/-! ### The level-list length read

`majorToCtor`'s `And` branch reads `viewLsLen ust` and fails with
`failDanglingLs` on `none`; the port reads the whole list (`view_ls`, which
fails with the same error) and takes its `len()`.  The same operation at a
different projection — the store's `viewLen` IS `view`'s length — so the twin
is rewritten to the whole read (`LS.twin_viewLsLen`). -/

theorem LsStore_viewLen_eq (st : LsStore) (i : LsIdx) :
    st.viewLen i = (st.view i).map List.length := by
  unfold LsStore.viewLen LsStore.view LsStore.persGetLen LsTables.getLen LsTables.get
  split_ifs <;> simp [Option.map_map] <;> rfl

theorem viewLsLen_bind {β : Type} (h : LsIdx) (k : Option Nat → AM β)
    (hk : k none = failDanglingLs) :
    (viewLsLen h >>= k) = (viewLs h >>= fun v => k (some v.length)) := by
  funext lst
  show (viewLsLen h >>= k).run lst = (viewLs h >>= _).run lst
  rw [StateT.run_bind, StateT.run_bind]
  show (k (lst.store.lss.viewLen h)).run lst = _
  rw [LsStore_viewLen_eq]
  show _ = ((match lst.store.lss.view h with
      | some v => (pure v : AM LsNodeView)
      | none => Arena.fail (.internal "arena: dangling level-list handle")).run lst >>= _)
  cases lst.store.lss.view h with
  | none => rw [Option.map_none, hk]; rfl
  | some v => rfl

theorem LS.twin_viewLsLen {α β : Type} {pers : arena.store.PersTier} {R : α → β → Prop}
    {m : Result (core.result.Result α kernel.core_types.CheckError × arena.monad.AState)}
    {lst : AState} {h : LsIdx} {k : Option Nat → AM β} (hk : k none = failDanglingLs)
    (hls : LS pers R m lst (viewLs h >>= fun v => k (some v.length))) :
    LS pers R m lst (viewLsLen h >>= k) := by
  rw [viewLsLen_bind h k hk]; exact hls

open Lean Meta Elab Tactic in
elab "c2_lslen" : tactic => do
  let g ← getMainGoal
  let others := (← getGoals).tail
  g.withContext do
    let ty ← instantiateMVars (← g.getType)
    unless ty.isAppOfArity ``LS 7 do throwError "c2_lslen: not LS"
    let x := (ty.getArg! 6).headBeta
    unless x.isAppOfArity ``Bind.bind 6 && (x.getArg! 4).headBeta.isAppOf ``Arena.viewLsLen do
      throwError "c2_lslen: no viewLsLen"
    let gs ← applyRule g ``LS.twin_viewLsLen
    runClosed (← pick gs `hk) (evalT `(tactic| rfl))
    setGoals ((← normAll [← pick gs `hls]) ++ others)

open Lean Meta Elab Tactic in
/-- A twin `l[i]?` read at an index the Rust has bounds-checked (`vec_index`
left `i < l.length` in the context): the twin read is `some l[i]`. -/
elab "c2_getelem" : tactic => do
  let g ← getMainGoal
  g.withContext do
    let mut done := false
    for d in (← getLCtx) do
      if d.isImplementationDetail then continue
      let t ← instantiateMVars d.type
      if t.isAppOfArity ``LT.lt 4 && (t.getArg! 3).isAppOf ``List.length then
        let h := mkIdent d.userName
        try
          evalTactic (← `(tactic| simp only [List.getElem?_eq_getElem $h:ident, Option.map_some,
            Option.bind_some]))
          done := true
        catch _ => pure ()
    unless done do throwError "c2_getelem: nothing to rewrite"
    let g ← getMainGoal
    let g ← g.replaceTargetDefEq ((← instantiateMVars (← g.getType)).consumeMData)
    setGoals (← normAll [g])

open Lean Meta Elab Tactic in
/-- A Rust `match` on a non-variable discriminant (`rl.fire`) was `split`, which
leaves `heq : rl.fire = C` in the context but does not touch the twin's own
`match` on the same field: rewrite the goal with it. -/
elab "c2_heq" : tactic => do
  let g ← getMainGoal
  g.withContext do
    let mut done := false
    for d in (← getLCtx) do
      if d.isImplementationDetail then continue
      let t ← instantiateMVars d.type
      if t.isAppOfArity ``Eq 3 && !(t.getArg! 1).isFVar then
        let r := t.getArg! 2
        if let some c := r.getAppFn.constName? then
          if (← getEnv).isConstructor c then
            let h := mkIdent d.userName
            try
              evalTactic (← `(tactic| simp only [$h:ident]))
              done := true
            catch _ => pure ()
    unless done do throwError "c2_heq: nothing to rewrite"
    let g ← getMainGoal
    let g ← g.replaceTargetDefEq ((← instantiateMVars (← g.getType)).consumeMData)
    setGoals (← normAll [g])

/-- The shared `lockstep` step with this region's moves around it.  The
twin-read rewrites (`c2_getelem`, `c2_cast`) come BEFORE the shared step: it
now cases a stuck twin `match` on its discriminant (task #97-T2-TACTIC round
2), which would abstract the read these rewrites resolve. -/
macro "lockstep_c2" : tactic =>
  `(tactic| repeat' (first
    | c2_heq | c2_getelem | c2_cast | lockstep_step | c2_bind_state | c2_lslen))

/-! ## Local normalisation: record projections and lengths

The twin reads fields of the abstracted records (`cvj.levelParams`,
`tbl.numParams`); the Rust reads the same fields of the Rust records.  The
record copies are identities (`PrimsC2.i_*_dup_ls`), so these projections are
all the glue the two readings need. -/

theorem vec_len_eq_iff {α β : Type} (x : alloc.vec.Vec α) (y : alloc.vec.Vec β) :
    (alloc.vec.Vec.len x = alloc.vec.Vec.len y) = (x.val.length = y.val.length) := by
  apply propext
  constructor
  · intro h; have := congrArg (·.val) h; simpa using this
  · intro h; apply UScalar.eq_imp; simpa using h

attribute [local lockstep_simp] PC1.absIIndCaps_eta vec_len_eq_iff
  List.length_map

/-! ## `teleArityOk`, `projCert` / `projCertAt` -/

/-- `tele_arity_ok` (the spine's telescope arity: `peel_pis` at the argument
count) against `teleArityOk`. -/
@[lockstep] theorem tele_arity_ok_ls {pers st ty args lst}
    (hrel : AStateRel₀ pers st lst) (hinv : AStateInv pers st) :
    LSR pers (fun a b => b = a) (arena.core.tele_arity_ok pers st ty args) st lst
      (teleArityOk (absEIdx ty) (absEIdxList args)) := by
  apply LSR.of_LS
  rw [arena.core.tele_arity_ok, teleArityOk]
  lockstep_c2

@[lockstep] theorem proj_cert_ls
    {pers st fe lfe c args lst}
    (hrel : AStateRel₀ pers st lst) (hinv : AStateInv pers st)
    (hctx : CoreCtx pers fe lfe) :
    LS pers (fun a b => b = a)
      (arena.core.proj_cert pers st fe c args) lst
      (projCert lfe (absNIdx c) (absEIdxList args)) := by
  rw [arena.core.proj_cert, projCert]
  lockstep_c2

@[lockstep] theorem proj_cert_at_ls
    {pers st fe lfe verified c args lst}
    (hrel : AStateRel₀ pers st lst) (hinv : AStateInv pers st)
    (hctx : CoreCtx pers fe lfe) :
    LS pers (fun a b => b = a)
      (arena.core.proj_cert_at pers st fe verified c args) lst
      (projCertAt lfe verified (absNIdx c) (absEIdxList args)) := by
  rw [arena.core.proj_cert_at, projCertAt]
  lockstep_c2

/-! ## The literal conversions -/

attribute [local lockstep_simp] ConRon.Refine.absLiteral

@[lockstep] theorem lit_major_to_ctor_ls {f : Nat} (hk : KnotRel f)
    {pers st mode eager lane fu fe lfe depth h lst}
    (hrel : AStateRel₀ pers st lst) (hinv : AStateInv pers st)
    (hctx : CoreCtx pers fe lfe) (hf : absU fu = f) :
    LS pers (fun a b => b = absEIdx a)
      (arena.core.lit_major_to_ctor pers st mode eager lane fu fe depth h) lst
      (litMajorToCtor (laneKnot (ConRon.Refine.absMode mode) eager lfe lane f) lfe (absU depth)
        (absEIdx h)) := by
  rw [arena.core.lit_major_to_ctor, litMajorToCtor, hctx.strLit]
  lockstep_c2

@[lockstep] theorem proj_lit_to_ctor_ls {f : Nat} (hk : KnotRel f)
    {pers st mode eager lane fu fe lfe depth h lst}
    (hrel : AStateRel₀ pers st lst) (hinv : AStateInv pers st)
    (hctx : CoreCtx pers fe lfe) (hf : absU fu = f) :
    LS pers (fun a b => b = absEIdx a)
      (arena.core.proj_lit_to_ctor pers st mode eager lane fu fe depth h) lst
      (projLitToCtor (laneKnot (ConRon.Refine.absMode mode) eager lfe lane f) lfe (absU depth)
        (absEIdx h)) := by
  rw [arena.core.proj_lit_to_ctor, projLitToCtor, hctx.strLit]
  lockstep_c2

/-! ## `etaFabArgsE` -/

@[lockstep] theorem eta_fab_args_e_ls {pers st t targs major nF lst}
    (hrel : AStateRel₀ pers st lst) (hinv : AStateInv pers st) :
    LS pers (fun a b => b = absEIdxList a)
      (arena.core.eta_fab_args_e pers st t targs major nF) lst
      (etaFabArgsE (absNIdx t) (absEIdxList targs) (absEIdx major) (absU nF)) := by
  rw [arena.core.eta_fab_args_e, etaFabArgsE]
  lockstep_c2

/-! ## `majorToCtor` -/

@[lockstep] theorem ctor_view_ls {pers st fe lfe e lst}
    (hrel : AStateRel₀ pers st lst) (hinv : AStateInv pers st)
    (hctx : CoreCtx pers fe lfe) :
    LSR pers (fun a b => b = absMajorView a) (arena.core.ctor_view pers st fe e) st lst
      (ctorView lfe (absEIdx e)) := by
  apply LSR.of_LS
  rw [arena.core.ctor_view, ctorView]
  lockstep_c2


attribute [lockstep_inline] arena.core.major_to_ctor_certs
  arena.core.major_to_ctor_k arena.core.major_to_ctor_eta arena.core.major_to_ctor_eta_sort
  arena.core.major_to_ctor_eta_build arena.core.major_to_ctor_and
  arena.core.major_to_ctor_and_build arena.core.major_to_ctor_at

/-- `former_z` ⊑ `formerZ`: the zero-ness datum of a former's stored sort. -/
@[lockstep] theorem former_z_ls {pers st cvt lst}
    (hrel : AStateRel₀ pers st lst) (hinv : AStateInv pers st) :
    LS pers (fun a b => ConRon.Refine.PropWhenWF a ∧ b = ConRon.Refine.absPropWhen a)
      (arena.core.former_z pers st cvt) lst (formerZ (absIConstantVal cvt)) := by
  rw [arena.core.former_z, formerZ]
  lockstep_c2
  intro o st' h
  cases Result.ok_injective h
  exact ⟨_, _, rfl,
    ⟨ConRon.Refine.PropWhen.if_all_zero_wf (fun _ hm => by simp [alloc.vec.Vec.new] at hm) hf,
      by rw [ConRon.Refine.PropWhen.if_all_zero_refines hf]; simp [ConRon.Refine.absNames,
        alloc.vec.Vec.new]⟩, hrel, hinv⟩

/-- `former_never_zero` ⊑ `formerNeverZero`: the stored datum at the use's levels. -/
@[lockstep] theorem former_never_zero_ls {pers st cvt us lst}
    (hrel : AStateRel₀ pers st lst) (hinv : AStateInv pers st) :
    LS pers (fun a b => b = a) (arena.core.former_never_zero pers st cvt us) lst
      (formerNeverZero (absIConstantVal cvt) (absLsIdx us)) := by
  rw [arena.core.former_never_zero, formerNeverZero]
  lockstep_c2

/-- `ctor_family` is pure on both sides: one lookup at the stored family name. -/
theorem ctor_family_abs {pers : arena.store.PersTier} {fe lfe} (hctx : CoreCtx pers fe lfe)
    {induct : arena.handle.NIdx} {o : Option (arena.env.IConstantVal × arena.env.IIndCaps)}
    (h : arena.core.ctor_family pers fe induct = ok o) :
    o.map (fun p => (absIConstantVal p.1, absIIndCaps p.2)) = ctorFamily lfe (absNIdx induct) := by
  rw [arena.core.ctor_family] at h
  obtain ⟨o1, ho1, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
  unfold ctorFamily
  rw [← ifenv_find_abs hctx ho1]
  rcases o1 with _ | ci
  · cases Result.ok_injective h; rfl
  · cases ci with
    | IndInfo cv caps =>
      obtain ⟨iv, hiv, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
      obtain ⟨ic, hic, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
      cases Result.ok_injective h
      simp [absIConstantInfo, i_constant_val_dup_abs hiv, i_ind_caps_dup_abs hic]
    | _ => cases Result.ok_injective h; rfl

/-- `ctor_family` ⊑ `ctorFamily`: the family stored at a constructor's `induct`. -/
@[lockstep] theorem ctor_family_ls {pers fe lfe} (hctx : CoreCtx pers fe lfe)
    (induct : arena.handle.NIdx) :
    LSP (arena.core.ctor_family pers fe induct)
      (fun o => TwinEq (ctorFamily lfe (absNIdx induct))
        (o.map fun p => (absIConstantVal p.1, absIIndCaps p.2))) :=
  fun _ h => (ctor_family_abs hctx h).symm

/-- `rules_never_zero` is pure on both sides: the first rule's constructor, its family
and the family's record, read in place. -/
theorem rules_never_zero_abs {pers : arena.store.PersTier} {fe lfe} (hctx : CoreCtx pers fe lfe)
    {rules : alloc.vec.Vec arena.env.IRecRule} {b : Bool}
    (h : arena.core.rules_never_zero pers fe rules = ok b) :
    b = rulesNeverZero lfe (rules.val.map absIRecRule) := by
  rw [arena.core.rules_never_zero] at h
  have hlen : (alloc.vec.Vec.len rules).val = rules.val.length := alloc.vec.Vec.len_val _
  rcases hv : rules.val with _ | ⟨r0, rest⟩
  · have hz : alloc.vec.Vec.len rules = 0#usize :=
      Std.UScalar.eq_of_val_eq (by rw [hlen, hv]; rfl)
    simp only [hz, ite_true] at h
    cases Result.ok_injective h
    simp [rulesNeverZero]
  · have hnz : ¬ alloc.vec.Vec.len rules = 0#usize := by
      intro hz
      have := congrArg Std.UScalar.val hz
      rw [hlen, hv] at this
      simp at this
    simp only [hnz, ite_false] at h
    have hi : (0#usize : Std.Usize).val < rules.length := by
      show 0 < rules.val.length
      rw [hv]; simp
    have hidx : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice arena.env.IRecRule)
        rules 0#usize = ok r0 := by
      simp only [alloc.vec.Vec.index_slice_index]
      obtain ⟨y, hy, hyv⟩ := WP.spec_imp_exists (alloc.vec.Vec.index_usize_spec rules 0#usize hi)
      rw [hy, hyv]
      simp [hv]
    rw [hidx] at h
    simp only [bind_ok] at h
    obtain ⟨o1, ho1, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
    have hct : (absIRecRule r0).ctor = absNIdx r0.ctor := rfl
    simp only [List.map_cons, rulesNeverZero, hct]
    rw [← ifenv_find_abs hctx ho1]
    rcases o1 with _ | ci
    · cases Result.ok_injective h; rfl
    · cases ci with
      | CtorInfo cv nP nF t =>
        obtain ⟨o2, ho2, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
        have hf := ctor_family_abs hctx ho2
        simp only [Option.map_some, absIConstantInfo]
        rw [← hf]
        rcases o2 with _ | ⟨cv', caps⟩
        · cases Result.ok_injective h; rfl
        · cases Result.ok_injective h; simp [absIIndCaps]
      | _ => cases Result.ok_injective h; rfl

/-- `rules_never_zero` ⊑ `rulesNeverZero`. -/
@[lockstep] theorem rules_never_zero_ls {pers fe lfe} (hctx : CoreCtx pers fe lfe)
    (rules : alloc.vec.Vec arena.env.IRecRule) :
    LSP (arena.core.rules_never_zero pers fe rules)
      (fun b => TwinEq (rulesNeverZero lfe (rules.val.map absIRecRule)) b) :=
  fun _ h => (rules_never_zero_abs hctx h).symm

/-- `iota_no_cert` is pure on both sides: the stored facts read in place. -/
theorem iota_no_cert_abs {pers : arena.store.PersTier} {fe lfe} (hctx : CoreCtx pers fe lfe)
    {isK : Bool} {induct : arena.handle.NIdx} {n : Std.U64} {b : Bool}
    (h : arena.core.iota_no_cert pers fe isK induct n = ok b) :
    b = iotaNoCert lfe isK (absNIdx induct) (absU n) := by
  rw [arena.core.iota_no_cert] at h
  unfold iotaNoCert
  cases isK
  · simp only [Bool.false_eq_true, ite_false] at h ⊢
    obtain ⟨o1, ho1, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
    rw [← ifenv_find_abs hctx ho1]
    rcases o1 with _ | ci
    · cases Result.ok_injective h; rfl
    · cases ci with
      | IndInfo cv caps =>
        simp only [Option.map_some, absIConstantInfo, absIIndCaps, absIConstantVal]
        simp only at h
        by_cases hz : caps.never_zero = true
        · rw [ite_eq_left hz] at h
          obtain ⟨i1, hi1, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
          cases Result.ok_injective h
          simp only [lift, Result.ok.injEq] at hi1
          subst hi1
          simp only [hz, Bool.true_and, List.length_map, absU]
          have hv : (UScalar.cast .U64 cv.level_params.len).val = cv.level_params.val.length := by
            rw [usize_cast_u64_val']; simp [alloc.vec.Vec.len]
          have hiff : (UScalar.cast .U64 cv.level_params.len = n) ↔
              cv.level_params.val.length = n.val := by
            constructor
            · intro e; rw [← hv, e]
            · intro e; apply Std.UScalar.eq_of_val_eq; rw [hv, e]
          rw [Bool.eq_iff_iff, decide_eq_true_iff, beq_iff_eq]
          exact hiff
        · rw [ite_eq_right hz] at h
          cases Result.ok_injective h
          simp [show caps.never_zero = false by simpa using hz]
      | _ => cases Result.ok_injective h; rfl
  · simp only [ite_true] at h ⊢
    cases Result.ok_injective h; rfl

/-- `iota_no_cert` ⊑ `iotaNoCert`. -/
@[lockstep] theorem iota_no_cert_ls {pers fe lfe} (hctx : CoreCtx pers fe lfe)
    (isK : Bool) (induct : arena.handle.NIdx) (n : Std.U64) :
    LSP (arena.core.iota_no_cert pers fe isK induct n)
      (fun b => TwinEq (iotaNoCert lfe isK (absNIdx induct) (absU n)) b) :=
  fun _ h => (iota_no_cert_abs hctx h).symm

/-- `rec_fire_level_count` is pure on both sides. -/
theorem rec_fire_level_count_abs {rl : arena.env.IRecRule}
    {lps : alloc.vec.Vec arena.handle.NIdx} {n : Std.U64}
    (h : arena.core.rec_fire_level_count rl lps = ok n) :
    absU n = recFireLevelCount (absIRecRule rl) (lps.val.map absNIdx) := by
  rw [arena.core.rec_fire_level_count] at h
  unfold recFireLevelCount
  simp only [absIRecRule]
  cases hf : rl.fire <;> simp only [hf] at h <;> cases Result.ok_injective h <;>
    simp [absIRecRuleFire, absU, alloc.vec.Vec.len]

/-- `rec_fire_level_count` ⊑ `recFireLevelCount`. -/
@[lockstep] theorem rec_fire_level_count_ls (rl : arena.env.IRecRule)
    (lps : alloc.vec.Vec arena.handle.NIdx) :
    LSP (arena.core.rec_fire_level_count rl lps)
      (fun n => TwinEq (recFireLevelCount (absIRecRule rl) (lps.val.map absNIdx)) (absU n)) :=
  fun _ h => (rec_fire_level_count_abs h).symm

/-- `former_never_zero_at` ⊑ `formerNeverZeroAt`: the family's sort is never zero
at the use's levels, read off its stored type at use. -/
@[lockstep] theorem former_never_zero_at_ls {f : Nat} (hk : KnotRel f)
    {pers st mode eager lane fu fe lfe cvt caps us lst}
    (hx : ExprOpsHyp pers)
    (hrel : AStateRel₀ pers st lst) (hinv : AStateInv pers st)
    (hctx : CoreCtx pers fe lfe) (hf : absU fu = f) :
    LS pers (fun a b => b = a)
      (arena.core.former_never_zero_at pers st mode eager lane fu fe cvt caps us) lst
      (formerNeverZeroAt (laneKnot (ConRon.Refine.absMode mode) eager lfe lane f)
        (absIConstantVal cvt) (absIIndCaps caps) (absLsIdx us)) := by
  rw [arena.core.former_never_zero_at, formerNeverZeroAt]
  lockstep_c2

/-- `family_never_zero_at` ⊑ `familyNeverZeroAt`: the stored fact first, else
the family's sort read at use. -/
@[lockstep] theorem family_never_zero_at_ls {f : Nat} (hk : KnotRel f)
    {pers st mode eager lane fu fe lfe cvt caps us lst}
    (hx : ExprOpsHyp pers)
    (hrel : AStateRel₀ pers st lst) (hinv : AStateInv pers st)
    (hctx : CoreCtx pers fe lfe) (hf : absU fu = f) :
    LS pers (fun a b => b = a)
      (arena.core.family_never_zero_at pers st mode eager lane fu fe cvt caps us) lst
      (familyNeverZeroAt (laneKnot (ConRon.Refine.absMode mode) eager lfe lane f)
        (absIConstantVal cvt) (absIIndCaps caps) (absLsIdx us)) := by
  rw [arena.core.family_never_zero_at, familyNeverZeroAt]
  lockstep_c2

/-- `iota_case3_at` ⊑ `iotaCase3At`: case 3 of the ι case split, the family the
one stored at the constructor's `induct`, its sort read at use. -/
@[lockstep] theorem iota_case3_at_ls {f : Nat} (hk : KnotRel f)
    {pers st mode eager lane fu fe lfe isK induct us lst}
    (hx : ExprOpsHyp pers)
    (hrel : AStateRel₀ pers st lst) (hinv : AStateInv pers st)
    (hctx : CoreCtx pers fe lfe) (hf : absU fu = f) :
    LS pers (fun a b => b = a)
      (arena.core.iota_case3_at pers st mode eager lane fu fe isK induct us) lst
      (iotaCase3At (laneKnot (ConRon.Refine.absMode mode) eager lfe lane f) lfe isK
        (absNIdx induct) (absLsIdx us)) := by
  rw [arena.core.iota_case3_at, iotaCase3At]
  lockstep_c2

section majorToCtor

theorem absIRecRule_ctor (r : arena.env.IRecRule) : (absIRecRule r).ctor = absNIdx r.ctor := rfl

attribute [local lockstep_simp] absIRecRule_ctor absIProjTable_ctor absIProjTable_numParams
  absIProjTable_numFields

/-- `eta_rescue_table` ⊑ `etaRescueTable?`: the structure-η rescue's standing
condition at use, and the family's table it fabricates at. -/
@[lockstep] theorem eta_rescue_table_ls {pers st tbl ctor cvj cvt caps lst}
    (hrel : AStateRel₀ pers st lst) (hinv : AStateInv pers st) :
    LSR pers (fun a b => b = a.map absIProjTable)
      (arena.core.eta_rescue_table st tbl ctor cvj cvt caps) st lst
      (etaRescueTable? (tbl.map absIProjTable) (absNIdx ctor) (absIConstantVal cvj)
        (absIConstantVal cvt) (absIIndCaps caps)) := by
  intro o h
  cases tbl with
  | none =>
    rw [arena.core.eta_rescue_table] at h
    cases Result.ok_injective h
    exact ⟨_, lst, rfl, rfl, hrel, hinv⟩
  | some t =>
  rw [arena.core.eta_rescue_table] at h
  dsimp +instances only [etaRescueTable?, Option.map_some, absIIndCaps, absIConstantVal]
  have htc : (absIProjTable t).ctor = absNIdx t.ctor := rfl
  rw [htc]
  by_cases he : caps.eta = true
  · rw [ite_eq_left he] at h
    obtain ⟨b, hb, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
    have hbv := PA2.nidx_eq2_ls _ _ _ hb
    by_cases hbt : b = true
    · rw [ite_eq_left hbt] at h
      obtain ⟨b1, hb1, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
      have hb1v := PC1.nidx_vec_beq_ls _ _ _ hb1
      by_cases hb1t : b1 = true
      · rw [ite_eq_left hb1t] at h
        obtain ⟨r, hr, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
        have hp := PA1.pin_and_intro_run₀ hrel hinv hr
        have hc : (absNIdx t.ctor == absNIdx ctor) = true := hbv ▸ hbt
        have hl : (cvj.level_params.val.map absNIdx == cvt.level_params.val.map absNIdx) = true := by
          rw [hb1t] at hb1v
          simpa [absNIdxList] using of_decide_eq_true hb1v.symm
        rw [ite_eq_left (by simp [he, hc, hl])]
        cases r with
        | Err e =>
          cases Result.ok_injective h
          show AErrSim e ((pinAndIntro >>= fun ai =>
            if absNIdx ctor != ai then pure (some (absIProjTable t)) else pure none).run lst)
          exact AErrSim.bind hp _
        | Ok ai =>
          simp only at h
          obtain ⟨b2, hb2, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
          have hb2v := PA2.nidx_eq2_ls _ _ _ hb2
          by_cases hb2t : b2 = true
          · rw [ite_eq_left hb2t] at h
            cases Result.ok_injective h
            have hq : (absNIdx ctor == absNIdx ai) = true := hb2v ▸ hb2t
            refine ⟨none, lst, ?_, rfl, hrel, hinv⟩
            show (pinAndIntro >>= fun ai =>
              if absNIdx ctor != ai then pure (some (absIProjTable t)) else pure none).run lst = _
            rw [run_bind_ok hp]
            have hq' : absNIdx ctor = absNIdx ai := by simpa using hq
            simp [hq']
            rfl
          · rw [ite_eq_right hb2t] at h
            cases Result.ok_injective h
            have hq : ¬ (absNIdx ctor == absNIdx ai) = true := by rw [← hb2v]; exact hb2t
            refine ⟨some (absIProjTable t), lst, ?_, rfl, hrel, hinv⟩
            show (pinAndIntro >>= fun ai =>
              if absNIdx ctor != ai then pure (some (absIProjTable t)) else pure none).run lst = _
            rw [run_bind_ok hp]
            have hq' : ¬ absNIdx ctor = absNIdx ai := by simpa using hq
            simp [hq']
            rfl
      · rw [ite_eq_right hb1t] at h
        cases Result.ok_injective h
        have hl : ¬ (cvj.level_params.val.map absNIdx == cvt.level_params.val.map absNIdx) = true := by
          have : b1 = false := by simpa using hb1t
          rw [this] at hb1v
          simpa [absNIdxList] using of_decide_eq_false hb1v.symm
        rw [ite_eq_right (by simp [hl])]
        exact ⟨_, lst, rfl, rfl, hrel, hinv⟩
    · rw [ite_eq_right hbt] at h
      cases Result.ok_injective h
      have hc : ¬ (absNIdx t.ctor == absNIdx ctor) = true := by
        rw [← hbv]; exact hbt
      rw [ite_eq_right (by simp [hc])]
      exact ⟨_, lst, rfl, rfl, hrel, hinv⟩
  · rw [ite_eq_right he] at h
    cases Result.ok_injective h
    rw [ite_eq_right (by simp [he])]
    exact ⟨_, lst, rfl, rfl, hrel, hinv⟩

set_option maxHeartbeats 0 in
@[lockstep] theorem major_to_ctor_rescue_ls {f : Nat} (hk : KnotRel f)
    {pers st mode eager lane fu fe lfe depth recName isK rules major lst}
    (hx : ExprOpsHyp pers)
    (hrel : AStateRel₀ pers st lst) (hinv : AStateInv pers st)
    (hctx : CoreCtx pers fe lfe) (hf : absU fu = f) :
    LS pers (fun a b => b = absEIdx a)
      (arena.core.major_to_ctor_rescue pers st mode eager lane fu fe depth recName isK rules major)
      lst
      (majorToCtorRescue (ConRon.Refine.absMode mode)
        (laneKnot (ConRon.Refine.absMode mode) eager lfe lane f)
        lfe (absU depth) (absNIdx recName) isK (rules.val.map absIRecRule) (absEIdx major)) := by
  rw [arena.core.major_to_ctor_rescue, majorToCtorRescue.eq_def]
  have hlenv : (alloc.vec.Vec.len rules).val = rules.val.length := alloc.vec.Vec.len_val _
  generalize hL : rules.val.map absIRecRule = L
  rcases L with _ | ⟨x, _ | ⟨y, zs⟩⟩
  · have h0 : rules.val.length = 0 := by simpa using congrArg List.length hL
    show LS _ _ _ _ _
    lockstep_c2
  · obtain ⟨r0, hr0, rfl⟩ := List.map_eq_singleton_iff.mp hL
    have h1 : rules.val.length = 1 := by simp [hr0]
    have hr0' : absIRecRule r0
        = absIRecRule (rules.val[(0#usize : Std.Usize).val]'(by grind)) := by
      simp [hr0]
    rw [hr0']
    show LS _ _ _ _ _
    lockstep_c2
  · have h2 : 2 ≤ rules.val.length := by
      have := congrArg List.length hL; simp at this; omega
    show LS _ _ _ _ _
    lockstep_c2

set_option maxHeartbeats 0 in
@[lockstep] theorem major_to_ctor_ls {f : Nat} (hk : KnotRel f)
    {pers st mode eager lane fu fe lfe depth recName isK rules major lst}
    (hx : ExprOpsHyp pers)
    (hrel : AStateRel₀ pers st lst) (hinv : AStateInv pers st)
    (hctx : CoreCtx pers fe lfe) (hf : absU fu = f) :
    LS pers (fun a b => b = absMajorView a)
      (arena.core.major_to_ctor pers st mode eager lane fu fe depth recName isK rules major) lst
      (majorToCtor (ConRon.Refine.absMode mode) (laneKnot (ConRon.Refine.absMode mode) eager lfe lane f)
        lfe (absU depth) (absNIdx recName) isK (rules.val.map absIRecRule) (absEIdx major)) := by
  rw [arena.core.major_to_ctor, majorToCtor]
  lockstep_c2

end majorToCtor

/-! ## `prepareMajor` (fragment `prepare_major_whnf`) -/

/-- `is_str_lit` (the rescue order's string-literal skip) against
`isStrLit`. -/
@[lockstep] theorem is_str_lit_ls {pers st e lst}
    (hrel : AStateRel₀ pers st lst) (hinv : AStateInv pers st) :
    LSR pers (fun a b => b = a) (arena.core.is_str_lit pers st e) st lst
      (isStrLit (absEIdx e)) := by
  apply LSR.of_LS
  rw [arena.core.is_str_lit, isStrLit]
  lockstep_c2

attribute [lockstep_inline] arena.core.prepare_major_whnf

/-- `is_nat_succ_app` (the constructor shortcut's `Nat.succ` exclusion) against
`isNatSuccApp`. -/
@[lockstep] theorem is_nat_succ_app_ls {pers st e lst}
    (hrel : AStateRel₀ pers st lst) (hinv : AStateInv pers st) :
    LSR pers (fun a b => b = a) (arena.core.is_nat_succ_app pers st e) st lst
      (isNatSuccApp (absEIdx e)) := by
  apply LSR.of_LS
  rw [arena.core.is_nat_succ_app, isNatSuccApp]
  lockstep_c2
  (simp only [Bool.true_and, beq_eq_decide]; lockstep_c2)

/-- `major_is_proof` ⊑ `majorIsProof`: the rules' family first, the head-symbol readers,
then `is_prop_type` of the major's io-inferred type. -/
@[lockstep] theorem major_is_proof_ls {f : Nat} (hk : KnotRel f)
    {pers st mode eager lane fu fe lfe depth rules m lst}
    (hx : ExprOpsHyp pers)
    (hrel : AStateRel₀ pers st lst) (hinv : AStateInv pers st)
    (hctx : CoreCtx pers fe lfe) (hf : absU fu = f) :
    LS pers (fun a b => b = a)
      (arena.core.major_is_proof pers st mode eager lane fu fe depth rules m) lst
      (majorIsProof (laneKnot (ConRon.Refine.absMode mode) eager lfe lane f)
        lfe (absU depth) (rules.val.map absIRecRule) (absEIdx m)) := by
  rw [arena.core.major_is_proof, majorIsProof]
  lockstep_c2

/-- `prepare_major_proof` ⊑ `prepareMajorProof`: a proof major stays as found, any other
is head-normalized (`prepare_major_whnf`). -/
@[lockstep] theorem prepare_major_proof_ls {f : Nat} (hk : KnotRel f)
    {pers st mode eager lane fu fe lfe depth recName isK rules vE lst}
    (hx : ExprOpsHyp pers)
    (hrel : AStateRel₀ pers st lst) (hinv : AStateInv pers st)
    (hctx : CoreCtx pers fe lfe) (hf : absU fu = f) :
    LS pers (fun a b => b = absMajorView a)
      (arena.core.prepare_major_proof pers st mode eager lane fu fe depth recName isK rules vE)
      lst
      (prepareMajorProof (ConRon.Refine.absMode mode)
        (laneKnot (ConRon.Refine.absMode mode) eager lfe lane f)
        lfe (absU depth) (absNIdx recName) isK (rules.val.map absIRecRule) (absMajorView vE)) := by
  rw [arena.core.prepare_major_proof, prepareMajorProof]
  lockstep_c2

set_option maxHeartbeats 0 in
@[lockstep] theorem prepare_major_ls {f : Nat} (hk : KnotRel f)
    {pers st mode eager lane fu fe lfe depth recName isK rules major lst}
    (hx : ExprOpsHyp pers)
    (hrel : AStateRel₀ pers st lst) (hinv : AStateInv pers st)
    (hctx : CoreCtx pers fe lfe) (hf : absU fu = f) :
    LS pers (fun a b => b = absMajorView a)
      (arena.core.prepare_major pers st mode eager lane fu fe depth recName isK rules major) lst
      (prepareMajor (ConRon.Refine.absMode mode) (laneKnot (ConRon.Refine.absMode mode) eager lfe lane f)
        lfe (absU depth) (absNIdx recName) isK (rules.val.map absIRecRule) (absEIdx major)) := by
  rw [arena.core.prepare_major, prepareMajor]
  simp only [prepareMajorWhnf]
  lockstep_c2

/-! ## `iotaRecAt` -/

section iota

theorem absIRecRule_nfields (r : arena.env.IRecRule) : (absIRecRule r).nfields = r.nfields.val := rfl
theorem absIRecRule_fire (r : arena.env.IRecRule) :
    (absIRecRule r).fire = absIRecRuleFire r.fire := rfl
theorem absIRecRule_rhs (r : arena.env.IRecRule) : (absIRecRule r).rhs = absEIdx r.rhs := rfl

attribute [local lockstep_simp] absIRecRule_ctor absIRecRule_nfields
  absIRecRule_fire absIRecRule_rhs absIRecRuleFire

attribute [lockstep_inline] arena.core.iota_rec_major arena.core.iota_rec_fire
  arena.core.iota_rec_cert arena.core.iota_rec_case3 arena.core.iota_rec_fam
  arena.core.iota_rec_reduct

/-- `iota_vals` (the ι reduct's values: two ranges pushed) against `iotaVals`. -/
@[lockstep] theorem iota_vals_spec (args margs : alloc.vec.Vec arena.handle.EIdx)
    (p q : Std.Usize) :
    LSP (arena.core.iota_vals args p margs q)
      (fun r => absEIdxArr r = iotaVals (absEIdxArr args) p.val (absEIdxArr margs) q.val) := by
  intro r h
  rw [arena.core.iota_vals] at h
  obtain ⟨nf, -, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
  obtain ⟨i1, -, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
  obtain ⟨acc, hacc, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
  have h1 := ExprOps.eidx_copy_upto_refines hacc
  have h2 := ExprOps.eidx_copy_upto_refines h
  rw [ExprOps.absEIdxArr_with_capacity, ExprOps.usize_zero_val] at h1
  have hacc' : ExprOps.absEIdxArr acc = eidxCopyUpto (ExprOps.absEIdxArr args) p.val 0 #[] := by
    apply Array.ext'; rw [h1]; simp [ExprOps.absEIdxArr]
  rw [hacc', ExprOps.absEIdxArr_size_len margs] at h2
  apply Array.ext'
  simp only [absEIdxArr, List.toList_toArray] at h2 ⊢
  rw [iotaVals]
  simpa [ExprOps.absEIdxArr, ExprOps.absEIdxL] using h2.symm

/-- The twin's ι values at its clamped range bounds are the Rust's `iota_vals`
answer (`iota_vals_spec`), once the bounds agree. -/
theorem iota_vals_twin {r A M : alloc.vec.Vec arena.handle.EIdx} {p q p' q' : Nat}
    (h : absEIdxArr r = iotaVals (absEIdxArr A) p (absEIdxArr M) q) (hp : p = p') (hq : q = q') :
    iotaVals (List.map absEIdx A.val).toArray p' (List.map absEIdx M.val).toArray q' =
      absEIdxArr r := by
  subst hp hq; exact h.symm

/-- The twin's spine read back as a list (`sargs.toList`) is the Rust
vector's list. -/
theorem absEIdxArr_toList_eq (v : alloc.vec.Vec arena.handle.EIdx) :
    (absEIdxArr v).toList = absEIdxList v := by
  simp [absEIdxArr, absEIdxList]

attribute [local lockstep_simp] absEIdxArr_toList_eq

set_option maxHeartbeats 0 in
@[lockstep] theorem iota_rec_at_ls {f : Nat} (hk : KnotRel f)
    {pers st mode eager lane fu fe lfe depth c us cv mI rP isK rules sargs lst}
    (hx : ExprOpsHyp pers)
    (hrel : AStateRel₀ pers st lst) (hinv : AStateInv pers st)
    (hctx : CoreCtx pers fe lfe) (hf : absU fu = f) :
    LS pers (fun a b => b = Option.map absEIdx a)
      (arena.core.iota_rec_at pers st mode eager lane fu fe depth c us cv mI rP isK rules sargs)
      lst
      (iotaRecAt (ConRon.Refine.absMode mode) (laneKnot (ConRon.Refine.absMode mode) eager lfe lane f)
        lfe (absU depth) (absNIdx c) (absLsIdx us) (absIConstantVal cv) (absU mI) (absU rP) isK
        (rules.val.map absIRecRule) (absEIdxArr sargs)) := by
  rw [arena.core.iota_rec_at, iotaRecAt]
  lockstep_c2
  -- the reduct's values: the twin clamps its two range bounds with pure
  -- `if`s inside the argument, the Rust with its own `if`s before `iota_vals`
  all_goals
    rw [iota_vals_twin ‹absEIdxArr _ = iotaVals _ _ _ _› ?hp ?hq]
    case hp =>
      split <;> (try rw [UScalar.cast_val_eq, Nat.mod_eq_of_lt (by scalar_tac)]) <;> scalar_tac
    case hq =>
      split <;> (try rw [UScalar.cast_val_eq, Nat.mod_eq_of_lt (by scalar_tac)]) <;> scalar_tac
    lockstep_c2

set_option maxHeartbeats 0 in
/-- `arena::core::whnf_app_iota` (the spine loop's ι step, the recursor's
record looked up once) against `Arena.whnfAppIota`. -/
@[lockstep] theorem whnf_app_iota_ls {f : Nat} (hk : KnotRel f)
    {pers st mode eager lane fu fe lfe depth hd vargs n lst}
    (hx : ExprOpsHyp pers)
    (hrel : AStateRel₀ pers st lst) (hinv : AStateInv pers st)
    (hctx : CoreCtx pers fe lfe) (hf : absU fu = f) :
    LS pers (fun a b => b = Option.map absEIdx a)
      (arena.core.whnf_app_iota pers st mode eager lane fu fe depth hd vargs n) lst
      (whnfAppIota (ConRon.Refine.absMode mode)
        (laneKnot (ConRon.Refine.absMode mode) eager lfe lane f)
        lfe (absU depth) (absEIdx hd) (absEIdxArr vargs) (absSz n)) := by
  rw [arena.core.whnf_app_iota, whnfAppIota]
  lockstep_c2

/-! ## Recursor η and the stuck fallback (con-leche task #632)

`stuckIrrel` sits here, after the ι step: its first two certificates are
recursor η, whose expansion ends in `whnfAppIota` at the full spine. -/

/-- `rec_major_eta` is pure on both sides: the single rule's constructor's
family's η flag, two lookups. -/
theorem rec_major_eta_abs {pers fe lfe} (hctx : CoreCtx pers fe lfe)
    {rules : alloc.vec.Vec arena.env.IRecRule} {b : Bool}
    (h : arena.core.rec_major_eta pers fe rules = ok b) :
    b = recMajorEta lfe (rules.val.map absIRecRule) := by
  rw [arena.core.rec_major_eta] at h
  by_cases hl : rules.val.length = 1
  · obtain ⟨rl, hrl⟩ : ∃ rl, rules.val = [rl] := List.length_eq_one_iff.mp hl
    have hlen : alloc.vec.Vec.len rules = 1#usize := by
      apply Std.UScalar.eq_of_val_eq
      simp [alloc.vec.Vec.len, hl]
    rw [hlen, ite_eq_left rfl] at h
    obtain ⟨ir, hir, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
    obtain ⟨_, hx⟩ := ExprOps.vecIndexAt hir
    have hir' : ir = rl := by simp_all
    subst hir'
    rw [hrl]
    simp only [List.map_cons, List.map_nil, recMajorEta, absIRecRule]
    obtain ⟨o1, ho1, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
    rw [← ifenv_find_abs hctx ho1]
    rcases o1 with _ | ci
    · cases Result.ok_injective h; rfl
    · cases ci with
      | CtorInfo cv np nf t =>
        simp only [Option.map_some, absIConstantInfo]
        obtain ⟨o2, ho2, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
        rw [← ifenv_find_abs hctx ho2]
        rcases o2 with _ | ci2
        · cases Result.ok_injective h; rfl
        · cases ci2 with
          | IndInfo cv2 caps =>
            simp only [Option.map_some, absIConstantInfo, absIIndCaps]
            cases Result.ok_injective h; rfl
          | _ => cases Result.ok_injective h; rfl
      | _ => simp only [Option.map_some, absIConstantInfo]; cases Result.ok_injective h; rfl
  · have hlen : ¬ (alloc.vec.Vec.len rules = 1#usize) := fun e => hl (by
      have := congrArg Std.UScalar.val e
      simpa [alloc.vec.Vec.len] using this)
    rw [ite_eq_right hlen] at h
    cases Result.ok_injective h
    unfold recMajorEta
    split
    · rename_i rl hm
      exact absurd (by simpa using congrArg List.length hm) hl
    · rfl

/-- `rec_major_eta` ⊑ `recMajorEta`. -/
@[lockstep] theorem rec_major_eta_ls {pers fe lfe} (hctx : CoreCtx pers fe lfe)
    (rules : alloc.vec.Vec arena.env.IRecRule) :
    LSP (arena.core.rec_major_eta pers fe rules)
      (fun b => TwinEq (recMajorEta lfe (rules.val.map absIRecRule)) b) :=
  fun _ h => (rec_major_eta_abs hctx h).symm

/-- `rec_eta_partial` ⊑ `recEtaPartial`: the gate, read off the records. -/
@[lockstep] theorem rec_eta_partial_ls {pers st fe lfe e lst}
    (hrel : AStateRel₀ pers st lst) (hinv : AStateInv pers st)
    (hctx : CoreCtx pers fe lfe) :
    LS pers (fun a b => b = a.map absU) (arena.core.rec_eta_partial pers st fe e) lst
      (recEtaPartial lfe (absEIdx e)) := by
  rw [arena.core.rec_eta_partial, recEtaPartial]
  lockstep_c2

/-- `iota_rec_spine` ⊑ `iotaRecSpine`: the ι step at a spine read off the term. -/
@[lockstep] theorem iota_rec_spine_ls {f : Nat} (hk : KnotRel f)
    {pers st mode eager lane fu fe lfe depth e lst}
    (hx : ExprOpsHyp pers)
    (hrel : AStateRel₀ pers st lst) (hinv : AStateInv pers st)
    (hctx : CoreCtx pers fe lfe) (hf : absU fu = f) :
    LS pers (fun a b => b = Option.map absEIdx a)
      (arena.core.iota_rec_spine pers st mode eager lane fu fe depth e) lst
      (iotaRecSpine (ConRon.Refine.absMode mode)
        (laneKnot (ConRon.Refine.absMode mode) eager lfe lane f)
        lfe (absU depth) (absEIdx e)) := by
  rw [arena.core.iota_rec_spine, iotaRecSpine]
  lockstep_c2

theorem rec_eta_tele_aux {f : Nat} (hk : KnotRel f) (n : Nat) :
    ∀ {pers st mode eager lane fu fe lfe lst} (kk depth : Std.U64) (g t : arena.handle.EIdx),
      kk.val = n → ExprOpsHyp pers →
      AStateRel₀ pers st lst → AStateInv pers st → CoreCtx pers fe lfe → absU fu = f →
      LS pers (fun a b => b = Option.map absEIdx a)
        (arena.core.rec_eta_tele pers st mode eager lane fu fe kk depth g t) lst
        (recEtaTele (ConRon.Refine.absMode mode)
          (laneKnot (ConRon.Refine.absMode mode) eager lfe lane f) lfe n
          (absU depth) (absEIdx g) (absEIdx t)) := by
  induction n with
  | zero =>
    intro pers st mode eager lane fu fe lfe lst kk depth g t hn hx hrel hinv hctx hf
    rw [arena.core.rec_eta_tele, recEtaTele]
    lockstep_c2
  | succ m ih =>
    intro pers st mode eager lane fu fe lfe lst kk depth g t hn hx hrel hinv hctx hf
    rw [arena.core.rec_eta_tele, recEtaTele]
    lockstep_c2

/-- `rec_eta_tele` ⊑ `recEtaTele`: the reduced η-expansion, `k` binders deep. -/
@[lockstep] theorem rec_eta_tele_ls {f : Nat} (hk : KnotRel f)
    {pers st mode eager lane fu fe lfe k depth g t lst}
    (hx : ExprOpsHyp pers)
    (hrel : AStateRel₀ pers st lst) (hinv : AStateInv pers st)
    (hctx : CoreCtx pers fe lfe) (hf : absU fu = f) :
    LS pers (fun a b => b = Option.map absEIdx a)
      (arena.core.rec_eta_tele pers st mode eager lane fu fe k depth g t) lst
      (recEtaTele (ConRon.Refine.absMode mode)
        (laneKnot (ConRon.Refine.absMode mode) eager lfe lane f) lfe k.val
        (absU depth) (absEIdx g) (absEIdx t)) :=
  rec_eta_tele_aux hk _ k depth g t rfl hx hrel hinv hctx hf

/-- `rec_eta_cert` ⊑ `recEtaCert`. -/
@[lockstep] theorem rec_eta_cert_ls {f : Nat} (hk : KnotRel f)
    {pers st mode eager lane fu fe lfe depth a b lst}
    (hx : ExprOpsHyp pers)
    (hrel : AStateRel₀ pers st lst) (hinv : AStateInv pers st)
    (hctx : CoreCtx pers fe lfe) (hf : absU fu = f) :
    LS pers (fun a b => b = a)
      (arena.core.rec_eta_cert pers st mode eager lane fu fe depth a b) lst
      (recEtaCert (ConRon.Refine.absMode mode)
        (laneKnot (ConRon.Refine.absMode mode) eager lfe lane f) lfe (absU depth)
        (absEIdx a) (absEIdx b)) := by
  rw [arena.core.rec_eta_cert, recEtaCert]
  lockstep_c2

/-- `stuck_irrel` ⊑ `stuckIrrel`. -/
@[lockstep] theorem stuck_irrel_ls {f : Nat} (hk : KnotRel f)
    {pers st mode eager lane fu fe lfe depth a b lst}
    (hx : ExprOpsHyp pers)
    (hrel : AStateRel₀ pers st lst) (hinv : AStateInv pers st)
    (hctx : CoreCtx pers fe lfe) (hf : absU fu = f) :
    LS pers (fun a b => b = a)
      (arena.core.stuck_irrel pers st mode eager lane fu fe depth a b) lst
      (stuckIrrel (ConRon.Refine.absMode mode)
        (laneKnot (ConRon.Refine.absMode mode) eager lfe lane f) lfe (absU depth)
        (absEIdx a) (absEIdx b)) := by
  rw [arena.core.stuck_irrel, stuckIrrel]
  lockstep_c2

end iota

end ConRon.Refine2.Lockstep
