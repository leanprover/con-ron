/-
# `ConRon.Bridge.Core.Proj` — projections: the rule, the inferred type, the guard; literals
-/
module

public import ConRon.Bridge.Core.DefeqLazy
public import ConRon.Bridge.Core.Infer
import ConRon.Bridge.Core.Walks.ProjLit
public import ConRon.Bridge.Core.Walks.ProjGuard
import ConRon.Bridge.Specs
import ConLeche.Verify.Cached.DiscC4
import ConLeche.Verify.EnvBound

public section

namespace ConRon.Bridge.Core

set_option autoImplicit false

open ConLeche ConRon.Arena ConRon.Bridge Std.WP
open scoped Lean.Order

variable {env : Env} {fe : IFEnv} {s : AState} {cs : Cached.CState} {r : CoreFnsA}
  {rc : Cached.CoreFnsC} {mode : CheckMode} {io : Bool}

/-- con-leche: none — a call of the twin whose theorem is over the whole state invariant. -/
theorem Sim.of_check {α β : Type} {dv : EStore → α → β → Prop} {m : AM α} {v : β}
    {Q : α → AState → Prop}
    (ht : ⦃fun t => t = s⦄ m ⦃fun r s' => CheckOK (.inStep cs) env fe s' ∧ Ext s.store s'.store ∧
      s'.pins = s.pins ∧ Q r s'; ⊤⦄) (hs : CRel env fe s cs)
    (h : ∀ r s', Q r s' → dv s'.store r v) : Sim env fe dv s cs m (Pure.pure v) :=
  fun _ _ hr => let ⟨h1, h2, h3, h4⟩ := run_of_triple ht hr
    ⟨v, cs, rfl, h _ _ h4, hs.ofCheck h1 h3, h2⟩

theorem optDenE {st : EStore} {o : Option EIdx} {o' : Option Expr} (h : denoteEO st o = some o') :
    OptRel DenE st o o' := by
  cases o with
  | none => cases h; exact .none
  | some i =>
    obtain ⟨e, rfl, he⟩ := denoteEO_some_inv h
    exact .some he

/-! ## Literals -/

@[sim] theorem strOfListExpand_sim (hs : CRel env fe s cs) {a b : EIdx} {a' b' : Expr}
    (ha : DenE s.store a a') (hb : DenE s.store b b') :
    Sim env fe (OptRel DenE) s cs (Arena.strOfListExpand fe a b)
      (pure (strOfListExpandF (mkFEnv env) a' b')) := by
  rw [strOfListExpandF_eq]
  exact .of_check (strOfListExpand_spec s _ _ _ _ hs.checkOK ha hb) hs fun _ _ h => optDenE h

@[sim] theorem litProj?_sim (hs : CRel env fe s cs) {n : NIdx} {n' : ConLeche.Name}
    (hn : DenN s.store n n') (i : Nat) {a : EIdx} {a' : Expr} (ha : DenE s.store a a') :
    Sim env fe (OptRel DenE) s cs (Arena.litProj? fe n i a)
      (pure (litProjF? (mkFEnv env) n' i a')) := by
  rw [litProjF?_eq]
  exact .of_check (litProj?_spec s _ _ _ _ _ hs.checkOK hn ha) hs fun _ _ h => optDenE h

@[sim] theorem strTableOk_rd (hs : CRel env fe s cs) :
    Rd s (Arena.strTableOk fe) (fun r => r = strTableOkF (mkFEnv env)) :=
  .of_triple (strTableOk_spec s hs.checkOK) fun _ h => h.trans (strTableOkF_eq env).symm

@[sim] theorem byteTableOk_rd (hs : CRel env fe s cs) :
    Rd s (Arena.byteTableOk fe) (fun r => r = byteTableOkF (mkFEnv env)) :=
  .of_triple (byteTableOk_spec s hs.checkOK) fun _ h => h.trans (byteTableOkF_eq env).symm

/-! ## The projection tables' entries -/

@[simrel] theorem isSome_rel {st : EStore} {o : Option EIdx} {o' : Option Expr}
    (h : OptRel DenE st o o') : EqV st o.isSome o'.isSome := by cases h <;> rfl

@[simrel] theorem getD_rel {st : EStore} {as : List EIdx} {bs : List Expr}
    (h : ListRel DenE st as bs) {a : EIdx} {b : Expr} (hab : DenE st a b) (i : Nat) :
    DenE st (as.getD i a) (bs.getD i b) := by
  induction h generalizing i with
  | nil => simpa using hab
  | cons h1 _ ih =>
    cases i with
    | zero => simpa using h1
    | succ i => simpa using ih i

attribute [sim_simp] Expr.mkBvar_eq

@[sim_grind →] theorem DenTbl.lps_len {st : EStore} {t : IProjTable} {t' : ProjTable}
    (h : DenTbl st t t') : t.levelParams.length = t'.levelParams.length := by
  have h := h.all
  simp only [Frontend.denoteProjTable] at h
  cases hs : denoteN st.ns t.structName with
  | none => rw [hs] at h; simp at h
  | some sn =>
    cases hl : Frontend.denoteNList st.ns t.levelParams with
    | none => rw [hs, hl] at h; simp at h
    | some lps =>
      cases hc : denoteN st.ns t.ctor with
      | none => rw [hs, hl, hc] at h; simp at h
      | some ct =>
        rw [hs, hl, hc] at h
        cases hb : Frontend.denoteEArray st t.bodies with
        | none => rw [hb] at h; simp at h
        | some bs => rw [hb] at h; cases h; exact (denNs_iff.mpr hl).length

/-! ## The rule -/

@[sim] theorem projCertAt_sim (hs : CRel env fe s cs) (v : Bool) {c : NIdx} {c' : ConLeche.Name}
    (hc : DenN s.store c c') {as : List EIdx} {as' : List Expr} (ha : ListRel DenE s.store as as') :
    Sim env fe EqV s cs (Arena.projCertAt fe v c as)
      (pure (Cached.projCertAtF (mkFEnv env) v c' as')) := by
  unfold Arena.projCertAt Cached.projCertAtF Arena.projCert Cached.projCertF Arena.teleArityOk
    ConLeche.teleArityOk
  sim

theorem reduceProjCore_sim : ProjRel mode env fe := by
  intro s cs sn sn' c c' i hs hn hc
  unfold Arena.reduceProjCore Cached.reduceProjCoreF
  sim

/-! ## The guard -/

@[sim] theorem formerSortLoop_simAt (K : KnotAt env fe io r rc) (n : Nat) {d : Nat} {h : EIdx}
    {e : Expr} (hs : CRel env fe s cs) (he : DenE s.store h e) :
    Sim env fe (OptRel DenL) s cs (Arena.formerSortLoop r d n h)
      (Cached.formerSortLoopI rc d n e) := formerSortLoop_whnf K.whnf n hs he

@[sim] theorem projGuardSort_sim (K : KnotAt env fe io r rc) (hs : CRel env fe s cs)
    {cv : IConstantVal} {cv' : ConstantVal} (hc : DenCV s.store cv cv') {cp : IIndCaps}
    {cp' : IndCaps} (hp : DenCaps s.store cp cp') {us : LsIdx} {us' : List Level}
    (hu : DenLs s.store us us') :
    Sim env fe (OptRel EqV) s cs (Arena.projGuardSort r cv cp us)
      (Cached.projGuardSortI rc cv' cp' us') := by
  unfold Arena.projGuardSort Cached.projGuardSortI
  rw [← hp.nparams, ← hp.nIdx]; sim

/-- con-leche: none — a row of the guard: a depth and a domain. -/
inductive RowRel (st : EStore) : Nat × EIdx → Nat × Expr → Prop
  | mk {d : Nat} {i : EIdx} {e : Expr} : DenE st i e → RowRel st (d, i) (d, e)

instance : RelMono RowRel := ⟨fun hx h => by cases h with | mk h => exact .mk (RelMono.mono hx h)⟩

theorem rows_iff {st : EStore} : ∀ {rs : List (Nat × EIdx)} {rs' : List (Nat × Expr)},
    denoteRows st rs = some rs' → ListRel RowRel st rs rs'
  | [], _, h => by cases h; exact .nil
  | (d, i) :: rs, _, h => by
    unfold denoteRows at h
    split at h
    · rename_i x xs h1 h2; cases h; exact .cons (.mk h1) (rows_iff h2)
    · cases h

theorem checkGuardRows_aux (K : KnotAt env fe io r rc) (g : Level) {rows : Array (Nat × EIdx)}
    (n : Nat) : ∀ {i : Nat} {rows' : List (Nat × Expr)} {s cs}, rows.size - i = n →
      CRel env fe s cs → ListRel RowRel s.store (rows.toList.drop i) rows' →
      Sim env fe EqV s cs (Arena.checkGuardRows r g rows i) (Cached.checkGuardRowsI rc g rows') := by
  induction n with
  | zero =>
    intro i rows' s cs hn hs h
    rw [List.drop_eq_nil_of_le (by rw [Array.length_toList]; omega)] at h; cases h
    unfold Arena.checkGuardRows Cached.checkGuardRowsI
    rw [dite_eq_right (by omega)]; sim
  | succ n ih =>
    intro i rows' s cs hn hs h
    have hi : i < rows.size := by omega
    rw [List.drop_eq_getElem_cons (by simpa using hi)] at h
    cases h with | cons h1 h2 => ?_
    rw [Array.getElem_toList] at h1
    unfold Arena.checkGuardRows Cached.checkGuardRowsI
    rw [dite_eq_left hi]
    have ih := @ih (i + 1)
    generalize rows[i] = row at h1 ⊢
    obtain ⟨h1⟩ := h1
    sim

@[sim] theorem checkGuardRows_sim (K : KnotAt env fe io r rc) (hs : CRel env fe s cs) (g : Level)
    {rows : Array (Nat × EIdx)} {rows' : List (Nat × Expr)}
    (h : ListRel RowRel s.store rows.toList rows') :
    Sim env fe EqV s cs (Arena.checkGuardRows r g rows 0) (Cached.checkGuardRowsI rc g rows') :=
  checkGuardRows_aux K g _ rfl hs h

/-- con-leche: ConLeche/Cached/CoreC.lean:1808-1822 checkProjRowsI — the rows, from the stored
constructor. -/
theorem projGuardRowsC_eq (p : ProjEntry) (us : List Level) :
    ConLeche.projGuardRows env.find? p us = match env.find? p.ctor with
      | some ci => ConLeche.projGuardRowsC p.numParams p.idx
          (ci.toConstantVal.type.instantiateLevelParams ci.toConstantVal.levelParams us)
      | none => none := by
  unfold ConLeche.projGuardRows
  cases env.find? p.ctor with
  | none => rfl
  | some ci =>
    dsimp only
    cases h : openPisAtFvars p.numParams
        (ci.toConstantVal.type.instantiateLevelParams ci.toConstantVal.levelParams us) 0 with
    | none => rw [Cached.projGuardRowsC_none h]
    | some q => obtain ⟨_, q⟩ := q; rw [Cached.projGuardRowsC_some h]

theorem projGuardRows_sim (hs : CRel env fe s cs) {e : IProjEntry} {p : ProjEntry}
    (he : denoteProjEntry s.store e = some p) {us : LsIdx} {us' : List Level}
    (hu : DenLs s.store us us') :
    Sim env fe (OptRel fun st a l => ListRel RowRel st (Array.toList a) l) s cs
      (Arena.projGuardRows fe e us) (pure (ConLeche.projGuardRows env.find? p us')) := by
  intro o s' hr
  obtain ⟨h1, h2, h3, h4⟩ := projGuardRows_run s s' e p us us' o hs.checkOK he hu hr
  refine ⟨_, cs, rfl, ?_, hs.ofCheck h1 h3, h2⟩
  cases o with
  | none => rw [← Option.some.inj h4]; exact .none
  | some a =>
    obtain ⟨l, h5, h6⟩ := Option.map_eq_some_iff.mp h4
    rw [← h6]; exact .some (rows_iff h5)

@[sim] theorem checkProjRows_sim (K : KnotAt env fe io r rc) (hs : CRel env fe s cs)
    {e : IProjEntry} {p : ProjEntry}
    (he : denoteProjEntry s.store e = some p) {us : LsIdx} {us' : List Level}
    (hu : DenLs s.store us us') (g : Level) :
    Sim env fe EqV s cs (do
        match ← Arena.projGuardRows fe e us with
        | some rows => Arena.checkGuardRows r g rows 0
        | none => fail (.invalid "projection from a propositional structure must be a proposition"))
      (Cached.checkProjRowsI (mkFEnv env) rc p us' g) := by
  refine Sim.twin (projGuardRows_sim hs he hu) fun o s₁ ho hs₁ _ => ?_
  rw [projGuardRowsC_eq] at ho
  unfold Cached.checkProjRowsI
  rw [mkFEnv_find?]
  cases hf : env.find? p.ctor with
  | none => rw [hf] at ho; cases ho; exact Sim.fail
  | some ci =>
    rw [hf] at ho; dsimp only at ho ⊢
    refine Sim.con (constTyAtM_cn hs₁ hf) fun cs₂ hs₂ => ?_
    generalize ConLeche.projGuardRowsC _ _ _ = q at ho ⊢
    cases ho with
    | none => exact Sim.fail
    | some h => exact checkGuardRows_sim K hs₂ g h

@[sim] theorem checkProjGuard_sim (K : KnotAt env fe io r rc) (hs : CRel env fe s cs)
    {t : IProjTable} {t' : ProjTable} (ht : DenTbl s.store t t') {i : Nat} (hi : i < t.numFields)
    {us : LsIdx} {us' : List Level} (hu : DenLs s.store us us') :
    Sim env fe EqV s cs (Arena.checkProjGuard r fe (t.entry i) us)
      (Cached.checkProjGuardI (mkFEnv env) rc (t'.entry i) us') := by
  have he := denoteProjTable_entry ht.all (i := i) (by rw [ht.shape.bodies]; exact hi)
  generalize t.entry i = e at *; generalize t'.entry i = p at *
  have hn : DenN _ _ _ := (denoteProjEntry_inv he).1
  unfold Arena.checkProjGuard Cached.checkProjGuardI
  rw [mkFEnv_find?]
  have h := find?_rel hs hn
  generalize fe.find? _ = a at h ⊢; generalize env.find? _ = b at h ⊢
  cases h with | none => exact Sim.fail | some h => ?_
  cases h with
  | indInfo hc hp =>
    refine Sim.bind (projGuardSort_sim K hs hc hp hu) fun o o' s₁ cs₁ ho hs₁ hx => ?_
    cases ho with
    | none => exact Sim.pure hs₁ rfl
    | some h => cases h; exact checkProjRows_sim K hs₁ (denoteProjEntry_ext he hx) (RelMono.mono hx hu) _
  | _ => exact Sim.fail

@[sim] theorem typeAt_sim (hs : CRel env fe s cs)
    {t : IProjTable} {t' : ProjTable} (ht : DenTbl s.store t t') {i : Nat} (hi : i < t.numFields)
    {us : LsIdx} {us' : List Level} (hu : DenLs s.store us us') {as : List EIdx} {as' : List Expr}
    (ha : ListRel DenE s.store as as') {e : EIdx} {e' : Expr} (he : DenE s.store e e') :
    Sim env fe DenE s cs ((t.entry i).typeAt us as e) (pure ((t'.entry i).typeAtI us' as' e')) := by
  obtain ⟨_, h2, _, h4, _⟩ := denoteProjEntry_inv
    (denoteProjTable_entry ht.all (i := i) (by rw [ht.shape.bodies]; exact hi))
  replace h2 := denNs_iff.mpr h2
  replace h4 : DenE _ _ _ := h4
  have hp : ArrRel DenE s.store (as.toArray.push e) (as'.toArray.push e') :=
    pushArr_rel (as := as.toArray) (A := as'.toArray) ha he
  generalize t.entry i = p at *; generalize t'.entry i = p' at *
  unfold IProjEntry.typeAt ProjEntry.typeAtI
  rw [Expr.instLevelParams_spec]
  sim

/-- con-leche: ConLeche/Cached/CoreC.lean:2000-2025 inferBodyI — the `.proj` clause. -/
theorem inferProj_sim (K : KnotAt env fe io r rc) (hs : CRel env fe s cs) (d : Nat)
    {n : NIdx} {n' : ConLeche.Name} (hn : DenN s.store n n') (i : Nat) {e : EIdx} {e' : Expr}
    (he : DenE s.store e e') : Sim env fe DenE s cs (Arena.inferProj r fe d n i e)
      (Cached.inferBodyI (mkFEnv env) rc io d (.proj n' i e')) := by
  unfold Arena.inferProj Cached.inferBodyI
  dsimp only
  sim

end ConRon.Bridge.Core
