/-
# `ConRon.Bridge.Checker.Readback` — the store readers in run form, and the record readback inverted

What the checker's bridges read a stored record through: the node intern and
the level and level-list readers in run form (off `Bridge/Specs.lean`'s
triples), the level readback's `.param` inversion, and `Frontend.denoteRule`,
`Frontend.denoteCI` and `Frontend.denoteCIList` inverted constructor by
constructor.  (The file was `Bridge/Checker/Canon.lean`, the bridge of the
level-parameter canonical form the pinned `And` was matched up to; the form
went with the `And` pin, con-leche task #669, and these lemmas are what the
other bridges kept reading.)
-/
module

import ConRon.Bridge.Checker.Inv
import ConRon.Bridge.EnvDenote
import ConRon.Bridge.Specs
public import ConRon.Bridge.Grind
public import ConRon.Arena.Core

public section

open ConLeche ConRon.Arena

namespace ConRon.Bridge

set_option autoImplicit false

/-- con-leche: none — `internNNode` in run form, off `Bridge/Specs.lean`'s
triple.  `Base.lean`'s `internName_run` is the same three lines one layer up;
the inductive tier calls the NODE intern directly, so it wants this one. -/
theorem internNNode_run {v : NNodeView} {s s' : AState} {h : NIdx}
    (hwf : StoreWF s.store) (hv : s.store.ns.ViewOK v)
    (hr : internNNode v s = .ok (h, s')) :
    StoreWF s'.store ∧ Ext s.store s'.store ∧ s'.caches = s.caches ∧
      s'.pins = s.pins ∧
      denoteN s'.store.ns h = denoteNView s'.store.ns v := by
  have hq := AM.of_run (P := fun t => t = s)
    (Q := fun r t => StoreWF t.store ∧ Ext s.store t.store ∧
        t.store.pers = s.store.pers ∧ t.store.scr = s.store.scr ∧
        t.store.scratchOn = s.store.scratchOn ∧
        t.memos = s.memos ∧ t.caches = s.caches ∧ t.pins = s.pins ∧
        t.store.ns.view r = some v ∧
        denoteN t.store.ns r = denoteNView t.store.ns v)
    rfl hr (internNNode_spec s v hwf hv)
  obtain ⟨q1, q2, -, -, -, -, q7, q8, -, q10⟩ := hq
  exact ⟨q1, q2, q7, q8, q10⟩

/-! ## The level store's readers and its inversion

`Bridge/Rel.lean` has the expression tier's ten `denote_*_inv` lemmas; the
LEVEL tier's one the inductive tier reads (`.param`) is here, off
`Arena/WFProofs.lean`'s `denoteL_unfold`, exactly as the expression ones are
off `denoteE_unfold`. -/

/-- con-leche: none — `viewL`'s inversion, off `Bridge/Specs.lean`'s triple. -/
theorem viewL_run {h : LIdx} {s s' : AState} {v : LNodeView}
    (hr : viewL h s = .ok (v, s')) : s' = s ∧ s.store.ls.view h = some v :=
  AM.of_run (P := fun t => t = s)
    (Q := fun r t => t = s ∧ s.store.ls.view h = some r) rfl hr (viewL_spec s h)

/-- con-leche: none — trade the fuel for the rank once, at the top of each
level inversion. -/
theorem denoteL_view_eq {st : LStore} (hwf : LStoreWF st) {i : LIdx}
    {v : LNodeView} (hv : st.view i = some v) :
    denoteL st i = denoteLView st v := by
  obtain ⟨rk, hr⟩ := hwf; exact denoteL_unfold hr hv

theorem denoteL_param_inv {st : LStore} (hwf : LStoreWF st) {i : LIdx}
    {n : NIdx} {x : Level} (hv : st.view i = some (.param n))
    (hd : denoteL st i = some x) :
    ∃ nm, x = .param nm ∧ denoteN st.ns n = some nm := by
  rw [denoteL_view_eq hwf hv, denoteLView, Option.map_eq_some_iff] at hd
  obtain ⟨nm, hn, rfl⟩ := hd; exact ⟨nm, rfl, hn⟩

/-! ## The universe-argument lists -/

/-- con-leche: none — `viewLs`'s inversion, off `Bridge/Specs.lean`'s
triple. -/
theorem viewLs_run {h : LsIdx} {s s' : AState} {v : LsNodeView}
    (hr : viewLs h s = .ok (v, s')) : s' = s ∧ s.store.lss.view h = some v :=
  AM.of_run (P := fun t => t = s)
    (Q := fun r t => t = s ∧ s.store.lss.view h = some r) rfl hr (viewLs_spec s h)

/-! ## The recursor rules

A rule record's equality over handles is a HANDLE record equality, so its
readers need the readback to be injective at each field a rule carries —
`denoteN_inj` at `ctor`, `denoteLList_inj`/`denoteEList_inj` inside a
`.nested` firing mode. -/

/-- con-leche: none — a rule's firing mode is determined by its denotation:
the leaf carries nothing, and `.nested`'s two handle lists are injective
(`denoteLList_inj`, `denoteEList_inj`). -/
theorem denoteFire_inj {st : EStore} (hwf : StoreWF st) {f g : IRecRuleFire}
    {F : RecRuleFire} (hf : Frontend.denoteFire st f = some F)
    (hg : Frontend.denoteFire st g = some F) : f = g := by
  obtain ⟨rk, hrk⟩ := hwf
  have hnest : ∀ (lvls : List LIdx) (pins : List EIdx) (G : RecRuleFire),
      Frontend.denoteFire st (.nested lvls pins) = some G →
      ∃ ls es, denoteLList st.ls lvls = some ls ∧
        Frontend.denoteEList st pins = some es ∧ G = .nested ls es := by
    intro lvls pins G h
    simp only [Frontend.denoteFire] at h
    cases hl : denoteLList st.ls lvls with
    | none => rw [hl] at h; simp at h
    | some ls =>
      cases he : Frontend.denoteEList st pins with
      | none => rw [hl, he] at h; simp at h
      | some es =>
        rw [hl, he] at h
        exact ⟨ls, es, rfl, rfl, (Option.some.inj h).symm⟩
  have hlev : ∀ (lvls : List LIdx) (G : RecRuleFire),
      Frontend.denoteFire st (.levels lvls) = some G →
      ∃ ls, denoteLList st.ls lvls = some ls ∧ G = .levels ls := by
    intro lvls G h
    simp only [Frontend.denoteFire, Option.map_eq_some_iff] at h
    obtain ⟨ls, hl, rfl⟩ := h
    exact ⟨ls, hl, rfl⟩
  cases f with
  | plain =>
    simp only [Frontend.denoteFire, Option.some.injEq] at hf
    subst hf
    cases g with
    | plain => rfl
    | nested l2 p2 => obtain ⟨_, _, _, _, hG⟩ := hnest l2 p2 _ hg; simp at hG
    | levels l2 => obtain ⟨_, _, hG⟩ := hlev l2 _ hg; simp at hG
  | nested l1 p1 =>
    obtain ⟨ls1, es1, hl1, he1, rfl⟩ := hnest l1 p1 _ hf
    cases g with
    | plain => simp only [Frontend.denoteFire, Option.some.injEq] at hg; simp at hg
    | nested l2 p2 =>
      obtain ⟨ls2, es2, hl2, he2, hG⟩ := hnest l2 p2 _ hg
      simp only [RecRuleFire.nested.injEq] at hG
      obtain ⟨rfl, rfl⟩ := hG
      rw [denoteLList_inj hrk.lsWF l1 l2 ls1 hl1 hl2,
        denoteEList_inj ⟨rk, hrk⟩ p1 p2 es1 he1 he2]
    | levels l2 => obtain ⟨_, _, hG⟩ := hlev l2 _ hg; simp at hG
  | levels l1 =>
    obtain ⟨ls1, hl1, rfl⟩ := hlev l1 _ hf
    cases g with
    | plain => simp only [Frontend.denoteFire, Option.some.injEq] at hg; simp at hg
    | nested l2 p2 => obtain ⟨_, _, _, _, hG⟩ := hnest l2 p2 _ hg; simp at hG
    | levels l2 =>
      obtain ⟨ls2, hl2, hG⟩ := hlev l2 _ hg
      simp only [RecRuleFire.levels.injEq] at hG
      subst hG
      rw [denoteLList_inj hrk.lsWF l1 l2 ls1 hl1 hl2]

/-- con-leche: none — `Frontend.denoteRule`'s inversion, field by field. -/
theorem denoteRule_inv {st : EStore} {rl : IRecRule} {R : RecRule}
    (h : Frontend.denoteRule st rl = some R) :
    denoteN st.ns rl.ctor = some R.ctor ∧
      Frontend.denoteFire st rl.fire = some R.fire ∧
      denoteE st rl.rhs = some R.rhs ∧ rl.nfields = R.nfields := by
  simp only [Frontend.denoteRule] at h
  cases hc : denoteN st.ns rl.ctor with
  | none => rw [hc] at h; simp at h
  | some c =>
    cases hf : Frontend.denoteFire st rl.fire with
    | none => rw [hc, hf] at h; simp at h
    | some f =>
      cases hr : denoteE st rl.rhs with
      | none => rw [hc, hf, hr] at h; simp at h
      | some x =>
        rw [hc, hf, hr] at h
        simp only [Option.some.injEq] at h
        subst h
        exact ⟨rfl, rfl, rfl, rfl⟩

/-- con-leche: none — `Frontend.denoteRules`'s cons inversion. -/
theorem denoteRules_cons {st : EStore} {a : IRecRule} {as : List IRecRule}
    {zs : List RecRule} (h : Frontend.denoteRules st (a :: as) = some zs) :
    ∃ x xs, Frontend.denoteRule st a = some x ∧
      Frontend.denoteRules st as = some xs ∧ zs = x :: xs := by
  simp only [Frontend.denoteRules] at h
  cases hx : Frontend.denoteRule st a with
  | none => rw [hx] at h; simp at h
  | some x =>
    cases hxs : Frontend.denoteRules st as with
    | none => rw [hx, hxs] at h; simp at h
    | some xs =>
      rw [hx, hxs] at h
      simp only [Option.some.injEq] at h
      exact ⟨x, xs, rfl, rfl, h.symm⟩

/-! ## The constants -/

/-! ### `Frontend.denoteCI`, inverted at each constructor -/

theorem denoteCI_axiom_inv {st : EStore} {v : IConstantVal} {c : ConstantInfo}
    (h : Frontend.denoteCI st (.axiomInfo v) = some c) :
    ∃ cv, c = .axiomInfo cv ∧ Frontend.denoteCV st v = some cv := by
  simp only [Frontend.denoteCI, Option.map_eq_some_iff] at h
  obtain ⟨cv, hcv, rfl⟩ := h; exact ⟨cv, rfl, hcv⟩

theorem denoteCI_ctor_inv {st : EStore} {v : IConstantVal} {nP nF : Nat} {T : NIdx}
    {c : ConstantInfo} (h : Frontend.denoteCI st (.ctorInfo v nP nF T) = some c) :
    ∃ cv, c = .ctorInfo cv nP nF ((denoteN st.ns T).getD default) ∧
      Frontend.denoteCV st v = some cv := by
  simp only [Frontend.denoteCI] at h
  split at h
  · rename_i cv t hcv ht; cases h; exact ⟨cv, by rw [ht]; rfl, hcv⟩
  · cases h

/-- con-leche: none — a denoting constructor record's family handle denotes. -/
theorem denoteCI_ctor_induct {st : EStore} {v : IConstantVal} {nP nF : Nat} {T : NIdx}
    {c : ConstantInfo} (h : Frontend.denoteCI st (.ctorInfo v nP nF T) = some c) :
    denoteN st.ns T = some ((denoteN st.ns T).getD default) := by
  simp only [Frontend.denoteCI] at h
  split at h
  · rename_i cv t hcv ht; rw [ht]; rfl
  · cases h

theorem denoteCI_defn_inv {st : EStore} {v : IConstantVal} {e : EIdx}
    {hint : ReducibilityHint} {c : ConstantInfo}
    (h : Frontend.denoteCI st (.defnInfo v e hint) = some c) :
    ∃ cv x, c = .defnInfo cv x hint ∧ Frontend.denoteCV st v = some cv ∧
      denoteE st e = some x := by
  simp only [Frontend.denoteCI] at h
  cases hcv : Frontend.denoteCV st v with
  | none => rw [hcv] at h; simp at h
  | some cv =>
    cases he : denoteE st e with
    | none => rw [hcv, he] at h; simp at h
    | some x => rw [hcv, he] at h; exact ⟨cv, x, (Option.some.inj h).symm, rfl, rfl⟩

theorem denoteCI_thm_inv {st : EStore} {v : IConstantVal}
    {c : ConstantInfo} (h : Frontend.denoteCI st (.thmInfo v) = some c) :
    ∃ cv, c = .thmInfo cv ∧ Frontend.denoteCV st v = some cv := by
  simp only [Frontend.denoteCI, Option.map_eq_some_iff] at h
  obtain ⟨cv, hcv, rfl⟩ := h; exact ⟨cv, rfl, hcv⟩

theorem denoteCI_ind_inv {st : EStore} {v : IConstantVal} {cap : IIndCaps}
    {c : ConstantInfo} (h : Frontend.denoteCI st (.indInfo v cap) = some c) :
    ∃ cv d, c = .indInfo cv d ∧ Frontend.denoteCV st v = some cv ∧
      Frontend.denoteCaps st cap = some d := by
  simp only [Frontend.denoteCI] at h
  cases hcv : Frontend.denoteCV st v with
  | none => rw [hcv] at h; simp at h
  | some cv =>
    cases hd : Frontend.denoteCaps st cap with
    | none => rw [hcv, hd] at h; simp at h
    | some d => rw [hcv, hd] at h; exact ⟨cv, d, (Option.some.inj h).symm, rfl, rfl⟩

theorem denoteCI_rec_inv {st : EStore} {v : IConstantVal} {mI rP : Nat} {k : Bool}
    {rs : List IRecRule} {c : ConstantInfo}
    (h : Frontend.denoteCI st (.recInfo v mI rP k rs) = some c) :
    ∃ cv Rs, c = .recInfo cv mI rP k Rs ∧ Frontend.denoteCV st v = some cv ∧
      Frontend.denoteRules st rs = some Rs := by
  simp only [Frontend.denoteCI] at h
  cases hcv : Frontend.denoteCV st v with
  | none => rw [hcv] at h; simp at h
  | some cv =>
    cases hr : Frontend.denoteRules st rs with
    | none => rw [hcv, hr] at h; simp at h
    | some Rs => rw [hcv, hr] at h; exact ⟨cv, Rs, (Option.some.inj h).symm, rfl, rfl⟩

/-- con-leche: none — `Frontend.denoteCIList`'s cons inversion.  (`Base.lean`
has the same three lines for `denoteEList` and sits above this module.) -/
theorem denoteCIList_cons {st : EStore} {a : IConstantInfo}
    {as : List IConstantInfo} {zs : List ConstantInfo}
    (h : Frontend.denoteCIList st (a :: as) = some zs) :
    ∃ x xs, Frontend.denoteCI st a = some x ∧
      Frontend.denoteCIList st as = some xs ∧ zs = x :: xs := by
  simp only [Frontend.denoteCIList] at h
  cases hx : Frontend.denoteCI st a with
  | none => rw [hx] at h; exact absurd h (by simp)
  | some x =>
    cases hxs : Frontend.denoteCIList st as with
    | none => rw [hx, hxs] at h; exact absurd h (by simp)
    | some xs =>
      rw [hx, hxs] at h
      simp only [Option.some.injEq] at h
      exact ⟨x, xs, rfl, rfl, h.symm⟩

/-! `denoteCIList_get` and `denoteCIList_length` live here rather than in
`Base.lean` and `Split.lean`: both are plain list inversions of the readback,
and `Basis.lean` — which is BELOW both of those — needs them for the quotient
pin's slot read. -/

/-- con-leche: none — `Frontend.denoteCIList`'s indexed inversion. -/
theorem denoteCIList_get {st : EStore} :
    ∀ (cs : List IConstantInfo) (xs : List ConstantInfo) (i : Nat)
      (ci : IConstantInfo),
      Frontend.denoteCIList st cs = some xs → cs[i]? = some ci →
        ∃ x, xs[i]? = some x ∧ Frontend.denoteCI st ci = some x := by
  intro cs
  induction cs with
  | nil => intro xs i ci _ h2; simp at h2
  | cons a as ih =>
    intro xs i ci h1 h2
    simp only [Frontend.denoteCIList] at h1
    cases ha : Frontend.denoteCI st a with
    | none => rw [ha] at h1; simp at h1
    | some y =>
      cases has : Frontend.denoteCIList st as with
      | none => rw [ha, has] at h1; simp at h1
      | some ys =>
        rw [ha, has] at h1
        simp only [Option.some.injEq] at h1
        subst h1
        cases i with
        | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at h2 ⊢
          subst h2
          exact ⟨y, rfl, ha⟩
        | succ k =>
          simp only [List.getElem?_cons_succ] at h2 ⊢
          exact ih ys k ci has h2

/-- con-leche: none — the readback preserves length. -/
theorem denoteCIList_length {st : EStore} : ∀ (cs : List IConstantInfo)
    (zs : List ConstantInfo), Frontend.denoteCIList st cs = some zs →
    cs.length = zs.length := by
  intro cs
  induction cs with
  | nil =>
    intro zs h
    simp only [Frontend.denoteCIList, Option.some.injEq] at h
    subst h; rfl
  | cons a as ih =>
    intro zs h
    obtain ⟨x, xs, -, has, rfl⟩ := denoteCIList_cons h
    simp only [List.length_cons, ih xs has]

end ConRon.Bridge
