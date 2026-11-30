/-
# `ConRon.Bridge.Core.Arms.DefeqBase` — the definitional-equality arm's toolkit

The pieces every spec of `Arms/DefeqLazy.lean`, `Arms/DefeqStuck.lean` and
`Arms/Defeq.lean` shares (con-leche's definitional equality after the
official `is_def_eq_core`, DESIGN `### Task #109`), in a module of their own
so that the three can build in parallel:

| group | contents |
|---|---|
| postcondition | `DqPost`, the frame-and-verdict postcondition |
| stage rules | `triple_ite_bind`, `CheckOK.of_store_eq` (`triple_pure_post` is `Memo.lean`'s) |
| guarded calls | `defeqNoFvars_spec`, `reduceNatIf_spec` |
| denotations | `VD` / `VD.of_view`, `ls_eq_iff_nil`, `n_eq_iff_pin` |
| exits | `dq_pure_exit`, `dq_defeq_exit`, `dq_stuck_exit` |
-/
module

import ConRon.Bridge.Core.Memo
import ConRon.Bridge.Core.Walks.RecEta
import ConRon.Bridge.Core.Walks.Guards
import ConRon.Bridge.ExprOps.Ranges
import ConRon.Bridge.Core.Walks.Spine
public import ConRon.Bridge.Core.Knot
public import ConLeche.Verify.EnvWF
import ConRon.Bridge.GrindAttr

public section

namespace ConRon.Bridge.Core

set_option autoImplicit false
set_option experimental.vcgen true
set_option maxHeartbeats 1000000

open ConLeche ConRon.Arena ConRon.Bridge Std.WP
open scoped Lean.Order

variable {mode : CheckMode} {eager : Bool} {env : Env}

/-! ## 1. The postcondition

Until con-leche's fuel-free pure tier every stage carried its pure facts in
an "eventually at every fuel" form `Ev`, closed under conjunction, with one
`Ev.exists` at the exit picking the fuel and each callee's `∃ F` entered by
its monotonicity lemma.  The facts are plain equations now, so a stage hands
them on as they are. -/

/-- con-leche: none — the frame-and-verdict postcondition every stage of the
step ends in: the state invariant, the store only grown and the pins
untouched since `s₀`, and the pure goal `G`. -/
@[expose] def DqPost (eager : Bool) (env : Env) (fe : IFEnv) (s₀ : AState)
    (G : Bool → Prop) (r : Bool) (s' : AState) : Prop :=
  CheckOK eager env fe s' ∧ Ext s₀.store s'.store ∧ s'.pins = s₀.pins ∧
    G r

/-- con-leche: none — **a join point**: the do-compiler's
`if c then x >>= jp else y >>= jp` is the bind of the `if`. -/
theorem triple_ite_bind {α β : Type} {c : Prop} [Decidable c] {x y : AM α}
    {f : α → AM β} {s₀ : AState} {R : β → AState → Prop}
    (h : ⦃fun s => s = s₀⦄ ((if c then x else y) >>= f)
      ⦃fun b s => R b s; ⊤⦄) :
    ⦃fun s => s = s₀⦄ (if c then x >>= f else y >>= f)
      ⦃fun b s => R b s; ⊤⦄ := by
  by_cases hc : c
  · rw [ite_eq_left hc] at h ⊢; exact h
  · rw [ite_eq_right hc] at h ⊢; exact h

/-! ## 2. Denotations and guards -/

/-! `exprTag` / `tag_of_denote` are `Walks/PropRead.lean`'s. -/

/-- con-leche: ConLeche/Kernel/Core.lean:1656-1689 lazyDeltaReduction — the literal
guard: the twin's two eager fvar-range reads are con-leche's
`!a'.hasFvar && !b'.hasFvar`. -/
theorem defeqNoFvars_spec {fe : IFEnv} (s₀ : AState) (a b : EIdx) (x y : Expr)
    (hok : CheckOK eager env fe s₀) (hx : denoteE s₀.store a = some x)
    (hy : denoteE s₀.store b = some y) :
    ⦃fun s => s = s₀⦄ ConRon.Arena.defeqNoFvars a b
    ⦃fun nf s' => CheckOK eager env fe s' ∧ s'.store = s₀.store ∧
        s'.pins = s₀.pins ∧ nf = (!x.hasFvar && !y.hasFvar); ⊤⦄ := by
  unfold ConRon.Arena.defeqNoFvars
  refine triple_seq (ExprOps.hasFvarFast_spec coreWalkFuel s₀ a hok.state
    (by rw [hx]; rfl)) ?_
  rintro hfa s1 ⟨hst1, hc1, hp1, hr1⟩
  have hok1 := hok.of_store_eq hst1 hc1 hp1
  have e1 : hfa = x.hasFvar := hr1 x hx
  subst e1
  cases hxa : x.hasFvar
  · simp only [Bool.false_eq_true, ite_false]
    refine triple_seq (ExprOps.hasFvarFast_spec coreWalkFuel s1 b hok1.state
      (by rw [hst1, hy]; rfl)) ?_
    rintro hfb s2 ⟨hst2, hc2, hp2, hr2⟩
    have e2 : hfb = y.hasFvar := hr2 y (by rw [hst1]; exact hy)
    subst e2
    exact triple_pure_post ⟨hok1.of_store_eq hst2 hc2 hp2, hst2.trans hst1,
      hp2.trans hp1, by simp⟩
  · simp only [ite_true]
    exact triple_pure_post ⟨hok1, hst1, hp1, by simp⟩

/-- con-leche: ConLeche/Kernel/Core.lean:1537-1572 lazyDeltaReduction — **the
literal fold's guard**: the eager flag, or both sides free of free variables
(official `(!has_fvar(t_n) && !has_fvar(s_n)) || m_eager_reduce`). -/
theorem lazyFoldOk_spec {fe : IFEnv} (s₀ : AState) (a b : EIdx) (x y : Expr)
    (hok : CheckOK eager env fe s₀) (hx : denoteE s₀.store a = some x)
    (hy : denoteE s₀.store b = some y) :
    ⦃fun s => s = s₀⦄ ConRon.Arena.lazyFoldOk eager a b
    ⦃fun nf s' => CheckOK eager env fe s' ∧ s'.store = s₀.store ∧
        s'.pins = s₀.pins ∧ nf = (eager || (!x.hasFvar && !y.hasFvar)); ⊤⦄ := by
  sym only [bridge_grind] =>
    vcgen [ConRon.Arena.lazyFoldOk, defeqNoFvars_spec s₀ a b x y hok hx hy] <;> finish

/-- con-leche: ConLeche/Kernel/Core.lean:1656-1689 lazyDeltaReduction — **the
guarded literal acceleration**, both guard outcomes, in the `SimOOp`
shape. -/
theorem reduceNatIf_spec {fe : IFEnv} {fuel : Nat}
    (hsim : KnotSpec eager env fe fuel) (s₀ : AState) (d : Nat) (e : EIdx)
    (x : Expr) (c : Bool) (hok : CheckOK eager env fe s₀)
    (hx : denoteE s₀.store e = some x) (hwx : Expr.WScoped d x) :
    ⦃fun s => s = s₀⦄
      (if c = true then
        ConRon.Arena.reduceNat (coreKnot .verified eager fe id fuel) fe d e
      else pure none)
    ⦃fun o s' => CheckOK eager env fe s' ∧ Ext s₀.store s'.store ∧
        s'.pins = s₀.pins ∧
        ∃ v, denoteEO s'.store o = some v ∧
          (∀ z, v = some z → Expr.WScoped d z) ∧
          (if c then
            ConLeche.reduceNat (ConLeche.pureFns .verified eager env) env d x
            else pure none) = (.ok v : CheckM (Option Expr)); ⊤⦄ := by
  cases c
  · simp only [Bool.false_eq_true, ite_false]
    exact triple_pure_post ⟨hok, Ext.refl _, rfl, none, rfl,
      (fun _ h => nomatch h), rfl⟩
  · simp only [ite_true]
    refine triple_mono (reduceNat_spec hsim s₀ d e hok ⟨x, hx, hwx⟩) ?_
    rintro o s1 ⟨hok1, hx1, hp1, hsim1⟩
    obtain ⟨v, hv, hwv, hF⟩ := hsim1 x hx
    exact ⟨hok1, hx1, hp1, v, hv, hwv, hF⟩

/-! ## 3. The exits, once

Every exit of a `Bool`-valued spec ends in a `pure` verdict, a knot `defeq`,
or the stuck fallback; each is proved here once, at an arbitrary pure goal
`G` that follows from the exit's own pure run. -/

/-- con-leche: none — **a `pure` verdict** at the end of a stage. -/
theorem dq_pure_exit {fe : IFEnv} {s₀ s : AState} {G : Bool → Prop}
    {v : Bool} (hok : CheckOK eager env fe s) (hxs : Ext s₀.store s.store)
    (hps : s.pins = s₀.pins) (hG : G v) :
    ⦃fun s' => s' = s⦄ (pure v : AM Bool)
    ⦃fun r s' => DqPost eager env fe s₀ G r s'; ⊤⦄ :=
  triple_pure_post ⟨hok, hxs, hps, hG⟩


/-- con-leche: ConLeche/Kernel/TypeChecker.lean:51 isDefEqCore — **a knot
`defeq`** as the verdict. -/
theorem dq_defeq_exit {fe : IFEnv} {fuel d : Nat}
    (hsim : KnotSpec eager env fe fuel) {s₀ s : AState}
    {G : Bool → Prop} (p q : EIdx) (u w : Expr)
    (hok : CheckOK eager env fe s) (hxs : Ext s₀.store s.store)
    (hps : s.pins = s₀.pins) (hp : denoteE s.store p = some u)
    (hq : denoteE s.store q = some w) (hwu : Expr.WScoped d u)
    (hww : Expr.WScoped d w)
    (hG : ∀ r, ConLeche.isDefEqCore .verified eager env d u w = .ok r → G r) :
    ⦃fun s' => s' = s⦄ (coreKnot .verified eager fe id fuel).defeq d p q
    ⦃fun r s' => DqPost eager env fe s₀ G r s'; ⊤⦄ := by
  refine triple_mono (hsim.defeq s d p q u w hok hp hq hwu hww) ?_
  rintro r s' ⟨hok', hx', hp', hr⟩
  exact ⟨hok', hxs.trans hx', hp'.trans hps, hG r hr⟩

/-- con-leche: ConLeche/Kernel/Core.lean:569-576 stuckIrrel — **the stuck
fallback** as the verdict, over `stuckIrrel_spec` (`Walks/RecEta.lean`).
The one call site of that rule in this module. -/
theorem dq_stuck_exit {fe : IFEnv} {fuel d : Nat}
    (henv : ConLeche.EnvWF env)
    (hsim : KnotSpec eager env fe fuel) {s₀ s : AState}
    {G : Bool → Prop} (p q : EIdx) (u w : Expr)
    (hok : CheckOK eager env fe s) (hxs : Ext s₀.store s.store)
    (hps : s.pins = s₀.pins) (hp : denoteE s.store p = some u)
    (hq : denoteE s.store q = some w) (hwu : Expr.WScoped d u)
    (hww : Expr.WScoped d w)
    (hG : ∀ r, ConLeche.stuckIrrel .verified
      (ConLeche.pureFns .verified eager env) env d u w = .ok r → G r) :
    ⦃fun s' => s' = s⦄
      ConRon.Arena.stuckIrrel .verified (coreKnot .verified eager fe id fuel) fe d p q
    ⦃fun r s' => DqPost eager env fe s₀ G r s'; ⊤⦄ := by
  refine triple_mono (stuckIrrel_spec henv hsim s d p q u w hok hp hq hwu hww) ?_
  rintro r s' ⟨hok', hx', hp', hr⟩
  exact ⟨hok', hxs.trans hx', hp'.trans hps, hG r hr⟩

/-! ### The congruence arms

`VD` is the `view`-and-denotation pair at one handle, as one inductive: a
case split on it names the view's children and the denotation's in one step,
which is what the congruence dispatch (a hundred pairs) needs. -/

/-- con-leche: none — **a handle's view and its denotation, together**:
`denoteEView`'s ten equations as constructors. -/
inductive VD (st : EStore) : ENodeView → Expr → Prop
  | bvar (i : Nat) : VD st (.bvar i) (.bvar i)
  | fvar (k : Nat) (t : EIdx) (e : Expr) :
      denoteE st t = some e → VD st (.fvar k t) (.fvar k e)
  | sort (u : LIdx) (l : ConLeche.Level) :
      denoteL st.ls u = some l → VD st (.sort u) (.sort l)
  | const (n : NIdx) (us : LsIdx) (nm : ConLeche.Name)
      (ls : List ConLeche.Level) :
      denoteN st.ns n = some nm → denoteLs st.lss us = some ls →
      VD st (.const n us) (.const nm ls)
  | app (f a : EIdx) (ef ea : Expr) :
      denoteE st f = some ef → denoteE st a = some ea →
      VD st (.app f a) (.app ef ea)
  | lam (ty b : EIdx) (et eb : Expr) :
      denoteE st ty = some et → denoteE st b = some eb →
      VD st (.lam ty b) (.lam et eb)
  | forallE (ty b : EIdx) (et eb : Expr) :
      denoteE st ty = some et → denoteE st b = some eb →
      VD st (.forallE ty b) (.forallE et eb)
  | letE (ty w b : EIdx) (et ew eb : Expr) :
      denoteE st ty = some et → denoteE st w = some ew →
      denoteE st b = some eb → VD st (.letE ty w b) (.letE et ew eb)
  | lit (l : ConLeche.Literal) : VD st (.lit l) (.lit l)
  | proj (n : NIdx) (i : Nat) (sub : EIdx) (nm : ConLeche.Name) (es : Expr) :
      denoteN st.ns n = some nm → denoteE st sub = some es →
      VD st (.proj n i sub) (.proj nm i es)

/-- con-leche: none — the ten `denote_*_inv` lemmas of `Bridge/Rel.lean`, at
once. -/
theorem VD.of_view {st : EStore} (hwf : StoreWF st) {h : EIdx}
    {v : ENodeView} {x : Expr} (hv : st.view h = some v)
    (hd : denoteE st h = some x) : VD st v x := by
  cases v with
  | bvar i => rw [denote_bvar_inv hwf hv hd]; exact .bvar i
  | fvar k t =>
    obtain ⟨t', rfl, ht⟩ := denote_fvar_inv hwf hv hd; exact .fvar k t t' ht
  | sort u =>
    obtain ⟨l, rfl, hl⟩ := denote_sort_inv hwf hv hd; exact .sort u l hl
  | const n us =>
    obtain ⟨nm, ls, rfl, hn, hl⟩ := denote_const_inv hwf hv hd
    exact .const n us nm ls hn hl
  | app f a =>
    obtain ⟨p, q, rfl, hp, hq⟩ := denote_app_inv hwf hv hd
    exact .app f a p q hp hq
  | lam ty b =>
    obtain ⟨p, q, rfl, hp, hq⟩ := denote_lam_inv hwf hv hd
    exact .lam ty b p q hp hq
  | forallE ty b =>
    obtain ⟨p, q, rfl, hp, hq⟩ := denote_forallE_inv hwf hv hd
    exact .forallE ty b p q hp hq
  | letE ty w b =>
    obtain ⟨p, q, r, rfl, hp, hq, hr⟩ := denote_letE_inv hwf hv hd
    exact .letE ty w b p q r hp hq hr
  | lit l => rw [denote_lit_inv hwf hv hd]; exact .lit l
  | proj n i sub =>
    obtain ⟨nm, es, rfl, hn, hs⟩ := denote_proj_inv hwf hv hd
    exact .proj n i sub nm es hn hs


/-- con-leche: none — the empty-levels pin against a denoted level list:
handle equality is list equality. -/
theorem ls_eq_iff_nil {st : EStore} (hwf : StoreWF st) {us el : LsIdx}
    {ls : List ConLeche.Level} (hus : denoteLs st.lss us = some ls)
    (hel : denoteLs st.lss el = some []) : us = el ↔ ls = [] := by
  obtain ⟨rk, hrk⟩ := hwf
  constructor
  · rintro rfl; rw [hus] at hel; exact Option.some.inj hel
  · rintro rfl; exact denoteLs_inj hrk.lss hus hel

/-- con-leche: none — a pinned name against a denoted name. -/
theorem n_eq_iff_pin {st : EStore} (hwf : StoreWF st) {c nz : NIdx}
    {nm x : ConLeche.Name} (hc : denoteN st.ns c = some nm)
    (hnz : denoteN st.ns nz = some x) : c = nz ↔ nm = x := by
  obtain ⟨rk, hrk⟩ := hwf
  exact name_eq_iff_of_denoteN hrk.nsWF hc hnz

end ConRon.Bridge.Core
