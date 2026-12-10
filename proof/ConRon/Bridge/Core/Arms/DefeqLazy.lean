/-
# `ConRon.Bridge.Core.Arms.DefeqLazy` — Theorem 1 for the easy cases and lazy delta

con-leche's definitional equality follows the official `is_def_eq_core`
(DESIGN `### Task #109`); this module holds one spec per twin function of
the part between the cheap head normalization and the stuck comparison,
each relating `Arena/Core.lean`'s function to con-leche's at
`pureFns .verified eager env` with the frame (`CheckOK`, `Ext`, pins) and the answer
as an equation:

| twin function | spec | answer relation |
|---|---|---|
| `quickDefEq` | `quickDefEq_spec` | the same `Option Bool` |
| `isNatZero`, `natPred?` | `isNatZero_spec`, `natPred?_spec` | equation / `denoteEO` |
| `defeqOffset` | `defeqOffset_spec` | the same `Option Bool` |
| `headIsProj` | `headIsProj_spec` | equation |
| `tryUnfoldProjApp` | `tryUnfoldProjApp_spec` | `denoteEO`, scoped |
| `deltaQuick`, `lazyDeltaStep` | `deltaQuick_spec`, `lazyDeltaStep_spec` | `DSRel` |
| `lazyDeltaReduction` | `lazyDeltaReduction_spec` (induction on the budget) | `LRRel` |

The ∀ and λ arms of `quickDefEq` are con-leche's binder-telescope
congruence `defeqBinders`, whose twin is `Arms/DefeqBinders.lean`'s
`defeqBinders_spec`; `qdArm_binders` enters it at the budget from the empty
variable list.
-/
module

public import ConRon.Bridge.Core.Arms.DefeqBase
import ConRon.Bridge.Core.Arms.DefeqBinders
public import ConLeche.Verify.Knot
import ConRon.Bridge.ExprOps.Walks
import ConRon.Bridge.Core.Walks.Nat
import ConRon.Bridge.Core.Walks.ProjLit
import ConRon.Bridge.Core.Walks.StrCtor
import ConRon.Bridge.Core.Walks.Spine
import ConRon.Bridge.Core.Walks.Cached
import ConRon.Bridge.Core.Memo
import ConRon.Bridge.Specs
import ConRon.Bridge.GrindAttr

public section

namespace ConRon.Bridge.Core

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option experimental.vcgen true

open ConLeche ConRon.Arena ConRon.Bridge Std.WP
open scoped Lean.Order

variable {mode : CheckMode} {eager : Bool} {env : Env}

/-! ## 1. `quickDefEq` -/

/-- con-leche: ConLeche/Kernel/Core.lean:1478-1515 quickDefEq — a pair that is
not one of the four easy kinds (two sorts, two literals, two `∀`s, two `λ`s)
answers `none`. -/
theorem quickDefEq_none {r : CoreFns} {d : Nat} {x y : Expr}
    (hne : (x == y) = false)
    (h : ¬ (exprTag x = exprTag y ∧ (exprTag x = ETag.sort ∨
      exprTag x = ETag.lit ∨ exprTag x = ETag.forallE ∨ exprTag x = ETag.lam))) :
    ConLeche.quickDefEq mode r d x y = pure none := by
  unfold ConLeche.quickDefEq
  rw [ite_eq_right (by simp [hne])]
  split
  all_goals first
    | rfl
    | (exfalso; apply h; simp [exprTag])

section QuickArms

variable {fe : IFEnv} {fuel d : Nat} {s₀ : AState} {x y : Expr}

/-- con-leche: ConLeche/Kernel/Core.lean:1478-1515 quickDefEq — **the `none`
exit**, at a pair `quickDefEq_none` covers. -/
theorem qd_none_exit (hok : CheckOK eager env fe s₀) (hne : (x == y) = false)
    (h : ¬ (exprTag x = exprTag y ∧ (exprTag x = ETag.sort ∨
      exprTag x = ETag.lit ∨ exprTag x = ETag.forallE ∨ exprTag x = ETag.lam))) :
    ⦃fun s => s = s₀⦄ (pure none : AM (Option Bool))
    ⦃fun o s' => CheckOK eager env fe s' ∧ Ext s₀.store s'.store ∧
        s'.pins = s₀.pins ∧
        (ConLeche.quickDefEq .verified (ConLeche.pureFns .verified eager env) d x y
          = .ok o); ⊤⦄ :=
  triple_pure_post ⟨hok, Ext.refl _, rfl, (quickDefEq_none hne h)⟩

/-- con-leche: ConLeche/Kernel/Core.lean:1478-1515 quickDefEq — **two sorts**:
the level comparison. -/
theorem qdArm_sort (u v : LIdx) (lu lv : ConLeche.Level)
    (hok : CheckOK eager env fe s₀)
    (hu : denoteL s₀.store.ls u = some lu) (hv : denoteL s₀.store.ls v = some lv)
    (hne : (Expr.sort lu == Expr.sort lv) = false) :
    ⦃fun s => s = s₀⦄
      (do
        let o ← lvlEq? u v
        let ok ← ConRon.Arena.liftFueled "level comparison" o
        pure (some ok))
    ⦃fun o s' => CheckOK eager env fe s' ∧ Ext s₀.store s'.store ∧
        s'.pins = s₀.pins ∧
        (ConLeche.quickDefEq .verified (ConLeche.pureFns .verified eager env) d
          (.sort lu) (.sort lv) = .ok o); ⊤⦄ := by
  refine triple_seq (lvlEq?_spec s₀ u v hok) ?_
  rintro o s2 ⟨hok2, hst2, hp2, lu', lv', hu', hv', rfl⟩
  rw [hu] at hu'; rw [hv] at hv'
  obtain rfl := Option.some.inj hu'
  obtain rfl := Option.some.inj hv'
  cases ho : ConLeche.Level.isEquiv lu lv with
  | none =>
    exact triple_seq (Q := fun _ _ => False) triple_fail (fun _ _ h => h.elim)
  | some b =>
    exact triple_pure_post ⟨hok2, by rw [hst2]; exact Ext.refl _, hp2,
      (by
        unfold ConLeche.quickDefEq
        rw [ite_eq_right (by simp [hne])]
        simp only [ConLeche.liftFueled, ho, bind, Except.bind, pure,
          Except.pure])⟩

/-- con-leche: ConLeche/Kernel/Core.lean:1478-1515 quickDefEq — **two
literals**: the literal comparison. -/
theorem qdArm_lit {l₁ l₂ : ConLeche.Literal} (hok : CheckOK eager env fe s₀)
    (hne : (Expr.lit l₁ == Expr.lit l₂) = false) :
    ⦃fun s => s = s₀⦄ (pure (some (l₁ == l₂)) : AM (Option Bool))
    ⦃fun o s' => CheckOK eager env fe s' ∧ Ext s₀.store s'.store ∧
        s'.pins = s₀.pins ∧
        (ConLeche.quickDefEq .verified (ConLeche.pureFns .verified eager env) d
          (.lit l₁) (.lit l₂) = .ok o); ⊤⦄ :=
  triple_pure_post ⟨hok, Ext.refl _, rfl, (by
    unfold ConLeche.quickDefEq; rw [ite_eq_right (by simp [hne])]; rfl)⟩

/-- con-leche: ConLeche/Kernel/Core.lean:1487-1509 quickDefEq — **two binders
of a kind** (`Expr.binderOf lam`): `defeqBinders` at its budget from the empty
variable list (`defeqBinders_spec`). -/
theorem qdArm_binders (hsim : KnotSpec eager env fe fuel) (lam : Bool)
    (ty₁ bd₁ ty₂ bd₂ : EIdx) (t₁ c₁ t₂ c₂ : Expr)
    (hok : CheckOK eager env fe s₀)
    (h1 : denoteE s₀.store ty₁ = some t₁) (h2 : denoteE s₀.store bd₁ = some c₁)
    (h3 : denoteE s₀.store ty₂ = some t₂) (h4 : denoteE s₀.store bd₂ = some c₂)
    (hwa : Expr.WScoped d (Expr.binderOf lam t₁ c₁))
    (hwb : Expr.WScoped d (Expr.binderOf lam t₂ c₂))
    (hne : (Expr.binderOf lam t₁ c₁ == Expr.binderOf lam t₂ c₂) = false) :
    ⦃fun s => s = s₀⦄
      (do
        let ok ← ConRon.Arena.defeqBinders .verified (coreKnot .verified eager fe id fuel) lam
          ConRon.Arena.bindersFuel d #[] ty₁ bd₁ ty₂ bd₂
        pure (some ok))
    ⦃fun o s' => CheckOK eager env fe s' ∧ Ext s₀.store s'.store ∧
        s'.pins = s₀.pins ∧
        (ConLeche.quickDefEq .verified (ConLeche.pureFns .verified eager env) d
          (Expr.binderOf lam t₁ c₁) (Expr.binderOf lam t₂ c₂) = .ok o); ⊤⦄ := by
  rw [wscoped_binderOf] at hwa hwb
  have hvec : ExprOps.InstLVec s₀.store #[] [] := rfl
  refine triple_seq (defeqBinders_spec hsim lam ConRon.Arena.bindersFuel d s₀ #[] []
    ty₁ bd₁ ty₂ bd₂ t₁ c₁ t₂ c₂ hok hvec h1 h2 h3 h4
    (by rw [Expr.instantiateList_nil]; exact hwa.1) (by rw [Expr.instantiateList_nil]; exact hwa.2)
    (by rw [Expr.instantiateList_nil]; exact hwb.1)
    (by rw [Expr.instantiateList_nil]; exact hwb.2)) ?_
  rintro ok s1 ⟨hok1, hx1, hp1, hF⟩
  have hbf : ConRon.Arena.bindersFuel = ConLeche.bindersFuel := by
    unfold ConRon.Arena.bindersFuel ConLeche.bindersFuel; rfl
  rw [hbf] at hF
  refine triple_pure_post ⟨hok1, hx1, hp1, ?_⟩
  cases lam <;> simp only [Expr.binderOf] at hne ⊢ <;> unfold ConLeche.quickDefEq <;>
    simp [hne, hF, bind, Except.bind, pure, Except.pure]

/-- con-leche: ConLeche/Kernel/Core.lean:1487-1509 quickDefEq — **two ∀s**:
`qdArm_binders` at `false`. -/
theorem qdArm_forallE (hsim : KnotSpec eager env fe fuel)
    (ty₁ bd₁ ty₂ bd₂ : EIdx) (t₁ c₁ t₂ c₂ : Expr)
    (hok : CheckOK eager env fe s₀)
    (h1 : denoteE s₀.store ty₁ = some t₁) (h2 : denoteE s₀.store bd₁ = some c₁)
    (h3 : denoteE s₀.store ty₂ = some t₂) (h4 : denoteE s₀.store bd₂ = some c₂)
    (hwa : Expr.WScoped d (.forallE t₁ c₁))
    (hwb : Expr.WScoped d (.forallE t₂ c₂))
    (hne : (Expr.forallE t₁ c₁ == .forallE t₂ c₂) = false) :
    ⦃fun s => s = s₀⦄
      (do
        let ok ← ConRon.Arena.defeqBinders .verified (coreKnot .verified eager fe id fuel) false
          ConRon.Arena.bindersFuel d #[] ty₁ bd₁ ty₂ bd₂
        pure (some ok))
    ⦃fun o s' => CheckOK eager env fe s' ∧ Ext s₀.store s'.store ∧
        s'.pins = s₀.pins ∧
        (ConLeche.quickDefEq .verified (ConLeche.pureFns .verified eager env) d
          (.forallE t₁ c₁) (.forallE t₂ c₂) = .ok o); ⊤⦄ :=
  qdArm_binders hsim false ty₁ bd₁ ty₂ bd₂ t₁ c₁ t₂ c₂ hok h1 h2 h3 h4 hwa hwb hne

/-- con-leche: ConLeche/Kernel/Core.lean:1487-1509 quickDefEq — **two λs**:
`qdArm_binders` at `true`. -/
theorem qdArm_lam (hsim : KnotSpec eager env fe fuel)
    (ty₁ bd₁ ty₂ bd₂ : EIdx) (t₁ c₁ t₂ c₂ : Expr)
    (hok : CheckOK eager env fe s₀)
    (h1 : denoteE s₀.store ty₁ = some t₁) (h2 : denoteE s₀.store bd₁ = some c₁)
    (h3 : denoteE s₀.store ty₂ = some t₂) (h4 : denoteE s₀.store bd₂ = some c₂)
    (hwa : Expr.WScoped d (.lam t₁ c₁))
    (hwb : Expr.WScoped d (.lam t₂ c₂))
    (hne : (Expr.lam t₁ c₁ == .lam t₂ c₂) = false) :
    ⦃fun s => s = s₀⦄
      (do
        let ok ← ConRon.Arena.defeqBinders .verified (coreKnot .verified eager fe id fuel) true
          ConRon.Arena.bindersFuel d #[] ty₁ bd₁ ty₂ bd₂
        pure (some ok))
    ⦃fun o s' => CheckOK eager env fe s' ∧ Ext s₀.store s'.store ∧
        s'.pins = s₀.pins ∧
        (ConLeche.quickDefEq .verified (ConLeche.pureFns .verified eager env) d
          (.lam t₁ c₁) (.lam t₂ c₂) = .ok o); ⊤⦄ :=
  qdArm_binders hsim true ty₁ bd₁ ty₂ bd₂ t₁ c₁ t₂ c₂ hok h1 h2 h3 h4 hwa hwb hne

end QuickArms

/-- con-leche: ConLeche/Kernel/Core.lean:1478-1515 quickDefEq — **THEOREM 1
for the easy cases**: handle equality is syntactic equality, the two tag
tests are con-leche's constructor match, and the four arms are `qdArm_*`. -/
theorem quickDefEq_spec {fe : IFEnv} {fuel : Nat}
    (hsim : KnotSpec eager env fe fuel) (d : Nat) (s₀ : AState) (a b : EIdx)
    (x y : Expr) (hok : CheckOK eager env fe s₀)
    (hx : denoteE s₀.store a = some x) (hy : denoteE s₀.store b = some y)
    (hwx : Expr.WScoped d x) (hwy : Expr.WScoped d y) :
    ⦃fun s => s = s₀⦄ ConRon.Arena.quickDefEq .verified (coreKnot .verified eager fe id fuel) d a b
    ⦃fun o s' => CheckOK eager env fe s' ∧ Ext s₀.store s'.store ∧
        s'.pins = s₀.pins ∧
        (ConLeche.quickDefEq .verified (ConLeche.pureFns .verified eager env) d x y
          = .ok o); ⊤⦄ := by
  have hwf := hok.state.wf
  unfold ConRon.Arena.quickDefEq
  rw [beq_of_denoteE hwf hx hy]
  split
  · rename_i hab
    exact triple_pure_post ⟨hok, Ext.refl _, rfl, (by
      unfold ConLeche.quickDefEq; rw [ite_eq_left hab]; rfl)⟩
  rename_i hab
  have hne : (x == y) = false := by simpa using hab
  simp only [tag_of_denote hwf hx, tag_of_denote hwf hy]
  split
  · rename_i ht
    exact qd_none_exit hok hne (by
      rintro ⟨h1, _⟩; simp [h1] at ht)
  rename_i ht
  split
  · rename_i hk
    obtain ⟨va, hva⟩ := denoteE_view hx
    obtain ⟨vb, hvb⟩ := denoteE_view hy
    refine view_bind_triple hva ?_
    refine view_bind_triple hvb ?_
    have hA := VD.of_view hwf hva hx
    have hB := VD.of_view hwf hvb hy
    rcases hA with ⟨i1⟩ | ⟨k1, t1, et1, ht1⟩ | ⟨u1, l1, hl1⟩ | ⟨n1, us1, nm1, ls1, hn1, hls1⟩ | ⟨f1, a1, ef1, ea1, hf1, ha1⟩ | ⟨ty1, bd1, et1, eb1, hty1, hbd1⟩ | ⟨ty1, bd1, et1, eb1, hty1, hbd1⟩ | ⟨ty1, w1, bd1, et1, ew1, eb1, hty1, hw1, hbd1⟩ | ⟨lit1⟩ | ⟨pn1, pi1, ps1, pnm1, pes1, hpn1, hps1⟩
    · -- left: bvar
      rcases hB with ⟨i2⟩ | ⟨k2, t2, et2, ht2⟩ | ⟨u2, l2, hl2⟩ | ⟨n2, us2, nm2, ls2, hn2, hls2⟩ | ⟨f2, a2, ef2, ea2, hf2, ha2⟩ | ⟨ty2, bd2, et2, eb2, hty2, hbd2⟩ | ⟨ty2, bd2, et2, eb2, hty2, hbd2⟩ | ⟨ty2, w2, bd2, et2, ew2, eb2, hty2, hw2, hbd2⟩ | ⟨lit2⟩ | ⟨pn2, pi2, ps2, pnm2, pes2, hpn2, hps2⟩
      · exact qd_none_exit hok hne (by simp only [exprTag]; decide)
      · exact qd_none_exit hok hne (by simp only [exprTag]; decide)
      · exact qd_none_exit hok hne (by simp only [exprTag]; decide)
      · exact qd_none_exit hok hne (by simp only [exprTag]; decide)
      · exact qd_none_exit hok hne (by simp only [exprTag]; decide)
      · exact qd_none_exit hok hne (by simp only [exprTag]; decide)
      · exact qd_none_exit hok hne (by simp only [exprTag]; decide)
      · exact qd_none_exit hok hne (by simp only [exprTag]; decide)
      · exact qd_none_exit hok hne (by simp only [exprTag]; decide)
      · exact qd_none_exit hok hne (by simp only [exprTag]; decide)
    · -- left: fvar
      rcases hB with ⟨i2⟩ | ⟨k2, t2, et2, ht2⟩ | ⟨u2, l2, hl2⟩ | ⟨n2, us2, nm2, ls2, hn2, hls2⟩ | ⟨f2, a2, ef2, ea2, hf2, ha2⟩ | ⟨ty2, bd2, et2, eb2, hty2, hbd2⟩ | ⟨ty2, bd2, et2, eb2, hty2, hbd2⟩ | ⟨ty2, w2, bd2, et2, ew2, eb2, hty2, hw2, hbd2⟩ | ⟨lit2⟩ | ⟨pn2, pi2, ps2, pnm2, pes2, hpn2, hps2⟩
      · exact qd_none_exit hok hne (by simp only [exprTag]; decide)
      · exact qd_none_exit hok hne (by simp only [exprTag]; decide)
      · exact qd_none_exit hok hne (by simp only [exprTag]; decide)
      · exact qd_none_exit hok hne (by simp only [exprTag]; decide)
      · exact qd_none_exit hok hne (by simp only [exprTag]; decide)
      · exact qd_none_exit hok hne (by simp only [exprTag]; decide)
      · exact qd_none_exit hok hne (by simp only [exprTag]; decide)
      · exact qd_none_exit hok hne (by simp only [exprTag]; decide)
      · exact qd_none_exit hok hne (by simp only [exprTag]; decide)
      · exact qd_none_exit hok hne (by simp only [exprTag]; decide)
    · -- left: sort
      rcases hB with ⟨i2⟩ | ⟨k2, t2, et2, ht2⟩ | ⟨u2, l2, hl2⟩ | ⟨n2, us2, nm2, ls2, hn2, hls2⟩ | ⟨f2, a2, ef2, ea2, hf2, ha2⟩ | ⟨ty2, bd2, et2, eb2, hty2, hbd2⟩ | ⟨ty2, bd2, et2, eb2, hty2, hbd2⟩ | ⟨ty2, w2, bd2, et2, ew2, eb2, hty2, hw2, hbd2⟩ | ⟨lit2⟩ | ⟨pn2, pi2, ps2, pnm2, pes2, hpn2, hps2⟩
      · exact qd_none_exit hok hne (by simp only [exprTag]; decide)
      · exact qd_none_exit hok hne (by simp only [exprTag]; decide)
      · exact qdArm_sort u1 u2 l1 l2 hok hl1 hl2 hne
      · exact qd_none_exit hok hne (by simp only [exprTag]; decide)
      · exact qd_none_exit hok hne (by simp only [exprTag]; decide)
      · exact qd_none_exit hok hne (by simp only [exprTag]; decide)
      · exact qd_none_exit hok hne (by simp only [exprTag]; decide)
      · exact qd_none_exit hok hne (by simp only [exprTag]; decide)
      · exact qd_none_exit hok hne (by simp only [exprTag]; decide)
      · exact qd_none_exit hok hne (by simp only [exprTag]; decide)
    · -- left: const
      rcases hB with ⟨i2⟩ | ⟨k2, t2, et2, ht2⟩ | ⟨u2, l2, hl2⟩ | ⟨n2, us2, nm2, ls2, hn2, hls2⟩ | ⟨f2, a2, ef2, ea2, hf2, ha2⟩ | ⟨ty2, bd2, et2, eb2, hty2, hbd2⟩ | ⟨ty2, bd2, et2, eb2, hty2, hbd2⟩ | ⟨ty2, w2, bd2, et2, ew2, eb2, hty2, hw2, hbd2⟩ | ⟨lit2⟩ | ⟨pn2, pi2, ps2, pnm2, pes2, hpn2, hps2⟩
      · exact qd_none_exit hok hne (by simp only [exprTag]; decide)
      · exact qd_none_exit hok hne (by simp only [exprTag]; decide)
      · exact qd_none_exit hok hne (by simp only [exprTag]; decide)
      · exact qd_none_exit hok hne (by simp only [exprTag]; decide)
      · exact qd_none_exit hok hne (by simp only [exprTag]; decide)
      · exact qd_none_exit hok hne (by simp only [exprTag]; decide)
      · exact qd_none_exit hok hne (by simp only [exprTag]; decide)
      · exact qd_none_exit hok hne (by simp only [exprTag]; decide)
      · exact qd_none_exit hok hne (by simp only [exprTag]; decide)
      · exact qd_none_exit hok hne (by simp only [exprTag]; decide)
    · -- left: app
      rcases hB with ⟨i2⟩ | ⟨k2, t2, et2, ht2⟩ | ⟨u2, l2, hl2⟩ | ⟨n2, us2, nm2, ls2, hn2, hls2⟩ | ⟨f2, a2, ef2, ea2, hf2, ha2⟩ | ⟨ty2, bd2, et2, eb2, hty2, hbd2⟩ | ⟨ty2, bd2, et2, eb2, hty2, hbd2⟩ | ⟨ty2, w2, bd2, et2, ew2, eb2, hty2, hw2, hbd2⟩ | ⟨lit2⟩ | ⟨pn2, pi2, ps2, pnm2, pes2, hpn2, hps2⟩
      · exact qd_none_exit hok hne (by simp only [exprTag]; decide)
      · exact qd_none_exit hok hne (by simp only [exprTag]; decide)
      · exact qd_none_exit hok hne (by simp only [exprTag]; decide)
      · exact qd_none_exit hok hne (by simp only [exprTag]; decide)
      · exact qd_none_exit hok hne (by simp only [exprTag]; decide)
      · exact qd_none_exit hok hne (by simp only [exprTag]; decide)
      · exact qd_none_exit hok hne (by simp only [exprTag]; decide)
      · exact qd_none_exit hok hne (by simp only [exprTag]; decide)
      · exact qd_none_exit hok hne (by simp only [exprTag]; decide)
      · exact qd_none_exit hok hne (by simp only [exprTag]; decide)
    · -- left: lam
      rcases hB with ⟨i2⟩ | ⟨k2, t2, et2, ht2⟩ | ⟨u2, l2, hl2⟩ | ⟨n2, us2, nm2, ls2, hn2, hls2⟩ | ⟨f2, a2, ef2, ea2, hf2, ha2⟩ | ⟨ty2, bd2, et2, eb2, hty2, hbd2⟩ | ⟨ty2, bd2, et2, eb2, hty2, hbd2⟩ | ⟨ty2, w2, bd2, et2, ew2, eb2, hty2, hw2, hbd2⟩ | ⟨lit2⟩ | ⟨pn2, pi2, ps2, pnm2, pes2, hpn2, hps2⟩
      · exact qd_none_exit hok hne (by simp only [exprTag]; decide)
      · exact qd_none_exit hok hne (by simp only [exprTag]; decide)
      · exact qd_none_exit hok hne (by simp only [exprTag]; decide)
      · exact qd_none_exit hok hne (by simp only [exprTag]; decide)
      · exact qd_none_exit hok hne (by simp only [exprTag]; decide)
      · exact qdArm_lam hsim ty1 bd1 ty2 bd2 et1 eb1 et2 eb2 hok hty1 hbd1 hty2 hbd2 hwx hwy hne
      · exact qd_none_exit hok hne (by simp only [exprTag]; decide)
      · exact qd_none_exit hok hne (by simp only [exprTag]; decide)
      · exact qd_none_exit hok hne (by simp only [exprTag]; decide)
      · exact qd_none_exit hok hne (by simp only [exprTag]; decide)
    · -- left: forallE
      rcases hB with ⟨i2⟩ | ⟨k2, t2, et2, ht2⟩ | ⟨u2, l2, hl2⟩ | ⟨n2, us2, nm2, ls2, hn2, hls2⟩ | ⟨f2, a2, ef2, ea2, hf2, ha2⟩ | ⟨ty2, bd2, et2, eb2, hty2, hbd2⟩ | ⟨ty2, bd2, et2, eb2, hty2, hbd2⟩ | ⟨ty2, w2, bd2, et2, ew2, eb2, hty2, hw2, hbd2⟩ | ⟨lit2⟩ | ⟨pn2, pi2, ps2, pnm2, pes2, hpn2, hps2⟩
      · exact qd_none_exit hok hne (by simp only [exprTag]; decide)
      · exact qd_none_exit hok hne (by simp only [exprTag]; decide)
      · exact qd_none_exit hok hne (by simp only [exprTag]; decide)
      · exact qd_none_exit hok hne (by simp only [exprTag]; decide)
      · exact qd_none_exit hok hne (by simp only [exprTag]; decide)
      · exact qd_none_exit hok hne (by simp only [exprTag]; decide)
      · exact qdArm_forallE hsim ty1 bd1 ty2 bd2 et1 eb1 et2 eb2 hok hty1 hbd1 hty2 hbd2 hwx hwy hne
      · exact qd_none_exit hok hne (by simp only [exprTag]; decide)
      · exact qd_none_exit hok hne (by simp only [exprTag]; decide)
      · exact qd_none_exit hok hne (by simp only [exprTag]; decide)
    · -- left: letE
      rcases hB with ⟨i2⟩ | ⟨k2, t2, et2, ht2⟩ | ⟨u2, l2, hl2⟩ | ⟨n2, us2, nm2, ls2, hn2, hls2⟩ | ⟨f2, a2, ef2, ea2, hf2, ha2⟩ | ⟨ty2, bd2, et2, eb2, hty2, hbd2⟩ | ⟨ty2, bd2, et2, eb2, hty2, hbd2⟩ | ⟨ty2, w2, bd2, et2, ew2, eb2, hty2, hw2, hbd2⟩ | ⟨lit2⟩ | ⟨pn2, pi2, ps2, pnm2, pes2, hpn2, hps2⟩
      · exact qd_none_exit hok hne (by simp only [exprTag]; decide)
      · exact qd_none_exit hok hne (by simp only [exprTag]; decide)
      · exact qd_none_exit hok hne (by simp only [exprTag]; decide)
      · exact qd_none_exit hok hne (by simp only [exprTag]; decide)
      · exact qd_none_exit hok hne (by simp only [exprTag]; decide)
      · exact qd_none_exit hok hne (by simp only [exprTag]; decide)
      · exact qd_none_exit hok hne (by simp only [exprTag]; decide)
      · exact qd_none_exit hok hne (by simp only [exprTag]; decide)
      · exact qd_none_exit hok hne (by simp only [exprTag]; decide)
      · exact qd_none_exit hok hne (by simp only [exprTag]; decide)
    · -- left: lit
      rcases hB with ⟨i2⟩ | ⟨k2, t2, et2, ht2⟩ | ⟨u2, l2, hl2⟩ | ⟨n2, us2, nm2, ls2, hn2, hls2⟩ | ⟨f2, a2, ef2, ea2, hf2, ha2⟩ | ⟨ty2, bd2, et2, eb2, hty2, hbd2⟩ | ⟨ty2, bd2, et2, eb2, hty2, hbd2⟩ | ⟨ty2, w2, bd2, et2, ew2, eb2, hty2, hw2, hbd2⟩ | ⟨lit2⟩ | ⟨pn2, pi2, ps2, pnm2, pes2, hpn2, hps2⟩
      · exact qd_none_exit hok hne (by simp only [exprTag]; decide)
      · exact qd_none_exit hok hne (by simp only [exprTag]; decide)
      · exact qd_none_exit hok hne (by simp only [exprTag]; decide)
      · exact qd_none_exit hok hne (by simp only [exprTag]; decide)
      · exact qd_none_exit hok hne (by simp only [exprTag]; decide)
      · exact qd_none_exit hok hne (by simp only [exprTag]; decide)
      · exact qd_none_exit hok hne (by simp only [exprTag]; decide)
      · exact qd_none_exit hok hne (by simp only [exprTag]; decide)
      · exact qdArm_lit hok hne
      · exact qd_none_exit hok hne (by simp only [exprTag]; decide)
    · -- left: proj
      rcases hB with ⟨i2⟩ | ⟨k2, t2, et2, ht2⟩ | ⟨u2, l2, hl2⟩ | ⟨n2, us2, nm2, ls2, hn2, hls2⟩ | ⟨f2, a2, ef2, ea2, hf2, ha2⟩ | ⟨ty2, bd2, et2, eb2, hty2, hbd2⟩ | ⟨ty2, bd2, et2, eb2, hty2, hbd2⟩ | ⟨ty2, w2, bd2, et2, ew2, eb2, hty2, hw2, hbd2⟩ | ⟨lit2⟩ | ⟨pn2, pi2, ps2, pnm2, pes2, hpn2, hps2⟩
      · exact qd_none_exit hok hne (by simp only [exprTag]; decide)
      · exact qd_none_exit hok hne (by simp only [exprTag]; decide)
      · exact qd_none_exit hok hne (by simp only [exprTag]; decide)
      · exact qd_none_exit hok hne (by simp only [exprTag]; decide)
      · exact qd_none_exit hok hne (by simp only [exprTag]; decide)
      · exact qd_none_exit hok hne (by simp only [exprTag]; decide)
      · exact qd_none_exit hok hne (by simp only [exprTag]; decide)
      · exact qd_none_exit hok hne (by simp only [exprTag]; decide)
      · exact qd_none_exit hok hne (by simp only [exprTag]; decide)
      · exact qd_none_exit hok hne (by simp only [exprTag]; decide)

  · rename_i hk
    exact qd_none_exit hok hne (by
      rintro ⟨_, h2⟩; apply hk; rcases h2 with h | h | h | h <;> simp [h])

/-! ## 2. Offsets: `isNatZero`, `natPred?`, `defeqOffset` -/

section Offsets

variable {fe : IFEnv}

/-! The zero and predecessor tests compare a name handle against a pin and a
level-list handle against the empty-levels pin: `Bridge/Grind.lean` §6's
handle inverses at those two stores, registered for this section. -/
local grind_pattern [bridge_grind] nameIdx => denoteN st.ns n
local grind_pattern [bridge_grind] NameIdx.some => NameIdx st n (some nm)
local grind_pattern [bridge_grind] lsIdxAt => denoteLs st.lss n
local grind_pattern [bridge_grind] LsIdxAt.some => LsIdxAt st n (some ls)

/-- con-leche: ConLeche/Kernel/Core.lean:1517-1521 Expr.isNatZero — the
function as ONE equation over the tag and the projections. -/
theorem isNatZero_eq (x : Expr) : x.isNatZero =
    if exprTag x = ETag.lit then litNat? (exprLit x) == some 0
    else if exprTag x = ETag.const ∧ exprConstLevels x = [] then
      exprConstName x == ConLeche.natZeroName
    else false := by
  cases x with
  | lit l => cases l with
    | natVal n => cases n <;> rfl
    | strVal _ => rfl
    | byteArrayVal _ => rfl
  | const n ls => cases ls <;> rfl
  | _ => rfl

/-- con-leche: ConLeche/Kernel/Core.lean:1517-1521 Expr.isNatZero — the twin
with its literal arm one constructor deep (`litNat?` reads the literal), the
shape `vcgen` gives `grind` a usable fall-through for
(`_tmp/corpus/vcgen-grind/nested-ctor-fallthrough-hyp.lean`). -/
theorem isNatZero_split (e : EIdx) : ConRon.Arena.isNatZero e =
    (if e.tag == ETag.lit then do
      match ← view e with
      | .lit l => pure (litNat? l == some 0)
      | _ => pure false
    else if e.tag == ETag.const then do
      match ← view e with
      | .const c us => do
        let el ← emptyLevels
        let nz ← pinNatZero
        pure (c == nz && us == el)
      | _ => pure false
    else pure false) := by
  unfold ConRon.Arena.isNatZero
  split
  · congr 1; funext v
    cases v with
    | lit l => cases l <;> rfl
    | _ => rfl
  · rfl

/-- con-leche: ConLeche/Kernel/Core.lean:1517-1521 Expr.isNatZero — **THEOREM
1 for the zero test**: read-only, and con-leche's answer. -/
theorem isNatZero_spec (s₀ : AState) (e : EIdx) (x : Expr)
    (hok : CheckOK eager env fe s₀) (hx : denoteE s₀.store e = some x) :
    ⦃fun s => s = s₀⦄ ConRon.Arena.isNatZero e
    ⦃fun r s' => s' = s₀ ∧ r = x.isNatZero; ⊤⦄ := by
  sym only [bridge_grind, isNatZero_eq] =>
    vcgen [isNatZero_split, ConRon.Arena.emptyLevels, ConRon.Arena.pinNatZero, pinAt_specE] <;>
      finish

/-- con-leche: ConLeche/Kernel/Core.lean:1528-1533 Expr.natPred? — a
predecessor of a well-scoped term is well-scoped. -/
theorem natPred?_WScoped {d : Nat} {x p : Expr} (h : x.natPred? = some p)
    (hw : Expr.WScoped d x) : Expr.WScoped d p := by
  unfold ConLeche.Expr.natPred? at h
  split at h
  · cases h; simp [Expr.WScoped]
  · split at h
    · cases h; simp only [Expr.WScoped] at hw; exact hw.2
    · cases h
  · cases h

/-- con-leche: ConLeche/Kernel/Core.lean:1528-1533 Expr.natPred? — a
literal's predecessor literal, if it is a nonzero `Nat`. -/
def litPred? : Literal → Option Expr
  | .natVal n => if n = 0 then none else some (.lit (.natVal (n - 1)))
  | .strVal _ => none
  | .byteArrayVal _ => none
attribute [local bridge_grind =] litPred?

/-- con-leche: ConLeche/Kernel/Core.lean:1528-1533 Expr.natPred? — the
function as ONE equation over the tags and the projections. -/
theorem natPred?_eq (x : Expr) : x.natPred? =
    if exprTag x = ETag.lit then litPred? (exprLit x)
    else if exprTag x = ETag.app ∧ exprTag (exprFn x) = ETag.const ∧
        exprConstLevels (exprFn x) = [] ∧ exprConstName (exprFn x) = ConLeche.natSuccName then
      some (exprArg x)
    else none := by
  cases x with
  | lit l => cases l with
    | natVal n => cases n <;> rfl
    | strVal _ => rfl
    | byteArrayVal _ => rfl
  | app f a =>
    cases f with
    | const c ls =>
      cases ls with
      | nil =>
        simp [ConLeche.Expr.natPred?, exprTag, exprFn, exprArg, exprConstLevels, exprConstName,
          ETag.app, ETag.lit, ETag.const]
      | cons _ _ => rfl
    | _ => rfl
  | _ => rfl

/-- con-leche: ConLeche/Kernel/Core.lean:1528-1533 Expr.natPred? — the twin
with its literal arm one constructor deep (the literal matched on its own),
for `vcgen`'s fall-through (`_tmp/corpus/vcgen-grind/nested-ctor-fallthrough-hyp.lean`). -/
theorem natPred?_split (e : EIdx) : ConRon.Arena.natPred? e =
    (if e.tag == ETag.lit then do
      match ← view e with
      | .lit l =>
        match l with
        | .natVal n =>
          if n = 0 then pure none else do
            let r ← internE (.lit (.natVal (n - 1)))
            pure (some r)
        | .strVal _ => pure none
        | .byteArrayVal _ => pure none
      | _ => pure none
    else if e.tag == ETag.app then do
      match ← viewApp e with
      | none => failDanglingE
      | some (f, x) =>
        if f.tag == ETag.const then do
          match ← view f with
          | .const c us => do
            let el ← emptyLevels
            let ns ← pinNatSucc
            if c == ns && us == el then pure (some x) else pure none
          | _ => pure none
        else pure none
    else pure none) := by
  unfold ConRon.Arena.natPred?
  split
  · congr 1; funext v
    cases v with
    | lit l => cases l with
      | natVal n => cases n <;> rfl
      | strVal _ => rfl
      | byteArrayVal _ => rfl
    | _ => rfl
  · rfl

/-- con-leche: ConLeche/Kernel/Core.lean:1528-1533 Expr.natPred? — **THEOREM 1
for the predecessor**: a nonzero literal's predecessor is interned, a
`Nat.succ x` answers `x`. -/
theorem natPred?_spec (s₀ : AState) (e : EIdx) (x : Expr)
    (hok : CheckOK eager env fe s₀) (hx : denoteE s₀.store e = some x) :
    ⦃fun s => s = s₀⦄ ConRon.Arena.natPred? e
    ⦃fun o s' => CheckOK eager env fe s' ∧ Ext s₀.store s'.store ∧
        s'.pins = s₀.pins ∧ denoteEO s'.store o = some x.natPred?; ⊤⦄ := by
  sym only [bridge_grind, natPred?_eq] =>
    vcgen [natPred?_split, ConRon.Arena.emptyLevels,
      ConRon.Arena.pinNatSucc, pinAt_specE,
      internE_specC (eager := eager) (env := env) (fe := fe)] <;> finish

/-- con-leche: ConLeche/Kernel/Core.lean:1523-1526 Expr.isLit — the twin's
tag test IS con-leche's `isLit`. -/
theorem exprTag_lit (x : Expr) : (exprTag x == ETag.lit) = x.isLit := by
  cases x <;> simp only [exprTag, ConLeche.Expr.isLit] <;> decide

/-- con-leche: ConLeche/Kernel/Core.lean:1535-1547 defeqOffset — **THEOREM 1
for the offset check**: the two zero tests, the literal guard, the two
predecessors, and the knot on the predecessors. -/
theorem defeqOffset_spec {fuel : Nat} (hsim : KnotSpec eager env fe fuel)
    (d : Nat) (s₀ : AState) (a b : EIdx) (x y : Expr)
    (hok : CheckOK eager env fe s₀)
    (hx : denoteE s₀.store a = some x) (hy : denoteE s₀.store b = some y)
    (hwx : Expr.WScoped d x) (hwy : Expr.WScoped d y) :
    ⦃fun s => s = s₀⦄ ConRon.Arena.defeqOffset (coreKnot .verified eager fe id fuel) d a b
    ⦃fun o s' => CheckOK eager env fe s' ∧ Ext s₀.store s'.store ∧
        s'.pins = s₀.pins ∧
        (ConLeche.defeqOffset (ConLeche.pureFns .verified eager env) d x y
          = .ok o); ⊤⦄ := by
  have hwf := hok.state.wf
  unfold ConRon.Arena.defeqOffset
  refine triple_seq (isNatZero_spec s₀ a x hok hx) ?_
  rintro za s1 ⟨hs1, rfl⟩
  subst s1
  refine triple_seq (isNatZero_spec s₀ b y hok hy) ?_
  rintro zb s1 ⟨hs1, rfl⟩
  subst s1
  split
  · rename_i hz
    exact triple_pure_post ⟨hok, Ext.refl _, rfl, (by
      unfold ConLeche.defeqOffset; rw [ite_eq_left hz]; rfl)⟩
  rename_i hz
  rw [tag_of_denote hwf hx, tag_of_denote hwf hy, exprTag_lit, exprTag_lit]
  split
  · rename_i hl
    exact triple_pure_post ⟨hok, Ext.refl _, rfl, (by
      unfold ConLeche.defeqOffset; rw [ite_eq_right hz, ite_eq_left hl]; rfl)⟩
  rename_i hl
  refine triple_seq (natPred?_spec s₀ a x hok hx) ?_
  rintro o1 s1 ⟨hok1, hx1, hp1, ho1⟩
  cases o1 with
  | none =>
    have hn : x.natPred? = none := by
      simp only [denoteEO, Option.some.injEq] at ho1; exact ho1.symm
    exact triple_pure_post ⟨hok1, hx1, hp1, (by
      unfold ConLeche.defeqOffset; rw [ite_eq_right hz, ite_eq_right hl, hn]; rfl)⟩
  | some p =>
    obtain ⟨px, hpx, hdp⟩ : ∃ px, x.natPred? = some px ∧
        denoteE s1.store p = some px := by
      simp only [denoteEO, Option.map_eq_some_iff] at ho1
      obtain ⟨px, hd, he⟩ := ho1
      exact ⟨px, he.symm, hd⟩
    dsimp only
    refine triple_seq (natPred?_spec s1 b y hok1 (denote_ext hy hx1)) ?_
    rintro o2 s2 ⟨hok2, hx2, hp2, ho2⟩
    cases o2 with
    | none =>
      have hn : y.natPred? = none := by
        simp only [denoteEO, Option.some.injEq] at ho2; exact ho2.symm
      exact triple_pure_post ⟨hok2, hx1.trans hx2, hp2.trans hp1, (by
        unfold ConLeche.defeqOffset
        rw [ite_eq_right hz, ite_eq_right hl, hpx, hn]; rfl)⟩
    | some q =>
      obtain ⟨qy, hqy, hdq⟩ : ∃ qy, y.natPred? = some qy ∧
          denoteE s2.store q = some qy := by
        simp only [denoteEO, Option.map_eq_some_iff] at ho2
        obtain ⟨qy, hd, he⟩ := ho2
        exact ⟨qy, he.symm, hd⟩
      dsimp only
      refine triple_seq (hsim.defeq s2 d p q px qy hok2 (denote_ext hdp hx2) hdq
        (natPred?_WScoped hpx hwx) (natPred?_WScoped hqy hwy)) ?_
      rintro ok s3 ⟨hok3, hx3, hp3, hF3⟩
      have e3 : (ConLeche.pureFns .verified eager env).defeq d px qy = .ok ok := hF3
      exact triple_pure_post ⟨hok3, (hx1.trans hx2).trans hx3,
        hp3.trans (hp2.trans hp1), (by
          unfold ConLeche.defeqOffset
          rw [ite_eq_right hz, ite_eq_right hl, hpx, hqy]
          simp only [e3, bind,
            Except.bind, pure, Except.pure])⟩

end Offsets

/-! ## 3. Projection heads: `headIsProj`, `tryUnfoldProjApp` -/

section ProjHeads

variable {fe : IFEnv}

/-- con-leche: ConLeche/Kernel/Core.lean:1549-1553 Expr.headIsProj — the tag
test IS con-leche's constructor match. -/
theorem exprTag_proj (z : Expr) :
    (exprTag z == ETag.proj) = (match z with | .proj _ _ _ => true | _ => false) := by
  cases z <;> simp only [exprTag] <;> decide

/-- con-leche: ConLeche/Kernel/Core.lean:1549-1553 Expr.headIsProj — **THEOREM
1 for the projection-head test**: read-only. -/
theorem headIsProj_spec (s₀ : AState) (e : EIdx) (x : Expr)
    (hok : CheckOK eager env fe s₀) (hx : denoteE s₀.store e = some x) :
    ⦃fun s => s = s₀⦄ ConRon.Arena.headIsProj e
    ⦃fun r s' => s' = s₀ ∧ r = x.headIsProj; ⊤⦄ := by
  unfold ConRon.Arena.headIsProj
  refine triple_seq (ExprOps.getAppFn_spec coreWalkFuel s₀ e hok.state
    (by rw [hx]; rfl)) ?_
  rintro h s1 ⟨hs1, hh⟩
  subst s1
  refine triple_pure_post ⟨rfl, ?_⟩
  rw [tag_of_denote hok.state.wf (hh x hx), exprTag_proj]
  rfl

/-- con-leche: ConLeche/Kernel/Core.lean:1555-1563 tryUnfoldProjApp — **THEOREM
1 for the projection-application unfolding**: the head test, the FULL
`whnfCore` through the knot, and handle equality as syntactic equality. -/
theorem tryUnfoldProjApp_spec {fuel : Nat} (hsim : KnotSpec eager env fe fuel)
    (d : Nat) (s₀ : AState) (e : EIdx) (x : Expr)
    (hok : CheckOK eager env fe s₀) (hx : denoteE s₀.store e = some x)
    (hwx : Expr.WScoped d x) :
    ⦃fun s => s = s₀⦄ ConRon.Arena.tryUnfoldProjApp (coreKnot .verified eager fe id fuel) d e
    ⦃fun o s' => CheckOK eager env fe s' ∧ Ext s₀.store s'.store ∧
        s'.pins = s₀.pins ∧
        ∃ v, denoteEO s'.store o = some v ∧ (∀ z, v = some z → Expr.WScoped d z) ∧
          (ConLeche.tryUnfoldProjApp (ConLeche.pureFns .verified eager env) d x
            = .ok v); ⊤⦄ := by
  unfold ConRon.Arena.tryUnfoldProjApp
  refine triple_seq (headIsProj_spec s₀ e x hok hx) ?_
  rintro hp s1 ⟨hs1, rfl⟩
  subst s1
  split
  · rename_i hh
    refine triple_seq (hsim.whnfCore (c := false) s₀ d e x hok hx hwx) ?_
    rintro e' s1 ⟨hok1, hx1, hp1, v, hv, hwv, hF1⟩
    have hE : (ConLeche.whnfCore .verified eager env d x false = .ok v) := hF1
    have hbeq := beq_of_denoteE hok1.state.wf hv (denote_ext hx hx1)
    split
    · rename_i heq
      rw [hbeq] at heq
      exact triple_pure_post ⟨hok1, hx1, hp1, none, rfl, (fun _ h => nomatch h),
        by
          unfold ConLeche.tryUnfoldProjApp
          simp only [hh, ite_true, ConLeche.whnfCore_def, hE, heq, bind,
            Except.bind, pure, Except.pure]⟩
    · rename_i heq
      rw [hbeq] at heq
      exact triple_pure_post ⟨hok1, hx1, hp1, some v, by simp [denoteEO, hv],
        (fun _ h => by cases h; exact hwv),
        by
          unfold ConLeche.tryUnfoldProjApp
          simp only [hh, ite_true, ConLeche.whnfCore_def, hE, heq, bind,
            Except.bind, pure, Except.pure, Bool.false_eq_true, ite_false]⟩
  · rename_i hh
    exact triple_pure_post ⟨hok, Ext.refl _, rfl, none, rfl, (fun _ h => nomatch h),
      (by
        unfold ConLeche.tryUnfoldProjApp; rw [ite_eq_right hh]; rfl)⟩

end ProjHeads

/-! ## 4. One lazy-delta step: `deltaQuick`, `lazyDeltaStep` -/

/-- con-leche: ConLeche/Kernel/Core.lean:1565-1572 DeltaStep — **the answer
relation of a lazy-delta step**: the same outcome, and at `cont` the two
handles denote the two terms, both well scoped. -/
@[expose] def DSRel (st : EStore) (d : Nat) : DeltaStepA → DeltaStep → Prop
  | .cont a b, .cont x y => denoteE st a = some x ∧ denoteE st b = some y ∧
      Expr.WScoped d x ∧ Expr.WScoped d y
  | .eq, .eq => True
  | .diff, .diff => True
  | .unknown, .unknown => True
  | _, _ => False

section Step

variable {fe : IFEnv}

/-- con-leche: ConLeche/Kernel/Core.lean:1574-1579 deltaQuick — **THEOREM 1
for the end of a step**: `quickDefEq` on the new pair. -/
theorem deltaQuick_spec {fuel : Nat} (hsim : KnotSpec eager env fe fuel)
    (d : Nat) (s₀ : AState) (a b : EIdx) (x y : Expr)
    (hok : CheckOK eager env fe s₀)
    (hx : denoteE s₀.store a = some x) (hy : denoteE s₀.store b = some y)
    (hwx : Expr.WScoped d x) (hwy : Expr.WScoped d y) :
    ⦃fun s => s = s₀⦄ ConRon.Arena.deltaQuick .verified (coreKnot .verified eager fe id fuel) d a b
    ⦃fun o s' => CheckOK eager env fe s' ∧ Ext s₀.store s'.store ∧
        s'.pins = s₀.pins ∧
        ∃ v, DSRel s'.store d o v ∧
          (ConLeche.deltaQuick .verified (ConLeche.pureFns .verified eager env) d x y
            = .ok v); ⊤⦄ := by
  unfold ConRon.Arena.deltaQuick
  refine triple_seq (quickDefEq_spec hsim d s₀ a b x y hok hx hy hwx hwy) ?_
  rintro q s1 ⟨hok1, hx1, hp1, hq⟩
  have fin : ∀ (o : DeltaStepA) (v : DeltaStep), DSRel s1.store d o v →
      (ConLeche.quickDefEq .verified (ConLeche.pureFns .verified eager env) d x y = .ok q →
        ConLeche.deltaQuick .verified (ConLeche.pureFns .verified eager env) d x y = .ok v) →
      ⦃fun s => s = s1⦄ (pure o : AM DeltaStepA)
      ⦃fun o s' => CheckOK eager env fe s' ∧ Ext s₀.store s'.store ∧
        s'.pins = s₀.pins ∧
        ∃ v, DSRel s'.store d o v ∧
          (ConLeche.deltaQuick .verified (ConLeche.pureFns .verified eager env) d x y
            = .ok v); ⊤⦄ := fun o v hr hv =>
    triple_pure_post ⟨hok1, hx1, hp1, v, hr, hv hq⟩
  rcases q with _ | _ | _
  · exact fin (.cont a b) (.cont x y)
      ⟨denote_ext hx hx1, denote_ext hy hx1, hwx, hwy⟩ (fun h => by
        unfold ConLeche.deltaQuick
        simp only [h, bind, Except.bind, pure, Except.pure])
  · exact fin .diff .diff trivial (fun h => by
      unfold ConLeche.deltaQuick
      simp only [h, bind, Except.bind, pure, Except.pure])
  · exact fin .eq .eq trivial (fun h => by
      unfold ConLeche.deltaQuick
      simp only [h, bind, Except.bind, pure, Except.pure])

end Step

/-- con-leche: none — **the postcondition of a lazy-delta step's stages**: the
frame, and an outcome related to the pure goal's answer `P`. -/
@[expose] def DSPost (eager : Bool) (env : Env) (fe : IFEnv) (s₀ : AState) (d : Nat)
    (P : CheckM DeltaStep) (o : DeltaStepA) (s' : AState) : Prop :=
  CheckOK eager env fe s' ∧ Ext s₀.store s'.store ∧ s'.pins = s₀.pins ∧
    ∃ v, DSRel s'.store d o v ∧ P = .ok v

section StepExits

variable {fe : IFEnv} {fuel d : Nat} {s₀ s : AState} {P : CheckM DeltaStep}

/-- con-leche: none — a `pure` outcome. -/
theorem ds_pure_exit {o : DeltaStepA} {v : DeltaStep}
    (hok : CheckOK eager env fe s) (hxs : Ext s₀.store s.store)
    (hps : s.pins = s₀.pins) (hr : DSRel s.store d o v)
    (hP : P = .ok v) :
    ⦃fun s' => s' = s⦄ (pure o : AM DeltaStepA)
    ⦃fun o s' => DSPost eager env fe s₀ d P o s'; ⊤⦄ :=
  triple_pure_post ⟨hok, hxs, hps, v, hr, hP⟩

/-- con-leche: ConLeche/Kernel/Core.lean:1574-1579 deltaQuick — **the step's
end**: `deltaQuick` on a pair the pure goal reduces to. -/
theorem ds_quick_exit (hsim : KnotSpec eager env fe fuel) (p q : EIdx) (u w : Expr)
    (hok : CheckOK eager env fe s) (hxs : Ext s₀.store s.store)
    (hps : s.pins = s₀.pins) (hp : denoteE s.store p = some u)
    (hq : denoteE s.store q = some w) (hwu : Expr.WScoped d u)
    (hww : Expr.WScoped d w)
    (hred : (P =
      ConLeche.deltaQuick .verified (ConLeche.pureFns .verified eager env) d u w)) :
    ⦃fun s' => s' = s⦄ ConRon.Arena.deltaQuick .verified (coreKnot .verified eager fe id fuel) d p q
    ⦃fun o s' => DSPost eager env fe s₀ d P o s'; ⊤⦄ := by
  refine triple_mono (deltaQuick_spec hsim d s p q u w hok hp hq hwu hww) ?_
  rintro o s' ⟨hok', hx', hp', v, hr, hv⟩
  exact ⟨hok', hxs.trans hx', hp'.trans hps, v, hr,
    hred.trans hv⟩

/-- con-leche: ConLeche/Kernel/Core.lean:1581-1642 lazyDeltaStep — **an
unfolded side through the cheap `whnfCore`, then the step's end**, the
unfolded side on the left. -/
theorem ds_whnf_quick_exit_l (hsim : KnotSpec eager env fe fuel) (p q : EIdx)
    (u w : Expr) (hok : CheckOK eager env fe s) (hxs : Ext s₀.store s.store)
    (hps : s.pins = s₀.pins) (hp : denoteE s.store p = some u)
    (hq : denoteE s.store q = some w) (hwu : Expr.WScoped d u)
    (hww : Expr.WScoped d w)
    (hred : (∀ u₃, ConLeche.whnfCore .verified eager env d u true = .ok u₃ →
      P = ConLeche.deltaQuick .verified (ConLeche.pureFns .verified eager env) d u₃ w)) :
    ⦃fun s' => s' = s⦄ (do
        let p₃ ← (coreKnot .verified eager fe id fuel).whnfCore true d p
        ConRon.Arena.deltaQuick .verified (coreKnot .verified eager fe id fuel) d p₃ q)
    ⦃fun o s' => DSPost eager env fe s₀ d P o s'; ⊤⦄ := by
  refine triple_seq (hsim.whnfCore (c := true) s d p u hok hp hwu) ?_
  rintro p₃ s1 ⟨hok1, hx1, hp1, u₃, hd3, hw3, hF1⟩
  have hW : (ConLeche.whnfCore .verified eager env d u true = .ok u₃) := hF1
  exact ds_quick_exit hsim p₃ q u₃ w hok1 (hxs.trans hx1) (hp1.trans hps) hd3
    (denote_ext hq hx1) hw3 hww (hred u₃ hW)

/-- con-leche: ConLeche/Kernel/Core.lean:1581-1642 lazyDeltaStep — the same,
the unfolded side on the right. -/
theorem ds_whnf_quick_exit_r (hsim : KnotSpec eager env fe fuel) (p q : EIdx)
    (u w : Expr) (hok : CheckOK eager env fe s) (hxs : Ext s₀.store s.store)
    (hps : s.pins = s₀.pins) (hp : denoteE s.store p = some u)
    (hq : denoteE s.store q = some w) (hwu : Expr.WScoped d u)
    (hww : Expr.WScoped d w)
    (hred : (∀ w₃, ConLeche.whnfCore .verified eager env d w true = .ok w₃ →
      P = ConLeche.deltaQuick .verified (ConLeche.pureFns .verified eager env) d u w₃)) :
    ⦃fun s' => s' = s⦄ (do
        let q₃ ← (coreKnot .verified eager fe id fuel).whnfCore true d q
        ConRon.Arena.deltaQuick .verified (coreKnot .verified eager fe id fuel) d p q₃)
    ⦃fun o s' => DSPost eager env fe s₀ d P o s'; ⊤⦄ := by
  refine triple_seq (hsim.whnfCore (c := true) s d q w hok hq hww) ?_
  rintro q₃ s1 ⟨hok1, hx1, hp1, w₃, hd3, hw3, hF1⟩
  have hW : (ConLeche.whnfCore .verified eager env d w true = .ok w₃) := hF1
  exact ds_quick_exit hsim p q₃ u w₃ hok1 (hxs.trans hx1) (hp1.trans hps)
    (denote_ext hp hx1) hd3 hwu hw3 (hred w₃ hW)

/-- con-leche: ConLeche/Kernel/CoreDefs.lean:62-81 unfoldDefinition — **an unfolding
and what follows it**, in the step's postcondition. -/
theorem ds_unfold_seq (henv : ConLeche.EnvWF env) (e : EIdx) (u : Expr)
    (f : Option EIdx → AM DeltaStepA)
    (hok : CheckOK eager env fe s) (he : denoteE s.store e = some u)
    (hwu : Expr.WScoped d u)
    (hsome : ∀ (s' : AState) (e₂ : EIdx) (u₂ : Expr),
      CheckOK eager env fe s' → Ext s.store s'.store → s'.pins = s.pins →
      denoteE s'.store e₂ = some u₂ → Expr.WScoped d u₂ →
      unfoldDefinition env u = some u₂ →
      ⦃fun t => t = s'⦄ f (some e₂) ⦃fun r t => DSPost eager env fe s₀ d P r t; ⊤⦄)
    (hnone : ∀ (s' : AState), CheckOK eager env fe s' →
      Ext s.store s'.store → s'.pins = s.pins →
      unfoldDefinition env u = none →
      ⦃fun t => t = s'⦄ f none ⦃fun r t => DSPost eager env fe s₀ d P r t; ⊤⦄) :
    ⦃fun t => t = s⦄ (ConRon.Arena.unfoldDefinition fe e >>= f)
    ⦃fun r t => DSPost eager env fe s₀ d P r t; ⊤⦄ := by
  refine triple_seq (unfoldDefinition_spec henv s d e hok ⟨u, he, hwu⟩) ?_
  rintro o s1 ⟨hok1, hx1, hp1, ho⟩
  obtain ⟨hdo, hwo⟩ := ho u he
  cases o with
  | some e₂ =>
    obtain ⟨u₂, hu₂, hd₂⟩ := denoteEO_some_inv hdo
    exact hsome s1 e₂ u₂ hok1 hx1 hp1 hd₂ (hwo u₂ hu₂) hu₂
  | none =>
    exact hnone s1 hok1 hx1 hp1 (denoteEO_none_inv hdo)

/-- con-leche: ConLeche/Kernel/Core.lean:1555-1563 tryUnfoldProjApp — **the
projection-application probe and what follows it**. -/
theorem ds_try_seq (hsim : KnotSpec eager env fe fuel) (e : EIdx) (u : Expr)
    (f : Option EIdx → AM DeltaStepA)
    (hok : CheckOK eager env fe s) (he : denoteE s.store e = some u)
    (hwu : Expr.WScoped d u)
    (hsome : ∀ (s' : AState) (e₂ : EIdx) (u₂ : Expr),
      CheckOK eager env fe s' → Ext s.store s'.store → s'.pins = s.pins →
      denoteE s'.store e₂ = some u₂ → Expr.WScoped d u₂ →
      (ConLeche.tryUnfoldProjApp (ConLeche.pureFns .verified eager env) d u
        = .ok (some u₂)) →
      ⦃fun t => t = s'⦄ f (some e₂) ⦃fun r t => DSPost eager env fe s₀ d P r t; ⊤⦄)
    (hnone : ∀ (s' : AState), CheckOK eager env fe s' →
      Ext s.store s'.store → s'.pins = s.pins →
      (ConLeche.tryUnfoldProjApp (ConLeche.pureFns .verified eager env) d u
        = .ok none) →
      ⦃fun t => t = s'⦄ f none ⦃fun r t => DSPost eager env fe s₀ d P r t; ⊤⦄) :
    ⦃fun t => t = s⦄
      (ConRon.Arena.tryUnfoldProjApp (coreKnot .verified eager fe id fuel) d e >>= f)
    ⦃fun r t => DSPost eager env fe s₀ d P r t; ⊤⦄ := by
  refine triple_seq (tryUnfoldProjApp_spec hsim d s e u hok he hwu) ?_
  rintro o s1 ⟨hok1, hx1, hp1, v, hv, hwv, hE⟩
  cases o with
  | some e₂ =>
    obtain ⟨u₂, rfl, hd₂⟩ := denoteEO_some_inv hv
    exact hsome s1 e₂ u₂ hok1 hx1 hp1 hd₂ (hwv u₂ rfl) hE
  | none =>
    obtain rfl := denoteEO_none_inv hv
    exact hnone s1 hok1 hx1 hp1 hE

/-- con-leche: ConLeche/Kernel/CoreDefs.lean:473-480 strOfListExpand — the old rule's
expansion is the literal's old constructor form, closed. -/
theorem strOfListExpand_WScoped {x y u : Expr}
    (h : ConLeche.strOfListExpand env x y = some u) : Expr.WScoped d u := by
  unfold ConLeche.strOfListExpand at h
  split at h
  · split at h
    · cases h; exact strLitOfList_WScoped _ d
    · cases h
  · cases h

/-- con-leche: ConLeche/Kernel/Core.lean:1667-1688 lazyDeltaStep — **the old string-literal
rule's expansion and what follows it** (con-leche task #662). -/
theorem ds_expand_seq (p q : EIdx) (x y : Expr)
    (f : Option EIdx → AM DeltaStepA)
    (hok : CheckOK eager env fe s) (hp : denoteE s.store p = some x)
    (hq : denoteE s.store q = some y)
    (hsome : ∀ (s' : AState) (e₂ : EIdx) (u₂ : Expr),
      CheckOK eager env fe s' → Ext s.store s'.store → s'.pins = s.pins →
      denoteE s'.store e₂ = some u₂ →
      ConLeche.strOfListExpand env x y = some u₂ →
      ⦃fun t => t = s'⦄ f (some e₂) ⦃fun r t => DSPost eager env fe s₀ d P r t; ⊤⦄)
    (hnone : ∀ (s' : AState), CheckOK eager env fe s' →
      Ext s.store s'.store → s'.pins = s.pins →
      ConLeche.strOfListExpand env x y = none →
      ⦃fun t => t = s'⦄ f none ⦃fun r t => DSPost eager env fe s₀ d P r t; ⊤⦄) :
    ⦃fun t => t = s⦄ (ConRon.Arena.strOfListExpand fe p q >>= f)
    ⦃fun r t => DSPost eager env fe s₀ d P r t; ⊤⦄ := by
  refine triple_seq (strOfListExpand_spec s p q x y hok hp hq) ?_
  rintro o s1 ⟨hok1, hx1, hp1, hv⟩
  cases o with
  | some e₂ =>
    obtain ⟨u₂, hu, hd₂⟩ := denoteEO_some_inv hv
    exact hsome s1 e₂ u₂ hok1 hx1 hp1 hd₂ hu
  | none =>
    simp only [denoteEO, Option.some.injEq] at hv
    exact hnone s1 hok1 hx1 hp1 hv.symm

end StepExits

/-- con-leche: ConLeche/Kernel/Core.lean:1581-1642 lazyDeltaStep — **THEOREM 1
for one lazy-delta step**: the two unfoldability reads, the one-sided arms
(the old string-literal rule, then the projection-application probe on the
other side), and the
two-sided arm (hints, the same-head spine shortcut, both unfoldings); every
unfolded side goes through the CHEAP `whnfCore` and the step ends in
`deltaQuick`. -/
theorem lazyDeltaStep_spec {fe : IFEnv} {fuel : Nat} (henv : ConLeche.EnvWF env)
    (hsim : KnotSpec eager env fe fuel) (d : Nat) (s₀ : AState) (a b : EIdx)
    (x y : Expr) (hok : CheckOK eager env fe s₀)
    (hx : denoteE s₀.store a = some x) (hy : denoteE s₀.store b = some y)
    (hwx : Expr.WScoped d x) (hwy : Expr.WScoped d y) :
    ⦃fun s => s = s₀⦄
      ConRon.Arena.lazyDeltaStep .verified (coreKnot .verified eager fe id fuel) fe d a b
    ⦃fun o s' => DSPost eager env fe s₀ d
      (ConLeche.lazyDeltaStep .verified (ConLeche.pureFns .verified eager env) env d x y)
      o s'; ⊤⦄ := by
  unfold ConRon.Arena.lazyDeltaStep
  refine triple_seq (unfoldableHead_spec s₀ a x hok hx) ?_
  rintro ua s2 ⟨hok2, hst2, hp2, rfl⟩
  refine triple_seq (unfoldableHead_spec s2 b y hok2 (by rw [hst2]; exact hy)) ?_
  rintro ub s3 ⟨hok3, hst3, hp3, rfl⟩
  have hst13 : s3.store = s₀.store := hst3.trans hst2
  have hx3 : denoteE s3.store a = some x := by rw [hst13]; exact hx
  have hy3 : denoteE s3.store b = some y := by rw [hst13]; exact hy
  have hx03 : Ext s₀.store s3.store := by rw [hst13]; exact Ext.refl _
  have hp03 : s3.pins = s₀.pins := hp3.trans hp2
  cases hua : ConLeche.unfoldableHead env x <;>
    cases hub : ConLeche.unfoldableHead env y
  · -- neither unfolds
    exact ds_pure_exit (v := .unknown) hok3 hx03 hp03 trivial (by
      unfold ConLeche.lazyDeltaStep; rw [hua, hub]; rfl)
  · -- only the right unfolds: the old string-literal rule, then the left's projection
    -- application
    refine ds_expand_seq a b x y _ hok3 hx3 hy3 ?_ ?_
    · intro s₄ a₂ u₂ hok₄ hx₄ hp₄ hd₂ hE
      exact ds_quick_exit hsim a₂ b u₂ y hok₄ (hx03.trans hx₄) (hp₄.trans hp03) hd₂
        (denote_ext hy3 hx₄) (strOfListExpand_WScoped hE) hwy (by
          unfold ConLeche.lazyDeltaStep
          simp only [hua, hub, hE])
    · intro s₄ hok₄ hx₄ hp₄ hE
      have hx3 := denote_ext hx3 hx₄
      have hy3 := denote_ext hy3 hx₄
      have hx03 := hx03.trans hx₄
      have hp03 := hp₄.trans hp03
      have hok3 := hok₄
      refine ds_try_seq hsim a x _ hok3 hx3 hwx ?_ ?_
      · intro s' a₂ u₂ hok' hx' hp' hd₂ hw₂ hT
        exact ds_quick_exit hsim a₂ b u₂ y hok' (hx03.trans hx') (hp'.trans hp03) hd₂
          (denote_ext hy3 hx') hw₂ hwy (by
            unfold ConLeche.lazyDeltaStep
            simp only [hua, hub, hE, hT, bind, Except.bind])
      · intro s' hok' hx' hp' hT
        refine ds_unfold_seq henv b y _ hok' (denote_ext hy3 hx') hwy ?_ ?_
        · intro s'' b₂ w₂ hok'' hx'' hp'' hd₂ hw₂ hu
          exact ds_whnf_quick_exit_r hsim a b₂ x w₂ hok'' ((hx03.trans hx').trans hx'')
            (hp''.trans (hp'.trans hp03)) (denote_ext (denote_ext hx3 hx') hx'') hd₂
            hwx hw₂ (fun w₃ hw => by
              unfold ConLeche.lazyDeltaStep
              simp only [hua, hub, hE, hT, hu, ConLeche.whnfCore_def, hw, bind,
                Except.bind])
        · intro s'' hok'' hx'' hp'' hu
          exact ds_pure_exit (v := .unknown) hok'' ((hx03.trans hx').trans hx'')
            (hp''.trans (hp'.trans hp03)) trivial (by
              unfold ConLeche.lazyDeltaStep
              simp only [hua, hub, hE, hT, hu, bind, Except.bind, pure, Except.pure])
  · -- only the left unfolds: the old string-literal rule, then the right's projection
    -- application
    refine ds_expand_seq b a y x _ hok3 hy3 hx3 ?_ ?_
    · intro s₄ b₂ w₂ hok₄ hx₄ hp₄ hd₂ hE
      exact ds_quick_exit hsim a b₂ x w₂ hok₄ (hx03.trans hx₄) (hp₄.trans hp03)
        (denote_ext hx3 hx₄) hd₂ hwx (strOfListExpand_WScoped hE) (by
          unfold ConLeche.lazyDeltaStep
          simp only [hua, hub, hE])
    · intro s₄ hok₄ hx₄ hp₄ hE
      have hx3 := denote_ext hx3 hx₄
      have hy3 := denote_ext hy3 hx₄
      have hx03 := hx03.trans hx₄
      have hp03 := hp₄.trans hp03
      have hok3 := hok₄
      refine ds_try_seq hsim b y _ hok3 hy3 hwy ?_ ?_
      · intro s' b₂ w₂ hok' hx' hp' hd₂ hw₂ hT
        exact ds_quick_exit hsim a b₂ x w₂ hok' (hx03.trans hx') (hp'.trans hp03)
          (denote_ext hx3 hx') hd₂ hwx hw₂ (by
            unfold ConLeche.lazyDeltaStep
            simp only [hua, hub, hE, hT, bind, Except.bind])
      · intro s' hok' hx' hp' hT
        refine ds_unfold_seq henv a x _ hok' (denote_ext hx3 hx') hwx ?_ ?_
        · intro s'' a₂ u₂ hok'' hx'' hp'' hd₂ hw₂ hu
          exact ds_whnf_quick_exit_l hsim a₂ b u₂ y hok'' ((hx03.trans hx').trans hx'')
            (hp''.trans (hp'.trans hp03)) hd₂ (denote_ext (denote_ext hy3 hx') hx'')
            hw₂ hwy (fun u₃ hw => by
              unfold ConLeche.lazyDeltaStep
              simp only [hua, hub, hE, hT, hu, ConLeche.whnfCore_def, hw, bind,
                Except.bind])
        · intro s'' hok'' hx'' hp'' hu
          exact ds_pure_exit (v := .unknown) hok'' ((hx03.trans hx').trans hx'')
            (hp''.trans (hp'.trans hp03)) trivial (by
              unfold ConLeche.lazyDeltaStep
              simp only [hua, hub, hE, hT, hu, bind, Except.bind, pure, Except.pure])
  · -- both unfold: the hints decide
    refine triple_seq (headHint_spec s3 a x hok3 hx3) ?_
    rintro ha s4 ⟨hok4, hst4, hp4, rfl⟩
    refine triple_seq (headHint_spec s4 b y hok4 (by rw [hst4]; exact hy3)) ?_
    rintro hb s5 ⟨hok5, hst5, hp5, rfl⟩
    have hst35 : s5.store = s3.store := hst5.trans hst4
    have hx5 : denoteE s5.store a = some x := by rw [hst35]; exact hx3
    have hy5 : denoteE s5.store b = some y := by rw [hst35]; exact hy3
    have hx05 : Ext s₀.store s5.store := by rw [hst35]; exact hx03
    have hp05 : s5.pins = s₀.pins := hp5.trans (hp4.trans hp03)
    split
    · rename_i hlt
      refine ds_unfold_seq henv a x _ hok5 hx5 hwx ?_ ?_
      · intro s' a₂ u₂ hok' hx' hp' hd₂ hw₂ hu
        exact ds_whnf_quick_exit_l hsim a₂ b u₂ y hok' (hx05.trans hx')
          (hp'.trans hp05) hd₂ (denote_ext hy5 hx') hw₂ hwy
          (fun u₃ hw => by
            unfold ConLeche.lazyDeltaStep
            simp only [hua, hub, hlt, ite_true, hu, ConLeche.whnfCore_def, hw,
              bind, Except.bind])
      · intro s' hok' hx' hp' hu
        exact ds_pure_exit (v := .unknown) hok' (hx05.trans hx') (hp'.trans hp05) trivial
          (by
            unfold ConLeche.lazyDeltaStep
            simp only [hua, hub, hlt, ite_true, hu, pure, Except.pure])
    rename_i hlt1
    simp only [Bool.not_eq_true] at hlt1
    split
    · rename_i hlt2
      refine ds_unfold_seq henv b y _ hok5 hy5 hwy ?_ ?_
      · intro s' b₂ w₂ hok' hx' hp' hd₂ hw₂ hu
        exact ds_whnf_quick_exit_r hsim a b₂ x w₂ hok' (hx05.trans hx')
          (hp'.trans hp05) (denote_ext hx5 hx') hd₂ hwx hw₂
          (fun w₃ hw => by
            unfold ConLeche.lazyDeltaStep
            simp only [Bool.false_eq_true, ↓reduceIte, hua, hub, hlt1, hlt2, hu,
              ConLeche.whnfCore_def, hw, bind, Except.bind])
      · intro s' hok' hx' hp' hu
        exact ds_pure_exit (v := .unknown) hok' (hx05.trans hx') (hp'.trans hp05) trivial
          (by
            unfold ConLeche.lazyDeltaStep
            simp only [Bool.false_eq_true, ↓reduceIte, hua, hub, hlt1, hlt2, hu, pure,
              Except.pure])
    rename_i hlt2
    simp only [Bool.not_eq_true] at hlt2
    refine triple_seq (sameConstHeads_spec s5 a b x y hok5 hx5 hy5) ?_
    rintro sch s6 ⟨hok6, hst6, hp6, rfl⟩
    have hx6 : denoteE s6.store a = some x := by rw [hst6]; exact hx5
    have hy6 : denoteE s6.store b = some y := by rw [hst6]; exact hy5
    have hx06 : Ext s₀.store s6.store := by rw [hst6]; exact hx05
    have hp06 : s6.pins = s₀.pins := hp6.trans hp05
    -- the same-head spine shortcut, at both guard outcomes
    have hsp : ∀ (c : Bool), ⦃fun s => s = s6⦄
        (if c = true then ConRon.Arena.defeqSpine (coreKnot .verified eager fe id fuel) fe d a b
          else pure false)
        ⦃fun sp s' => CheckOK eager env fe s' ∧ Ext s6.store s'.store ∧
          s'.pins = s6.pins ∧
          ((if c = true then ConLeche.defeqSpine
            (ConLeche.pureFns .verified eager env) env d x y else pure false)
            = (.ok sp : CheckM Bool)); ⊤⦄ := by
      intro c
      cases c
      · exact triple_pure_post ⟨hok6, Ext.refl _, rfl, rfl⟩
      · refine triple_mono (defeqSpine_spec hsim s6 d a b x y hok6 hx6 hy6 hwx hwy) ?_
        rintro sp s7 ⟨hok7, hx7, hp7, hspF⟩
        exact ⟨hok7, hx7, hp7, hspF⟩
    dsimp only
    refine triple_ite_bind ?_
    refine triple_seq (hsp _) ?_
    rintro sp s7 ⟨hok7, hx7, hp7, hspE⟩
    have hx07 := hx06.trans hx7
    have hp07 : s7.pins = s₀.pins := hp7.trans hp06
    cases sp
    · simp only [Bool.false_eq_true, ↓reduceIte]
      refine ds_unfold_seq henv a x _ hok7 (denote_ext hx6 hx7) hwx ?_ ?_
      · intro s' a₂ u₂ hok' hx' hp' hd₂ hw₂ hu
        refine ds_unfold_seq henv b y _ hok' (denote_ext (denote_ext hy6 hx7) hx')
          hwy ?_ ?_
        · intro s'' b₂ w₂ hok'' hx'' hp'' hd₂' hw₂' hu'
          dsimp only
          refine triple_seq (hsim.whnfCore (c := true) s'' d a₂ u₂ hok''
            (denote_ext hd₂ hx'') hw₂) ?_
          rintro a₃ t1 ⟨hokt1, hxt1, hpt1, u₃, hdu₃, hwu₃, hFa⟩
          refine triple_seq (hsim.whnfCore (c := true) t1 d b₂ w₂ hokt1
            (denote_ext hd₂' hxt1) hw₂') ?_
          rintro b₃ t2 ⟨hokt2, hxt2, hpt2, w₃, hdw₃, hww₃, hFb⟩
          have hWa : (ConLeche.whnfCore .verified eager env d u₂ true = .ok u₃) := hFa
          have hWb : (ConLeche.whnfCore .verified eager env d w₂ true = .ok w₃) := hFb
          exact ds_quick_exit hsim a₃ b₃ u₃ w₃ hokt2
            ((((hx07.trans hx').trans hx'').trans hxt1).trans hxt2)
            (hpt2.trans (hpt1.trans (hp''.trans (hp'.trans hp07))))
            (denote_ext hdu₃ hxt2) hdw₃ hwu₃ hww₃
            (by
              unfold ConLeche.lazyDeltaStep
              simp only [hua, hub, hlt1, hlt2, Bool.false_eq_true, ↓reduceIte]
              rw [hspE]
              simp only [bind, Except.bind, Bool.false_eq_true, ↓reduceIte, hu, hu',
                ConLeche.whnfCore_def, hWa, hWb])
        · intro s'' hok'' hx'' hp'' hu'
          exact ds_pure_exit (v := .unknown) hok'' ((hx07.trans hx').trans hx'')
            (hp''.trans (hp'.trans hp07)) trivial (by
              unfold ConLeche.lazyDeltaStep
              simp only [hua, hub, hlt1, hlt2, Bool.false_eq_true, ↓reduceIte]
              rw [hspE]
              simp only [bind, Except.bind, Bool.false_eq_true, ↓reduceIte, hu, hu',
                pure, Except.pure])
      · intro s' hok' hx' hp' hu
        refine triple_seq (unfoldDefinition_spec henv s' d b hok'
          ⟨y, denote_ext (denote_ext hy6 hx7) hx', hwy⟩) ?_
        rintro o s'' ⟨hok'', hx'', hp'', _⟩
        exact ds_pure_exit (v := .unknown) hok'' ((hx07.trans hx').trans hx'')
          (hp''.trans (hp'.trans hp07)) trivial (by
            unfold ConLeche.lazyDeltaStep
            simp only [hua, hub, hlt1, hlt2, Bool.false_eq_true, ↓reduceIte]
            rw [hspE]
            simp only [bind, Except.bind, Bool.false_eq_true, ↓reduceIte, hu,
              pure, Except.pure])
    · simp only [↓reduceIte]
      exact ds_pure_exit (v := .eq) hok7 hx07 hp07 trivial (by
        unfold ConLeche.lazyDeltaStep
        simp only [hua, hub, hlt1, hlt2, Bool.false_eq_true, ↓reduceIte]
        rw [hspE]
        simp only [bind, Except.bind, ↓reduceIte, pure, Except.pure])

/-! ## 5. The lazy-delta loop -/

/-- con-leche: ConLeche/Kernel/Core.lean:1644-1649 LazyRes — **the answer
relation of the loop**: the same verdict, or the pair it got stuck on,
denoted and well scoped. -/
@[expose] def LRRel (st : EStore) (d : Nat) : LazyResA → LazyRes → Prop
  | .verdict v, .verdict w => v = w
  | .unknown a b, .unknown x y => denoteE st a = some x ∧ denoteE st b = some y ∧
      Expr.WScoped d x ∧ Expr.WScoped d y
  | _, _ => False

unseal ConLeche.defeqLoopFuel in
/-- con-leche: ConLeche/Kernel/Core.lean:1651-1654 defeqLoopFuel — the two
budgets are the same number (task #97c); con-leche's is `@[irreducible]`. -/
theorem defeqLoopFuel_eq :
    ConRon.Arena.defeqLoopFuel = ConLeche.defeqLoopFuel := rfl

/-- con-leche: ConLeche/Kernel/Core.lean:1656-1689 lazyDeltaReduction —
**THEOREM 1 for the lazy-delta loop**, at every budget, by induction on it:
the offset check, the fvar-guarded literal acceleration on either side
(whose reduct goes to the knot), then one `lazyDeltaStep`, whose `cont` is
the next iteration. -/
theorem lazyDeltaReduction_spec {fe : IFEnv} {fuel : Nat}
    (henv : ConLeche.EnvWF env) (hsim : KnotSpec eager env fe fuel) (d : Nat) :
    ∀ (n : Nat) (s₀ : AState) (a b : EIdx) (x y : Expr),
      CheckOK eager env fe s₀ →
      denoteE s₀.store a = some x → denoteE s₀.store b = some y →
      Expr.WScoped d x → Expr.WScoped d y →
      ⦃fun s => s = s₀⦄
        ConRon.Arena.lazyDeltaReduction .verified eager (coreKnot .verified eager fe id fuel) fe d n a b
      ⦃fun o s' => CheckOK eager env fe s' ∧ Ext s₀.store s'.store ∧
          s'.pins = s₀.pins ∧
          ∃ v, LRRel s'.store d o v ∧
            (ConLeche.lazyDeltaReduction .verified eager
              (ConLeche.pureFns .verified eager env) env d n x y = .ok v); ⊤⦄
  | 0, s₀, a, b, x, y, _, _, _, _, _ => by
    rw [ConRon.Arena.lazyDeltaReduction]
    exact triple_fail
  | n + 1, s₀, a, b, x, y, hok, hx, hy, hwx, hwy => by
    rw [ConRon.Arena.lazyDeltaReduction]
    refine triple_seq (defeqOffset_spec hsim d s₀ a b x y hok hx hy hwx hwy) ?_
    rintro o s1 ⟨hok1, hx1, hp1, hO⟩
    cases o with
    | some v =>
      exact triple_pure_post ⟨hok1, hx1, hp1, .verdict v, rfl, by
        rw [ConLeche.lazyDeltaReduction]
        simp only [hO, bind, Except.bind, pure, Except.pure]⟩
    | none =>
    dsimp only
    refine triple_seq (lazyFoldOk_spec s1 a b x y hok1 (denote_ext hx hx1)
      (denote_ext hy hx1)) ?_
    rintro nf s2 ⟨hok2, hst2, hp2, rfl⟩
    have hx12 : Ext s1.store s2.store := by rw [hst2]; exact Ext.refl _
    have hx02 := hx1.trans hx12
    have hp02 : s2.pins = s₀.pins := hp2.trans hp1
    have hdx2 := denote_ext hx hx02
    have hdy2 := denote_ext hy hx02
    -- literal acceleration on the left
    refine triple_seq (reduceNatIf_spec hsim s2 d a x _ hok2 hdx2 hwx) ?_
    rintro o1 s3 ⟨hok3, hx3, hp3, v1, hv1, hwv1, hN1⟩
    have hx03 := hx02.trans hx3
    have hp03 : s3.pins = s₀.pins := hp3.trans hp02
    cases o1 with
    | some a₂ =>
      obtain ⟨z, rfl, hz⟩ := denoteEO_some_inv hv1
      dsimp only
      refine triple_seq (hsim.defeq s3 d a₂ b z y hok3 hz (denote_ext hdy2 hx3)
        (hwv1 z rfl) hwy) ?_
      rintro v s4 ⟨hok4, hx4, hp4, hF4⟩
      have hD : (ConLeche.pureFns .verified eager env).defeq d z y = .ok v := hF4
      exact triple_pure_post ⟨hok4, hx03.trans hx4, hp4.trans hp03, .verdict v, rfl, by
          rw [ConLeche.lazyDeltaReduction]
          simp only [hO, bind, Except.bind]
          rw [hN1]
          simp only [hD, pure, Except.pure]⟩
    | none =>
    obtain rfl := denoteEO_none_inv hv1
    dsimp only
    -- literal acceleration on the right
    refine triple_seq (reduceNatIf_spec hsim s3 d b y _ hok3 (denote_ext hdy2 hx3)
      hwy) ?_
    rintro o2 s4 ⟨hok4, hx4, hp4, v2, hv2, hwv2, hN2⟩
    have hx04 := hx03.trans hx4
    have hp04 : s4.pins = s₀.pins := hp4.trans hp03
    have hdx4 := denote_ext hx hx04
    have hdy4 := denote_ext hy hx04
    cases o2 with
    | some b₂ =>
      obtain ⟨z, rfl, hz⟩ := denoteEO_some_inv hv2
      dsimp only
      refine triple_seq (hsim.defeq s4 d a b₂ x z hok4 hdx4 hz hwx
        (hwv2 z rfl)) ?_
      rintro v s5 ⟨hok5, hx5, hp5, hF5⟩
      have hD : (ConLeche.pureFns .verified eager env).defeq d x z = .ok v := hF5
      exact triple_pure_post ⟨hok5, hx04.trans hx5, hp5.trans hp04, .verdict v, rfl, by
          rw [ConLeche.lazyDeltaReduction]
          simp only [hO, bind, Except.bind]
          rw [hN1]
          simp only
          rw [hN2]
          simp only [hD, pure, Except.pure]⟩
    | none =>
    obtain rfl := denoteEO_none_inv hv2
    dsimp only
    -- one lazy-delta step
    refine triple_seq (lazyDeltaStep_spec henv hsim d s4 a b x y hok4 hdx4 hdy4
      hwx hwy) ?_
    rintro st s5 ⟨hok5, hx5, hp5, w, hr, hS⟩
    have hx05 := hx04.trans hx5
    have hp05 : s5.pins = s₀.pins := hp5.trans hp04
    have hpre : ConLeche.defeqOffset (ConLeche.pureFns .verified eager env) d x y
          = .ok none →
        (if (eager || !x.hasFvar && !y.hasFvar) = true then
          ConLeche.reduceNat (ConLeche.pureFns .verified eager env) env d x
          else pure none) = (.ok none : CheckM (Option Expr)) →
        (if (eager || !x.hasFvar && !y.hasFvar) = true then
          ConLeche.reduceNat (ConLeche.pureFns .verified eager env) env d y
          else pure none) = (.ok none : CheckM (Option Expr)) →
        ConLeche.lazyDeltaReduction .verified eager (ConLeche.pureFns .verified eager env) env d (n + 1)
          x y =
        (ConLeche.lazyDeltaStep .verified (ConLeche.pureFns .verified eager env) env d x y >>=
          fun r => match r with
            | .cont a' b' => ConLeche.lazyDeltaReduction .verified eager
                (ConLeche.pureFns .verified eager env) env d n a' b'
            | .eq => pure (.verdict true)
            | .diff => pure (.verdict false)
            | .unknown => pure (.unknown x y)) := by
      intro h1 h2 h3
      rw [ConLeche.lazyDeltaReduction]
      simp only [h1, bind, Except.bind]
      rw [h2]
      simp only
      rw [h3]
      rfl
    have hP := hpre hO hN1 hN2
    rcases st with ⟨a', b'⟩ | _ | _ | _ <;> rcases w with ⟨x', y'⟩ | _ | _ | _ <;>
      simp only [DSRel] at hr
    · -- `cont`: the next iteration
      obtain ⟨ha', hb', hwx', hwy'⟩ := hr
      refine triple_mono (lazyDeltaReduction_spec henv hsim d n s5 a' b' x' y' hok5
        ha' hb' hwx' hwy') ?_
      rintro o s6 ⟨hok6, hx6, hp6, v, hrv, hL⟩
      exact ⟨hok6, hx05.trans hx6, hp6.trans hp05, v, hrv,
        by
          rw [hP, show ConLeche.lazyDeltaStep .verified (ConLeche.pureFns .verified eager env) env d x y
            = _ from hS]; exact hL⟩
    · -- `eq`
      exact triple_pure_post ⟨hok5, hx05, hp05, .verdict true, rfl,
        by
          rw [hP, show ConLeche.lazyDeltaStep .verified (ConLeche.pureFns .verified eager env) env d
            x y = _ from hS]
          rfl⟩
    · -- `diff`
      exact triple_pure_post ⟨hok5, hx05, hp05, .verdict false, rfl,
        by
          rw [hP, show ConLeche.lazyDeltaStep .verified (ConLeche.pureFns .verified eager env) env d
            x y = _ from hS]
          rfl⟩
    · -- `unknown`: the pair the loop got stuck on
      exact triple_pure_post ⟨hok5, hx05, hp05, .unknown x y,
        ⟨denote_ext hx hx05, denote_ext hy hx05, hwx, hwy⟩,
        by
          rw [hP, show ConLeche.lazyDeltaStep .verified (ConLeche.pureFns .verified eager env) env d
            x y = _ from hS]
          rfl⟩

end ConRon.Bridge.Core
