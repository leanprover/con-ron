/-
# `ConRon.Bridge.Core.Walks.AppSpine` — the one-walk spine reads

`getAppSpine` (the head, the arguments and the spine's own nodes) and `headAndArgs`: readers of
the store, stated over `StateOK`.
-/
module

public import ConRon.Bridge.StateOK
public import ConRon.Arena.Core
import ConRon.Bridge.Core.Memo
import ConRon.Bridge.Core.Walks.Spine
import ConRon.Bridge.ExprOps.Spine
import ConRon.Bridge.Specs
import ConRon.Bridge.ExprOps.Subst

public section

namespace ConRon.Bridge.Core

set_option autoImplicit false
set_option experimental.vcgen true

open ConLeche ConRon.Arena ConRon.Bridge Std.WP
open scoped Lean.Order

/-- con-leche: ConLeche/Kernel/ExprOps.lean:915-923 getAppFn/getAppArgs — the
answer of the arena's one-walk spine read: the head, the argument vector,
and the spine's own `.app` nodes, node `j` denoting the prefix applied to
`j + 1` arguments. -/
@[expose] def SpineOK (st : EStore) (E : Expr) (r : EIdx × Array EIdx × Array EIdx) :
    Prop :=
  denoteE st r.1 = some E.getAppFn ∧
  Frontend.denoteEList st r.2.1.toList = some E.getAppArgs ∧
  r.2.2.size = r.2.1.size ∧
  ∀ j (hj : j < r.2.2.size),
    denoteE st r.2.2[j] = some (Expr.mkAppN E.getAppFn (E.getAppArgs.take (j + 1)))

/-- con-leche: ConLeche/Kernel/ExprOps.lean:915-923 getAppFn/getAppArgs —
**THEOREM 1 for `getAppSpineGo`**: read-only, and the answer is `SpineOK`. -/
theorem getAppSpineGo_spec : ∀ (fuel : Nat) (s₀ : AState) (h : EIdx)
    (E : Expr), StateOK s₀ → denoteE s₀.store h = some E →
    ⦃fun s => s = s₀⦄ getAppSpineGo fuel h
    ⦃fun r s' => s' = s₀ ∧ SpineOK s₀.store E r; ⊤⦄
  | 0, s₀, h, E, _, _ => by
    rw [getAppSpineGo]; exact triple_fail
  | fuel + 1, s₀, h, E, hok, hd => by
    rw [getAppSpineGo]
    by_cases htg : (h.tag == ETag.app) = true
    · rw [ite_eq_left htg]
      refine triple_seq (viewApp_spec s₀ h) ?_
      rintro o s1 ⟨hs1, rfl⟩
      subst s1
      cases hva : s₀.store.viewApp h with
      | none => exact triple_failDanglingE
      | some p =>
        obtain ⟨f, a⟩ := p
        dsimp only
        have hview := view_of_viewApp_tag htg hva
        obtain ⟨Ef, Ea, rfl, hf, ha⟩ := denote_app_inv hok.wf hview hd
        refine triple_seq (getAppSpineGo_spec fuel s₀ f Ef hok hf) ?_
        rintro t s2 ⟨hs2, ht1, ht2, ht3, ht4⟩
        subst s2
        vcgen
        subst_vars
        refine ⟨?_, ?_, ?_, ?_⟩
        · simpa [Expr.getAppFn] using ht1
        · simp only [Array.toList_push, Expr.getAppArgs]
          exact ExprOps.denoteEList_snoc ha _ _ ht2
        · simp [ht3]
        · intro j hj
          have hlen := ExprOps.denoteEList_length _ _ ht2
          simp only [Array.length_toList] at hlen
          simp only [Array.size_push] at hj
          simp only [Expr.getAppFn, Expr.getAppArgs]
          by_cases hjl : j < t.2.2.size
          · rw [Array.getElem_push_lt hjl, ht4 j hjl,
              List.take_append_of_le_length (by omega)]
          · have hje : j = t.2.2.size := by omega
            subst hje
            rw [Array.getElem_push_eq, List.take_of_length_le (by simp; omega),
              Expr.mkAppN_append_one, Expr.mkAppN_getApp]
            exact hd
    · rw [ite_eq_right htg]
      vcgen
      subst_vars
      have hna : ∀ x y, E ≠ Expr.app x y := by
        obtain ⟨w, hw⟩ := denoteE_view hd
        refine denote_not_app hok.wf hw hd ?_
        intro f a hfa; subst hfa
        exact htg (by rw [EStore.tagOf_of_view hw]; rfl)
      refine ⟨?_, ?_, rfl, ?_⟩
      · simpa [ExprOps.getAppFn_of_not_app hna] using hd
      · simp [ExprOps.getAppArgs_of_not_app hna, Frontend.denoteEList]
      · intro j hj; simp at hj

/-- con-leche: ConLeche/Kernel/ExprOps.lean:915-923 getAppFn — the entry. -/
theorem getAppSpine_spec (fuel : Nat) (s₀ : AState) (h : EIdx) (E : Expr)
    (hok : StateOK s₀) (hd : denoteE s₀.store h = some E) :
    ⦃fun s => s = s₀⦄ getAppSpine fuel h
    ⦃fun r s' => s' = s₀ ∧ SpineOK s₀.store E r; ⊤⦄ :=
  getAppSpineGo_spec fuel s₀ h E hok hd

/-- con-leche: ConLeche/Kernel/ExprOps.lean:915-923 getAppFn/getAppArgs —
**THEOREM 1 for `headAndArgs`**: read-only; the head and the argument vector
of a reduct. -/
theorem headAndArgs_spec (s₀ : AState) (v : EIdx) (V : Expr)
    (hok : StateOK s₀) (hd : denoteE s₀.store v = some V) :
    ⦃fun s => s = s₀⦄ headAndArgs v
    ⦃fun r s' => s' = s₀ ∧ denoteE s₀.store r.1 = some V.getAppFn ∧
        Frontend.denoteEList s₀.store r.2.toList = some V.getAppArgs; ⊤⦄ := by
  unfold headAndArgs
  by_cases htg : (v.tag == ETag.app) = true
  · rw [ite_eq_left htg]
    refine triple_seq (ExprOps.getAppFn_spec coreWalkFuel s₀ v hok
      (by rw [hd]; rfl)) ?_
    rintro hh s1 ⟨hs1, hr1⟩
    subst s1
    refine triple_seq (ExprOps.getAppArgs_spec coreWalkFuel s₀ v hok
      (by rw [hd]; rfl)) ?_
    rintro va s2 ⟨hs2, hr2⟩
    subst s2
    vcgen <;> subst_vars
    all_goals first
      | exact hr1 V hd
      | simpa using hr2 V hd
      | exact ⟨hr1 V hd, by simpa using hr2 V hd⟩
  · rw [ite_eq_right htg]
    have hna : ∀ x y, V ≠ Expr.app x y := by
      obtain ⟨w, hw⟩ := denoteE_view hd
      refine denote_not_app hok.wf hw hd ?_
      intro f a hfa; subst hfa
      exact htg (by rw [EStore.tagOf_of_view hw]; rfl)
    vcgen <;> subst_vars
    all_goals first
      | simpa [ExprOps.getAppFn_of_not_app hna] using hd
      | simp [ExprOps.getAppArgs_of_not_app hna, Frontend.denoteEList]
      | exact ⟨by simpa [ExprOps.getAppFn_of_not_app hna] using hd,
          by simp [ExprOps.getAppArgs_of_not_app hna, Frontend.denoteEList]⟩

end ConRon.Bridge.Core
