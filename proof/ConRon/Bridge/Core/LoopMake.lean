/-
# `ConRon.Bridge.Core.LoopMake` — making a specialised recursor

`getSpec`, `getProjSpec` and what is built with them, against con-leche's `getSpecM` and
`getProjSpecM`: **the same number for the same recursor at the same prefix**, which decides the terms
the core goes on with.  Pure parts need not run in step: con-leche collects a prefix's variables in a
hash set, whose order never shows (`prefixBVars_eq`: the answer is a filter of a descending range).
-/
module

public import ConRon.Bridge.Core.LoopOut
public import ConRon.Bridge.Core.Certs
import ConRon.Bridge.Core.Walks.Telescope
import ConRon.Bridge.ExprOps.Ranges
import ConRon.Bridge.ExprOps.Subst
import ConRon.Bridge.Pers
import ConLeche.Verify.Cached.LoopVarsC
import ConLeche.Verify.LooseBVar

public section

namespace ConRon.Bridge.Core

set_option autoImplicit false

open ConLeche ConRon.Arena ConRon.Bridge

variable {env : Env} {fe : IFEnv} {s : AState} {cs : Cached.CState}

/-- con-leche: none — the relation past a call that moves the readback tables and the level
verdicts. -/
theorem CRel.ofFrame {s' : AState} (h : CRel env fe s cs) (hst : StateOK s')
    (hx : Ext s.store s'.store) (hc : CacheFrame s s') (hp : s'.pins = s.pins) : CRel env fe s' cs :=
  h.ofCheck (h.checkOK.monoF hst hx hc hp) hp

@[sim] theorem bvarB_sim (hs : CRel env fe s cs) {e : EIdx} {e' : Expr} (he : DenE s.store e e') :
    Sim env fe EqV s cs (Arena.bvarB coreWalkFuel e) (pure e'.bvarB) := fun _ _ hr =>
  let ⟨h1, h2, h3, _, h5⟩ := ExprOps.bvarB_run hs.state (by rw [he]; rfl) hr
  ⟨_, _, rfl, h5 _ he, hs.mono ⟨by rw [h1]; exact hs.state.wf⟩ (by rw [h1]; exact .refl _) h2 h3,
    .of_store h1 h3⟩

/-! ## The variables of a prefix -/

/-- con-leche: none — `prefixBVars` does not depend on the order of its hash set: it is a filter of a
descending range by a test on the prefix. -/
theorem prefixBVars_eq (pre : List Expr) : Cached.prefixBVars pre =
    (List.range (pre.foldl (fun n a => max n a.bvarB) 0)).reverse.filter
      fun j => pre.any (·.hasLooseBVarB j) := by
  unfold Cached.prefixBVars
  simp only
  split
  · rename_i h; rw [h]; rfl
  · apply List.filter_congr
    intro j _
    have h := Cached.prefixBVars_go pre ({}, {}) (fun e d hv => by simp at hv)
    rw [Bool.eq_iff_iff, List.any_eq_true]
    constructor
    · intro hj
      rcases h.2.2.2 j hj with h | ⟨a, ha, h⟩
      · simp at h
      · exact ⟨a, ha, by rw [Expr.hasLooseBVarB_eq]; exact h⟩
    · rintro ⟨a, ha, hj⟩
      exact h.2.2.1 a ha j (by rw [← Expr.hasLooseBVarB_eq]; exact hj)

/-- con-leche: none — an entry of a vector, against con-leche's list. -/
theorem _root_.ConRon.Bridge.Core.ListRel.drop_getElem {α β : Type} {R : EStore → α → β → Prop}
    {st : EStore} {as : Array α} {l : List β}
    {i : Nat} (hi : i < as.size) (h : ListRel R st (as.toList.drop i) l) :
    ∃ x l', l = x :: l' ∧ R st as[i] x ∧ ListRel R st (as.toList.drop (i + 1)) l' := by
  rw [List.drop_eq_getElem_cons (by simpa using hi)] at h
  cases h with
  | cons h1 h2 => exact ⟨_, _, rfl, by simpa using h1, h2⟩

theorem ListRel.drop_nil {α β : Type} {R : EStore → α → β → Prop}
    {st : EStore} {as : Array α} {l : List β} {i : Nat}
    (hi : ¬ i < as.size) (h : ListRel R st (as.toList.drop i) l) : l = [] := by
  rw [List.drop_eq_nil_of_le (by simp; omega)] at h
  cases h; rfl

theorem maxBVar_sim {as : Array EIdx} (n : Nat) : ∀ {i m : Nat} {l : List Expr} {s cs}, as.size - i ≤ n →
    CRel env fe s cs → ListRel DenE s.store (as.toList.drop i) l →
    Sim env fe EqV s cs (maxBVar as i m) (pure (l.foldl (fun n a => max n a.bvarB) m)) := by
  induction n with
  | zero =>
    intro i m l s cs hn hs h
    unfold maxBVar
    rw [dite_eq_right (by omega), ListRel.drop_nil (by omega) h]; exact Sim.pure hs rfl
  | succ n ih =>
    intro i m l s cs hn hs h
    unfold maxBVar
    by_cases hi : i < as.size
    · obtain ⟨x, l, rfl, h1, h2⟩ := ListRel.drop_getElem hi h
      rw [dite_eq_left hi, List.foldl_cons]
      have hm : ∀ b, (if m < b then b else m) = max m b := fun b => by split <;> omega
      simp only [hm]
      clear h
      sim
    · rw [dite_eq_right hi, ListRel.drop_nil hi h]; exact Sim.pure hs rfl

@[sim] theorem hasLooseBVarBFast_sim (hs : CRel env fe s cs) {e : EIdx} {e' : Expr}
    (he : DenE s.store e e') (i : Nat) :
    Sim env fe EqV s cs (hasLooseBVarBFast i e) (pure (e'.hasLooseBVarB i)) := fun _ _ hr =>
  let ⟨h1, h2⟩ := Core.Guard.hasLooseBVarBFast_spec i e e' _ _ _ hs.state he hr
  ⟨_, _, rfl, h2, hs.ofFrame h1.ok h1.ext h1.cframe h1.pins, ⟨h1.ext, h1.pins⟩⟩

theorem anyLoose_sim {as : Array EIdx} (j n : Nat) : ∀ {i : Nat} {l : List Expr} {s cs}, as.size - i ≤ n →
    CRel env fe s cs → ListRel DenE s.store (as.toList.drop i) l →
    Sim env fe EqV s cs (anyLoose j as i) (pure (l.any (·.hasLooseBVarB j))) := by
  induction n with
  | zero =>
    intro i l s cs hn hs h
    unfold anyLoose
    rw [dite_eq_right (by omega), ListRel.drop_nil (by omega) h]; exact Sim.pure hs rfl
  | succ n ih =>
    intro i l s cs hn hs h
    unfold anyLoose
    by_cases hi : i < as.size
    · obtain ⟨x, l, rfl, h1, h2⟩ := ListRel.drop_getElem hi h
      rw [dite_eq_left hi, List.any_cons]
      clear h
      sim
    · rw [dite_eq_right hi, ListRel.drop_nil hi h]; exact Sim.pure hs rfl

@[sim] theorem anyLoose_sim' (hs : CRel env fe s cs) {as : Array EIdx} {A : Array Expr} (j : Nat)
    (ha : ArrRel DenE s.store as A) :
    Sim env fe EqV s cs (anyLoose j as 0) (pure (A.toList.any (·.hasLooseBVarB j))) :=
  anyLoose_sim j _ (Nat.le_refl _) hs ha

theorem prefixBVars_sim {as : Array EIdx} {A : Array Expr} (n : Nat) : ∀ {out : List Nat} {s cs},
    CRel env fe s cs → ArrRel DenE s.store as A →
    Sim env fe EqV s cs (Arena.prefixBVars as n out)
      (pure (out ++ (List.range n).reverse.filter fun j => A.toList.any (·.hasLooseBVarB j))) := by
  induction n with
  | zero => intro out s cs hs h; unfold Arena.prefixBVars; exact Sim.pure hs (by simp [EqV])
  | succ n ih =>
    intro out s cs hs h
    unfold Arena.prefixBVars
    rw [List.range_succ, List.reverse_append, List.reverse_singleton, List.singleton_append,
      List.filter_cons]
    refine Sim.twin (anyLoose_sim' hs n h) fun b s₁ hb hs₁ hx _ => ?_
    cases hb
    have h := (RelMono.mono hx h : ArrRel DenE _ _ _)
    cases A.toList.any (·.hasLooseBVarB n) with
    | true => simpa using ih (out := out ++ [n]) hs₁ h
    | false => simpa using ih (out := out) hs₁ h

/-! ## The prefix over its parameters -/

/-- con-leche: none — a vector of the twin's against a list of con-leche's. -/
@[expose] def ArrL (st : EStore) (a : Array EIdx) (l : List Expr) : Prop := ListRel DenE st a.toList l
instance : RelMono ArrL := ⟨fun hx h => (RelMono.mono hx h : ListRel DenE _ _ _)⟩

/-- con-leche: ConLeche/Cached/LoopSpec.lean:293-298 renumber — what `Arena.renumber` computes. -/
@[expose] def renum : Nat → List Nat → List Expr
  | 0, _ => []
  | n + 1, [] => .bvar 0 :: renum n []
  | n + 1, p :: ps => if p = n then .bvar ps.length :: renum n ps else .bvar 0 :: renum n (p :: ps)

theorem renumber_sim (n : Nat) : ∀ {ps : List Nat} {out : Array EIdx} {O : List Expr} {s cs},
    CRel env fe s cs → ArrL s.store out O →
    Sim env fe ArrL s cs (Arena.renumber n ps out) (pure (O ++ renum n ps)) := by
  induction n with
  | zero => intro ps out O s cs hs h; simpa [Arena.renumber, renum] using Sim.pure hs h
  | succ n ih =>
    intro ps out O s cs hs h
    have step : ∀ (k : Nat) (qs : List Nat), Sim env fe ArrL s cs (do
        let b ← internBVarE k
        Arena.renumber n qs (out.push b)) (pure (O ++ (.bvar k :: renum n qs))) := fun k qs => by
      refine Sim.twin (internBVar_sim hs k) fun b s₁ hb hs₁ hx _ => ?_
      have := ih (ps := qs) (out := out.push b) (O := O ++ [.bvar k]) hs₁ (by
        unfold ArrL; rw [Array.toList_push]
        exact (RelMono.mono hx h : ListRel DenE _ _ _).append (.cons hb .nil))
      simpa using this
    unfold Arena.renumber
    cases ps with
    | nil => exact step 0 []
    | cons p ps =>
      simp only [renum]
      split
      · exact step _ _
      · exact step _ _

theorem renum_get : ∀ (n : Nat) {ps : List Nat}, ps.Pairwise (· > ·) → (∀ p ∈ ps, p < n) →
    (renum n ps).length = n ∧ (∀ j < n, j ∉ ps → (renum n ps)[n - 1 - j]? = some (.bvar 0)) ∧
      ∀ q j, ps[q]? = some j → (renum n ps)[n - 1 - j]? = some (.bvar (ps.length - 1 - q))
  | 0, ps, _, hl => ⟨rfl, by simp, fun q j h => absurd (hl j (List.mem_of_getElem? h)) (by omega)⟩
  | n + 1, [], _, _ => by
    obtain ⟨h1, h2, _⟩ := renum_get n (ps := []) .nil (by simp)
    refine ⟨by simp [renum, h1], fun j hj _ => ?_, by simp⟩
    rcases Nat.lt_or_ge j n with h | h
    · rw [show n + 1 - 1 - j = (n - 1 - j) + 1 by omega]
      simpa [renum] using h2 j h (by simp)
    · rw [show n + 1 - 1 - j = 0 by omega]; rfl
  | n + 1, p :: ps, hp, hl => by
    have hp' := List.pairwise_cons.mp hp
    by_cases h : p = n
    · subst h
      obtain ⟨h1, h2, h3⟩ := renum_get p hp'.2 fun x hx => hp'.1 x hx
      have e : renum (p + 1) (p :: ps) = .bvar ps.length :: renum p ps := by simp [renum]
      rw [e]
      refine ⟨by simp [h1], fun j hj hn => ?_, fun q j hq => ?_⟩
      · simp only [List.mem_cons, not_or] at hn
        rw [show p + 1 - 1 - j = (p - 1 - j) + 1 by omega]
        simpa using h2 j (by omega) hn.2
      · cases q with
        | zero => obtain rfl := Option.some.inj hq; simp
        | succ q =>
          have hq : ps[q]? = some j := by simpa using hq
          have := hp'.1 j (List.mem_of_getElem? hq)
          rw [show p + 1 - 1 - j = (p - 1 - j) + 1 by omega, List.getElem?_cons_succ, h3 q j hq]
          congr 2; simp; omega
    · have hl' : ∀ x ∈ p :: ps, x < n := fun x hx => by
        rcases List.mem_cons.mp hx with rfl | hx'
        · have := hl x hx; omega
        · have := hl p (.head _); have := hp'.1 x hx'; omega
      obtain ⟨h1, h2, h3⟩ := renum_get n hp hl'
      have e : renum (n + 1) (p :: ps) = .bvar 0 :: renum n (p :: ps) := by simp [renum, h]
      rw [e]
      refine ⟨by simp [h1], fun j hj hn => ?_, fun q j hq => ?_⟩
      · rcases Nat.lt_or_ge j n with h' | h'
        · rw [show n + 1 - 1 - j = (n - 1 - j) + 1 by omega]
          simpa using h2 j h' hn
        · rw [show n + 1 - 1 - j = 0 by omega]; rfl
      · have := hl' j (List.mem_of_getElem? hq)
        rw [show n + 1 - 1 - j = (n - 1 - j) + 1 by omega, List.getElem?_cons_succ, h3 q j hq]

theorem foldl_max_desc {p : Nat} : ∀ {ps : List Nat}, (∀ x ∈ ps, x < p) → ps.foldl max p = p
  | [], _ => rfl
  | x :: ps, h => by
    have := h x (.head _)
    rw [List.foldl_cons, Nat.max_eq_left (by omega)]
    exact foldl_max_desc fun y hy => h y (.tail _ hy)

/-- con-leche: ConLeche/Cached/LoopSpec.lean:293-298 renumber — in push order it is `renum`. -/
theorem renumber_eq {p : Nat} {ps : List Nat} (h : (p :: ps).Pairwise (· > ·)) :
    (Cached.renumber (p :: ps)).reverse = renum (p + 1) (p :: ps) := by
  have hp := List.pairwise_cons.mp h
  have hl : ∀ x ∈ p :: ps, x < p + 1 := fun x hx => by
    rcases List.mem_cons.mp hx with rfl | hx'
    · omega
    · have := hp.1 x hx'; omega
  have hmax : (p :: ps).foldl max 0 = p := by
    rw [List.foldl_cons, Nat.max_eq_right (Nat.zero_le _)]; exact foldl_max_desc hp.1
  obtain ⟨h1, h2, h3⟩ := renum_get (p + 1) h hl
  have hn : (p :: ps).Nodup := h.imp fun h => by omega
  have hgo := Cached.renumber_go (p :: ps) (p :: ps).length 0
    (Array.replicate ((p :: ps).foldl max 0 + 1) (Expr.mkBvar 0)) hn
    (fun j hj => by rw [Array.size_replicate, hmax]; exact hl j hj)
  simp only at hgo
  have hlen : (Cached.renumber (p :: ps)).length = p + 1 := by
    unfold Cached.renumber
    rw [Array.length_toList]
    exact hgo.1.trans (by rw [Array.size_replicate, hmax])
  apply List.ext_getElem?
  intro k
  rcases Nat.lt_or_ge k (p + 1) with hk | hk
  · have hrev : (Cached.renumber (p :: ps)).reverse[k]? = (Cached.renumber (p :: ps))[p - k]? := by
      rw [List.getElem?_reverse (by omega), hlen]; congr 1
    rw [hrev]
    by_cases hm : p - k ∈ p :: ps
    · obtain ⟨q, hq⟩ := List.getElem?_of_mem hm
      rw [Cached.renumber_get hn hq, ← h3 q _ hq]
      congr 1; omega
    · have := h2 (p - k) (by omega) hm
      rw [show p + 1 - 1 - (p - k) = k by omega] at this
      rw [this]
      unfold Cached.renumber
      rw [Array.getElem?_toList]
      rw [hgo.2.2 _ hm]
      rw [Array.getElem?_replicate, ite_eq_left (by omega), Expr.mkBvar_eq]
  · rw [List.getElem?_eq_none (by simp [hlen]; omega), List.getElem?_eq_none (by omega)]

theorem instLiftAll_sim {vs : Array EIdx} {ws : List Expr} {as : Array EIdx} (n : Nat) :
    ∀ {i : Nat} {out : Array EIdx} {l O : List Expr} {s cs}, as.size - i ≤ n → CRel env fe s cs →
      ListRel DenE s.store vs.toList ws.reverse → ListRel DenE s.store (as.toList.drop i) l →
      ArrL s.store out O →
      Sim env fe ArrL s cs (instLiftAll vs as i out) (pure (O ++ l.map (·.instantiateLift ws))) := by
  induction n with
  | zero =>
    intro i out l O s cs hn hs hv h ho
    unfold instLiftAll
    rw [dite_eq_right (by omega), ListRel.drop_nil (by omega) h]
    exact Sim.pure hs (by simpa using ho)
  | succ n ih =>
    intro i out l O s cs hn hs hv h ho
    unfold instLiftAll
    by_cases hi : i < as.size
    · obtain ⟨x, l, rfl, h1, h2⟩ := ListRel.drop_getElem hi h
      rw [dite_eq_left hi]
      refine Sim.twin (instantiateLiftFast_sim hs h1 hv 0) fun y s₁ hy hs₁ hx _ => ?_
      have := ih (i := i + 1) (out := out.push y) (O := O ++ [x.instantiateLift ws]) (by omega) hs₁
        (RelMono.mono hx hv) (RelMono.mono hx h2) (by
          unfold ArrL; rw [Array.toList_push]
          exact (RelMono.mono hx ho : ListRel DenE _ _ _).append (.cons hy .nil))
      simpa using this
    · rw [dite_eq_right hi, ListRel.drop_nil hi h]
      exact Sim.pure hs (by simpa using ho)

/-- con-leche: ConLeche/Cached/LoopSpec.lean:334-342 abstractVars — its renumbered prefix. -/
@[expose] def overParams' (ps : List Nat) (pre : Array Expr) : Array Expr :=
  if ps.length = 0 then pre else
    let vs := Cached.renumber ps
    pre.map (Expr.instantiateLiftC · vs)

theorem overParams_sim (hs : CRel env fe s cs) {as : Array EIdx} {A : Array Expr} {ps : List Nat}
    (hp : ps.Pairwise (· > ·)) (ha : ArrRel DenE s.store as A) :
    Sim env fe (ArrRel DenE) s cs (overParams ps as) (pure (overParams' ps A)) := by
  unfold overParams
  cases ps with
  | nil => exact Sim.pure hs ha
  | cons p ps =>
    refine Sim.twin (renumber_sim (p + 1) (ps := p :: ps) hs (out := #[]) (O := []) .nil)
      fun vs s₁ hv hs₁ hx _ => ?_
    rw [List.nil_append, ← renumber_eq hp] at hv
    have := instLiftAll_sim _ (Nat.le_refl _) hs₁ hv (i := 0) (out := #[]) (O := [])
      (RelMono.mono hx ha : ArrRel DenE _ _ _) .nil
    intro r s' hr
    obtain ⟨_, _, h1, h2, h3, h4⟩ := this r s' hr
    cases h1
    refine ⟨_, _, rfl, ?_, h3, h4⟩
    unfold ArrRel overParams'
    have h2 : ListRel DenE _ _ _ := h2
    rw [List.nil_append] at h2
    rw [ite_eq_right (by simp)]
    simpa only [Array.toList_map, Expr.instantiateLiftC_spec] using h2

/-- con-leche: none — the largest bound of a list: at most `1` where every one is, and `0` where none is
open. -/
theorem foldl_bvarB (l : List Expr) : ∀ m : Nat,
    (l.foldl (fun n a => max n a.bvarB) m ≤ 1 ↔ m ≤ 1 ∧ l.all (·.bvarB ≤ 1) = true) ∧
    (l.foldl (fun n a => max n a.bvarB) m = 0 ↔ m = 0 ∧ l.any Cached.isOpen = false) := by
  induction l with
  | nil => intro m; simp
  | cons a l ih =>
    intro m
    obtain ⟨h1, h2⟩ := ih (max m a.bvarB)
    rw [List.foldl_cons, h1, h2, List.all_cons, List.any_cons]
    have h3 : Cached.isOpen a = false ↔ a.bvarB = 0 := by unfold Cached.isOpen; simp
    constructor
    · simp only [Bool.and_eq_true, decide_eq_true_eq, Nat.max_le, and_assoc]
    · rw [Bool.or_eq_false_iff, h3, Nat.max_eq_zero_iff, and_assoc]

/-- con-leche: ConLeche/Cached/LoopSpec.lean:334-342 abstractVars — the variables, and the arguments over
them. -/
@[expose] def DenAbs (st : EStore) (p : List Nat × Array EIdx) (p' : List Nat × Array Expr) : Prop :=
  p.1 = p'.1 ∧ ArrRel DenE st p.2 p'.2

instance : RelMono DenAbs := ⟨fun hx h => ⟨h.1, RelMono.mono hx h.2⟩⟩

theorem abstractVars_sim (hs : CRel env fe s cs) {pre : Array EIdx} {pre' : Array Expr}
    (hp : ArrRel DenE s.store pre pre') :
    Sim env fe DenAbs s cs (Arena.abstractVars pre) (pure (Cached.abstractVars pre')) := by
  unfold Arena.abstractVars
  refine Sim.twin (maxBVar_sim _ (Nat.le_refl _) hs hp) fun n s₁ hn hs₁ hx₁ _ => ?_
  have hp := (RelMono.mono hx₁ hp : ArrRel DenE _ _ _)
  obtain ⟨h1, h2⟩ := foldl_bvarB pre'.toList 0
  have hn : n = pre'.toList.foldl (fun n a => max n a.bvarB) 0 := hn
  rw [← hn] at h1 h2
  have h1 : n ≤ 1 ↔ pre'.all (·.bvarB ≤ 1) = true := by rw [h1, Array.all_toList]; simp
  have h2 : n = 0 ↔ pre'.any Cached.isOpen = false := by rw [h2, Array.any_toList]; simp
  unfold Cached.abstractVars
  by_cases hle : n ≤ 1
  · rw [ite_eq_left hle, ite_eq_left (h1.mp hle)]
    refine Sim.pure hs₁ ⟨?_, hp⟩
    cases ho : pre'.any Cached.isOpen with
    | false => rw [ite_eq_left (h2.mpr ho)]; rfl
    | true => rw [ite_eq_right (fun h => by rw [h2.mp h] at ho; exact nomatch ho)]; rfl
  · rw [ite_eq_right hle, ite_eq_right (fun h => hle (h1.mpr h))]
    refine Sim.twin (prefixBVars_sim _ (out := []) hs₁ hp) fun ps s₂ hps hs₂ hx₂ _ => ?_
    rw [List.nil_append, EqV, hn, ← prefixBVars_eq] at hps
    subst hps
    have hp := (RelMono.mono hx₂ hp : ArrRel DenE _ _ _)
    have hdesc : (Cached.prefixBVars pre'.toList).Pairwise (· > ·) := by
      rw [prefixBVars_eq]
      exact List.Pairwise.filter _ (List.pairwise_reverse.mpr (List.pairwise_lt_range.imp fun h => h))
    refine Sim.twin (overParams_sim hs₂ hdesc hp) fun pre₁ s₃ hp₁ hs₃ _ _ => ?_
    refine Sim.pure hs₃ ?_
    unfold overParams' at hp₁
    dsimp only
    cases hps : Cached.prefixBVars pre'.toList with
    | nil => rw [hps] at hp₁; exact ⟨rfl, hp₁⟩
    | cons p ps => rw [hps] at hp₁; exact ⟨rfl, hp₁⟩

/-! ## A new one -/

@[simrel] theorem ctorParams_rel (hs : CRel env fe s cs) {rs : List IRecRule} {rs' : List RecRule}
    (h : ListRel DenRule s.store rs rs') :
    EqV s.store (Arena.ctorParams fe rs) (Cached.ctorParams env.find? rs') := by
  cases h with
  | nil => rfl
  | cons h1 _ =>
    simp only [Arena.ctorParams, Cached.ctorParams]
    have := find?_rel hs h1.ctor
    revert this
    generalize fe.find? _ = a; generalize env.find? _ = b
    intro h
    cases h with
    | none => rfl
    | some h => cases h <;> rfl

theorem nameIsC_eq (a b : ConLeche.Name) : Cached.nameIsC a b = (a == b) := by
  unfold Cached.nameIsC
  by_cases h : a = b
  · subst h; simp
  · have : (a == b) = false := by simpa using h
    simp [h, this]

attribute [sim_simp] nameIsC_eq

theorem isNatRules_rd (hs : CRel env fe s cs) (nP : Nat) {rs : List IRecRule} {rs' : List RecRule}
    (h : ListRel DenRule s.store rs rs') :
    Rd s (Arena.isNatRules nP rs) (fun b => b = Cached.isNatRules nP rs') := by
  intro r s' hr
  unfold Arena.isNatRules at hr
  cases h with
  | nil => cases hr; exact ⟨rfl, rfl⟩
  | cons h1 h =>
    cases h with
    | nil => cases hr; exact ⟨rfl, rfl⟩
    | cons h2 h =>
      obtain ⟨z, s₁, h3, h4⟩ := AM.bind_ok hr
      obtain ⟨rfl, hz⟩ := pinNatZero_rd hs _ _ h3
      obtain ⟨n, s₂, h5, h6⟩ := AM.bind_ok h4
      obtain ⟨rfl, hn⟩ := pinNatSucc_rd hs _ _ h5
      cases h6
      refine ⟨rfl, ?_⟩
      unfold Cached.isNatRules
      simp only [nameIsC_eq, DenN.beq_eq hs h1.ctor hz, DenN.beq_eq hs h2.ctor hn, h1.nfields, h2.nfields]

/-- con-leche: none — the twin's `specIxSetIfNew`, on the table. -/
@[expose] def insNew {K V : Type} [BEq K] [Hashable K] (t : Std.HashMap K V) (a : K) (r : V) :
    Std.HashMap K V := match t[a]? with | some _ => t | none => t.insert a r

/-- con-leche: none — an insert that keeps an entry that is there. -/
theorem _root_.ConRon.Bridge.TblRel.insertIfNew {H E V W : Type} [BEq H] [LawfulBEq H] [Hashable H]
    [LawfulHashable H] [BEq E] [LawfulBEq E] [Hashable E] [LawfulHashable E] {dk : H → E → Prop}
    {dv : V → W → Prop} {t : Std.HashMap H V} {c : Std.HashMap E W} (h : TblRel dk dv t c)
    (hfun : ∀ a e e', dk a e → dk a e' → e = e') (hinj : ∀ a a' e, dk a e → dk a' e → a = a')
    {a : H} {e : E} {r : V} {v : W} (ha : dk a e) (hv : dv r v) :
    TblRel dk dv (insNew t a r) (c.insertIfNew e v) := by
  unfold insNew
  have hag := h.agree hfun hinj ha
  revert hag
  cases ht : t[a]? with
  | none =>
    intro hag
    have hc : c[e]? = none := by revert hag; cases c[e]? <;> intro h <;> cases h; rfl
    refine (h.insert hfun hinj ha hv).congr fun x => ?_
    rw [Std.HashMap.getElem?_insertIfNew, Std.HashMap.getElem?_insert]
    have : e ∉ c := by simpa using hc
    by_cases hx : (e == x) = true
    · obtain rfl := eq_of_beq hx; simp [this]
    · simp [hx]
  | some y =>
    intro hag
    have hc : e ∈ c := by
      rw [Std.HashMap.mem_iff_isSome_getElem?]
      revert hag; cases c[e]? <;> intro h <;> cases h; rfl
    refine h.congr fun x => ?_
    rw [Std.HashMap.getElem?_insertIfNew]
    by_cases hx : (e == x) = true
    · obtain rfl := eq_of_beq hx; simp [hc]
    · simp [hx]

/-- con-leche: ConLeche/Cached/LoopSpec.lean:300-305 newSpecM — its run. -/
theorem newSpecM_run (sr : Nat → Cached.SpecRec) (ix : Nat → Cached.LoopState → Cached.LoopState)
    (cs : Cached.CState) :
    Cached.newSpecM sr ix cs = .ok (cs.loops.specs.size, { cs with
      loops := ix cs.loops.specs.size
        { cs.loops with specs := cs.loops.specs.push (sr cs.loops.specs.size) } }) := rfl

theorem DenSpec.push {st : EStore} {l : Array ISpecRec} {l' : Array Cached.SpecRec} {sr : ISpecRec}
    {sr' : Cached.SpecRec} (h : ArrRel DenSpec st l l') (h1 : DenSpec st sr sr') :
    ArrRel DenSpec st (l.push sr) (l'.push sr') := by
  unfold ArrRel
  rw [Array.toList_push, Array.toList_push]
  exact ListRel.append h (.cons h1 .nil)

/-- con-leche: ConLeche/Cached/LoopSpec.lean:344-364 getSpecM — a new one. -/
theorem newSpec_sim (hs : CRel env fe s cs) {c : NIdx} {c' : ConLeche.Name} {us : LsIdx}
    {us' : List Level} {mI rP nP k : Nat} {isK : Bool} {rs : List IRecRule}
    {rs' : List RecRule} {pre : Array EIdx} {pre' : Array Expr} {key out : EIdx} {key' out' : Expr}
    (hc : DenN s.store c c')
    (hus : DenLs s.store us us') (hr : ListRel DenRule s.store rs rs')
    (hp : ArrRel DenE s.store pre pre') (hk : DenE s.store key key') (ho : DenE s.store out out') :
    Sim env fe EqV s cs (newSpec c us mI rP isK rs nP k pre key out)
      (Cached.newSpecM (fun i =>
        { recN := c', us := us', k, pre := pre', out := out', mI, rP, isK, rules := rs', nP
          isNat := Cached.isNatRules nP rs', root := i })
        (fun i l => { l with specIx := (l.specIx.insert (key', k) i).insertIfNew (out', k) i })) := by
  unfold newSpec
  refine Sim.read (isNatRules_rd hs nP hr) fun nat hnat => ?_
  subst hnat
  intro r s' hrun
  have hsz : s.caches.loops.specs.size = cs.loops.specs.size := hs.loops.specs.size
  have hl := hs.loops
  have h1 := hl.specIx.insert DenEK.fun (DenEK.inj hs.state.wf) (a := (key, k)) (e := (key', k))
    ⟨hk, rfl⟩ hsz
  have h2 := h1.insertIfNew DenEK.fun (DenEK.inj hs.state.wf) (a := (out, k)) (e := (out', k))
    ⟨ho, rfl⟩ hsz
  have hrun' : r = s.caches.loops.specs.size ∧ s' = { s with caches := { s.caches with
      loops := { s.caches.loops with
        specs := s.caches.loops.specs.push { recN := c, us, k, pre, out, mI, rP, isK, rules := rs, nP, isNat := Cached.isNatRules nP rs', projs := [], root := s.caches.loops.specs.size, mark := none }
        specIx := insNew (s.caches.loops.specIx.insert (key, k) s.caches.loops.specs.size) (out, k)
          s.caches.loops.specs.size } } } := by
    unfold insNew
    simp only [bind, StateT.bind, Except.bind, get, getThe, MonadStateOf.get, StateT.get, pure,
      Except.pure, specsPush, specIxSet, specIxSetIfNew, specIxProbe, modify, modifyGet,
      MonadStateOf.modifyGet, StateT.modifyGet, StateT.pure] at hrun
    cases hM : (s.caches.loops.specIx.insert (key, k) s.caches.loops.specs.size)[(out, k)]? <;>
      (simp only [hM] at hrun; cases hrun; exact ⟨rfl, rfl⟩)
  obtain ⟨rfl, rfl⟩ := hrun'
  refine ⟨_, _, newSpecM_run _ _ _, hsz, ?_, .of_store rfl rfl⟩
  refine hs.setLoops ?_ ?_
  · exact { hl with
      specs := DenSpec.push hl.specs ⟨hc, hus, rfl, hp, ho, rfl, rfl, rfl, hr, rfl, rfl, .nil, hsz, .none,
        fun h => nomatch h⟩
      specIx := h2 }
  · rfl

/-- con-leche: ConLeche/Cached/LoopSpec.lean:344-364 getSpecM — **the same number for the same
recursor at the same prefix**, the tables in step before and after. -/
@[sim] theorem getSpec_sim (hs : CRel env fe s cs) {c : NIdx} {c' : ConLeche.Name} {us : LsIdx}
    {us' : List Level} {mI rP nP : Nat} {isK : Bool} {rs : List IRecRule}
    {rs' : List RecRule} {pre : Array EIdx} {pre' : Array Expr}
    (hc : DenN s.store c c')
    (hus : DenLs s.store us us') (hr : ListRel DenRule s.store rs rs')
    (hp : ArrRel DenE s.store pre pre') :
    Sim env fe EqV s cs (getSpec c us mI rP isK rs nP pre)
      (Cached.getSpecM c' us' mI rP isK rs' nP pre') := by
  unfold getSpec Cached.getSpecM
  refine Sim.twin (abstractVars_sim hs hp) fun p s₃ hp₁ hs₃ hx _ => ?_
  have hc := (RelMono.mono hx hc : DenN _ _ _)
  have hus := (RelMono.mono hx hus : DenLs _ _ _)
  have hr := (RelMono.mono hx hr : ListRel DenRule _ _ _)
  obtain ⟨ps, pre₁⟩ := p
  generalize Cached.abstractVars pre' = p' at hp₁ ⊢
  obtain ⟨ps', P⟩ := p'
  obtain ⟨h1, hp₁⟩ := hp₁
  dsimp only at h1 hp₁ ⊢
  subst h1
  simp only [mkAppRange_size, List.drop_zero]
  refine Sim.twin (internConst_sim hs₃ hc hus) fun hd s₄ hhd hs₄ hx₄ _ => ?_
  have hp₁ := (RelMono.mono hx₄ hp₁ : ArrRel DenE _ _ _)
  refine Sim.twin (mkAppNFrom_sim hs₄ hhd hp₁ 0) fun key s₅ hkey hs₅ hx₅ _ => ?_
  have hp₁ := (RelMono.mono hx₅ hp₁ : ArrRel DenE _ _ _)
  have hc := (RelMono.mono (hx₄.trans hx₅) hc : DenN _ _ _)
  have hus := (RelMono.mono (hx₄.trans hx₅) hus : DenLs _ _ _)
  have hr := (RelMono.mono (hx₄.trans hx₅) hr : ListRel DenRule _ _ _)
  rw [List.drop_zero] at hkey
  generalize (Expr.const c' us').mkAppN P.toList = K at hkey ⊢
  refine Sim.conGet (Sim.read (specIxProbe_rd _) fun o ho => ?_)
  subst ho
  have hl := specIx_rel hs₅ (a := ps.length) hkey
  revert hl
  generalize s₅.caches.loops.specIx[(key, ps.length)]? = a
  generalize cs.loops.specIx[(K, ps.length)]? = b
  intro hl
  cases hl with
  | some h => cases h; exact Sim.pure hs₅ rfl
  | none =>
    dsimp only
    refine Sim.bind (unspec_sim hs₅ hkey) fun out out' s₆ cs₆ hout hs₆ hx₆ _ => ?_
    have hkey := (RelMono.mono hx₆ hkey : DenE _ _ _)
    refine Sim.conGet (Sim.read (specIxProbe_rd _) fun o ho => ?_)
    subst ho
    have hl := specIx_rel hs₆ (a := ps.length) hout
    revert hl
    generalize s₆.caches.loops.specIx[(out, ps.length)]? = a
    generalize cs₆.loops.specIx[(out', ps.length)]? = b
    intro hl
    cases hl with
    | @some i i' h =>
      cases h
      exact Sim.bind (specIxSet_sim hs₆ hkey) fun _ _ s₇ cs₇ _ hs₇ _ _ => Sim.pure hs₇ rfl
    | none =>
      exact Sim.bind (newSpec_sim hs₆ (RelMono.mono hx₆ hc) (RelMono.mono hx₆ hus) (RelMono.mono hx₆ hr)
        (RelMono.mono hx₆ hp₁) hkey hout) fun i i' s₇ cs₇ h hs₇ _ _ => Sim.pure hs₇ (by cases h; rfl)

/-! ## The projected ones -/

/-- con-leche: ConLeche/Cached/LoopSpec.lean:328-335 getProjSpecM -/
@[sim] theorem getProjSpec_sim (hs : CRel env fe s cs) (i : Nat) {sr : ISpecRec} {sr' : Cached.SpecRec}
    {sn : NIdx} {sn' : ConLeche.Name} (j : Nat) (hr : DenSpec s.store sr sr')
    (hn : DenN s.store sn sn') :
    Sim env fe EqV s cs (getProjSpec i sr sn j) (Cached.getProjSpecM i sr' sn' j) := by
  unfold getProjSpec Cached.getProjSpecM
  refine Sim.conGet (Sim.read (projIxProbe_rd _) fun o ho => ?_)
  subst ho
  have hl := projIx_rel hs (a := i) (b := j) hn
  generalize s.caches.loops.projIx[(i, sn, j)]? = a at hl ⊢
  generalize cs.loops.projIx[(i, sn', j)]? = b at hl ⊢
  cases hl with
  | some h => cases h; exact Sim.pure hs rfl
  | none =>
    intro r s' hrun
    cases hrun
    have hsz : s.caches.loops.specs.size = cs.loops.specs.size := hs.loops.specs.size
    refine ⟨_, _, newSpecM_run _ _ _, hsz, ?_, .of_store rfl rfl⟩
    refine hs.setLoops ?_ ?_
    · exact { hs.loops with
        specs := DenSpec.push hs.loops.specs { hr with projs := hr.projs.append (.cons ⟨hn, rfl⟩ .nil) }
        projIx := hs.loops.projIx.insert DenKNK.fun (DenKNK.inj hs.state.wf) ⟨rfl, hn, rfl⟩ hsz }
    · rfl

end ConRon.Bridge.Core
