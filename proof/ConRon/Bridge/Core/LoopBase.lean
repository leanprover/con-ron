/-
# `ConRon.Bridge.Core.LoopBase` — the loops' tables and terms: the elementary steps

What `Arena/LoopSpec.lean` reads and writes, against con-leche's `Cached/LoopSpec.lean` and
`Cached/StateC.lean`: open terms, ranges of an argument vector, the constant of a specialised
recursor, the lookups and the inserts of each table.
-/
module

public import ConRon.Bridge.Core.Memos
public import ConRon.Bridge.Core.Reads
import ConRon.Bridge.Core.Memo
import ConRon.Bridge.ExprOps.Subst
import ConRon.Bridge.ExprOps.Spine
import ConRon.Bridge.ExprOps.Ranges
import ConRon.Bridge.Specs
import ConRon.Bridge.Pers
public import ConLeche.Verify.Cached.DiscC3

public section

namespace ConRon.Bridge.Core

set_option autoImplicit false

open ConLeche ConRon.Arena ConRon.Bridge

variable {env : Env} {fe : IFEnv} {s : AState} {cs : Cached.CState}

/-! ## Positions -/

theorem clampTo_eq_min (n m : Nat) : clampTo n m = min n m := by
  unfold clampTo; split <;> omega

@[sim_simp] theorem clampTo_lt (n m : Nat) : clampTo n m < m ↔ n < m := by
  rw [clampTo_eq_min]; omega

@[sim_simp] theorem eidxCopyUpto_clamp (xs : Array EIdx) (k i : Nat) (out : Array EIdx) :
    eidxCopyUpto xs (clampTo k xs.size) i out = eidxCopyUpto xs k i out := by
  apply Array.toList_inj.mp
  rw [ExprOps.eidxCopyUpto_toList, ExprOps.eidxCopyUpto_toList, clampTo_eq_min]
  congr 1
  rcases Nat.le_total k xs.size with h | h
  · rw [Nat.min_eq_left h]
  · rw [Nat.min_eq_right h, List.take_of_length_le (by simp),
      List.take_of_length_le (by simp; omega)]

@[sim_simp] theorem eidxCopyUpto_clamp' (xs : Array EIdx) (k i : Nat) (out : Array EIdx) :
    eidxCopyUpto xs k (clampTo i xs.size) out = eidxCopyUpto xs k i out := by
  apply Array.toList_inj.mp
  rw [ExprOps.eidxCopyUpto_toList, ExprOps.eidxCopyUpto_toList, clampTo_eq_min]
  congr 1
  rcases Nat.le_total i xs.size with h | h
  · rw [Nat.min_eq_left h]
  · rw [Nat.min_eq_right h, List.drop_eq_nil_of_le (by simp), List.drop_eq_nil_of_le (by simpa)]
    simp

/-- con-leche: none — a range of a vector, after another one. -/
theorem eidxCopyUpto_rel {st : EStore} {xs out : Array EIdx} {X : Array Expr} {O : List Expr}
    (hx : ArrRel DenE st xs X) (ho : ListRel DenE st out.toList O) (k i : Nat) :
    ListRel DenE st (eidxCopyUpto xs k i out).toList (O ++ (X.toList.drop i).take (k - i)) := by
  rw [ExprOps.eidxCopyUpto_toList]; exact ho.append ((hx.drop i).take (k - i))

/-- con-leche: none — `args[i:k]`. -/
@[simrel] theorem extract_rel {st : EStore} {xs : Array EIdx} {X : Array Expr}
    (hx : ArrRel DenE st xs X) (i k : Nat) :
    ArrRel DenE st (eidxCopyUpto xs k i #[]) (X.extract i k) := by
  have h := eidxCopyUpto_rel hx .nil k i
  unfold ArrRel
  rw [Array.toList_extract]
  simpa [List.extract_eq_take_drop] using h

attribute [sim] internBVar_sim
attribute [sim_simp] Cached.getAppArgsArr_toList Cached.getAppArgsArr_size Option.isSome_none
  Option.isSome_some
attribute [sim_simp] Cached.iotaNumArgs_eq_length Nat.zero_add List.size_toArray
attribute [sim_grind =] Cached.getAppArgsArr_size Array.length_toList

/-! ## Open terms -/

@[sim] theorem isOpen_sim (hs : CRel env fe s cs) {i : EIdx} {e : Expr} (h : DenE s.store i e) :
    Sim env fe EqV s cs (Arena.isOpen i) (pure (Cached.isOpen e)) := by
  intro r s' hr
  obtain ⟨b, s₁, h1, h2⟩ := ConRon.Bridge.AM.bind_ok hr
  cases h2
  obtain ⟨h3, h4, h5, _, h6⟩ := ExprOps.bvarB_run hs.state (by rw [h]; rfl) h1
  exact ⟨_, _, rfl, by rw [h6 _ h]; rfl,
    hs.mono ⟨by rw [h3]; exact hs.state.wf⟩ (by rw [h3]; exact .refl _) h4 h5, .of_store h3 h5⟩

theorem mentionsSpec_rd (hs : CRel env fe s cs) {i : EIdx} {e : Expr} (h : DenE s.store i e) :
    Rd s (Arena.mentionsSpec i) (fun b => b = Cached.mentionsSpec e) := by
  intro r s' hr
  cases hr
  refine ⟨rfl, ?_⟩
  rw [EStore.derived_exact hs.state.wf h]
  rfl

attribute [sim] mentionsSpec_rd

theorem anyOpen_sim {as : Array EIdx} {A : Array Expr} (n : Nat) :
    ∀ {i : Nat} {s cs}, as.size - i ≤ n → CRel env fe s cs → ArrRel DenE s.store as A →
      Sim env fe EqV s cs (Arena.anyOpen as i) (pure ((A.toList.drop i).any Cached.isOpen)) := by
  induction n with
  | zero =>
    intro i s cs hn hs ha
    have := ha.size
    unfold Arena.anyOpen
    rw [dite_eq_right (by omega), List.drop_eq_nil_of_le (by simp; omega)]
    exact Sim.pure hs rfl
  | succ n ih =>
    intro i s cs hn hs ha
    have hsz := ha.size
    unfold Arena.anyOpen
    by_cases hi : i < as.size
    · have hiA : i < A.size := by omega
      have h1 : DenE s.store as[i] A[i] := by
        have := ha.get (i := i) (by simpa using hi) default (.bvar 0)
        simpa [List.getD_eq_getElem?_getD, hi, hiA] using this
      rw [dite_eq_left hi, List.drop_eq_getElem_cons (by simpa using hiA), List.any_cons]
      simp only [Array.getElem_toList]
      sim
    · rw [dite_eq_right hi, List.drop_eq_nil_of_le (by simp; omega)]
      exact Sim.pure hs rfl

@[sim] theorem anyOpen_sim' (hs : CRel env fe s cs) {as : Array EIdx} {A : Array Expr}
    (ha : ArrRel DenE s.store as A) :
    Sim env fe EqV s cs (Arena.anyOpen as 0) (pure (A.any Cached.isOpen)) := by
  have h := anyOpen_sim _ (Nat.le_refl _) (i := 0) hs ha
  rwa [List.drop_zero, Array.any_toList] at h

/-! ## Nodes -/

@[sim] theorem internLetE_sim (hs : CRel env fe s cs) {t v b : EIdx} {t' v' b' : Expr}
    (ht : DenE s.store t t') (hv : DenE s.store v v') (hb : DenE s.store b b') :
    Sim env fe DenE s cs (internE (.letE t v b)) (pure (.letE t' v' b')) :=
  internE_sim hs (viewOK_letE (by rw [ht]; rfl) (by rw [hv]; rfl) (by rw [hb]; rfl)) fun _ hx => by
    simp only [denoteEView, show denoteE _ _ = _ from hx.expr _ _ ht,
      show denoteE _ _ = _ from hx.expr _ _ hv, show denoteE _ _ = _ from hx.expr _ _ hb, opt3]

attribute [sim_simp] Arena.internBVarE Arena.internFVarE Arena.internSortE Arena.internConstE
  Arena.internAppE Arena.internLetEE Arena.internLitE Arena.internProjE

/-! ## Substitution and application -/

@[sim] theorem mkAppNFrom_sim (hs : CRel env fe s cs) {f : EIdx} {f' : Expr} {as : Array EIdx}
    {A : Array Expr} (hf : DenE s.store f f') (ha : ArrRel DenE s.store as A) (i : Nat) :
    Sim env fe DenE s cs (mkAppNFrom f as i) (pure (Expr.mkAppN f' (A.toList.drop i))) :=
  .of_triple (ExprOps.mkAppNFrom_spec _ s f as i rfl hs.state (by rw [hf]; rfl)
      (by rw [denEs_iff.mp (ha.drop i)]; rfl)) hs
    fun _ _ ⟨h1, h2, _, h4, h5, h6⟩ => ⟨h1, h2, h4, h5, by
      exact h6 _ _ hf (denEs_iff.mp (ha.drop i))⟩

@[sim] theorem instantiateRevRange_sim (hs : CRel env fe s cs) {e : EIdx} {e' : Expr}
    {as : Array EIdx} {A : Array Expr} (he : DenE s.store e e') (ha : ArrRel DenE s.store as A)
    (a b : Nat) : Sim env fe DenE s cs (instantiateRevRange coreWalkFuel e as a b 0)
      (pure (Cached.instRevRangeAt false e' A a b)) :=
  .of_triple (ExprOps.instantiateRevRange_spec coreWalkFuel s e as a b 0
      (A.extract a b).toList.reverse hs.state
      (by
        rw [ExprOps.InstLVec, List.reverse_reverse]
        refine denEs_iff.mp ?_
        simpa using (ha.drop a).take (b - a))
      (by rw [he]; rfl)) hs
    fun _ _ ⟨h1, h2, h3, h4, _, h6⟩ => ⟨h1, h2, h3, h4, by
      show DenE _ _ (Expr.instantiateRevRange e' A a b)
      rw [Expr.instantiateRevRange_spec]; exact h6 _ he⟩

@[sim] theorem instantiateLiftFast_sim (hs : CRel env fe s cs) {e : EIdx} {e' : Expr}
    {vs : Array EIdx} {ws : List Expr} (he : DenE s.store e e')
    (hv : ListRel DenE s.store vs.toList ws.reverse) (d : Nat) :
    Sim env fe DenE s cs (instantiateLiftFast coreWalkFuel e vs d)
      (pure (e'.instantiateLift ws d)) :=
  .of_triple (ExprOps.instantiateLiftFast_spec coreWalkFuel s e vs d ws hs.state (denEs_iff.mp hv)
      (by rw [he]; rfl)) hs
    fun _ _ ⟨h1, h2, _, h4, h5, _, h7⟩ => ⟨h1, h2, h4, h5, h7 _ he⟩

theorem instRevRangeAt_clamp (opn : Bool) (t : EIdx) (as : Array EIdx) (a i : Nat) :
    Arena.instRevRangeAt opn t as a (clampTo i as.size) = Arena.instRevRangeAt opn t as a i := by
  unfold Arena.instRevRangeAt
  rw [eidxCopyUpto_clamp]
  split
  · rfl
  · unfold instantiateRevRange
    have : (if clampTo i as.size < as.size then clampTo i as.size else as.size) =
        if i < as.size then i else as.size := by
      rw [clampTo_eq_min]
      by_cases h : i < as.size
      · rw [Nat.min_eq_left (Nat.le_of_lt h)]
      · rw [Nat.min_eq_right (by omega), ite_eq_right h]; simp
    simp only [this]

attribute [sim_simp] instRevRangeAt_clamp

@[sim] theorem instRevRangeAt_sim (hs : CRel env fe s cs) (opn : Bool) {e : EIdx} {e' : Expr}
    {as : Array EIdx} {A : Array Expr} (he : DenE s.store e e') (ha : ArrRel DenE s.store as A)
    (a b : Nat) : Sim env fe DenE s cs (Arena.instRevRangeAt opn e as a b)
      (pure (Cached.instRevRangeAt opn e' A a b)) := by
  cases opn with
  | false => exact instantiateRevRange_sim hs he ha a b
  | true =>
    show Sim _ _ _ _ _ (instantiateLiftFast coreWalkFuel e (eidxCopyUpto as b a #[]) 0)
      (pure (Expr.instantiateLiftC e' (A.extract a b).toList.reverse))
    rw [Expr.instantiateLiftC_spec]
    exact instantiateLiftFast_sim hs he (by rw [List.reverse_reverse]; exact extract_rel ha a b) 0

theorem mkAppRange_sim {as : Array EIdx} {A : Array Expr} (j n : Nat) :
    ∀ {i : Nat} {f : EIdx} {f' : Expr} {s cs}, j - i ≤ n → CRel env fe s cs →
      DenE s.store f f' → ArrRel DenE s.store as A →
      Sim env fe DenE s cs (Arena.mkAppRange f as i j) (pure (Cached.mkAppRange f' A i j)) := by
  induction n with
  | zero =>
    intro i f f' s cs hn hs hf ha
    unfold Arena.mkAppRange Cached.mkAppRange
    rw [dite_eq_right (by omega), dite_eq_right (by omega)]
    exact Sim.pure hs hf
  | succ n ih =>
    intro i f f' s cs hn hs hf ha
    have hsz := ha.size
    unfold Arena.mkAppRange Cached.mkAppRange
    by_cases hi : i < j ∧ i < as.size
    · have hiA : i < A.size := by omega
      have h1 : DenE s.store as[i] A[i] := by
        have := ha.get (i := i) (by simpa using hi.2) default (.bvar 0)
        simpa [List.getD_eq_getElem?_getD, hi.2, hiA] using this
      rw [dite_eq_left hi, dite_eq_left ⟨hi.1, hiA⟩]
      sim
    · rw [dite_eq_right hi, dite_eq_right (by omega)]
      exact Sim.pure hs hf

@[sim] theorem mkAppRange_sim' (hs : CRel env fe s cs) {f : EIdx} {f' : Expr} {as : Array EIdx}
    {A : Array Expr} (hf : DenE s.store f f') (ha : ArrRel DenE s.store as A) (i j : Nat) :
    Sim env fe DenE s cs (Arena.mkAppRange f as i j) (pure (Cached.mkAppRange f' A i j)) :=
  mkAppRange_sim j _ (Nat.le_refl _) hs hf ha

@[sim_simp] theorem mkAppRange_clamp (f : EIdx) (as : Array EIdx) (i j : Nat) :
    Arena.mkAppRange f as i (clampTo j as.size) = Arena.mkAppRange f as i j := by
  generalize hn : j - i = n
  induction n generalizing i f with
  | zero =>
    unfold Arena.mkAppRange
    rw [dite_eq_right (by rw [clampTo_eq_min]; omega), dite_eq_right (by omega)]
  | succ n ih =>
    unfold Arena.mkAppRange
    by_cases h : i < j ∧ i < as.size
    · rw [dite_eq_left h, dite_eq_left ⟨by rw [clampTo_eq_min]; omega, h.2⟩]
      simp only [ih _ _ (show j - (i + 1) = n by omega)]
    · rw [dite_eq_right h, dite_eq_right (by rw [clampTo_eq_min]; omega)]

@[sim_simp] theorem mkAppRange_clamp' (f : EIdx) (as : Array EIdx) (i j : Nat) :
    Arena.mkAppRange f as (clampTo i as.size) j = Arena.mkAppRange f as i j := by
  by_cases h : i < as.size
  · rw [clampTo, ite_eq_left h]
  · rw [clampTo, ite_eq_right h]
    unfold Arena.mkAppRange
    rw [dite_eq_right (by omega), dite_eq_right (by omega)]

@[sim_simp] theorem mkAppNFrom_clamp (f : EIdx) (as : Array EIdx) (i : Nat) :
    mkAppNFrom f as (clampTo i as.size) = mkAppNFrom f as i := by
  by_cases h : i < as.size
  · rw [clampTo, ite_eq_left h]
  · rw [clampTo, ite_eq_right h]
    unfold mkAppNFrom
    rw [dite_eq_right (by omega), dite_eq_right (by omega)]

@[sim_simp] theorem mkAppRange_size (f : Expr) (A : Array Expr) (i : Nat) :
    Cached.mkAppRange f A i A.size = Expr.mkAppN f (A.toList.drop i) := by
  rw [Cached.mkAppRange_eq, List.take_of_length_le (by simp)]

@[sim_simp] theorem mkAppRange_length (f e : Expr) (i : Nat) :
    Cached.mkAppRange f (Cached.getAppArgsArr e) i e.getAppArgs.length =
      Expr.mkAppN f (e.getAppArgs.drop i) := by
  rw [← Cached.getAppArgsArr_size, mkAppRange_size, Cached.getAppArgsArr_toList]

@[simrel] theorem argsArr_rel {st : EStore} {as : List EIdx} {e : Expr}
    (h : ListRel DenE st as e.getAppArgs) : ArrRel DenE st as.toArray (Cached.getAppArgsArr e) := by
  unfold ArrRel; rw [Cached.getAppArgsArr_toList]; simpa using h

/-! ## The constants of the specialised recursors -/

theorem addWord_rd (a b : Nat) : Rd s (addWord a b) (fun r => r = a + b) := by
  intro r s' hr
  unfold addWord at hr
  split at hr
  · exact nomatch hr
  · cases hr; exact ⟨rfl, rfl⟩

attribute [sim] addWord_rd

/-- con-leche: ConLeche/Cached/LoopSpec.lean:65-69 specConst — **the constant of the specialised
recursor number `i`**, the same term on both sides. -/
@[sim] theorem specConst_sim (hs : CRel env fe s cs) (i : Nat) :
    Sim env fe DenE s cs (Arena.specConst i) (pure (Cached.specConst i)) := by
  unfold Arena.specConst Cached.specConst Cached.specBase Arena.specBase; sim

@[sim] theorem viewFVarIdx_rd (hs : CRel env fe s cs) {h : EIdx} {k : Nat} {t : Expr}
    (hd : DenE s.store h (.fvar k t)) : Rd s (viewFVarIdx h) (fun r => r = some k) := by
  intro r s' hr; cases hr
  refine ⟨rfl, ?_⟩
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (view_isSome_of_denote hd)
  have h1 := ViewRel.of_view hs hd hv
  cases h1 with
  | @fvar _ t' _ h1 =>
    have key : ∀ t : ETables, t.get h = some (.fvar k t') → t.getFVarIdx h = some k := by
      intro t h
      simp only [ETables.get] at h
      repeat' split at h
      all_goals grind [ETables.getFVarIdx, Option.map_eq_some_iff]
    simp only [EStore.view, EStore.viewFVarIdx, EStore.persGetFVarIdx] at hv ⊢
    repeat' split at hv
    all_goals simp_all

@[sim] theorem viewFVarTy_rd (hs : CRel env fe s cs) {h : EIdx} {k : Nat} {t : Expr}
    (hd : DenE s.store h (.fvar k t)) :
    Rd s (viewFVarTy h) (fun r => ∃ t', r = some t' ∧ DenE s.store t' t) := by
  intro r s' hr; cases hr
  refine ⟨rfl, ?_⟩
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (view_isSome_of_denote hd)
  have h1 := ViewRel.of_view hs hd hv
  cases h1 with
  | @fvar _ t' _ h1 =>
    refine ⟨t', ?_, h1⟩
    have key : ∀ t : ETables, t.get h = some (.fvar k t') → t.getFVarTy h = some t' := by
      intro t h
      simp only [ETables.get] at h
      repeat' split at h
      all_goals grind [ETables.getFVarTy, Option.map_eq_some_iff]
    simp only [EStore.view, EStore.viewFVarTy, EStore.persGetFVarTy] at hv ⊢
    repeat' split at hv
    all_goals simp_all

@[sim] theorem specNum?_sim (hs : CRel env fe s cs) {i : EIdx} {e : Expr} (h : DenE s.store i e) :
    Sim env fe EqV s cs (Arena.specNum? i) (pure (Cached.specNum? e)) := by
  have small : ∀ k t, k < 32768 → Cached.specNum? (.fvar k t) = none := by
    intro k t hk
    cases t with
    | fvar j t' =>
      show (if (k == j && decide (32768 ≤ k)) = true then some (k - 32768) else none) = none
      rw [decide_eq_false (by omega), Bool.and_false]; rfl
    | _ => rfl
  unfold Arena.specNum? Arena.specBase
  by_cases h' : ∃ k t, e = .fvar k t ∧ k < 32768
  · obtain ⟨k, t, rfl, hk⟩ := h'
    rw [small k t hk]
    sim
  · unfold Cached.specNum? Cached.specBase
    sim
    all_goals exact absurd ⟨_, _, rfl, ‹_›⟩ h'

/-! ## The tables, read -/

section Look

variable {K V K' V' : Type} [BEq K] [LawfulBEq K] [Hashable K] [LawfulHashable K]
  [BEq K'] [LawfulBEq K'] [Hashable K'] [LawfulHashable K']

/-- con-leche: none — two lookups in step, as `OptRel`. -/
theorem _root_.ConRon.Bridge.TblRel.lookV {dk : K → K' → Prop} {st : EStore}
    {dv : EStore → V → V' → Prop} {t : Std.HashMap K V} {c : Std.HashMap K' V'}
    (h : TblRel dk (dv st) t c) (hfun : ∀ a e e', dk a e → dk a e' → e = e')
    (hinj : ∀ a a' e, dk a e → dk a' e → a = a') {k : K} {k' : K'} (hk : dk k k') :
    OptRel dv st t[k]? c[k']? := by
  have := h.agree hfun hinj hk
  revert this
  cases t[k]? <;> cases c[k']? <;> intro h <;> cases h
  · exact .none
  · exact .some ‹_›

/-- con-leche: none — the same for a table without values. -/
theorem _root_.ConRon.Bridge.TblRel.lookS {dk : K → K' → Prop} {t : Std.HashMap K V}
    {c : Std.HashMap K' V'} (h : TblRel dk AnyV t c) (hfun : ∀ a e e', dk a e → dk a e' → e = e')
    (hinj : ∀ a a' e, dk a e → dk a' e → a = a') {k : K} {k' : K'} (hk : dk k k') :
    t[k]?.isSome = c.contains k' := by
  have := h.agree hfun hinj hk
  rw [Std.HashMap.contains_eq_isSome_getElem?]
  revert this
  cases t[k]? <;> cases c[k']? <;> intro h <;> cases h <;> rfl

end Look

theorem DenN.fun {st : EStore} : ∀ a e e', DenN st a e → DenN st a e' → e = e' :=
  fun _ _ _ h h' => Option.some.inj (h.symm.trans h')
theorem DenN.inj {st : EStore} (hwf : StoreWF st) : ∀ a a' e, DenN st a e → DenN st a' e → a = a' :=
  fun _ _ _ h h' => denoteN_injS hwf h h'
theorem DenEK.fun {st : EStore} : ∀ a e e', DenEK st a e → DenEK st a e' → e = e' :=
  fun _ _ _ h h' => Prod.ext (DenE.fun _ _ _ h.1 h'.1) (h.2.symm.trans h'.2)
theorem DenEK.inj {st : EStore} (hwf : StoreWF st) :
    ∀ a a' e, DenEK st a e → DenEK st a' e → a = a' :=
  fun _ _ _ h h' => Prod.ext (DenE.inj hwf _ _ _ h.1 h'.1) (h.2.trans h'.2.symm)
theorem DenKNK.fun {st : EStore} : ∀ a e e', DenKNK st a e → DenKNK st a e' → e = e' :=
  fun _ _ _ h h' => Prod.ext (h.1.symm.trans h'.1)
    (Prod.ext (DenN.fun _ _ _ h.2.1 h'.2.1) (h.2.2.symm.trans h'.2.2))
theorem DenKNK.inj {st : EStore} (hwf : StoreWF st) :
    ∀ a a' e, DenKNK st a e → DenKNK st a' e → a = a' :=
  fun _ _ _ h h' => Prod.ext (h.1.trans h'.1.symm)
    (Prod.ext (DenN.inj hwf _ _ _ h.2.1 h'.2.1) (h.2.2.trans h'.2.2.symm))
theorem DenKN.fun {st : EStore} : ∀ a e e', DenKN st a e → DenKN st a e' → e = e' :=
  fun _ _ _ h h' => Prod.ext (h.1.symm.trans h'.1) (DenN.fun _ _ _ h.2 h'.2)
theorem DenKN.inj {st : EStore} (hwf : StoreWF st) :
    ∀ a a' e, DenKN st a e → DenKN st a' e → a = a' :=
  fun _ _ _ h h' => Prod.ext (h.1.trans h'.1.symm) (DenN.inj hwf _ _ _ h.2 h'.2)
section Read

variable (hs : CRel env fe s cs) {i : EIdx} {e : Expr} {n : NIdx} {n' : ConLeche.Name} {a b : Nat}
include hs

@[simrel] theorem specs_rel (j : Nat) :
    OptRel DenSpec s.store s.caches.loops.specs[j]? cs.loops.specs[j]? := by
  have h := hs.loops.specs
  rw [← Array.getElem?_toList, ← Array.getElem?_toList]
  unfold ArrRel at h
  revert h
  generalize s.caches.loops.specs.toList = l; generalize cs.loops.specs.toList = l'
  intro h
  induction h generalizing j with
  | nil => simpa using OptRel.none
  | cons h1 _ ih => cases j with
    | zero => simpa using OptRel.some h1
    | succ j => simpa using ih j

@[simrel] theorem specIx_rel (h : DenE s.store i e) :
    OptRel EqV s.store s.caches.loops.specIx[(i, a)]? cs.loops.specIx[(e, a)]? :=
  hs.loops.specIx.lookV (dv := EqV) DenEK.fun (DenEK.inj hs.state.wf) ⟨h, rfl⟩

@[simrel] theorem projIx_rel (h : DenN s.store n n') :
    OptRel EqV s.store s.caches.loops.projIx[(a, n, b)]? cs.loops.projIx[(a, n', b)]? :=
  hs.loops.projIx.lookV (dv := EqV) DenKNK.fun (DenKNK.inj hs.state.wf) ⟨rfl, h, rfl⟩

@[simrel] theorem ruleC_rel (h : DenN s.store n n') :
    OptRel DenE s.store s.caches.loops.ruleC[(a, n, b)]? cs.loops.ruleC[(a, n', b)]? :=
  hs.loops.ruleC.lookV DenKNK.fun (DenKNK.inj hs.state.wf) ⟨rfl, h, rfl⟩

@[simrel] theorem markIx_rel (h : DenE s.store i e) :
    OptRel EqV s.store s.caches.loops.markIx[(i, a)]? cs.loops.markIx[(e, a)]? :=
  hs.loops.markIx.lookV (dv := EqV) DenEK.fun (DenEK.inj hs.state.wf) ⟨h, rfl⟩

@[simrel] theorem markC_rel (h : DenE s.store i e) :
    OptRel DenE s.store s.caches.loops.markC[i]? cs.loops.markC[e]? :=
  hs.loops.markC.lookV DenE.fun (DenE.inj hs.state.wf) h

@[simrel] theorem hyps_rel (h : DenE s.store i e) :
    OptRel DenN s.store s.caches.loops.hyps[i]? cs.loops.hyps[e]? :=
  hs.loops.hyps.lookV DenE.fun (DenE.inj hs.state.wf) h

@[simrel] theorem fired_rel (h : DenN s.store n n') :
    EqV s.store s.caches.loops.fired[(a, n)]?.isSome (cs.loops.fired.contains (a, n')) :=
  hs.loops.fired.lookS DenKN.fun (DenKN.inj hs.state.wf) ⟨rfl, h⟩

@[simrel] theorem coreC_rel (h : DenE s.store i e) :
    OptRel DenE s.store s.caches.loops.coreC[i]? cs.loops.coreC[e]? :=
  hs.loops.coreC.lookV DenE.fun (DenE.inj hs.state.wf) h

@[simrel] theorem loopWhnfC_rel (h : DenE s.store i e) :
    OptRel DenE s.store s.caches.loops.whnfC[i]? cs.loops.whnfC[e]? :=
  hs.loops.whnfC.lookV DenE.fun (DenE.inj hs.state.wf) h

@[simrel] theorem openCoreC_rel (h : DenE s.store i e) :
    OptRel DenE s.store s.caches.loops.openCoreC[i]? cs.loops.openCoreC[e]? :=
  hs.loops.openCoreC.lookV DenE.fun (DenE.inj hs.state.wf) h

@[simrel] theorem openWhnfC_rel (h : DenE s.store i e) :
    OptRel DenE s.store s.caches.loops.openWhnfC[i]? cs.loops.openWhnfC[e]? :=
  hs.loops.openWhnfC.lookV DenE.fun (DenE.inj hs.state.wf) h

@[simrel] theorem outC_rel (h : DenE s.store i e) :
    OptRel (OptRel DenE) s.store s.caches.loops.outC[i]? cs.loops.outC[e]? :=
  hs.loops.outC.lookV DenE.fun (DenE.inj hs.state.wf) h

@[simrel] theorem inC_rel (h : DenE s.store i e) :
    OptRel DenE s.store s.caches.loops.inC[i]? cs.loops.inC[e]? :=
  hs.loops.inC.lookV DenE.fun (DenE.inj hs.state.wf) h

end Read

/-! The twin's readers. -/

theorem Rd.look {α : Type} {m : AM α} {a : α} (h : m s = .ok (a, s)) : Rd s m (fun r => r = a) := by
  intro r s' hr; rw [h] at hr; cases hr; exact ⟨rfl, rfl⟩

@[sim] theorem specAt_rd (i : Nat) :
    Rd s (specAt i) (fun r => r = s.caches.loops.specs[i]?) := .look rfl
@[sim] theorem specIxProbe_rd (k : EIdx × Nat) :
    Rd s (specIxProbe k) (fun r => r = s.caches.loops.specIx[k]?) := .look rfl
@[sim] theorem projIxProbe_rd (k : Nat × NIdx × Nat) :
    Rd s (projIxProbe k) (fun r => r = s.caches.loops.projIx[k]?) := .look rfl
@[sim] theorem ruleCProbe_rd (k : Nat × NIdx × Nat) :
    Rd s (ruleCProbe k) (fun r => r = s.caches.loops.ruleC[k]?) := .look rfl
@[sim] theorem markIxProbe_rd (k : EIdx × Nat) :
    Rd s (markIxProbe k) (fun r => r = s.caches.loops.markIx[k]?) := .look rfl
@[sim] theorem markCProbe_rd (i : EIdx) :
    Rd s (markCProbe i) (fun r => r = s.caches.loops.markC[i]?) := .look rfl
@[sim] theorem inCProbe_rd (i : EIdx) :
    Rd s (inCProbe i) (fun r => r = s.caches.loops.inC[i]?) := .look rfl
@[sim] theorem hypCtor_rd (i : EIdx) :
    Rd s (hypCtor i) (fun r => r = s.caches.loops.hyps[i]?) := .look rfl
@[sim] theorem hasFired_rd (i : Nat) (n : NIdx) :
    Rd s (hasFired i n) (fun r => r = s.caches.loops.fired[(i, n)]?.isSome) := .look rfl
@[sim] theorem coreCProbe_rd (i : EIdx) :
    Rd s (coreCProbe i) (fun r => r = s.caches.loops.coreC[i]?) := .look rfl
@[sim] theorem loopWhnfCProbe_rd (i : EIdx) :
    Rd s (loopWhnfCProbe i) (fun r => r = s.caches.loops.whnfC[i]?) := .look rfl
@[sim] theorem openCoreCProbe_rd (i : EIdx) :
    Rd s (openCoreCProbe i) (fun r => r = s.caches.loops.openCoreC[i]?) := .look rfl
@[sim] theorem openWhnfCProbe_rd (i : EIdx) :
    Rd s (openWhnfCProbe i) (fun r => r = s.caches.loops.openWhnfC[i]?) := .look rfl
@[sim] theorem outCProbe_rd (i : EIdx) :
    Rd s (outCProbe i) (fun r => r = s.caches.loops.outC[i]?) := .look rfl

theorem hasSpecs_eq (hs : CRel env fe s cs) :
    (s.caches.loops.specs.size != 0) = !cs.loops.specs.isEmpty := by
  rw [ArrRel.size hs.loops.specs]
  cases h : cs.loops.specs.isEmpty with
  | true => rw [Array.isEmpty_iff.mp h]; rfl
  | false =>
    have : cs.loops.specs.size ≠ 0 := by
      intro h0; rw [Array.eq_empty_of_size_eq_zero h0] at h; exact nomatch h
    simpa using this

@[sim] theorem hasSpecs_sim (hs : CRel env fe s cs) :
    Sim env fe EqV s cs Arena.hasSpecs Cached.hasSpecsM := by
  intro r s' hr; cases hr
  exact ⟨_, _, rfl, hasSpecs_eq hs, hs, .refl _⟩

@[sim] theorem hasHyps_rd (hs : CRel env fe s cs) :
    Rd s Arena.hasHyps (fun r => r = !cs.loops.hyps.isEmpty) := by
  intro r s' hr; cases hr; exact ⟨rfl, hs.loops.hasHyps⟩

/-! ## The tables, written -/

section Write

variable (hs : CRel env fe s cs) {i j : EIdx} {e f : Expr} {n : NIdx} {n' : ConLeche.Name} {a b : Nat}
include hs

/-- con-leche: none — one table of the loops changed on both sides. -/
theorem setLoops_sim {l' : ILoopState} {g : Cached.LoopState → Cached.LoopState} {m : AM Unit}
    (hm : m s = .ok ((), { s with caches := { s.caches with loops := l' } }))
    (hl : LoopRel s.store l' (g cs.loops)) (he : (g cs.loops).enabled = cs.loops.enabled) :
    Sim env fe EqV s cs m (Cached.modifyLoops g) := by
  intro r s' hr
  rw [hm] at hr; cases hr
  exact ⟨(), _, rfl, rfl, hs.setLoops hl he,
    .of_store rfl rfl⟩

@[sim] theorem ruleCSet_sim (h : DenN s.store n n') (hv : DenE s.store i e) :
    Sim env fe EqV s cs (ruleCSet (a, n, b) i)
      (Cached.modifyLoops fun l => { l with ruleC := l.ruleC.insert (a, n', b) e }) :=
  setLoops_sim hs rfl { hs.loops with
    ruleC := hs.loops.ruleC.insert DenKNK.fun (DenKNK.inj hs.state.wf) ⟨rfl, h, rfl⟩ hv } rfl

@[sim] theorem specIxSet_sim (h : DenE s.store i e) :
    Sim env fe EqV s cs (specIxSet (i, a) b)
      (Cached.modifyLoops fun l => { l with specIx := l.specIx.insert (e, a) b }) :=
  setLoops_sim hs rfl { hs.loops with
    specIx := hs.loops.specIx.insert DenEK.fun (DenEK.inj hs.state.wf) ⟨h, rfl⟩ rfl } rfl

@[sim] theorem markCSet_sim (h : DenE s.store i e) (hv : DenE s.store j f) :
    Sim env fe EqV s cs (markCSet i j)
      (Cached.modifyLoops fun l => { l with markC := l.markC.insert e f }) :=
  setLoops_sim hs rfl { hs.loops with
    markC := hs.loops.markC.insert DenE.fun (DenE.inj hs.state.wf) h hv } rfl

/-- con-leche: ConLeche/Cached/LoopSpec.lean:667-672 markStoredM — the memo of the walk is dropped; con-leche
asks first whether it has an entry. -/
theorem markCClear_sim : Sim env fe EqV s cs markCClear (do
    unless (← get).loops.markC.isEmpty do Cached.modifyLoops fun l => { l with markC := {} }) := by
  have hl : LoopRel s.store { s.caches.loops with markC := ∅ } { cs.loops with markC := {} } :=
    { hs.loops with markC := .empty }
  refine Sim.conGet ?_
  cases hem : cs.loops.markC.isEmpty with
  | false => exact setLoops_sim hs (g := fun l => { l with markC := {} }) rfl hl rfl
  | true =>
    intro r s' hr
    cases hr
    refine ⟨(), cs, rfl, rfl, hs.setLoops (c := cs.loops) ?_ rfl, .of_store rfl rfl⟩
    have h0 : TblRel (DenE s.store) (DenE s.store) ∅ cs.loops.markC := TblRel.empty.congr fun e => by
      rw [Std.HashMap.getElem?_empty]; exact Std.HashMap.getElem?_of_isEmpty hem
    exact { hs.loops with markC := h0 }

@[sim] theorem hypsSet_sim (h : DenE s.store i e) (hn : DenN s.store n n') :
    Sim env fe EqV s cs (hypsSet i n)
      (Cached.modifyLoops fun l => { l with hyps := l.hyps.insert e n' }) :=
  setLoops_sim hs rfl { hs.loops with
    hyps := hs.loops.hyps.insert DenE.fun (DenE.inj hs.state.wf) h hn
    hasHyps := by simp } rfl

/-- con-leche: ConLeche/Cached/LoopSpec.lean:399-401 markFiredM -/
@[sim] theorem markFired_sim (h : DenN s.store n n') :
    Sim env fe EqV s cs (markFired a n) (Cached.markFiredM a n') :=
  setLoops_sim hs rfl { hs.loops with
    fired := hs.loops.fired.insert DenKN.fun (DenKN.inj hs.state.wf) ⟨rfl, h⟩ trivial } rfl

end Write

/-! ## The induction hypotheses -/

/-- con-leche: ConLeche/Cached/LoopSpec.lean:467-473 markHypM -/
@[sim] theorem markHyp_sim (hs : CRel env fe s cs) {c j : NIdx} {c' j' : ConLeche.Name} {a : EIdx}
    {a' : Expr} (hc : DenN s.store c c') (hj : DenN s.store j j') (ha : DenE s.store a a') :
    Sim env fe EqV s cs (Arena.markHyp c j a) (Cached.markHypM c' j' a') := by
  unfold Arena.markHyp Cached.markHypM; sim

theorem markHypsGo_sim {c j : NIdx} {c' j' : ConLeche.Name} (n : Nat) :
    ∀ {i : EIdx} {e : Expr} {s cs}, CRel env fe s cs → DenN s.store c c' → DenN s.store j j' →
      DenE s.store i e →
      Sim env fe EqV s cs (Arena.markHypsGo c j n i) (Cached.markHypsGo c' j' e) := by
  induction n with
  | zero => intros; exact Sim.fail
  | succ n ih =>
    intro i e s cs hs hc hj hi
    unfold Arena.markHypsGo
    cases e <;> (unfold Cached.markHypsGo; sim)

/-- con-leche: ConLeche/Cached/LoopSpec.lean:480-483 markHypsM — the flag is the run's constant
here. -/
@[sim] theorem markHyps_sim (hs : CRel env fe s cs) {c j : NIdx} {c' j' : ConLeche.Name} {i : EIdx}
    {e : Expr} (hc : DenN s.store c c') (hj : DenN s.store j j') (hi : DenE s.store i e) :
    Sim env fe EqV s cs (Arena.markHyps c j i) (Cached.markHypsM c' j' e) := by
  show Sim _ _ _ _ _ (if s.pins.loopPartialEval then _ else _)
    (if cs.loops.enabled then _ else _)
  rw [hs.flag]
  split
  · exact markHypsGo_sim _ hs hc hj hi
  · exact Sim.pure hs rfl

end ConRon.Bridge.Core
