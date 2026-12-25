/-
# `ConRon.Bridge.Core.WhnfCoreLoop` — the head-normalisation loop

The loop reads the memo at every step and stores the whole chain at its end, in both modes'
tables; the two sides store the chain's keys in opposite orders, all with the chain's one answer
(`insertMany`).
-/
module

public import ConRon.Bridge.Core.WhnfCore
import ConRon.Bridge.Core.Memos
import ConRon.Bridge.Core.Memo

public section

namespace ConRon.Bridge.Core

set_option autoImplicit false

open ConLeche ConRon.Arena ConRon.Bridge

variable {env : Env} {fe : IFEnv} {s : AState} {cs : Cached.CState} {r : CoreFnsA}
  {rc : Cached.CoreFnsC} {mode : CheckMode} {eager : Bool}

/-! ## The chain's keys -/

/-- con-leche: none — two lists of keys, in step up to order. -/
structure KeysRel (st : EStore) (ks : Array EIdx) (es : List Expr) : Prop where
  fwd : ∀ i ∈ ks, ∃ e ∈ es, DenE st i e
  bwd : ∀ e ∈ es, ∃ i ∈ ks, DenE st i e

theorem KeysRel.empty {st : EStore} : KeysRel st #[] [] := ⟨by simp, by simp⟩

theorem KeysRel.mono {st st' : EStore} {ks : Array EIdx} {es : List Expr}
    (h : KeysRel st ks es) (hx : Ext st st') : KeysRel st' ks es :=
  ⟨fun i hi => let ⟨e, h1, h2⟩ := h.fwd i hi; ⟨e, h1, hx.expr _ _ h2⟩,
    fun e he => let ⟨i, h1, h2⟩ := h.bwd e he; ⟨i, h1, hx.expr _ _ h2⟩⟩

theorem KeysRel.push {st : EStore} {ks : Array EIdx} {es : List Expr} (h : KeysRel st ks es)
    {i : EIdx} {e : Expr} (hi : DenE st i e) (b : Bool) :
    KeysRel st (Arena.pushKey b i ks) (Cached.pushKey b e es) := by
  cases b with
  | false => exact h
  | true =>
    constructor
    · intro k hk
      simp only [Arena.pushKey, ite_true, Array.mem_push] at hk
      rcases hk with hk | rfl
      · obtain ⟨e', h1, h2⟩ := h.fwd k hk
        exact ⟨e', by simp [Cached.pushKey, h1], h2⟩
      · exact ⟨e, by simp [Cached.pushKey], hi⟩
    · intro e' he
      simp only [Cached.pushKey, ite_true, List.mem_cons] at he
      rcases he with rfl | he
      · exact ⟨i, by simp [Arena.pushKey], hi⟩
      · obtain ⟨k, h1, h2⟩ := h.bwd e' he
        exact ⟨k, by simp [Arena.pushKey, h1], h2⟩

theorem KeysRel.isEmpty {st : EStore} {ks : Array EIdx} {es : List Expr} (h : KeysRel st ks es) :
    es.isEmpty = decide (ks.size = 0) := by
  cases es with
  | nil =>
    have : ks.size = 0 := by
      rcases Nat.eq_zero_or_pos ks.size with h0 | h0
      · exact h0
      · obtain ⟨_, h1, _⟩ := h.fwd ks[0] (Array.getElem_mem h0); cases h1
    simp [this]
  | cons e es =>
    obtain ⟨i, h1, _⟩ := h.bwd e (by simp)
    have : ks.size ≠ 0 := by
      intro h0; rw [Array.size_eq_zero_iff] at h0; subst h0; simp at h1
    simp [this]

/-- con-leche: none — a chain's keys all mapped to its answer: the lookup after
the fold. -/
theorem foldl_insert_getElem? {K V : Type} [BEq K] [LawfulBEq K] [Hashable K] [LawfulHashable K]
    (v : V) (k : K) : ∀ (ks : List K) (m : Std.HashMap K V),
      (ks.foldl (fun m k => m.insert k v) m)[k]? = if ks.contains k then some v else m[k]? := by
  intro ks
  induction ks with
  | nil => intro m; simp
  | cons a as ih =>
    intro m
    rw [List.foldl_cons, ih, Std.HashMap.getElem?_insert, List.contains_cons]
    have hs : (a == k) = (k == a) := by
      rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]; exact eq_comm
    rw [hs]
    cases as.contains k <;> cases k == a <;> rfl

/-- con-leche: none — **the chain's store, in any order**: every key of the two
key sets mapped to the one answer. -/
theorem insertMany {st : EStore} (hwf : StoreWF st) {t t' : Std.HashMap EIdx EIdx}
    {c c' : Std.HashMap Expr Expr} (h : TblRel (DenE st) (DenE st) t c)
    {ks : Array EIdx} {es : List Expr} (hk : KeysRel st ks es) {r : EIdx} {v : Expr}
    (hr : DenE st r v)
    (ht : ∀ i, t'[i]? = if ks.toList.contains i then some r else t[i]?)
    (hc : ∀ e, c'[e]? = if es.contains e then some v else c[e]?) :
    TblRel (DenE st) (DenE st) t' c' where
  fwd i x hx := by
    rw [ht] at hx
    split at hx
    · rename_i hi
      cases hx
      obtain ⟨e, he, hd⟩ := hk.fwd i (by simpa using hi)
      exact ⟨e, v, hd, hr, by rw [hc, ite_eq_left (by simpa using he)]⟩
    · rename_i hi
      obtain ⟨e, w, h1, h2, h3⟩ := h.fwd i x hx
      refine ⟨e, w, h1, h2, ?_⟩
      rw [hc, ite_eq_right, h3]
      intro he
      obtain ⟨j, hj, hd⟩ := hk.bwd e (by simpa using he)
      obtain rfl := DenE.inj hwf _ _ _ h1 hd
      exact hi (by simpa using hj)
  bwd e w hw := by
    rw [hc] at hw
    split at hw
    · rename_i he
      obtain ⟨i, hi, hd⟩ := hk.bwd e (by simpa using he)
      exact ⟨i, r, hd, by rw [ht, ite_eq_left (by simpa using hi)]⟩
    · rename_i he
      obtain ⟨i, x, h1, h2⟩ := h.bwd e w hw
      refine ⟨i, x, h1, ?_⟩
      rw [ht, ite_eq_right, h2]
      intro hi
      obtain ⟨e', he', hd⟩ := hk.fwd i (by simpa using hi)
      obtain rfl := DenE.fun _ _ _ h1 hd
      exact he (by simpa using he')

/-- con-leche: ConLeche/Cached/CoreC.lean:357-367 storeChain — the twin's full
keys, as a fold. -/
theorem whnfCoreStoreKeys_run (ks : Array EIdx) (v : EIdx) : ∀ (n i : Nat) (s : AState),
    ks.size - i = n →
    whnfCoreStoreKeys ks i v s = .ok ((), { s with caches := { s.caches with
      whnfCoreC := (ks.toList.drop i).foldl (fun m k => m.insert k v) s.caches.whnfCoreC } }) := by
  intro n
  induction n with
  | zero =>
    intro i s hn
    rw [whnfCoreStoreKeys, dite_eq_right (by omega), List.drop_eq_nil_of_le (by simp; omega)]
    rfl
  | succ n ih =>
    intro i s hn
    have hi : i < ks.size := by omega
    rw [whnfCoreStoreKeys, dite_eq_left hi, List.drop_eq_getElem_cons (by simpa using hi)]
    show whnfCoreStoreKeys ks (i + 1) v _ = _
    rw [ih (i + 1) _ (by omega)]
    rfl

/-- con-leche: ConLeche/Cached/CoreC.lean:357-367 storeChain — the twin's cheap
keys, as a fold. -/
theorem whnfCoreStoreCheapKeys_run (ks : Array EIdx) (v : EIdx) : ∀ (n i : Nat) (s : AState),
    ks.size - i = n →
    whnfCoreStoreCheapKeys ks i v s = .ok ((), { s with caches := { s.caches with
      whnfCoreCheapC :=
        (ks.toList.drop i).foldl (fun m k => m.insert k v) s.caches.whnfCoreCheapC } }) := by
  intro n
  induction n with
  | zero =>
    intro i s hn
    rw [whnfCoreStoreCheapKeys, dite_eq_right (by omega), List.drop_eq_nil_of_le (by simp; omega)]
    rfl
  | succ n ih =>
    intro i s hn
    have hi : i < ks.size := by omega
    rw [whnfCoreStoreCheapKeys, dite_eq_left hi, List.drop_eq_getElem_cons (by simpa using hi)]
    show whnfCoreStoreCheapKeys ks (i + 1) v _ = _
    rw [ih (i + 1) _ (by omega)]
    rfl

/-- con-leche: ConLeche/Cached/CoreC.lean:403-414 storeChain — a chain with keys. -/
theorem storePlain_sim (hs : CRel env fe s cs) {ks kc : Array EIdx} {es ec : List Expr}
    (hk : KeysRel s.store ks es) (hkc : KeysRel s.store kc ec) {r : EIdx} {v : Expr}
    (hr : DenE s.store r v) :
    Sim env fe EqV s cs (do whnfCoreStoreKeys ks 0 r; whnfCoreStoreCheapKeys kc 0 r)
      (modify fun st => Cached.storeChain st es ec v) := by
  intro x s' hx
  simp only [bind, StateT.bind, Except.bind, whnfCoreStoreKeys_run ks r _ 0 s rfl,
    whnfCoreStoreCheapKeys_run kc r _ 0 _ rfl, List.drop_zero] at hx
  cases hx
  refine ⟨(), _, rfl, rfl, hs.setModes rfl rfl { hs.plain with whnfCore := ?_, whnfCoreCheap := ?_ }
    hs.eager rfl hs.stored hs.eagerStored, .of_store rfl rfl⟩
  · exact insertMany hs.state.wf hs.plain.whnfCore hk hr
      (fun i => foldl_insert_getElem? _ _ _ _) (fun e => foldl_insert_getElem? _ _ _ _)
  · exact insertMany hs.state.wf hs.plain.whnfCoreCheap hkc hr
      (fun i => foldl_insert_getElem? _ _ _ _) (fun e => foldl_insert_getElem? _ _ _ _)

/-- con-leche: ConLeche/Cached/CoreC.lean:448-458 storeChainI — **a finished chain
stored on both sides**. -/
@[sim] theorem storeChain_sim (hs : CRel env fe s cs) {cheap : Bool} {at' : Cached.CoreAt}
    (hc : at'.isCheap = cheap) (hl : at'.inLoops = false) {ks kc : Array EIdx} {es ec : List Expr}
    (hk : KeysRel s.store ks es)
    (hkc : KeysRel s.store kc ec) {r : EIdx} {v : Expr} (hr : DenE s.store r v) :
    Sim env fe EqV s cs (whnfCoreStoreChain cheap ks kc r) (Cached.storeChainI at' es ec v) := by
  rw [whnfCoreStoreChain, Cached.storeChainI, hk.isEmpty, hc]
  cases cheap with
  | true => exact Sim.pure hs rfl
  | false =>
    by_cases h0 : ks.size = 0
    · simp only [h0]; exact Sim.pure hs rfl
    · simp only [h0, Bool.false_eq_true, ite_false, decide_false, Bool.or_self]
      refine Sim.con (isHotM_cn hs hl) fun cs₁ hs => ?_
      simp only [Bool.false_eq_true, ite_false]
      exact storePlain_sim hs hk hkc hr

/-! ## The loop -/

section Policy
variable {st : EStore}

@[simrel] theorem stuckTag_rel (hs : CRel env fe s cs) {i : EIdx} {e : Expr} (hi : DenE s.store i e) :
    EqV s.store (whnfCoreStuckTag i) (Cached.whnfCoreEasy e) := by
  simp only [whnfCoreStuckTag, hi.tag hs, EqV]; cases e <;> rfl

theorem key_eq (hs : CRel env fe s cs) {h i : EIdx} {hd e : Expr} (hh : DenE s.store h hd)
    (hi : DenE s.store i e) : whnfCoreKey h i = Cached.whnfCoreKeyC hd e ∧
      whnfCoreCheapSafe h i = Cached.whnfCoreCheapSafeC hd e := by
  simp only [whnfCoreKey, whnfCoreCheapSafe, isStuckHead, hh.tag hs, hi.tag hs]
  constructor <;> cases e <;> first | rfl | (cases hd <;> rfl)

@[simrel] theorem storesDone_rel (hs : CRel env fe s cs) {i j : EIdx} {e v : Expr} (key : Bool)
    (hi : DenE s.store i e) (hj : DenE s.store j v) :
    EqV s.store (whnfCoreStoresDone key i j) (Cached.whnfCoreStoresDone key e v) := by
  have hb : (j == i) = (v == e) := by
    rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]; exact DenE.eq_iff hs hj hi
  simp only [EqV, whnfCoreStoresDone, Cached.whnfCoreStoresDone, hi.tag hs, hb]
  cases e <;> cases key <;> rfl

attribute [simrel] KeysRel.empty
instance : RelMono KeysRel := ⟨fun hx h => h.mono hx⟩

@[simrel] theorem pushKey_rel {ks : Array EIdx} {es : List Expr} (h : KeysRel st ks es)
    {i : EIdx} {e : Expr} (hi : DenE st i e) {b b' : Bool} (hb : EqV st b b') :
    KeysRel st (Arena.pushKey b i ks) (Cached.pushKey b' e es) := hb ▸ h.push hi b

@[simrel] theorem pushCheapKey_rel {ks : Array EIdx} {es : List Expr} (h : KeysRel st ks es)
    {i : EIdx} {e : Expr} (hi : DenE st i e) (safe : Bool) {b b' : Bool} (hb : EqV st b b') :
    KeysRel st (Arena.pushCheapKey safe b i ks) (Cached.pushCheapKey safe b' e es) := by
  cases safe with
  | true => exact pushKey_rel h hi hb
  | false => exact .empty

end Policy

/-- con-leche: ConLeche/Cached/CoreC.lean:460-468 whnfCoreLookupI — the loop's lookup. -/
@[sim] theorem lookupAt_sim (hs : CRel env fe s cs) (key : Bool) {cheap : Bool} {at' : Cached.CoreAt}
    (hc : at'.isCheap = cheap) (hl : at'.inLoops = false) {i : EIdx} {e : Expr}
    (hi : DenE s.store i e) :
    Sim env fe (OptRel DenE) s cs (whnfCoreLookupAt key cheap i)
      (if key = true then Cached.whnfCoreLookupI at' e else pure none) := by
  have h1 := hs.plain.whnfCoreCheap.look DenE.fun (DenE.inj hs.state.wf) hi
  have h2 := hs.plain.whnfCore.look DenE.fun (DenE.inj hs.state.wf) hi
  cases key with
  | false => exact Sim.pure hs .none
  | true =>
    unfold Cached.whnfCoreLookupI
    simp only [hc, hl, Bool.false_and, Bool.false_eq_true, ite_false, ite_true]
    cases cheap with
    | true => exact Sim.pure (dv := OptRel DenE) hs h1
    | false => exact Sim.pure (dv := OptRel DenE) hs h2

/-- con-leche: ConLeche/Cached/CoreC.lean:1643-1666 whnfCoreLoopI — **the
head-normalisation loop with its memo policy**. -/
theorem whnfCoreLoop_sim (hR : RulesOK env) (K : KnotRel env fe r rc)
    (d : Nat) {cheap : Bool} {at' : Cached.CoreAt} (hc : at'.isCheap = cheap)
    (hl : at'.inLoops = false) :
    ∀ n {s cs i e ks kc es ec}, CRel env fe s cs → DenE s.store i e → KeysRel s.store ks es →
      KeysRel s.store kc ec →
      Sim env fe DenE s cs (Arena.whnfCoreLoop mode r fe cheap d n i ks kc)
        (Cached.whnfCoreLoopI mode (mkFEnv env) rc at' d es ec e) := by
  intro n
  induction n with
  | zero => intros; exact Sim.fail
  | succ n ih =>
    intro s cs i e ks kc es ec hs hi hk hkc
    rw [Cached.whnfCoreLoopI.eq_def, Arena.whnfCoreLoop]
    have hstep := fun {s cs h e e'} hs hh he => @whnfCoreStep_sim env fe s cs r rc mode hR K hs d
      cheap at' hc hl h e e' hh he
    refine Sim.ite (by rw [show whnfCoreStuckTag i = _ from stuckTag_rel hs hi]) (fun _ _ => by sim)
      fun _ _ => ?_
    refine Sim.read (getAppFn_rd _ hs hi) fun h hh => ?_
    obtain ⟨hkey, hsafe⟩ := key_eq hs hh hi
    simp only [hkey, hsafe]
    cases cheap <;> simp only [hc, Bool.not_true, Bool.not_false, Bool.false_and, Bool.true_and,
      Bool.false_eq_true, ite_true, ite_false, pure_bind] <;> sim

end ConRon.Bridge.Core
