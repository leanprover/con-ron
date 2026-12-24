/-
# `ConRon.Bridge.Core.Infer` — the two inference bodies

Both grades of con-leche's `inferBodyI` by one statement: the twin's record read at the
grade (`CoreFnsA.ioView`) is the grade's `KnotAt`.
-/
module

public import ConRon.Bridge.Core.Proj
import ConRon.Bridge.ExprOps.Owed
import ConRon.Bridge.Specs
import ConRon.Bridge.SpecsL
import ConRon.Bridge.Core.Walks.FvarB
import ConRon.Bridge.Core.Walks.Guards
import ConLeche.Verify.Cached.OpsC

public section

namespace ConRon.Bridge.Core

set_option autoImplicit false

open ConLeche ConRon.Arena ConRon.Bridge

variable {n : Nat} {env : Env} {fe : IFEnv} {s : AState} {cs : Cached.CState} {r : CoreFnsA}
  {rc : Cached.CoreFnsC} {mode : CheckMode} {io : Bool}

/-! ## Leaves -/

@[sim] theorem ensureSort_sim (K : KnotAt env fe io r rc) (hs : CRel env fe s cs) (d : Nat)
    {a : EIdx} {a' : Expr} (ha : DenE s.store a a') :
    Sim env fe DenL s cs (Arena.ensureSort r fe d a) (Cached.ensureSortI rc d a') := by
  unfold Arena.ensureSort Cached.ensureSortI; sim

@[sim] theorem isEagerReduce_sim (hs : CRel env fe s cs) {a : EIdx} {a' : Expr}
    (ha : DenE s.store a a') :
    Sim env fe EqV s cs (Arena.isEagerReduce a) (pure a'.isEagerReduce) := by
  unfold Arena.isEagerReduce Expr.isEagerReduce; sim

@[sim] theorem defeqArg_sim (K : KnotAt env fe io r rc) (hs : CRel env fe s cs) (d : Nat)
    {a b c : EIdx} {a' b' c' : Expr} (ha : DenE s.store a a') (hb : DenE s.store b b')
    (hc : DenE s.store c c') :
    Sim env fe EqV s cs (Arena.defeqArg r d a b c) (Cached.defeqArgI rc d a' b' c') := by
  unfold Arena.defeqArg Cached.defeqArgI; sim

/-! ## The application spine -/

theorem drop_rel {st : EStore} {as : Array EIdx} {as' : List Expr} {i : Nat}
    (h : ListRel DenE st (as.toList.drop i) as') (hi : i < as.size) :
    ∃ a l, as' = a :: l ∧ DenE st as[i] a ∧ ListRel DenE st (as.toList.drop (i + 1)) l := by
  rw [List.drop_eq_getElem_cons (by simpa using hi)] at h
  cases h with | cons h1 h2 => exact ⟨_, _, rfl, by simpa using h1, h2⟩

theorem drop_nil {st : EStore} {as : Array EIdx} {as' : List Expr} {i : Nat}
    (h : ListRel DenE st (as.toList.drop i) as') (hi : ¬ i < as.size) : as' = [] := by
  rw [List.drop_eq_nil_of_le (by simpa using hi)] at h; cases h; rfl

theorem inferSpine_aux (K : KnotAt env fe io r rc) (d : Nat) {args : Array EIdx} (n : Nat) :
    ∀ {i : Nat} {t : EIdx} {t' : Expr} {acc : Array EIdx} {acc' : Array Expr} {args' : List Expr}
      {s cs}, args.size - i = n → CRel env fe s cs → DenE s.store t t' → ArrRel DenE s.store acc acc' →
      ListRel DenE s.store (args.toList.drop i) args' →
      Sim env fe DenE s cs (Arena.inferSpine r fe d t acc args i)
        (Cached.inferSpineI rc io d t' acc' args') := by
  induction n with
  | zero =>
    intro i t t' acc acc' args' s cs hn hs ht ha hl
    cases drop_nil hl (by omega)
    unfold Arena.inferSpine Cached.inferSpineI
    rw [dite_eq_right (by omega)]; sim
  | succ n ih =>
    intro i t t' acc acc' args' s cs hn hs ht ha hl
    obtain ⟨a, l, rfl, h1, h2⟩ := drop_rel hl (by omega)
    unfold Arena.inferSpine Cached.inferSpineI
    rw [dite_eq_left (by omega)]
    have ih := @ih (i + 1)
    sim

@[sim] theorem inferSpine_sim (K : KnotAt env fe io r rc) (hs : CRel env fe s cs) (d : Nat)
    {args : Array EIdx} {t : EIdx} {t' : Expr} {acc : Array EIdx} {acc' : Array Expr}
    {args' : List Expr} (ht : DenE s.store t t') (ha : ArrRel DenE s.store acc acc')
    (hl : ListRel DenE s.store args.toList args') :
    Sim env fe DenE s cs (Arena.inferSpine r fe d t acc args 0) (Cached.inferSpineI rc io d t' acc' args') :=
  inferSpine_aux K d _ rfl hs ht ha hl

theorem inferSpineIO_aux (K : KnotAt env fe io r rc) (d : Nat) {args : Array EIdx} (n : Nat) :
    ∀ {i : Nat} {t : EIdx} {t' : Expr} {acc : Array EIdx} {acc' : Array Expr} {args' : List Expr}
      {s cs}, args.size - i = n → CRel env fe s cs → DenE s.store t t' → ArrRel DenE s.store acc acc' →
      ListRel DenE s.store (args.toList.drop i) args' →
      Sim env fe DenE s cs (Arena.inferSpineIO r fe d t acc args i)
        (Cached.inferSpineIOI rc d t' acc' args') := by
  induction n with
  | zero =>
    intro i t t' acc acc' args' s cs hn hs ht ha hl
    cases drop_nil hl (by omega)
    unfold Arena.inferSpineIO Cached.inferSpineIOI
    rw [dite_eq_right (by omega)]; sim
  | succ n ih =>
    intro i t t' acc acc' args' s cs hn hs ht ha hl
    obtain ⟨a, l, rfl, h1, h2⟩ := drop_rel hl (by omega)
    unfold Arena.inferSpineIO Cached.inferSpineIOI
    rw [dite_eq_left (by omega)]
    have ih := @ih (i + 1)
    sim

@[sim] theorem inferSpineIO_sim (K : KnotAt env fe io r rc) (hs : CRel env fe s cs) (d : Nat)
    {args : Array EIdx} {t : EIdx} {t' : Expr} {acc : Array EIdx} {acc' : Array Expr}
    {args' : List Expr} (ht : DenE s.store t t') (ha : ArrRel DenE s.store acc acc')
    (hl : ListRel DenE s.store args.toList args') :
    Sim env fe DenE s cs (Arena.inferSpineIO r fe d t acc args 0) (Cached.inferSpineIOI rc d t' acc' args') :=
  inferSpineIO_aux K d _ rfl hs ht ha hl

/-! ## The binder telescopes: the twin's stack is an array, con-leche's a list, innermost
first -/

/-- con-leche: none — the first `n` entries of the twin's stack, read backwards. -/
@[expose] def StackRel {α β : Type} (dv : EStore → α → β → Prop) (n : Nat) (st : EStore) (a : Array α)
    (l : List β) : Prop := ListRel dv st (a.toList.take n).reverse l

instance {α β : Type} {dv : EStore → α → β → Prop} [RelMono dv] {n : Nat} :
    RelMono (StackRel dv n) := ⟨fun hx h => RelMono.mono (dv := ListRel dv) hx h⟩

@[simrel] theorem StackRel.push {α β : Type} {dv : EStore → α → β → Prop} {st : EStore} {a : Array α}
    {l : List β} (h : StackRel dv a.size st a l) {x : α} {y : β} (hx : dv st x y) :
    StackRel dv (a.push x).size st (a.push x) (y :: l) := by
  unfold StackRel at *
  simp only [Array.toList_push, List.take_length, ← Array.length_toList] at h ⊢
  rw [List.reverse_append]
  exact .cons hx h

theorem StackRel.pop {α β : Type} [Inhabited α] {dv : EStore → α → β → Prop} {st : EStore}
    {a : Array α} {n : Nat} {l : List β} (h : StackRel dv (n + 1) st a l) (hn : n < a.size) :
    ∃ y l', l = y :: l' ∧ dv st a[n]! y ∧ StackRel dv n st a l' := by
  unfold StackRel at *
  rw [List.take_succ_eq_append_getElem (by simpa using hn), List.reverse_append] at h
  cases h with
  | cons h1 h2 => exact ⟨_, _, rfl, by rw [getElem!_pos a n hn]; simpa using h1, h2⟩

@[simrel] theorem StackRel.single {α β : Type} {dv : EStore → α → β → Prop} {st : EStore} {x : α}
    {y : β} (hx : dv st x y) : StackRel dv (#[x] : Array α).size st #[x] [y] := .cons hx .nil

@[sim_simp] theorem peelFuelM_eq : Cached.peelFuelM = pure Arena.peelFuel := rfl

@[sim] theorem inferLamsOut_sim (d : Nat) {stk : Array EIdx} (n : Nat) :
    ∀ {j : Nat} {l : List Expr} {cur : EIdx} {cur' : Expr} {s cs}, n ≤ stk.size → j = n - 1 →
      CRel env fe s cs → StackRel DenE n s.store stk l → DenE s.store cur cur' →
      Sim env fe DenE s cs (Arena.inferLamsOut d stk n cur) (Cached.inferLamsOutI d l j cur') := by
  induction n with
  | zero =>
    intro j l cur cur' s cs _ hj hs hl hc
    unfold StackRel at hl; simp only [List.take_zero, List.reverse_nil] at hl; cases hl
    unfold Arena.inferLamsOut Cached.inferLamsOutI; sim
  | succ n ih =>
    intro j l cur cur' s cs hn hj hs hl hc
    obtain ⟨y, l', rfl, h1, h2⟩ := hl.pop (by omega)
    rw [Nat.add_sub_cancel] at hj
    rw [hj]
    unfold Arena.inferLamsOut Cached.inferLamsOutI
    simp only [Nat.add_sub_cancel, Nat.add_eq_zero_iff, Nat.succ_ne_self, and_false, ite_false]
    have ih := fun {l cur cur' s cs} => @ih (n - 1) l cur cur' s cs (by omega) rfl
    sim

@[sim] theorem inferPisOut_sim {stk : Array LIdx} (n : Nat) :
    ∀ {l : List Level} {cur : LIdx} {cur' : Level} {s cs}, n ≤ stk.size →
      CRel env fe s cs → StackRel DenL n s.store stk l → DenL s.store cur cur' →
      Sim env fe DenL s cs (Arena.inferPisOut stk n cur) (Cached.inferPisOutI l cur') := by
  induction n with
  | zero =>
    intro l cur cur' s cs _ hs hl hc
    unfold StackRel at hl; simp only [List.take_zero, List.reverse_nil] at hl; cases hl
    unfold Arena.inferPisOut Cached.inferPisOutI; sim
  | succ n ih =>
    intro l cur cur' s cs hn hs hl hc
    obtain ⟨y, l', rfl, h1, h2⟩ := hl.pop (by omega)
    unfold Arena.inferPisOut Cached.inferPisOutI
    simp only [Nat.add_sub_cancel, Nat.add_eq_zero_iff, Nat.succ_ne_self, and_false, ite_false]
    have ih := fun {l cur cur' s cs} => @ih l cur cur' s cs (by omega)
    sim

@[sim] theorem inferLamsLeaf_sim (K : KnotAt env fe io r rc) (hs : CRel env fe s cs) (d k : Nat)
    {t : EIdx} {t' : Expr} (ht : DenE s.store t t') {fvs : Array EIdx} {fvs' : Array Expr}
    (hv : ArrRel DenE s.store fvs fvs') {stk : Array EIdx} {stk' : List Expr}
    (hk : StackRel DenE stk.size s.store stk stk') (h : k = stk.size) :
    Sim env fe DenE s cs (Arena.inferLamsLeaf r d t k fvs stk)
      (Cached.inferLamsLeafI rc io d t' k fvs' stk') := by
  unfold Arena.inferLamsLeaf Cached.inferLamsLeafI; sim

@[sim] theorem inferLams_sim (K : KnotAt env fe io r rc) (d : Nat) (n : Nat) :
    ∀ {k : Nat} {t : EIdx} {t' : Expr} {fvs : Array EIdx} {fvs' : Array Expr} {stk : Array EIdx}
      {stk' : List Expr} {s cs}, CRel env fe s cs → DenE s.store t t' →
      ArrRel DenE s.store fvs fvs' → StackRel DenE stk.size s.store stk stk' → k = stk.size →
      Sim env fe DenE s cs (Arena.inferLams r d n t k fvs stk)
        (Cached.inferLamsI rc io d n t' k fvs' stk') := by
  induction n with
  | zero => intros; unfold Arena.inferLams Cached.inferLamsI; sim
  | succ n ih =>
    intro k t t' fvs fvs' stk stk' s cs hs ht hv hk h
    unfold Arena.inferLams Cached.inferLamsI
    sim

@[sim] theorem inferPisLeaf_sim (K : KnotAt env fe io r rc) (hs : CRel env fe s cs) (d k : Nat)
    {t : EIdx} {t' : Expr} (ht : DenE s.store t t') {fvs : Array EIdx} {fvs' : Array Expr}
    (hv : ArrRel DenE s.store fvs fvs') {stk : Array LIdx} {stk' : List Level}
    (hk : StackRel DenL stk.size s.store stk stk') :
    Sim env fe DenE s cs (Arena.inferPisLeaf r fe d t k fvs stk)
      (Cached.inferPisLeafI rc io d t' k fvs' stk') := by
  unfold Arena.inferPisLeaf Cached.inferPisLeafI Arena.ensureSort; sim

@[sim] theorem inferPis_sim (K : KnotAt env fe io r rc) (d : Nat) (n : Nat) :
    ∀ {k : Nat} {t : EIdx} {t' : Expr} {fvs : Array EIdx} {fvs' : Array Expr} {stk : Array LIdx}
      {stk' : List Level} {s cs}, CRel env fe s cs → DenE s.store t t' →
      ArrRel DenE s.store fvs fvs' → StackRel DenL stk.size s.store stk stk' →
      Sim env fe DenE s cs (Arena.inferPis r fe d n t k fvs stk)
        (Cached.inferPisI rc io d n t' k fvs' stk') := by
  induction n with
  | zero => intros; unfold Arena.inferPis Cached.inferPisI; sim
  | succ n ih =>
    intro k t t' fvs fvs' stk stk' s cs hs ht hv hk
    unfold Arena.inferPis Cached.inferPisI
    sim

/-! ## The bodies -/

@[sim] theorem inferApp_sim (K : KnotAt env fe io r rc) (hs : CRel env fe s cs) (d : Nat)
    {f a : Expr} {e : EIdx} (he : DenE s.store e (.app f a)) :
    Sim env fe DenE s cs (Arena.inferApp r fe d e)
      (Cached.inferBodyI (mkFEnv env) rc io d (.app f a)) := by
  unfold Arena.inferApp Cached.inferBodyI
  dsimp only
  refine Sim.read (headAndArgs_rd hs he) fun hv ⟨h1, h2⟩ => ?_
  sim

theorem inferBody_sim (K : KnotAt env fe io r rc) (hs : CRel env fe s cs)
    (d : Nat) {e : EIdx} {e' : Expr} (he : DenE s.store e e') :
    Sim env fe DenE s cs (Arena.inferBody r fe d e) (Cached.inferBodyI (mkFEnv env) rc io d e') := by
  unfold Arena.inferBody
  refine Sim.read (view_rd hs he) fun v hv => ?_
  cases hv
  case proj hn he' => exact inferProj_sim K hs d hn _ he'
  all_goals unfold Cached.inferBodyI
  case lit l =>
    cases l <;> dsimp only
    · sim
    · rw [← show fe.strLit = _ from strLit_rel hs]; sim
    · rw [← show fe.byteLitStoredBy = _ from byteLit_rel hs]; sim
  case app => exact inferApp_sim K hs d he
  case lam => unfold Arena.inferLam; dsimp only; sim
  case forallE => unfold Arena.inferForall; dsimp only; sim
  all_goals (dsimp only; sim)

theorem inferBodyIO_sim (K : KnotAt env fe true r rc)
    (hs : CRel env fe s cs) (d : Nat) {e : EIdx} {e' : Expr} (he : DenE s.store e e') :
    Sim env fe DenE s cs (Arena.inferBodyIO r fe d e) (Cached.inferBodyIOI (mkFEnv env) rc d e') := by
  unfold Arena.inferBodyIO
  refine Sim.read (view_rd hs he) fun v hv => ?_
  cases hv <;> unfold Cached.inferBodyIOI
  case proj hn he' => exact inferProj_sim K hs d hn _ he'
  case lit l =>
    unfold Cached.inferBodyI
    cases l <;> dsimp only
    · sim
    · rw [← show fe.strLit = _ from strLit_rel hs]; sim
    · rw [← show fe.byteLitStoredBy = _ from byteLit_rel hs]; sim
  case app =>
    unfold Arena.inferAppIOAt; dsimp only
    refine Sim.read (headAndArgs_rd hs he) fun hv ⟨h1, h2⟩ => ?_
    sim
  case lam => unfold Arena.inferLamResult; dsimp only; sim
  all_goals (try unfold Cached.inferBodyI) <;> dsimp only <;> sim

end ConRon.Bridge.Core
