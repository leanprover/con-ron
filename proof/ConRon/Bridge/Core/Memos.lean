/-
# `ConRon.Bridge.Core.Memos` — the knot's memos, and the eager tower's swap
-/
module

public import ConRon.Bridge.Core.Records

public section

namespace ConRon.Bridge.Core

set_option autoImplicit false

open ConLeche ConRon.Arena ConRon.Bridge Std.WP
open scoped Lean.Order

variable {env : Env} {fe : IFEnv} {s : AState} {cs : Cached.CState} {r : CoreFnsA}
  {rc : Cached.CoreFnsC} {eager : Bool}

/-! ## Lookups and inserts -/

theorem _root_.ConRon.Bridge.TblRel.look {dk : EIdx → Expr → Prop} {st : EStore} {dv : EStore → EIdx → Expr → Prop}
    {t : Std.HashMap EIdx EIdx} {c : Std.HashMap Expr Expr} (h : TblRel dk (dv st) t c)
    (hfun : ∀ a e e', dk a e → dk a e' → e = e') (hinj : ∀ a a' e, dk a e → dk a' e → a = a')
    {i : EIdx} {e : Expr} (hi : dk i e) : OptRel dv st t[i]? c[e]? := by
  have := h.agree hfun hinj hi
  revert this
  cases t[i]? <;> cases c[e]? <;> intro h <;> cases h
  · exact .none
  · exact .some ‹_›

section

variable (hs : CRel env fe s cs) {i r' : EIdx} {e v : Expr}
include hs

@[simrel] theorem whnfC_rel (hi : DenE s.store i e) :
    OptRel DenE s.store s.caches.whnfC[i]? cs.whnfC[e]? :=
  hs.plain.whnf.look DenE.fun (DenE.inj hs.state.wf) hi

@[simrel] theorem inferC_rel (hi : DenE s.store i e) :
    OptRel DenE s.store s.caches.inferC[i]? cs.inferC[e]? :=
  hs.plain.infer.look DenE.fun (DenE.inj hs.state.wf) hi

@[simrel] theorem inferIOC_rel (hi : DenE s.store i e) :
    OptRel DenE s.store s.caches.inferIOC[i]? cs.inferIOC[e]? :=
  hs.plain.inferIO.look DenE.fun (DenE.inj hs.state.wf) hi

@[simrel] theorem defeqC_rel {j : EIdx} {f : Expr} (hi : DenE s.store i e) (hj : DenE s.store j f) :
    OptRel EqV s.store s.caches.defeqC[(i, j)]? cs.defeqC[(e, f)]? := by
  have := hs.plain.defeq.agree DenEE.fun (DenEE.inj hs.state.wf) (a := (i, j)) (e := (e, f)) ⟨hi, hj⟩
  simp only [Caches.modeMemos, Cached.CState.modeMemos] at this
  revert this
  cases s.caches.defeqC[(i, j)]? <;> cases cs.defeqC[(e, f)]? <;> intro h <;> cases h
  · exact .none
  · exact .some ‹_›

@[sim] theorem whnfSet_sim (hi : DenE s.store i e) (hr : DenE s.store r' v) :
    Sim env fe EqV s cs (whnfSet i r')
      (modify fun st => { st with whnfC := st.whnfC.insert e v }) := by
  intro _ _ h; cases h
  exact ⟨(), _, rfl, rfl, hs.setModes rfl rfl
    { hs.plain with whnf := hs.plain.whnf.insert DenE.fun (DenE.inj hs.state.wf) hi hr }
    hs.eager rfl hs.stored hs.eagerStored, .of_store rfl rfl⟩

@[sim] theorem inferSet_sim (hi : DenE s.store i e) (hr : DenE s.store r' v) :
    Sim env fe EqV s cs (inferSet i r')
      (modify fun st => { st with inferC := st.inferC.insert e v }) := by
  intro _ _ h; cases h
  exact ⟨(), _, rfl, rfl, hs.setModes rfl rfl
    { hs.plain with infer := hs.plain.infer.insert DenE.fun (DenE.inj hs.state.wf) hi hr }
    hs.eager rfl hs.stored hs.eagerStored, .of_store rfl rfl⟩

@[sim] theorem inferIOSet_sim (hi : DenE s.store i e) (hr : DenE s.store r' v) :
    Sim env fe EqV s cs (inferIOSet i r')
      (modify fun st => { st with inferIOC := st.inferIOC.insert e v }) := by
  intro _ _ h; cases h
  exact ⟨(), _, rfl, rfl, hs.setModes rfl rfl
    { hs.plain with inferIO := hs.plain.inferIO.insert DenE.fun (DenE.inj hs.state.wf) hi hr }
    hs.eager rfl hs.stored hs.eagerStored, .of_store rfl rfl⟩

@[sim] theorem defeqSet_sim {j : EIdx} {f : Expr} {b : Bool} (hi : DenE s.store i e)
    (hj : DenE s.store j f) :
    Sim env fe EqV s cs (defeqSet i j b)
      (modify fun st => { st with defeqC := st.defeqC.insert (e, f) b }) := by
  intro _ _ h; cases h
  exact ⟨(), _, rfl, rfl, hs.setModes rfl rfl
    { hs.plain with
      defeq := hs.plain.defeq.insert (a := (i, j)) (e := (e, f)) DenEE.fun
        (DenEE.inj hs.state.wf) ⟨hi, hj⟩ rfl }
    hs.eager rfl hs.stored hs.eagerStored, .of_store rfl rfl⟩

end

/-! ## The eager tower -/

/-- con-leche: none — a tower's saved memos: in step, their loops' recursors stored. -/
@[expose] def SavedMemos (env : Env) (b : Bool) (st : EStore) (m : Arena.ModeMemos)
    (c : Cached.ModeMemos) : Prop :=
  ModeRel st m c ∧ c.loops.enabled = b ∧ SpecsStored env c.loops

instance {b : Bool} : RelMono (SavedMemos env b) := ⟨fun hx h => ⟨h.1.mono hx, h.2⟩⟩

@[sim] theorem enterEager_sim (hs : CRel env fe s cs) {b : Bool} (hb : FlagIs s b) :
    Sim env fe (OptRel (SavedMemos env b)) s cs (Arena.enterEager eager)
      (modifyGet (Cached.CState.enterEager eager)) := by
  subst hb
  cases eager with
  | true => intro r s' hr; cases hr; exact ⟨none, cs, rfl, .none, hs, .of_store rfl rfl⟩
  | false =>
    intro r s' hr
    cases hr
    have he := hs.eager
    exact ⟨some cs.modeMemos, _, rfl, .some ⟨hs.plain, hs.flag, hs.stored⟩,
      hs.setModes rfl rfl ⟨he.whnfCore, he.whnfCoreCheap, he.whnf, he.infer, he.inferIO, he.defeq,
        he.loops.enabled _⟩ (ModeRel.empty (b := true)) rfl hs.eagerStored (fun _ h => by simp at h),
      .of_store rfl rfl⟩

/-- con-leche: ConLeche/Cached/StateC.lean:642-648 CState.leaveEager -/
@[sim] theorem leaveEager_sim (hs : CRel env fe s cs) {o : Option Arena.ModeMemos}
    {co : Option Cached.ModeMemos} {b : Bool} (h : OptRel (SavedMemos env b) s.store o co)
    (hb : FlagIs s b) :
    Sim env fe EqV s cs (Arena.leaveEager o) (modify (·.leaveEager co)) := by
  intro r s' hr
  subst hb
  cases h with
  | none => cases hr; exact ⟨(), _, rfl, rfl, hs, .of_store rfl rfl⟩
  | some h =>
    cases hr
    exact ⟨(), _, rfl, rfl, hs.setModes rfl rfl
      ⟨h.1.whnfCore, h.1.whnfCoreCheap, h.1.whnf, h.1.infer, h.1.inferIO, h.1.defeq, h.1.loops⟩
      hs.plain (h.2.1.trans hs.flag.symm) h.2.2 hs.stored, .of_store rfl rfl⟩

end ConRon.Bridge.Core
