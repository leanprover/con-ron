/-
# `ConRon.Bridge.Core.Whnf` — the knots, slot for slot

`KnotRel r rc`: the twin's record of entry points against con-leche's
(`CoreFnsC`), each slot a `Sim`.  The bodies are proved over any two related
records; the induction (`knot_rel`) is on the twin's fuel alone, con-leche's knot
being a least fixed point: its equation is used once per level, and there is no
level of con-leche's to keep in step.
-/
module

public import ConRon.Bridge.Core.Unfold
import ConRon.Bridge.Core.Memo

public section

namespace ConRon.Bridge.Core

set_option autoImplicit false

open ConLeche ConRon.Arena ConRon.Bridge

/-- con-leche: ConLeche/Cached/CoreOrderC.lean CoreFnsC — the entry points in step. -/
structure KnotRel (env : Env) (fe : IFEnv) (r : CoreFnsA) (rc : Cached.CoreFnsC) : Prop where
  whnfCore : ∀ {s cs i e} {cheap : Bool} {at' : Cached.CoreAt} (d : Nat), at'.isCheap = cheap →
    at'.inLoops = false → CRel env fe s cs → DenE s.store i e →
    Sim env fe DenE s cs (r.whnfCore cheap d i) (rc.whnfCore at' d e)
  whnf : ∀ {s cs i e} (d : Nat), CRel env fe s cs → DenE s.store i e →
    Sim env fe DenE s cs (r.whnf d i) (rc.whnf d e)
  infer : ∀ {s cs i e} (d : Nat), CRel env fe s cs → DenE s.store i e →
    Sim env fe DenE s cs (r.infer d i) (rc.infer false d e)
  inferIO : ∀ {s cs i e} (d : Nat), CRel env fe s cs → DenE s.store i e →
    Sim env fe DenE s cs (r.inferIO d i) (rc.infer true d e)
  defeq : ∀ {s cs i e j f} (d : Nat), CRel env fe s cs → DenE s.store i e → DenE s.store j f →
    Sim env fe EqV s cs (r.defeq d i j) (rc.defeq d e f)
  defeqE : ∀ {s cs i e j f} (d : Nat), CRel env fe s cs → DenE s.store i e → DenE s.store j f →
    Sim env fe EqV s cs (r.defeqE d i j) (rc.defeqE d e f)

attribute [sim] KnotRel.whnfCore KnotRel.whnf KnotRel.infer KnotRel.inferIO KnotRel.defeq
  KnotRel.defeqE

variable {env : Env} {fe : IFEnv} {s : AState} {cs : Cached.CState} {r : CoreFnsA}
  {rc : Cached.CoreFnsC}

/-- con-leche: none — the hypothesis of the `whnf` loop, the literal acceleration. -/
abbrev NatRel (env : Env) (fe : IFEnv) (r : CoreFnsA) (rc : Cached.CoreFnsC) : Prop :=
  ∀ {s cs i e} (d : Nat), CRel env fe s cs → DenE s.store i e →
    Sim env fe (OptRel DenE) s cs (Arena.reduceNat r fe d i)
      (Cached.reduceNatI (mkFEnv env) rc .full d e)

@[sim_simp] theorem whnfStuckTag_eq (i : EIdx) : whnfStuckTag i =
    if i.tag == ETag.sort then true else if i.tag == ETag.fvar then true
    else if i.tag == ETag.lam then true else if i.tag == ETag.forallE then true
    else if i.tag == ETag.lit then true else false := by rfl

/-- con-leche: ConLeche/Cached/CoreC.lean:1735-1748 whnfLoopI — the reduction loop. -/
theorem whnfLoop_sim (K : KnotRel env fe r rc) (hnat : NatRel env fe r rc) (d : Nat) :
    ∀ n {s cs i e}, CRel env fe s cs → DenE s.store i e →
      Sim env fe DenE s cs (Arena.whnfLoop r fe d n i)
        (Cached.whnfLoopI (mkFEnv env) rc .full d e) := by
  intro n
  induction n with
  | zero => intro s cs i e _ _; exact Sim.fail
  | succ n ih =>
    intro s cs i e hs hi
    rw [Cached.whnfLoopI.eq_def, Arena.whnfLoop, Arena.whnfStep]
    sim

/-! ## The memos of the knot -/

section Memo

theorem _root_.ConRon.Bridge.TblRel.look {dk : EIdx → Expr → Prop} {st : EStore} {dv : EStore → EIdx → Expr → Prop}
    {t : Std.HashMap EIdx EIdx} {c : Std.HashMap Expr Expr} (h : TblRel dk (dv st) t c)
    (hfun : ∀ a e e', dk a e → dk a e' → e = e') (hinj : ∀ a a' e, dk a e → dk a' e → a = a')
    {i : EIdx} {e : Expr} (hi : dk i e) : OptRel dv st t[i]? c[e]? := by
  have := h.agree hfun hinj hi
  revert this
  cases t[i]? <;> cases c[e]? <;> intro h <;> cases h
  · exact .none
  · exact .some ‹_›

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
    hs.eager hs.loops hs.eagerLoops, .refl _⟩

@[sim] theorem inferSet_sim (hi : DenE s.store i e) (hr : DenE s.store r' v) :
    Sim env fe EqV s cs (inferSet i r')
      (modify fun st => { st with inferC := st.inferC.insert e v }) := by
  intro _ _ h; cases h
  exact ⟨(), _, rfl, rfl, hs.setModes rfl rfl
    { hs.plain with infer := hs.plain.infer.insert DenE.fun (DenE.inj hs.state.wf) hi hr }
    hs.eager hs.loops hs.eagerLoops, .refl _⟩

@[sim] theorem inferIOSet_sim (hi : DenE s.store i e) (hr : DenE s.store r' v) :
    Sim env fe EqV s cs (inferIOSet i r')
      (modify fun st => { st with inferIOC := st.inferIOC.insert e v }) := by
  intro _ _ h; cases h
  exact ⟨(), _, rfl, rfl, hs.setModes rfl rfl
    { hs.plain with inferIO := hs.plain.inferIO.insert DenE.fun (DenE.inj hs.state.wf) hi hr }
    hs.eager hs.loops hs.eagerLoops, .refl _⟩

@[sim] theorem defeqSet_sim {j : EIdx} {f : Expr} {b : Bool} (hi : DenE s.store i e)
    (hj : DenE s.store j f) :
    Sim env fe EqV s cs (defeqSet i j b)
      (modify fun st => { st with defeqC := st.defeqC.insert (e, f) b }) := by
  intro _ _ h; cases h
  exact ⟨(), _, rfl, rfl, hs.setModes rfl rfl
    { hs.plain with
      defeq := hs.plain.defeq.insert (a := (i, j)) (e := (e, f)) DenEE.fun
        (DenEE.inj hs.state.wf) ⟨hi, hj⟩ rfl }
    hs.eager hs.loops hs.eagerLoops, .refl _⟩

end Memo

/-- con-leche: ConLeche/Cached/CoreC.lean:1768-1776 whnfTopI — `whnf` past its memo: with the
loops off, the plain loop. -/
theorem whnfTop_sim (K : KnotRel env fe r rc) (hnat : NatRel env fe r rc) (d n : Nat)
    (hs : CRel env fe s cs) {i : EIdx} {e : Expr} (hi : DenE s.store i e) :
    Sim env fe DenE s cs (Arena.whnfLoop r fe d n i) (Cached.whnfTopI (mkFEnv env) rc d e) := by
  have h : Cached.whnfTopI (mkFEnv env) rc d e cs =
      Cached.whnfLoopI (mkFEnv env) rc .full d e cs := by
    unfold Cached.whnfTopI
    show (if (Cached.isOpen e || !cs.loops.enabled) = true then _ else _ : Cached.CheckCM Expr) cs = _
    rw [hs.loops, show (Cached.isOpen e || !false) = true by simp, ite_eq_left rfl]; rfl
  intro r s' hr
  rw [h]
  exact whnfLoop_sim K hnat d n hs hi r s' hr

end ConRon.Bridge.Core
