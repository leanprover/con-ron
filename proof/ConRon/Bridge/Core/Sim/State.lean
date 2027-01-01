/-
# `ConRon.Bridge.Core.Sim.State` — the state relation of the simulation

`CRel env fe s cs`: the twin's state `s` and the state `cs` of con-leche's cached core belong
together.  The knot's memos are in step (`InStep`); the memos of pure functions are not related
to each other, each side's are correct for themselves, so that a hit and a miss give the same
answer.  No clause mentions con-leche's pure knot, `EnvWF`, a scope or the eager flag.
-/
module

public import ConRon.Bridge.StateOK

public section

namespace ConRon.Bridge.Core

set_option autoImplicit false

open ConLeche ConRon.Arena ConRon.Bridge

/-- con-leche: none — **the state relation**. -/
structure CRel (env : Env) (fe : IFEnv) (s : AState) (cs : Cached.CState) : Prop where
  /-- the twin's own invariant, its memos in step with `cs` -/
  checkOK : CheckOK (.inStep cs) env fe s
  /-- con-leche's memos of pure functions are right -/
  con : Cached.PureTablesOK env cs
  maxNat : s.pins.maxNatSize = cs.maxNatSize
  /-- both sides evaluate loops partially, or neither -/
  flag : cs.loops.enabled = s.pins.loopPartialEval

variable {env : Env} {fe : IFEnv} {s s' : AState} {cs cs' : Cached.CState}

theorem CRel.state (h : CRel env fe s cs) : StateOK s := h.checkOK.state
theorem CRel.pins (h : CRel env fe s cs) : PinsOK s := h.checkOK.pins
theorem CRel.ienv (h : CRel env fe s cs) : IFEnvOK env fe s := h.checkOK.ienv
theorem CRel.twin (h : CRel env fe s cs) : CacheOK (.inStep cs) env s := h.checkOK.caches
theorem CRel.inStep (h : CRel env fe s cs) : InStep s.store s.caches.modeMemos s.caches.eagerMemos cs := h.checkOK.caches.knot
theorem CRel.plain (h : CRel env fe s cs) : ModeRel s.store s.caches.modeMemos cs.modeMemos :=
  h.inStep.plain
theorem CRel.eager (h : CRel env fe s cs) : ModeRel s.store s.caches.eagerMemos cs.eagerMemos :=
  h.inStep.eager
theorem CRel.loops (h : CRel env fe s cs) : LoopRel s.store s.caches.loops cs.loops := h.plain.loops

/-- con-leche: none — past a call of the twin alone. -/
theorem CRel.ofCheck (h : CRel env fe s cs) (hs : CheckOK (.inStep cs) env fe s')
    (hp : s'.pins = s.pins) : CRel env fe s' cs :=
  ⟨hs, h.con, by rw [hp]; exact h.maxNat, by rw [hp]; exact h.flag⟩

/-- con-leche: none — **the relation survives the growth of the store**, the
caches and the pins standing still. -/
theorem CRel.mono (h : CRel env fe s cs) (hwf : StateOK s') (hx : Ext s.store s'.store)
    (hc : s'.caches = s.caches) (hp : s'.pins = s.pins) : CRel env fe s' cs :=
  h.ofCheck (h.checkOK.mono hwf hx hc hp) hp

/-- con-leche: none — the invariants of the twin that do not look at the caches. -/
theorem checkOK_caches {cs cs' : Cached.CState} (h : CheckOK (.inStep cs) env fe s) {c' : Caches}
    (hc : CacheOK (.inStep cs') env { s with caches := c' }) :
    CheckOK (.inStep cs') env fe { s with caches := c' } :=
  ⟨⟨h.state.wf⟩, hc, ⟨h.pins.ready, h.pins.names, h.pins.reserved, h.pins.emptyLevels,
    h.pins.zeroLevel, h.pins.sortOne, h.pins.anon⟩,
    ⟨h.ienv.hit, h.ienv.cover, h.ienv.tblHit, h.ienv.tblCover, h.ienv.flags, h.ienv.lits⟩, trivial⟩

/-- con-leche: none — the relation past a change of the twin's caches. -/
theorem CRel.setTwin {c' : Caches} (h : CRel env fe s cs)
    (hc : CacheOK (.inStep cs) env { s with caches := c' }) :
    CRel env fe { s with caches := c' } cs :=
  ⟨checkOK_caches h.checkOK hc, h.con, h.maxNat, h.flag⟩

/-- con-leche: none — the relation past a change of the mode memos alone. -/
theorem CRel.setModes {c' : Caches} (h : CRel env fe s cs)
    (ht : c' = { s.caches with
      whnfCoreC := c'.whnfCoreC, whnfCoreCheapC := c'.whnfCoreCheapC, whnfC := c'.whnfC
      inferC := c'.inferC, inferIOC := c'.inferIOC, defeqC := c'.defeqC
      eagerMemos := c'.eagerMemos, loops := c'.loops })
    (hcs : cs' = { cs with
      whnfCoreC := cs'.whnfCoreC, whnfCoreCheapC := cs'.whnfCoreCheapC, whnfC := cs'.whnfC
      inferC := cs'.inferC, inferIOC := cs'.inferIOC, defeqC := cs'.defeqC
      eagerMemos := cs'.eagerMemos, loops := cs'.loops })
    (hpl : ModeRel s.store c'.modeMemos cs'.modeMemos)
    (hea : ModeRel s.store c'.eagerMemos cs'.eagerMemos)
    (hl : cs'.loops.enabled = cs.loops.enabled) :
    CRel env fe { s with caches := c' } cs' where
  checkOK := checkOK_caches h.checkOK (by
    have hk : InStep s.store c'.modeMemos c'.eagerMemos cs' := ⟨hpl, hea⟩
    have t := h.twin
    rw [ht] at hk ⊢
    exact ⟨t.lvlEq, t.lvlsEq, t.constTy, t.constVal, t.constBody, t.ruleBody, t.readL, t.readN, t.readLs, hk⟩)
  con := by
    rw [hcs]
    exact ⟨⟨h.con.eqv⟩, h.con.constTy, h.con.constVal, h.con.constBody, h.con.ruleBody, h.con.instC⟩
  maxNat := by rw [hcs]; exact h.maxNat
  flag := hl.trans h.flag

/-- con-leche: none — the relation past a change of the loops' tables alone. -/
theorem CRel.setLoops {l' : ILoopState} {c : Cached.LoopState} (h : CRel env fe s cs)
    (hl : LoopRel s.store l' c) (he : c.enabled = cs.loops.enabled) :
    CRel env fe { s with caches := { s.caches with loops := l' } } { cs with loops := c } :=
  h.setModes (c' := { s.caches with loops := l' }) rfl rfl { h.plain with loops := hl } h.eager he

/-- con-leche: ConLeche/Verify/Cached/SimC.lean PureFill — past a reader of con-leche's memos of
pure functions. -/
theorem CRel.fill (h : CRel env fe s cs) (hf : Cached.PureFill env cs cs') : CRel env fe s cs' :=
  have t := h.twin
  ⟨⟨h.state, ⟨t.lvlEq, t.lvlsEq, t.constTy, t.constVal, t.constBody, t.ruleBody, t.readL, t.readN, t.readLs,
      ⟨by rw [hf.modeMemos]; exact h.plain, by rw [hf.eagerMemos]; exact h.eager⟩⟩,
    h.pins, h.ienv, trivial⟩, hf.tables, by rw [hf.maxNatSize]; exact h.maxNat,
    by rw [hf.loops]; exact h.flag⟩

end ConRon.Bridge.Core
