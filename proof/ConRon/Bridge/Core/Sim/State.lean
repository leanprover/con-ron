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

/-- con-leche: ConLeche/Verify/Cached/SimC.lean CSOK — **con-leche's tables that
memoise a pure function**, each correct for itself: `CSOK`'s clauses that do not
mention the knot. -/
structure ConPure (env : Env) (cs : Cached.CState) : Prop where
  constTy : ∀ n us i, cs.constTyAt[(n, us)]? = some i → ∃ ci, env.find? n = some ci ∧
    i = ci.toConstantVal.type.instantiateLevelParams ci.toConstantVal.levelParams us
  constVal : ∀ n us i, cs.constValAt[(n, us)]? = some i → ∃ cv v h,
    env.find? n = some (.defnInfo cv v h) ∧ i = v.instantiateLevelParams cv.levelParams us
  ruleBody : ∀ c j us i, cs.ruleBodyAt[(c, j, us)]? = some i →
    ∃ cv mI rP isK rules rl, env.find? c = some (.recInfo cv mI rP isK rules) ∧
      rules.find? (fun r' => r'.ctor == j) = some rl ∧
      i = rl.foldedBody c cv.levelParams us rP
  eqv : ∀ l r b, cs.eqvC[(l, r)]? = some b → Level.isEquiv l r = b
  instC : ∀ (k : Expr) (vs : List Expr) (d : Nat) (r : Expr),
    cs.instC[(k, vs, d)]? = some r → r = Expr.instantiateList k vs d

/-- con-leche: ConLeche/Verify/Cached/SimC.lean CSOK — `CSOK` gives them. -/
theorem ConPure.of_csok {eager : Bool} {env : Env} {cs : Cached.CState}
    (h : Cached.CSOK .verified eager env cs) : ConPure env cs :=
  ⟨h.constTy, h.constVal, h.ruleBody, h.eqv, h.instC⟩

/-- con-leche: none — **the state relation**. -/
structure CRel (env : Env) (fe : IFEnv) (s : AState) (cs : Cached.CState) : Prop where
  /-- the twin's own invariant, its memos in step with `cs` -/
  checkOK : CheckOK (.inStep cs) env fe s
  con : ConPure env cs
  maxNat : s.pins.maxNatSize = cs.maxNatSize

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
theorem CRel.loops (h : CRel env fe s cs) : cs.loops = { enabled := false } := h.inStep.loops
theorem CRel.eagerLoops (h : CRel env fe s cs) : ∃ b, cs.eagerMemos.loops = { enabled := b } :=
  h.inStep.eagerLoops

/-- con-leche: none — past a call of the twin alone. -/
theorem CRel.ofCheck (h : CRel env fe s cs) (hs : CheckOK (.inStep cs) env fe s')
    (hp : s'.pins = s.pins) : CRel env fe s' cs :=
  ⟨hs, h.con, by rw [hp]; exact h.maxNat⟩

/-- con-leche: none — **the relation survives the growth of the store**, the
caches and the pins standing still. -/
theorem CRel.mono (h : CRel env fe s cs) (hwf : StateOK s') (hx : Ext s.store s'.store)
    (hc : s'.caches = s.caches) (hp : s'.pins = s.pins) : CRel env fe s' cs :=
  h.ofCheck (h.checkOK.mono hwf hx hc hp) hp

/-- con-leche: none — the invariants of the twin that do not look at the caches. -/
theorem checkOK_caches {k k' : KnotInv} (h : CheckOK k env fe s) {c' : Caches}
    (hc : CacheOK k' env { s with caches := c' }) : CheckOK k' env fe { s with caches := c' } :=
  ⟨⟨h.state.wf⟩, hc, ⟨h.pins.ready, h.pins.names, h.pins.reserved, h.pins.emptyLevels,
    h.pins.zeroLevel, h.pins.sortOne, h.pins.anon⟩,
    ⟨h.ienv.hit, h.ienv.cover, h.ienv.tblHit, h.ienv.tblCover, h.ienv.flags, h.ienv.lits⟩⟩

/-- con-leche: none — the relation past a change of the twin's caches. -/
theorem CRel.setTwin {c' : Caches} (h : CRel env fe s cs)
    (hc : CacheOK (.inStep cs) env { s with caches := c' }) :
    CRel env fe { s with caches := c' } cs :=
  ⟨checkOK_caches h.checkOK hc, h.con, h.maxNat⟩

/-- con-leche: none — the relation past a change of the mode memos alone. -/
theorem CRel.setModes {c' : Caches} (h : CRel env fe s cs)
    (ht : c' = { s.caches with
      whnfCoreC := c'.whnfCoreC, whnfCoreCheapC := c'.whnfCoreCheapC, whnfC := c'.whnfC
      inferC := c'.inferC, inferIOC := c'.inferIOC, defeqC := c'.defeqC
      eagerMemos := c'.eagerMemos })
    (hcs : cs' = { cs with
      whnfCoreC := cs'.whnfCoreC, whnfCoreCheapC := cs'.whnfCoreCheapC, whnfC := cs'.whnfC
      inferC := cs'.inferC, inferIOC := cs'.inferIOC, defeqC := cs'.defeqC
      eagerMemos := cs'.eagerMemos, loops := cs'.loops })
    (hpl : ModeRel s.store c'.modeMemos cs'.modeMemos)
    (hea : ModeRel s.store c'.eagerMemos cs'.eagerMemos)
    (hl : cs'.loops = { enabled := false }) (hel : ∃ b, cs'.eagerMemos.loops = { enabled := b }) :
    CRel env fe { s with caches := c' } cs' where
  checkOK := checkOK_caches h.checkOK (by
    have hk : InStep s.store c'.modeMemos c'.eagerMemos cs' := ⟨hpl, hea, hl, hel⟩
    have t := h.twin
    rw [ht] at hk ⊢
    exact ⟨t.lvlEq, t.lvlsEq, t.constTy, t.constVal, t.ruleBody, t.readL, t.readN, t.readLs, hk⟩)
  con := by
    rw [hcs]
    exact ⟨h.con.constTy, h.con.constVal, h.con.ruleBody, h.con.eqv, h.con.instC⟩
  maxNat := by rw [hcs]; exact h.maxNat

end ConRon.Bridge.Core
