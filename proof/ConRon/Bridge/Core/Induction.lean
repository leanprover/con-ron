/-
# `ConRon.Bridge.Core.Induction` — the knot: against con-leche's cached core, and against its
pure checker

`knot_rel`: the twin's knot at every fuel runs in step with con-leche's cached core, in both
towers.  The induction is on the twin's fuel alone: con-leche's knot is a least fixed point, whose
equation is used once per level.

`knot_spec`: con-leche proves of its cached core that its answers are the pure checker's (`ssimC`),
between states that satisfy its invariant (`CSOK`).  The two together are Theorem 1 of the core
(`KnotSpec`, `Core/Knot.lean`), which is all that the rest of `Bridge` reads.
-/
module

public import ConRon.Bridge.Core.Knot
public import ConLeche.Verify.EnvWF
import ConRon.Bridge.Core.Defeq
import ConRon.Bridge.Core.Memos
import ConRon.Bridge.Core.Whnf
import ConRon.Bridge.Core.LoopWhnf
import ConLeche.Verify.Cached.KnotC

public section

namespace ConRon.Bridge.Core

set_option autoImplicit false

open ConLeche ConRon.Arena ConRon.Bridge Std.WP
open scoped Lean.Order

variable {lim : Nat}

/-! ## The slots, unfolded once -/

/-- con-leche: ConLeche/Cached/CoreC.lean:1918-1923 whnfCoreI — the
`whnfCore` slot at `fuel + 1`: the loop itself, which reads and writes the
memo (`Arms/WhnfCore.lean`). -/
theorem coreKnot_whnfCore_succ (mode : CheckMode) (eager : Bool) (fe : IFEnv) (fuel : Nat)
    (c : Bool) (d : Nat) (i : EIdx) :
    (coreKnot mode eager fe id (fuel + 1)).whnfCore c d i =
      whnfCoreBody mode (coreKnot mode eager fe id fuel) fe c d i := by
  rw [ConRon.Arena.coreKnot]; rfl

/-- con-leche: ConLeche/Cached/CoreC.lean:1916-1979 coreKnotI — the `whnf`
slot at `fuel + 1`. -/
theorem coreKnot_whnf_succ (mode : CheckMode) (eager : Bool) (fe : IFEnv) (fuel d : Nat)
    (i : EIdx) :
    (coreKnot mode eager fe id (fuel + 1)).whnf d i =
      (do
        if whnfStuckTag i then pure i
        else
        match (← get).caches.whnfC[i]? with
        | some x => pure x
        | none => do
          let x ← whnfTop (coreKnot mode eager fe id fuel) fe d i
          whnfSet i x
          pure x) := rfl

/-- con-leche: ConLeche/Cached/CoreC.lean:2657-2662 whnfCoreI — the `whnfCore` slot of `whnf`'s
loop. -/
theorem coreKnot_whnfCoreIn_succ (mode : CheckMode) (eager : Bool) (fe : IFEnv) (fuel d : Nat)
    (i : EIdx) :
    (coreKnot mode eager fe id (fuel + 1)).whnfCoreIn d i =
      whnfCoreLoopIn mode (coreKnot mode eager fe id fuel) fe d whnfCoreLoopFuel i #[] #[] := by
  rw [ConRon.Arena.coreKnot]; rfl

/-- con-leche: ConLeche/Cached/CoreC.lean:2676-2691 whnfInI — the slot `whnf` inside its loop. -/
theorem coreKnot_whnfIn_succ (mode : CheckMode) (eager : Bool) (fe : IFEnv) (fuel d : Nat)
    (i : EIdx) :
    (coreKnot mode eager fe id (fuel + 1)).whnfIn d i =
      (do
        if whnfStuckTag i then pure i
        else
        match ← whnfLookupIn i with
        | some x => pure x
        | none => do
          let x ← whnfInMiss (coreKnot mode eager fe id fuel) fe d i
          whnfStoreIn i x
          pure x) := rfl

/-- con-leche: ConLeche/Cached/CoreC.lean:2693-2702 whnfRuleI — the slot for a body that is
stored. -/
theorem coreKnot_whnfRule_succ (mode : CheckMode) (eager : Bool) (fe : IFEnv) (fuel d : Nat)
    (i : EIdx) :
    (coreKnot mode eager fe id (fuel + 1)).whnfRule d i =
      whnfRuleBody (coreKnot mode eager fe id fuel) fe d i := by
  rw [ConRon.Arena.coreKnot]; rfl

/-- con-leche: ConLeche/Cached/CoreC.lean:1916-1979 coreKnotI — the `infer`
slot at `fuel + 1`. -/
theorem coreKnot_infer_succ (mode : CheckMode) (eager : Bool) (fe : IFEnv) (fuel d : Nat)
    (i : EIdx) :
    (coreKnot mode eager fe id (fuel + 1)).infer d i =
      (do
        match (← get).caches.inferC[i]? with
        | some x => pure x
        | none => do
          let x ← inferBody (coreKnot mode eager fe id fuel) fe d i
          inferSet i x
          pure x) := rfl

/-- con-leche: ConLeche/Cached/CoreC.lean:1893-1906 memoBI — the `defeq` slot
at `fuel + 1`, keyed on the ORDERED pair with the verdict. -/
theorem coreKnot_defeq_succ (mode : CheckMode) (eager : Bool) (fe : IFEnv) (fuel d : Nat)
    (a b : EIdx) :
    (coreKnot mode eager fe id (fuel + 1)).defeq d a b =
      (do
        match (← get).caches.defeqC[(a, b)]? with
        | some x => pure x
        | none => do
          let x ← defeqBody mode eager (coreKnot mode eager fe id fuel) fe d a b
          defeqSet a b x
          pure x) := rfl

/-- con-leche: ConLeche/Cached/CoreC.lean:1488-1561 coreKnotI — the eager
slot at `fuel + 1`: the `defeq` memo at `eager := true` over the knot at
`eager := true` one level down, between entering the eager tower's memos and
leaving them (con-leche's `withEagerMemos`). -/
theorem coreKnot_defeqE_succ (mode : CheckMode) (eager : Bool) (fe : IFEnv) (fuel d : Nat)
    (a b : EIdx) :
    (coreKnot mode eager fe id (fuel + 1)).defeqE d a b =
      (do
        let saved ← enterEager eager
        match (← get).caches.defeqC[(a, b)]? with
        | some x => do
          leaveEager saved
          pure x
        | none => do
          let x ← defeqBody mode true (coreKnot mode true fe id fuel) fe d a b
          defeqSet a b x
          leaveEager saved
          pure x) := rfl

/-- con-leche: ConLeche/Cached/CoreC.lean:1966-1979 coreKnotI — the `inferIO`
slot at `fuel + 1`: the io body under the io-grade view of the knot one
level down, at every mode (con-leche task #346). -/
theorem coreKnot_inferIO_succ (mode : CheckMode) (eager : Bool) (fe : IFEnv) (fuel d : Nat)
    (i : EIdx) :
    (coreKnot mode eager fe id (fuel + 1)).inferIO d i =
      (do
        match (← get).caches.inferIOC[i]? with
        | some x => pure x
        | none => do
          let x ← inferBodyIO (CoreFnsA.ioView (coreKnot mode eager fe id fuel)) fe d i
          inferIOSet i x
          pure x) := rfl

/-! ## In step with the cached core -/

variable {env : Env} {fe : IFEnv} {mode : CheckMode}

/-- con-leche: ConLeche/Cached/CoreC.lean:2596-2709 the knot — **the twin's knot at every
fuel against con-leche's least fixed point**, in both towers. -/
private theorem knot_rel (hR : RulesOK env) : ∀ (f : Nat) (eager : Bool),
    KnotRel env fe (coreKnot mode eager fe id f) (Cached.cachedFns mode (mkFEnv env) eager) := by
  intro f
  induction f with
  | zero => intro eager; constructor <;> intros <;> exact Sim.fail
  | succ f ih =>
    intro eager
    have K := ih eager
    have KE := ih true
    have htop := fun {s cs i e} (d : Nat) hs hi => whnfTop_sim K (s := s) (cs := cs) hs d
      (i := i) (e := e) hi
    have hin := fun {s cs i e} (d : Nat) hs hi => whnfLoopIn_sim K d whnfLoopFuel (s := s) (cs := cs)
      (i := i) (e := e) hs hi
    -- the knot's own equations spell the record out
    dsimp only [Cached.cachedFns] at K KE htop hin
    constructor
    · intro s cs i e cheap at' d hc hl hs hi
      show Sim _ _ _ _ _ _ (Cached.whnfCoreI mode (mkFEnv env) eager at' d e)
      rw [coreKnot_whnfCore_succ, Cached.whnfCoreI]
      exact whnfCoreLoop_sim hR K d hc hl _ hs hi .empty .empty
    · intro s cs i e d hs hi
      show Sim _ _ _ _ _ _ (Cached.whnfI mode (mkFEnv env) eager d e)
      rw [coreKnot_whnf_succ, Cached.whnfI]
      simp only [Cached.memoEI]
      sim
    · intro s cs i e d hs hi
      show Sim _ _ _ _ _ _ (Cached.whnfCoreI mode (mkFEnv env) eager .loops d e)
      rw [coreKnot_whnfCoreIn_succ, Cached.whnfCoreI]
      exact whnfCoreLoopIn_sim hR K d _ hs hi .empty .empty
    · intro s cs i e d hs hi
      show Sim _ _ _ _ _ _ (Cached.whnfInI mode (mkFEnv env) eager d e)
      rw [coreKnot_whnfIn_succ, Cached.whnfInI]
      simp only [Arena.whnfInMiss, Arena.whnfBodyIn, Cached.whnfBodyI, bind_assoc]
      -- the name that the term had in the loop, one level down
      have hself : ∀ {s : AState} {cs : Cached.CState} {i : EIdx} {e : Expr}, CRel env fe s cs →
          DenE s.store i e → Sim env fe DenE s cs ((coreKnot mode eager fe id f).whnfIn d i)
            (Cached.whnfInI mode (mkFEnv env) eager d e) := fun hs hi => K.whnfIn d hs hi
      sim
    · intro s cs i e d hs hi
      show Sim _ _ _ _ _ _ (Cached.whnfRuleI mode (mkFEnv env) eager d e)
      rw [coreKnot_whnfRule_succ, Cached.whnfRuleI]
      exact whnfRuleLoop_sim K d _ hs hi
    · intro s cs i e d hs hi
      show Sim _ _ _ _ _ _ (Cached.inferI mode (mkFEnv env) eager false d e)
      rw [coreKnot_infer_succ, Cached.inferI]
      simp only [Cached.memoEI]
      have hb := fun {s cs i e} (hs : CRel env fe s cs) (hi : DenE s.store i e) => inferBody_sim K.atFull hs d hi
      sim
    · intro s cs i e d hs hi
      show Sim _ _ _ _ _ _ (Cached.inferI mode (mkFEnv env) eager true d e)
      rw [coreKnot_inferIO_succ, Cached.inferI]
      simp only [Cached.memoEI]
      have hb := fun {s cs i e} (hs : CRel env fe s cs) (hi : DenE s.store i e) => inferBodyIO_sim K.atIO hs d hi
      sim
    · intro s cs i e j g d hs hi hj
      show Sim _ _ _ _ _ _ (Cached.defeqI mode (mkFEnv env) eager d e g)
      rw [coreKnot_defeq_succ, Cached.defeqI]
      simp only [Cached.memoBI]
      have hb := fun {s cs i e j g} (hs : CRel env fe s cs) (hi : DenE s.store i e) (hj : DenE s.store j g) => defeqBody_sim (mode := mode) hR K hs eager d hi hj
      sim
    · intro s cs i e j g d hs hi hj
      show Sim _ _ _ _ _ _ (Cached.defeqEI mode (mkFEnv env) eager d e g)
      rw [coreKnot_defeqE_succ, Cached.defeqEI, Cached.withEagerMemos, Cached.defeqI]
      simp only [Cached.memoBI]
      have hb := fun {s cs i e j g} (hs : CRel env fe s cs) (hi : DenE s.store i e) (hj : DenE s.store j g) => defeqBody_sim (mode := mode) hR KE hs true d hi hj
      have hflag : FlagIs s s.pins.loopPartialEval := rfl
      sim

/-- con-leche: ConLeche/Kernel/Inductives/RecCheck.lean — a stored recursor's prefix ends before
its major premise. -/
private theorem RulesOK.of_envWF (henv : EnvWF env) : RulesOK env :=
  fun _ _ _ _ _ _ h rl hrl => (henv.rules _ (Env.find?_mem h) _ _ _ _ _ rfl rl hrl).1

/-! ## The pure checker -/

section Compose

variable {eager : Bool} {r : CoreFnsA}

/-- con-leche: none — between two calls, the state invariant is a con-leche state in step that
satisfies con-leche's invariant. -/
private theorem crel_of_checkOK {s : AState} (h : CheckOK (.backed lim eager) env fe s) :
    ∃ cs, CRel env fe s cs ∧ Cached.CSOK (.verified lim) eager env cs := by
  obtain ⟨cs, h1, h2⟩ := h.caches.knot
  -- the loops' flag is no part of the invariant
  refine ⟨{ cs with loops := { cs.loops with enabled := s.pins.loopPartialEval } },
    ⟨⟨h.state, ⟨h.caches.lvlEq, h.caches.lvlsEq,
      h.caches.constTy, h.caches.constVal, h.caches.constBody, h.caches.ruleBody, h.caches.readL, h.caches.readN,
      h.caches.readLs, ⟨{ h1.plain with loops := h1.plain.loops.enabled _ }, h1.eager⟩⟩,
      h.pins, h.ienv, trivial⟩, ?_, h.limit.trans h2.limit.symm, rfl⟩, ?_⟩
  · exact ⟨⟨h2.eqv⟩, h2.constTy, h2.constVal, h2.constBody, h2.ruleBody, h2.instC⟩
  · exact ⟨⟨⟨h2.eqv⟩, h2.constTy, h2.constVal, h2.constBody, h2.ruleBody, h2.instC⟩,
      ⟨{ h2.plain with loops := h2.plain.loops.enabled _ }, h2.eager⟩, h2.limit⟩

private theorem checkOK_of_crel {s : AState} {cs : Cached.CState} (h : CRel env fe s cs)
    (h2 : Cached.CSOK (.verified lim) eager env cs) : CheckOK (.backed lim eager) env fe s :=
  have t := h.twin
  ⟨h.state, ⟨t.lvlEq, t.lvlsEq, t.constTy, t.constVal, t.constBody, t.ruleBody, t.readL, t.readN, t.readLs,
    ⟨cs, h.inStep, h2⟩⟩, h.pins, h.ienv, h.maxNat.trans h2.limit⟩

/-- con-leche: none — a slot that answers a term, from its two halves. -/
private theorem slotE {s₀ : AState} {d : Nat} {e : Expr} {m : AM EIdx}
    {c : Cached.CheckCM Expr} {op : Nat → Expr → CheckM Expr} (hok : CheckOK (.backed lim eager) env fe s₀)
    (h : ∀ {cs}, CRel env fe s₀ cs → Sim env fe DenE s₀ cs m c)
    (hc : ∀ {cs}, Cached.CSOK (.verified lim) eager env cs →
      Cached.SimC (.verified lim) eager env cs (Cached.RelEC d) c (op d e)) :
    ⦃fun s => s = s₀⦄ m
    ⦃fun r s' => CheckOK (.backed lim eager) env fe s' ∧ Ext s₀.store s'.store ∧ s'.pins = s₀.pins ∧
        SimE op d e s'.store r; ⊤⦄ :=
  AM.triple_of_run (P := fun s => s = s₀) (by
    rintro s r s' rfl hr
    obtain ⟨cs, h1, h2⟩ := crel_of_checkOK hok
    obtain ⟨e', cs', h3, h4, h5, h6⟩ := h h1 _ _ hr
    obtain ⟨h7, v, ⟨rfl, h8⟩, h9⟩ := hc h2 _ _ h3
    exact ⟨checkOK_of_crel h5 h7, h6.ext, h6.pins, _, h4, h8, h9⟩)

/-- con-leche: none — a slot that answers a verdict. -/
private theorem slotV {s₀ : AState} {d : Nat} {a b : Expr} {m : AM Bool}
    {c : Cached.CheckCM Bool} {op : Nat → Expr → Expr → CheckM Bool} (hok : CheckOK (.backed lim eager) env fe s₀)
    (h : ∀ {cs}, CRel env fe s₀ cs → Sim env fe EqV s₀ cs m c)
    (hc : ∀ {cs}, Cached.CSOK (.verified lim) eager env cs →
      Cached.SimC (.verified lim) eager env cs Cached.RelVC c (op d a b)) :
    ⦃fun s => s = s₀⦄ m
    ⦃fun x s' => CheckOK (.backed lim eager) env fe s' ∧ Ext s₀.store s'.store ∧ s'.pins = s₀.pins ∧
        SimV op d a b x; ⊤⦄ :=
  AM.triple_of_run (P := fun s => s = s₀) (by
    rintro s r s' rfl hr
    obtain ⟨cs, h1, h2⟩ := crel_of_checkOK hok
    obtain ⟨_, cs', h3, rfl, h5, h6⟩ := h h1 _ _ hr
    obtain ⟨h7, _, rfl, h9⟩ := hc h2 _ _ h3
    exact ⟨checkOK_of_crel h5 h7, h6.ext, h6.pins, h9⟩)

end Compose

/-- con-leche: ConLeche/Verify/Cached/KnotC.lean ssimC — **THEOREM 1 AT EVERY TWIN FUEL AND BOTH
FLAGS**: the knot in step with con-leche's cached core, whose answers are the pure checker's. -/
theorem knot_spec {eager : Bool} {env : Env} {fe : IFEnv} (henv : ConLeche.EnvWF env) (f : Nat) :
    KnotSpec lim eager env fe f :=
  have K : KnotRel env fe _ _ := knot_rel (.of_envWF henv) f eager
  have C := Cached.ssimC (eager := eager) env henv
  { whnfCore := fun {c} _ d _ _ hok hi hw => slotE hok
      (fun hs => K.whnfCore (at' := .ofCheap c) d (Cached.CoreAt.ofCheap_isCheap c)
        (Cached.CoreAt.ofCheap_inLoops c) hs hi)
      (op := fun d e => ConLeche.whnfCore (.verified lim) eager env d e c)
      fun hs => C.whnfCore_sim hs rfl hw
    whnf := fun _ d _ _ hok hi hw => slotE hok (fun hs => K.whnf d hs hi) fun hs => C.whnf_sim hs rfl hw
    infer := fun _ d _ _ hok hi hw =>
      slotE hok (fun hs => K.infer d hs hi) fun hs => C.infer_sim hs rfl hw
    inferIO := fun _ d _ _ hok hi hw =>
      slotE hok (fun hs => K.inferIO d hs hi) fun hs => C.inferIO_sim hs rfl hw
    defeq := fun _ d _ _ _ _ hok hi hj ha hb =>
      slotV hok (fun hs => K.defeq d hs hi hj) fun hs => C.defeq_sim hs rfl rfl ha hb
    defeqE := fun _ d _ _ _ _ hok hi hj ha hb =>
      slotV hok (fun hs => K.defeqE d hs hi hj) fun hs => C.defeqE_sim hs rfl rfl ha hb }

/-- con-leche: ConLeche/Kernel/Core.lean:1960-1963 checkFuel — **what the
Checker tier takes as its hypothesis**: the knot at the fuel the seven entry
points of `Arena/Core.lean` are called with. -/
theorem knot_spec_checkFuel {eager : Bool} {env : Env} {fe : IFEnv}
    (henv : ConLeche.EnvWF env) :
    KnotSpec lim eager env fe ConRon.Arena.checkFuel :=
  knot_spec henv _

section Census

#print axioms knot_rel
#print axioms knot_spec
#print axioms knot_spec_checkFuel

end Census

end ConRon.Bridge.Core
