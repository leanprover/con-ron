/-
# `ConRon.Bridge.Core.Sim.Tactic` — the tactic `sim`

`sim` runs the two programs of a `Sim` goal in step.  One step (`sim_step`):

1. normalise both programs (`sim_simp`, and the matches on constructors);
2. a leaf: `pure`/`pure` (the relation by `sim_side`), or a failure of the twin's;
3. the next bind, or a tail call, by a lemma filed under the head constant of the
   twin's next action (`Sim`, `Rd`: `@[sim]`, or a local hypothesis), or of
   con-leche's (`Cn`); the relations in the context are carried over;
4. a branch: con-leche's next test decides.  On a term `e` with `DenE st h e` in
   the context, the ten constructors, each with the tag of `h`; on a datum that a
   relation of the context or an `@[simrel]` lemma ties to the twin's, that
   relation; on a condition, `Sim.ite` with the equivalence by `sim_side`, or
   both cases.

What no step moves stays, as the goal where the two programs part.
-/
module

public import ConRon.Bridge.Core.Sim.Rules
public import ConRon.Bridge.Core.Sim.Eqs
public meta import ConRon.Bridge.Core.Sim.Attr
public meta import Lean

public meta section

/-- A condition from the relations. -/
syntax "sim_cond" : tactic
macro_rules | `(tactic| sim_cond) => `(tactic| grind only [$(Lean.mkIdent `sim_grind):ident])

open Lean Meta Elab Tactic

namespace ConRon.Bridge.Core

/-- con-leche: none — the parts of a goal `Sim env fe dv s cs m c`. -/
structure SimGoal where
  s : Expr
  m : Expr
  c : Expr

/-- con-leche: none — the first hypothesis `CRel …` of the context. -/
def crel? : MetaM (Option (Expr × Expr)) := do
  for d in (← getLCtx) do
    let t := (← instantiateMVars d.type).consumeMData
    if t.isAppOf ``CRel then return some (d.toExpr, t)
  return none

def simGoal? (g : MVarId) : MetaM (Option SimGoal) := g.withContext do
  let t ← instantiateMVars (← g.getType)
  let t := t.consumeMData.headBeta
  if t.isAppOfArity ``Sim 9 then
    let a := t.getAppArgs
    return some ⟨a[5]!, a[7]!.headBeta, a[8]!.headBeta⟩
  return none

/-- con-leche: none — the action a program does next, and whether more follows. -/
def nextAction (p : Expr) : Expr × Bool :=
  if p.isAppOfArity ``Bind.bind 6 then (p.appFn!.appArg!.headBeta, true) else (p, false)

/-- Print why a step was not taken (`set_option trace.debug true`); to the
standard error, since `repeat'` drops the messages of what fails. -/
def simTrace (msg : MessageData) : MetaM Unit := do
  if ← isTracingEnabledFor `debug then IO.eprintln (← (← addMessageContextFull msg).toString)

/-- con-leche: none — run a tactic, its failures as exceptions. -/
def runAt (t : Syntax) (g : MVarId) : TacticM (List MVarId) :=
  Tactic.withoutRecover <| Term.withoutErrToSorry <| evalTacticAt t g

/-- con-leche: none — is this the rule's premise of that name? -/
def tagged (g : MVarId) (n : Name) : MetaM Bool := 
  return (← g.getTag).eraseMacroScopes.components.getLast? == some n

/-! ### Side goals -/

/-- con-leche: none — a side goal by the relations of the context and the
`@[simrel]` lemmas, else by `sim_grind`. -/
partial def sideGoal (g : MVarId) (depth : Nat := 6) : TacticM Bool := g.withContext do
  if ← g.isAssigned then return true
  let t ← instantiateMVars (← g.getType)
  let t := t.consumeMData.headBeta
  -- an assumption; the metavariables of data are fixed here
  for d in (← getLCtx) do
    if d.isImplementationDetail then continue
    let dt := (← instantiateMVars d.type).consumeMData
    if dt.getAppFn == t.getAppFn || !t.getAppFn.isConst then
      if ← withReducible (isDefEq dt t) then g.assign d.toExpr; return true
  if depth == 0 then return false
  -- two tests of related verdicts
  if let (``Iff, #[p, q]) := t.getAppFnArgs then
    if p.isAppOfArity ``Eq 3 && q.isAppOfArity ``Eq 3 && p.appArg!.isConstOf ``Bool.true &&
        q.appArg!.isConstOf ``Bool.true then
      let saved ← saveState
      let b := mkConst ``Bool
      -- the relation reads no store: any will do
      let some (_, t) ← crel? | return false
      let st := mkApp (mkConst ``ConRon.Arena.AState.store) t.appFn!.appArg!
      let e := mkAppN (mkConst ``EqV) #[b, st, p.appFn!.appArg!, q.appFn!.appArg!]
      let h ← mkFreshExprSyntheticOpaqueMVar e
      if ← sideGoal h.mvarId! (depth - 1) then
        g.assign (← mkAppM ``EqV.iff #[h])
        return true
      saved.restore
  -- a relation of pure terms
  if t.getAppNumArgs ≥ 2 then
    let key := match t.appArg!.getAppFn.constName? with
      | some k => some k
      | none => if t.appArg!.getAppFn.isMVar then
          t.appFn!.appArg!.getAppFn.constName?.map (`twin ++ ·) else none
    if let some k := key then
      for n in ((simrelExt.getState (← getEnv)).getD k #[]).reverse do
        let saved ← saveState
        try
          let gs ← withReducible (g.apply (← mkConstWithFreshMVarLevels n))
          let mut ok := true
          for g' in gs do
            unless ← g'.isAssigned do
              if ← g'.withContext do isProp (← g'.getType) then
                unless ← sideGoal g' (depth - 1) do ok := false; break
          if ok then return true
          saved.restore
        catch _ => saved.restore
  if t.isAppOf ``EqV then
    let g ← g.replaceTargetDefEq (← mkEq t.appFn!.appArg! t.appArg!)
    return ← sideGoal g (depth - 1)
  if t.hasExprMVar then return false
  let saved ← saveState
  try
    let gs ← runAt (← `(tactic| first
      | rfl
      | omega
      | (simp only [sim_simp]; omega)
      | (simp only [sim_simp] at *; assumption)
      | (sim_cond; done)
      | (simp only [sim_simp, *]; done))) g
    if gs.isEmpty then return true
    saved.restore
    return false
  catch _ => saved.restore; return false

/-! ### After a step -/

/-- con-leche: none — the store a relation `dv st a b` is about. -/
def relStore? (t : Expr) : Option (Expr × Expr) :=
  let args := t.getAppArgs
  if args.size ≥ 3 then
    some (args[args.size - 3]!, mkAppN t.getAppFn (args.extract 0 (args.size - 3)))
  else none

/-- con-leche: none — introduce a step's results, take the conjunctions and the
equations apart, carry the context over to the new store. -/
partial def absorb (g : MVarId) : MetaM MVarId := do
  let t ← instantiateMVars (← g.getType)
  let t := t.consumeMData.headBeta
  if !t.isForall then return g
  let g ← if t == (← g.getType) then pure g else g.replaceTargetDefEq t
  let (fv, g) ← g.intro1
  g.withContext do
    let ty ← instantiateMVars (← fv.getType)
    let ty := ty.consumeMData.headBeta
    let ty := if ty.isAppOf ``EqV then
        mkAppN (mkConst ``Eq [Level.one]) #[ty.getAppArgs[0]!, ty.appFn!.appArg!, ty.appArg!]
      else ty
    -- (a relation given by one constructor: the data have that shape)
    let e ← getEnv
    let single := match ty.getAppFn.constName?.bind e.find? with
      | some (.inductInfo i) => i.ctors.length == 1 && i.name != ``Eq && ty.getAppNumArgs ≥ 3 &&
          !isStructure e i.name
      | _ => false
    if ty.isAppOf ``And || ty.isAppOf ``Exists || single then
      let #[c] ← g.cases fv | throwError "sim: cases"
      -- the fields are introduced by `cases`; put them back to look at them
      let (_, g) ← c.mvarId.revert (c.fields.filterMap fun e => e.fvarId?)
      return ← absorb g
    if ty.isAppOfArity ``Eq 3 && ty.appArg!.isAppOfArity ``ConRon.Arena.AState.pins 1 then
      -- the flag at the older state
      let old := ty.appArg!.appArg!
      let mut g := g
      for d in (← getLCtx) do
        let dt := (← instantiateMVars d.type).consumeMData
        if dt.isAppOfArity ``FlagIs 2 && dt.appFn!.appArg! == old then
          g ← g.withContext do
            let new := mkApp2 (mkConst ``FlagIs) ty.appFn!.appArg!.appArg! dt.appArg!
            let pf ← mkEqTrans (← mkCongrArg (mkConst ``ConRon.Arena.Pins.loopPartialEval) (.fvar fv))
              d.toExpr
            let g' ← g.assert d.userName new (← mkExpectedTypeHint pf new)
            let (_, g') ← g'.intro1P
            g'.tryClear d.fvarId
      return ← absorb (← g.tryClear fv)
    if ty.isAppOfArity ``Eq 3 then
      let g ← g.replaceLocalDeclDefEq fv ty
      let r ← try some <$> (subst g fv) catch _ => pure none
      return ← absorb (r.getD g)
    if ty.isAppOf ``ViewRel then
      if ← isConstructorApp ty.appArg! then
        let gs ← g.cases fv
        if h : gs.size = 1 then
          let g := gs[0].mvarId
          let (_, g) ← g.revert (gs[0].fields.filterMap fun e => e.fvarId?)
          return ← absorb g
    if ty.isAppOf ``CRel then
      -- the older one goes
      let mut g := g
      for d in (← getLCtx) do
        if d.fvarId != fv && (← instantiateMVars d.type).consumeMData.isAppOf ``CRel then
          g ← g.tryClear d.fvarId
      return ← absorb g
    if ty.isAppOf ``ConRon.Arena.Ext then
      let old := ty.appFn!.appArg!
      let mut g := g
      for d in (← getLCtx) do
        if d.isImplementationDetail || d.fvarId == fv then continue
        let dt ← instantiateMVars d.type
        let some (st, dv) := relStore? dt.consumeMData | continue
        unless st == old do continue
        let pf? ← observing? <| mkAppOptM ``RelMono.mono
          #[none, none, some dv, none, none, none, none, none, some (.fvar fv), some d.toExpr]
        let some pf := pf? | continue
        g ← g.withContext do
          let g' ← g.assert d.userName (← instantiateMVars (← inferType pf)) pf
          let (_, g') ← g'.intro1P
          g'.tryClear d.fvarId
      g ← g.tryClear fv
      return ← absorb g
    return ← absorb g

/-! ### Calls -/

/-- con-leche: none — which rule carries a step of this conclusion. -/
def ruleFor (concl : Expr) (more moreC : Bool) : Option Name :=
  if concl.isAppOf ``Sim then
    let c := concl.appArg!
    if c.isAppOf ``Pure.pure && more then some ``Sim.twin else some ``Sim.bind
  else if concl.isAppOf ``Rd then some (if more then ``Sim.read else ``Sim.readTail)
  else if concl.isAppOf ``Cn then some (if moreC then ``Sim.con else ``Sim.conTail)
  else none

/-- con-leche: none — one lemma, against the next action of the goal. -/
def tryLemma (g : MVarId) (thm : Expr) (tailOK : Bool) : TacticM (Option (List MVarId)) :=
  g.withContext do
  let saved ← saveState
  try
    let (mvs, _, concl) ← withReducible <|
      forallMetaTelescopeReducing (← instantiateMVars (← inferType thm))
    let concl := (← instantiateMVars concl).consumeMData.headBeta
    let some sg ← simGoal? g | return none
    let more := (nextAction sg.m).2
    let pf := mkAppN thm mvs
    let rest ←
      if ← (pure (concl.isAppOf ``Sim && tailOK && !(more && concl.appArg!.isAppOf ``Pure.pure)))
          <&&> withReducible (do isDefEq concl (← g.getType)) then do
        g.assign pf
        pure none
      else do
        let some rule := ruleFor concl more (nextAction sg.c).2 | saved.restore; return none
        let gs ← withReducible (g.apply (← mkConstWithFreshMVarLevels rule))
        let some h ← gs.findM? (fun g => return (← tagged g `h)) |
          saved.restore; simTrace m!"sim: no premise h"; return none
        let some hk ← gs.findM? (fun g => return (← tagged g `hk)) | saved.restore; return none
        unless ← h.withContext (withReducible (isDefEq (← h.getType) concl)) do
          let msg ← addMessageContextFull m!"{← h.getType}"
          saved.restore
          simTrace m!"sim: {thm}: does not fit {msg}"
          return none
        h.assign pf
        pure (some hk)
    for mv in mvs do
      let mv := mv.mvarId!
      unless ← mv.isAssigned do
        if ← mv.withContext do isProp (← mv.getType) then
          unless ← sideGoal mv do
            let msg ← addMessageContextFull m!"{mv}"
            saved.restore
            simTrace m!"sim: side goal of {thm}: {msg}"
            return none
    match rest with
    | none => return some []
    | some hk => return some [← absorb hk]
  catch e =>
    let msg := e.toMessageData
    saved.restore
    simTrace m!"sim: {thm}: {msg}"
    return none

/-- con-leche: none — the lemmas filed under a program, the context's first. -/
def lemmasFor (p : Expr) : MetaM (Array Expr) := do
  let hd := p.getAppFn
  unless hd.isConst || hd.isFVar do return #[]
  let mut out := #[]
  for d in (← getLCtx) do
    if d.isImplementationDetail then continue
    let t ← instantiateMVars d.type
    unless ← isProp t do continue
    if ← withReducible <| forallTelescopeReducing t fun _ concl => do
        let some q := simProgram? concl.consumeMData | return false
        let q := q.headBeta.getAppFn
        return q == hd || (q.isConst && q.constName? == hd.constName?) then
      out := out.push d.toExpr
  let some k := hd.constName? | return out
  for n in ((simExt.getState (← getEnv)).getD k #[]).reverse do
    out := out.push (← mkConstWithFreshMVarLevels n)
  return out

def stepCall (g : MVarId) : TacticM (Option (List MVarId)) := g.withContext do
  let some sg ← simGoal? g | return none
  let (x, _) := nextAction sg.m
  let (y, _) := nextAction sg.c
  if x.isAppOf ``MonadState.get && y.isAppOf ``MonadState.get then
    return some (← g.apply (← mkConstWithFreshMVarLevels ``Sim.get))
  if y.isAppOf ``MonadState.get then
    return some (← g.apply (← mkConstWithFreshMVarLevels ``Sim.conGet))
  if x.isAppOf ``MonadState.get then
    return some (← g.apply (← mkConstWithFreshMVarLevels ``Sim.twinGet))
  for l in ← lemmasFor y do
    -- con-leche's own steps
    if (← inferType l).getForallBody.isAppOf ``Cn then
      if let some gs ← tryLemma g l false then return some gs
  for l in ← lemmasFor x do
    if let some gs ← tryLemma g l true then return some gs
  return none

/-! ### Branches -/

/-- con-leche: none — the argument of an application. -/
def _root_.Lean.Expr.appArg? : Expr → Option Expr
  | .app _ a => some a
  | _ => none

mutual

/-- con-leche: none — the data a match is stuck on: a discriminant, or what its
constructors are applied to. -/
partial def stuckOn (d : Expr) : MetaM (Array Expr) := do
  let d' ← whnfR d
  if d'.isRawNatLit || d'.isLit then return #[]
  if ← isConstructorApp d' then
    let some c := d'.getAppFn.constName? | return #[]
    let .ctorInfo ci ← getConstInfo c | return #[]
    let mut out := #[]
    for a in d'.getAppArgs[ci.numParams:] do
      out := out ++ (← stuckOn a)
    return out
  -- a branch as the datum: what it is stuck on
  if d.isAppOf ``ite || d.isAppOf ``dite || (isMatcherAppCore? (← getEnv) d).isSome then
    return ← branches d
  let t ← whnfR (← inferType d)
  if t.isSort || (← isProp t) then return #[]
  return #[d]

/-- con-leche: none — the data a program branches on next. -/
partial def branches (p : Expr) : MetaM (Array Expr) := do
  let p := (nextAction p).1
  let p := if p.isAppOfArity ``Pure.pure 4 then p.appArg!.headBeta else p
  if p.isAppOf ``ite || p.isAppOf ``dite then return #[p.getAppArgs[1]!]
  if p.isAppOfArity ``Option.map 4 then return ← stuckOn p.appArg!
  if let some info := isMatcherAppCore? (← getEnv) p then
    let args := p.getAppArgs
    -- the discriminants themselves before what is inside of them
    let mut out := #[]
    let mut inner := #[]
    for i in [info.getFirstDiscrPos : info.getFirstDiscrPos + info.numDiscrs] do
      let ds ← stuckOn args[i]!
      if ← isConstructorApp (← whnfR args[i]!) then inner := inner ++ ds else out := out ++ ds
    return out ++ inner
  return #[]

end

/-- con-leche: none — does the program branch next? -/
def isBranch (p : Expr) : MetaM Bool := return !(← branches p).isEmpty

/-- con-leche: none — a relation given by constructors. -/
def isInductiveRel (env : Environment) (t : Expr) : Bool :=
  match t.getAppFn.constName?.bind env.find? with
  | some (.inductInfo i) => !isStructure env i.name
  | _ => false

/-- con-leche: none — take a relation of the context apart, its two data
generalised. -/
def caseOn (g : MVarId) (h : Expr) : TacticM (List MVarId) := g.withContext do
  let ty ← instantiateMVars (← inferType h)
  let a := ty.appFn!.appArg!
  let b := ty.appArg!
  let g ← g.assert `hrel ty h
  let mut g := g
  let mut gens : Array GeneralizeArg := #[]
  for x in #[a, b] do
    unless x.isFVar || (← isConstructorApp x) do gens := gens.push { expr := x, hName? := some `heq }
  if gens.size > 0 then
    let (_, g') ← g.generalize gens
    -- the equations stay
    g := g'
  -- `hrel` is the premise under the introduced data
  let t ← g.getType
  let _ := t
  let (fv, g') ← g.intro `hrel
  let gs ← g'.cases fv
  gs.toList.mapM fun c => do
    let (_, g) ← c.mvarId.revert (c.fields.filterMap fun e => e.fvarId?)
    absorb g

/-- con-leche: none — the ten constructors of `d`, (a relation to a handle is in the
context, so its tag is known in each). -/
def splitTerm (g : MVarId) (d : Expr) : TacticM (Option (List MVarId)) := g.withContext do
  let saved ← saveState
  let ds ← Term.exprToSyntax d
  try
    if d.isFVar then return some (← runAt (← `(tactic| cases $ds:term)) g)
    else return some (← runAt (← `(tactic| (generalize hexpr : $ds = e' at *; cases e'))) g)
  catch _ => saved.restore; return none

partial def stepBranchOn (g : MVarId) (sg : SimGoal) (d : Expr) : TacticM (Option (List MVarId)) :=
    g.withContext do
  let saved ← saveState
  let dty ← whnfR (← inferType d)
  -- a condition
  if dty.isProp then
    let isIte (p : Expr) : Bool := p.isAppOf ``ite
    let rule? := match isIte sg.m, isIte (nextAction sg.m).1, isIte sg.c, isIte (nextAction sg.c).1 with
      | true, _, true, _ => some ``Sim.ite
      | true, _, _, true => some ``Sim.iteR
      | _, true, true, _ => some ``Sim.iteL
      | _, _, _, _ => none
    if let some rule := rule? then
      try
        let gs ← withReducible (g.apply (← mkConstWithFreshMVarLevels rule))
        let mut rest := []
        let mut ok := true
        for g' in gs do
          if (← tagged g' `h) then ok ← sideGoal g'
          else if (← tagged g' `ht) || (← tagged g' `hf) then rest := rest ++ [← absorb g']
        if ok then return some rest
        saved.restore
        simTrace m!"sim: the two tests differ"
      catch e =>
        let msg := e.toMessageData
        saved.restore
        simTrace m!"sim: ite: {msg}"
    -- a test of a tag: the term decides
    for p in #[sg.m, sg.c] do
      let some t := ((← branches p).foldl mkApp (mkConst ``True)).find? (·.isAppOfArity ``ConRon.Arena.Idx.tag 2) | continue
      for dcl in (← getLCtx) do
        let ty ← instantiateMVars dcl.type
        if ty.isAppOfArity ``DenE 3 && ty.appFn!.appArg! == t.appArg! then
          unless ← isConstructorApp ty.appArg! do
            if let some gs ← splitTerm g ty.appArg! then return some gs
    -- the twin looks at a datum
    unless isIte (nextAction sg.m).1 do
      for d' in ← branches sg.m do
        if (← whnfR (← inferType d')).isProp then continue
        if let some gs ← stepBranchOn g sg d' then return some gs
    let ds ← Term.exprToSyntax d
    let saved ← saveState
    -- what the context decides
    for t in [← `(tactic| rw [ite_eq_left (show $ds by sim_cond)]),
        ← `(tactic| rw [ite_eq_right (show ¬ $ds by sim_cond)])] do
      try return some (← runAt t g)
      catch _ => saved.restore
    if let (``Eq, #[_, b, t]) := d.getAppFnArgs then
      if t.isConstOf ``Bool.true && !b.isConst then
        let bs ← Term.exprToSyntax b
        try return some (← runAt (← `(tactic| cases hb : $bs)) g)
        catch _ => saved.restore
    try return some (← runAt (← `(tactic| by_cases hc : $ds <;> first
      | simp only [hc, ite_true, ite_false, not_true_eq_false, not_false_eq_true]
      | rw [ite_eq_left hc]
      | rw [ite_eq_right hc])) g)
    catch _ => saved.restore; return none
  -- a term
  if dty.isConstOf ``ConLeche.Expr then
    for dcl in (← getLCtx) do
      let t ← instantiateMVars dcl.type
      if ← pure (t.isAppOfArity ``DenE 3) <&&> withReducible (isDefEq t.appArg! d) then
        if let some gs ← splitTerm g d then return some gs
  if d.isFVar && dty.isAppOf ``List then
    unless (← getLCtx).any fun dcl => dcl.type.appArg? == some d && dcl.type.isAppOf ``ListRel do
      let ds ← Term.exprToSyntax d
      try return some (← runAt (← `(tactic| cases $ds:term)) g)
      catch _ => saved.restore
  if dty.isConstOf ``Bool then
    let ds ← Term.exprToSyntax d
    try return some (← runAt (← `(tactic| cases hb : $ds)) g)
    catch _ => saved.restore
  -- a relation of the context
  for dcl in (← getLCtx) do
    if dcl.isImplementationDetail then continue
    let t ← instantiateMVars dcl.type
    if ← pure (t.getAppNumArgs ≥ 3 && !t.isAppOf ``Eq && isInductiveRel (← getEnv) t) <&&>
        withReducible (isDefEq t.appArg! d <||> isDefEq t.appFn!.appArg! d) then
      try return some (← caseOn g dcl.toExpr)
      catch e =>
        let msg := e.toMessageData
        saved.restore
        simTrace m!"sim: cases on {dcl.toExpr}: {msg}"
  -- a relation by lemma
  if let some k := d.getAppFn.constName? then
    for n in ((simrelExt.getState (← getEnv)).getD k #[]).reverse do
      try
        let l ← mkConstWithFreshMVarLevels n
        let (mvs, _, concl) ← forallMetaTelescope (← inferType l)
        if ← pure (isInductiveRel (← getEnv) concl) <&&> withReducible (isDefEq concl.appArg! d) then
          let mut ok := true
          for mv in mvs do
            let mv := mv.mvarId!
            unless ← mv.isAssigned do
              if ← mv.withContext do isProp (← mv.getType) then
                unless ← sideGoal mv do ok := false; break
          if ok then return some (← caseOn g (← instantiateMVars (mkAppN l mvs)))
        saved.restore
      catch _ => saved.restore
  -- one and the same datum on both sides
  if (← branches sg.m).contains d then
    let ds ← Term.exprToSyntax d
    let saved ← saveState
    try return some (← runAt (← `(tactic| cases hb : $ds:term)) g)
    catch _ => saved.restore
  return none

def stepBranch (g : MVarId) : TacticM (Option (List MVarId)) := g.withContext do
  let some sg ← simGoal? g | return none
  let ds := (← branches sg.c) ++ (← branches sg.m)
  for d in ds do
    if let some gs ← stepBranchOn g sg d then return some gs
  -- a pattern on a number
  for d in ds do
    if d.isFVar && (← whnfR (← inferType d)).isConstOf ``Nat then
      let ds ← Term.exprToSyntax d
      return some (← runAt (← `(tactic| cases $ds:term)) g)
  return none

/-- con-leche: none — nothing to do next: the context excludes the case. -/
def stepAbsurd (g : MVarId) : TacticM (Option (List MVarId)) := do
  let saved ← saveState
  try return some (← runAt (← `(tactic| (exfalso; sim_cond; done))) g)
  catch _ => saved.restore; return none

/-! ### The tactic -/

def stepLeaf (g : MVarId) : TacticM (Option (List MVarId)) := g.withContext do
  let some sg ← simGoal? g | return none
  let (x, _) := nextAction sg.m
  if x.isAppOf ``Arena.fail || x.isAppOf ``Arena.failDanglingE || x.isAppOf ``Arena.failDanglingLs then
    let saved ← saveState
    try return some (← runAt (← `(tactic| first
      | exact Sim.fail
      | (intro r s' hr; exact nomatch hr))) g)
    catch _ => saved.restore; return none
  if sg.m.isAppOfArity ``Pure.pure 4 && sg.c.isAppOfArity ``Pure.pure 4 then
    if ← isBranch sg.c then return none
    let saved ← saveState
    try
      let gs ← withReducible (g.apply (← mkConstWithFreshMVarLevels ``Sim.pure))
      let mut ok := true
      for g in gs do unless ← sideGoal g do ok := false; break
      if ok then return some []
      saved.restore
    catch _ => saved.restore
    -- a combination of answers the context excludes
    try return some (← runAt (← `(tactic| (exfalso; sim_cond; done))) g)
    catch _ => saved.restore
  return none

/-- con-leche: none — a branching step of both sides that more follows on. -/
def stepBindR (g : MVarId) : TacticM (Option (List MVarId)) := g.withContext do
  let some sg ← simGoal? g | return none
  let (x, mx) := nextAction sg.m
  let (y, my) := nextAction sg.c
  unless mx && my do return none
  unless ← isBranch x <&&> isBranch y do return none
  let saved ← saveState
  try
    let gs ← withReducible (g.apply (← mkConstWithFreshMVarLevels ``Sim.bindR))
    let mut out := []
    for g in gs do
      if (← tagged g `h) then out := g :: out
      else if (← tagged g `hk) then out := out ++ [← absorb g]
    return some out
  catch _ => saved.restore; return none

/-- con-leche: none — normalise the two programs, with the tags and the verdicts
the branches have given. -/
partial def simNorm (g : MVarId) : TacticM (List MVarId) := g.withContext do
  let mut facts : Array (TSyntax ``Parser.Tactic.simpLemma) := #[]
  let tests ← IO.mkRef (#[] : Array Expr)
  (← instantiateMVars (← g.getType)).forEach fun e => do
    if e.isAppOfArity ``BEq.beq 4 && e.appFn!.appArg!.isAppOfArity ``ConRon.Arena.Idx.tag 2 then
      tests.modify (·.push e)
  let tests ← tests.get
  let lctx ← getLCtx
  let hs? := (← crel?).map (·.1)
  for d in lctx do
    if d.isImplementationDetail then continue
    let t := (← instantiateMVars d.type).consumeMData
    if t.isAppOfArity ``DenE 3 then
      -- the tests of the tag of a handle whose term is known, computed
      let some hs := hs? | continue
      unless tests.any (·.appFn!.appArg!.appArg! == t.appFn!.appArg!) do continue
      unless ← isConstructorApp t.appArg! do continue
      let htag ← mkAppM ``DenE.tag #[hs, d.toExpr]
      let some (_, _, tag) := (← inferType htag).eq? | continue
      for e in tests do
        unless e.appFn!.appArg!.appArg! == t.appFn!.appArg! do continue
        let e' := mkApp (mkApp e.appFn!.appFn! tag) e.appArg!
        for b in [mkConst ``Bool.true, mkConst ``Bool.false] do
          let p ← mkEq e' b
          if (← whnfD (← mkDecide p)).isConstOf ``Bool.true then
            let pf ← mkEqTrans (← mkCongrFun (← mkCongrArg e.appFn!.appFn! htag) e.appArg!)
              (← mkDecideProof p)
            facts := facts.push (← `(Parser.Tactic.simpLemma| $(← Term.exprToSyntax pf):term))
    else if t.isAppOfArity ``DenTbl 3 then
      -- the counts of two related projection tables
      for n in [``DenTbl.numParams, ``DenTbl.numFields] do
        facts := facts.push (← `(Parser.Tactic.simpLemma|
          $(← Term.exprToSyntax (← mkAppM n #[d.toExpr])):term))
    else if t.isAppOfArity ``Eq 3 && (t.appArg!.isConstOf ``Bool.true || t.appArg!.isConstOf ``Bool.false) then
      facts := facts.push (← `(Parser.Tactic.simpLemma| $(← Term.exprToSyntax d.toExpr):term))
  let saved ← saveState
  try
    let gs ← runAt (← `(tactic| simp only [sim_simp, $facts,*])) g
    -- a test under the pattern of a match is about a known handle once the match is reduced
    if tests.any (·.hasLooseBVars) then return (← gs.mapM simNorm).flatten
    return gs
  catch e =>
    let msg := e.toMessageData
    saved.restore
    simTrace m!"sim_norm: {msg}"
    return [g]

/-- One step of `sim` on the main goal. -/
elab "sim_step" : tactic => do
  let g ← getMainGoal
  unless (← simGoal? g).isSome do throwError "sim: not a `Sim` goal"
  -- normalise
  let gs ← simNorm g
  let g :: _ := gs | replaceMainGoal []; return
  for step in [stepLeaf, stepCall, stepBindR, stepBranch, stepAbsurd] do
    if let some gs ← step g then
      replaceMainGoal gs
      return
  throwError "sim: no step at{indentD (← g.withContext (ppGoal g))}"

end ConRon.Bridge.Core

/-- Run the two programs in step, as far as it goes. -/
macro "sim" : tactic => `(tactic| repeat' sim_step)
