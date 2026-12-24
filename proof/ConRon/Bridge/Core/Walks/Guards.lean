/-
# `ConRon.Bridge.Core.Walks.Guards` — the `defeq` body's cheap tests

`Arena/Core.lean`'s definitional-equality block (`defeqBody` and its
lazy-delta steps) runs cheap tests that read the handle word, one `view` and
the environment index.  con-leche's comparand is a plain function (no
`CheckM`, no fuel), so the conclusion is an EQUATION between the arena's
answer and con-leche's and there is no `∃ F` to carry.

This module holds the constructor shortcut's readers (`ctorTarget_spec`,
`ctorTargetFor_spec`, `ctorHeadAgainst_spec`) and `isEagerReduce_spec`.  The
siblings that need only `getAppFn` (`sameConstHeads_spec`,
`unfoldableHead_spec`) are in `Spine.lean`, over the `ExprOps` tier.

## What it cashes

DESIGN §8.3's **"index inequality IS structural inequality"**: the twin
compares name handles where con-leche compares `Name`s; `denoteN_inj`
(`Arena/WFProofs.lean`) turns each handle test into its structural one, and
`PinsOK` says a pin handle denotes what it is named for.
-/
module

public import ConRon.Bridge.Grind
import ConRon.Bridge.Core.Walks.PropRead
import ConRon.Bridge.Core.Walks.Nat
import ConLeche.Verify.PropRead
import ConRon.Bridge.Core.Memo
import ConRon.Bridge.Core.Walks.StrLit
import ConRon.Bridge.Core.Walks.Proj
import ConRon.Bridge.Core.Walks.IotaLeaves
import ConRon.Bridge.ExprOps.Ranges
import ConRon.Bridge.ExprOps.Spine
import ConRon.Bridge.Specs
import ConRon.Bridge.GrindAttr
public import ConRon.Arena.Core

public section

namespace ConRon.Bridge.Core

set_option autoImplicit false
set_option experimental.vcgen true
set_option maxHeartbeats 1000000

open ConLeche ConRon.Arena ConRon.Bridge Std.WP
open scoped Lean.Order

variable {knot : KnotInv} {env : Env} {fe : IFEnv}

/-- con-leche: none — `CheckOK` across a stage that moved nothing but the
memos. -/
theorem _root_.ConRon.Bridge.CheckOK.of_store_eq {knot : KnotInv} {env : Env} {fe : IFEnv}
    {s s' : AState} (h : CheckOK knot env fe s) (hst : s'.store = s.store)
    (hc : s'.caches = s.caches) (hp : s'.pins = s.pins) :
    CheckOK knot env fe s' :=
  h.mono ⟨by rw [hst]; exact h.state.wf⟩ (by rw [hst]; exact Ext.refl _) hc hp

/-! ## The constructor shortcut's readers

`ctorTarget`, `ctorTargetFor` and `ctorHeadAgainst` (con-leche task #592) read
the head and the environment index; their answers are names, related by
`OptNRel` (the handle denotes the name, or both are absent). -/

/-- An optional name handle against an optional name: both absent, or the
handle denotes the name. -/
@[expose] def OptNRel (st : EStore) (r : Option NIdx) (o : Option ConLeche.Name) : Prop :=
  r.map (denoteN st.ns) = o.map some

/-! ## `isEagerReduce`

The argument check's test (con-leche's `Expr.isEagerReduce`, official
`is_eager_reduce`): the head constant `eagerReduce` under exactly two
applications.  The twin reads two `viewApp`s and one `viewConst` and compares
the name handle against the `eagerReduce` pin; con-leche's function is met as
ONE equation over tags and projections (`isEagerReduce_eq`), and the handle
test is the name test by `nidx_eq_of_denote` (registered here, guarded). -/

local grind_pattern [bridge_grind] nidx_eq_of_denote => StoreWF st, denoteN st.ns a, denoteN st.ns b where
  guard denoteN st.ns a = denoteN st.ns b
  a =/= b
local grind_pattern [bridge_grind] view_of_viewConst => st.viewConst i, some (n, us) where
  guard st.viewConst i = some (n, us)

/-! ## The axiom census -/

section Census


end Census

end ConRon.Bridge.Core
