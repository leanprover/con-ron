/-
# `ConRon.Bridge.Core.Walks.Spec` — the shape of a non-slot walk's theorem

`Bridge/Core/Knot.lean` fixes ONE shape for the six
bodies (`BodySpec`, `BodySpecV`) because all six take one or two `EIdx`
subjects and answer an `EIdx` or a `Bool`.  The ~110 walks of
`Arena/Core.lean` that are not knot slots do not: they answer `Option EIdx`
(`unfoldDefinition`, `reduceNat`, `iotaRec`), `LIdx` (`ensureSort`),
`List EIdx` (`etaProjs`), `Bool` at one subject, at
two, at a pair of LISTS, at no subject at all.

So this module does not fix a body shape; it fixes the **answer relation**,
and every walk's theorem is then `⦃s = s₀⦄ walk … ⦃fun r s' => CheckOK … ∧
Ext … ∧ <answer relation>; ⊤⦄` with the pure side one `CheckM` value.

## The abstraction: the pure call, applied

`Bridge/Core/Knot.lean`'s `SimE op d e st' r` reads `op d e = .ok v`.
The walks' pure comparands do not share `op`'s arity — `ConLeche.iotaRec`
takes the mode, the record, the environment, the depth and the subject;
`ConLeche.projCertAt` takes two `Bool` switches besides — so the relations
below take the pure call **already applied to everything**, as a `CheckM α`.
`SimV` is the `d`-and-`e`-applied instance of
`SimBOp` (definitionally), which is what lets an arm of a body theorem hand a
walk theorem's conclusion straight to `Bridge/Core/Knot.lean`'s.  (Until
con-leche's fuel-free pure tier the call was applied to everything but its
fuel, `Nat → CheckM α`, and the relations closed it with `∃ F`.)
-/
module

public import ConLeche.Verify.Shift
public import ConRon.Bridge.Rel
public import ConLeche.Kernel.Core

public section

namespace ConRon.Bridge.Core

set_option autoImplicit false

open ConLeche ConRon.Arena ConRon.Bridge Std.WP
open scoped Lean.Order

/-! ## The answer relation -/

/-- con-leche: ConLeche/Verify/SimI.lean:252 RelV — **the `Bool`-valued
answer**, which names no handle and therefore needs no target store.
`Bridge/Core/Knot.lean`'s `SimV` is this at `op d a b`. -/
@[expose] def SimBOp (P : CheckM Bool) (x : Bool) : Prop := P = .ok x

end ConRon.Bridge.Core
