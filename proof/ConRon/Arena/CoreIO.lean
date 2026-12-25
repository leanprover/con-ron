/-
# `ConRon.Arena.CoreIO` — the io knot (the leaf lane), over handles

The twin of the knot's io slot, con-leche's `inferTypeIO` over the io view
`(pureFns mode eager env).ioView` (`ConLeche/Kernel/CoreIO.lean`'s separate
`coreKnotIO` went with con-leche's fuel-free pure tier; the twin keeps its
fueled leaf lane, which Theorem 1 relates to that slot).  `whnfCore` / `whnf` / `defeq`
are the *full* knot's at the same fuel — the io lane consumes the
certified reduction and definitional equality and never supplies them — and
`infer` is `inferBodyIO` tied to the io knot one level down.  The full knot
never mentions this one: that asymmetry is con-leche's mode-provenance
discipline, and it survives the change of representation unchanged.

**Class (S) in the census, twinned anyway.**  con-leche's Rust port skips
these three ("the port's `infer_at_i` carries the io grade as a runtime
flag"), because the Rust has one knot.  The arena has one knot too — the
memoized `coreKnot` — so this lane is, here as in con-leche, the *statement
subject* the io claims will be phrased at rather than a thing the checker
runs.  It is twinned because P3 will need it to state the knot equations,
and because it costs twelve lines.

**No memo.**  con-leche's leaf lane is unmemoized (it is a specification,
not an executed core), and so is this one: adding a table here would give
the io grade two of them and break DESIGN §8.3's lesson 9 ("a hit in one
grade never serves another") in the other direction.
-/
module

public import ConRon.Arena.Core

@[expose] public section

namespace ConRon.Arena

open ConLeche

/-- con-leche: ConLeche/Kernel/TypeChecker.lean:82-89 inferTypeIO
-- con-leche: CHANGED since f5224f94 — re-port, re-test, re-prove CoreIO.coreKnotIO_bridge, then delete this line
con-leche: ConLeche/Kernel/Core.lean:141-147 CoreFns.ioView — **the io
knot** (the leaf lane).  Its own `inferIO` slot is the io body again: the io
grade is idempotent, there being nothing below io to select. -/
def coreKnotIO (mode : CheckMode) (eager : Bool) (fe : IFEnv) : Nat → CoreFnsA
  | 0 =>
    { whnfCore := fun _ _ _ => fail (.internal "fuel exhausted: whnfCore")
      whnfCoreIn := fun _ _ => fail (.internal "fuel exhausted: whnfCore")
      whnf := fun _ _ => fail (.internal "fuel exhausted: whnf")
      whnfIn := fun _ _ => fail (.internal "fuel exhausted: whnf")
      whnfRule := fun _ _ => fail (.internal "fuel exhausted: whnf")
      infer := fun _ _ => fail (.internal "fuel exhausted: infer")
      defeq := fun _ _ _ => fail (.internal "fuel exhausted: defeq")
      defeqE := fun _ _ _ => fail (.internal "fuel exhausted: defeq")
      inferIO := fun _ _ => fail (.internal "fuel exhausted: infer") }
  | fuel + 1 =>
    { whnfCore := (coreKnot mode eager fe id (fuel + 1)).whnfCore
      whnfCoreIn := (coreKnot mode eager fe id (fuel + 1)).whnfCoreIn
      whnf := (coreKnot mode eager fe id (fuel + 1)).whnf
      whnfIn := (coreKnot mode eager fe id (fuel + 1)).whnfIn
      whnfRule := (coreKnot mode eager fe id (fuel + 1)).whnfRule
      defeq := (coreKnot mode eager fe id (fuel + 1)).defeq
      defeqE := (coreKnot mode eager fe id (fuel + 1)).defeqE
      infer := fun d e => inferBodyIO (coreKnotIO mode eager fe fuel) fe d e
      inferIO := fun d e => inferBodyIO (coreKnotIO mode eager fe fuel) fe d e }

end ConRon.Arena
