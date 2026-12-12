/-
# `ConRon.Arena.NatOpPinSet` — one toolchain's `Nat`-operation pins, over handles

The twin of `ConLeche/Kernel/NatOpPinSet.lean` (the record) and of
`ConLeche/Kernel/NatOpPins.lean` (the `#load_natop_pins` splice that fills
it, one variant per committed dump under con-leche's `pins/`).

Twenty-four of the record's twenty-five fields carry terms — eight pinned
defining expressions, eight certificate-proof lists and eight type-pin lists —
so the record is DESIGN §8's census class (T) and its twin is the same
twenty-five fields with `Expr ↦ EIdx` and `Name ↦ NIdx`.
The pin DATA itself is con-leche's: DESIGN §8.6 P2d says to "intern con-leche's
`natOpPinSets` `Expr`s into the persistent tier at startup — a one-time tree
walk", which is `internPinSets` below, called by `Arena/Checker.lean`'s
`internAllPins`.  `Modeller`-style indirection is explicitly NOT wanted here:
the pins are data the checker reads, not a seam.
-/
module

public import ConLeche.Kernel.NatOpPinSet
public import ConRon.Arena.Intern

@[expose] public section

namespace ConRon.Arena

open ConLeche

/-- con-leche: ConLeche/Kernel/NatOpPinSet.lean:35-88 NatOpPinSet — the pins
of one toolchain: eight pinned defining expressions, eight certificate-proof
lists and eight type-pin lists, in the order of `natDivModNames`' family
(`div`, `mod`, `gcd`, `land`, `lor`, `xor`, `shiftLeft`, `shiftRight`), then
`String`'s and `String.ofList`'s value pins, the UTF-8, `String.ofList` and
`Char.ofNat` certificates and their type pins (con-leche tasks #657, #662),
plus the toolchain string for diagnostics.  A type pin `(n, ty)` says that the
constant `n`, which the operation's certificates use, has type `ty` in that
toolchain. -/
structure INatOpPinSet where
  /-- The generating toolchain, named in the decline message when no variant
  matches. -/
  toolchain : String
  divPin : EIdx
  modPin : EIdx
  gcdPin : EIdx
  landPin : EIdx
  lorPin : EIdx
  xorPin : EIdx
  shiftLeftPin : EIdx
  shiftRightPin : EIdx
  stringPin : EIdx
  ofListPin : EIdx
  divProofs : List EIdx
  modProofs : List EIdx
  gcdProofs : List EIdx
  landProofs : List EIdx
  lorProofs : List EIdx
  xorProofs : List EIdx
  shiftLeftProofs : List EIdx
  shiftRightProofs : List EIdx
  stringProofs : List EIdx
  ofListProofs : List EIdx
  charOfNatProofs : List EIdx
  divTypePins : List (NIdx × EIdx)
  modTypePins : List (NIdx × EIdx)
  gcdTypePins : List (NIdx × EIdx)
  landTypePins : List (NIdx × EIdx)
  lorTypePins : List (NIdx × EIdx)
  xorTypePins : List (NIdx × EIdx)
  shiftLeftTypePins : List (NIdx × EIdx)
  shiftRightTypePins : List (NIdx × EIdx)
  stringTypePins : List (NIdx × EIdx)
  ofListTypePins : List (NIdx × EIdx)
  charOfNatTypePins : List (NIdx × EIdx)

/-- con-leche: ConLeche/Kernel/NatOpPins.lean:77-81 _ — one type-pin list:
-- con-leche: CHANGED since ae06c0a0 — re-port, re-test, re-prove NatOpPinSet.internTypePins_bridge, then delete this line
each name and each type interned, in list order. -/
def internTypePins : List (ConLeche.Name × ConLeche.Expr) → AM (List (NIdx × EIdx))
  | [] => pure []
  | p :: rest => do
    let n ← internName p.1
    let t ← internExpr p.2
    let r ← internTypePins rest
    pure ((n, t) :: r)

/-- con-leche: ConLeche/Kernel/NatOpPins.lean:77-81 _ — the literal
-- con-leche: CHANGED since ae06c0a0 — re-port, re-test, re-prove NatOpPinSet.internPinSetLitTypePins_bridge, then delete this line
certificates' three type-pin lists (con-leche tasks #657, #662), written into
the record last. -/
def internPinSetLitTypePins (ps : NatOpPinSet) (s : INatOpPinSet) : AM INatOpPinSet := do
  let stp ← internTypePins ps.stringTypePins
  let otp ← internTypePins ps.ofListTypePins
  let ctp ← internTypePins ps.charOfNatTypePins
  pure { s with
    stringTypePins := stp
    ofListTypePins := otp
    charOfNatTypePins := ctp }

/-- con-leche: ConLeche/Kernel/NatOpPins.lean:77-81 _ — the eight type-pin
-- con-leche: CHANGED since ae06c0a0 — re-port, re-test, re-prove NatOpPinSet.internPinSetTypePins_bridge, then delete this line
lists, written into the record the term fields built (its type-pin fields
empty until here), then the literal certificates' three
(`internPinSetLitTypePins`). -/
def internPinSetTypePins (ps : NatOpPinSet) (s : INatOpPinSet) : AM INatOpPinSet := do
  let dtp ← internTypePins ps.divTypePins
  let mtp ← internTypePins ps.modTypePins
  let gtp ← internTypePins ps.gcdTypePins
  let latp ← internTypePins ps.landTypePins
  let lotp ← internTypePins ps.lorTypePins
  let xtp ← internTypePins ps.xorTypePins
  let sltp ← internTypePins ps.shiftLeftTypePins
  let srtp ← internTypePins ps.shiftRightTypePins
  internPinSetLitTypePins ps { s with
    divTypePins := dtp
    modTypePins := mtp
    gcdTypePins := gtp
    landTypePins := latp
    lorTypePins := lotp
    xorTypePins := xtp
    shiftLeftTypePins := sltp
    shiftRightTypePins := srtp }

/-- con-leche: ConLeche/Kernel/NatOpPins.lean:77-81 _ — the literal
-- con-leche: CHANGED since ae06c0a0 — re-port, re-test, re-prove NatOpPinSet.internPinSetLits_bridge, then delete this line
certificates' fields (con-leche tasks #657, #662): `String`'s and
`String.ofList`'s value pins and the three proof lists, written into the record
the sixteen term fields built (their slots a placeholder until here), then the
type-pin lists (`internPinSetTypePins`). -/
def internPinSetLits (ps : NatOpPinSet) (s : INatOpPinSet) : AM INatOpPinSet := do
  let sp ← internExpr ps.stringPin
  let op ← internExpr ps.ofListPin
  let sc ← internExprList ps.stringProofs
  let oc ← internExprList ps.ofListProofs
  let cc ← internExprList ps.charOfNatProofs
  internPinSetTypePins ps { s with
    stringPin := sp
    ofListPin := op
    stringProofs := sc
    ofListProofs := oc
    charOfNatProofs := cc }

/-- con-leche: ConLeche/Kernel/NatOpPins.lean:77-81 _ — intern one pin
-- con-leche: CHANGED since ae06c0a0 — re-port, re-test, re-prove NatOpPinSet.internPinSet_bridge, then delete this line
variant: the one-time tree walk of DESIGN §8.6 P2d, thirty-two fields
deep: the sixteen term fields here, the literal certificates' five
(`internPinSetLits`), the eleven type-pin lists (`internPinSetTypePins`).  The
two literal pin slots hold `modPin` until `internPinSetLits` writes them, as
the Rust's placeholder does. -/
def internPinSet (ps : NatOpPinSet) : AM INatOpPinSet := do
  let dp ← internExpr ps.divPin
  let mp ← internExpr ps.modPin
  let gp ← internExpr ps.gcdPin
  let lap ← internExpr ps.landPin
  let lop ← internExpr ps.lorPin
  let xp ← internExpr ps.xorPin
  let slp ← internExpr ps.shiftLeftPin
  let srp ← internExpr ps.shiftRightPin
  let dc ← internExprList ps.divProofs
  let mc ← internExprList ps.modProofs
  let gc ← internExprList ps.gcdProofs
  let lac ← internExprList ps.landProofs
  let loc ← internExprList ps.lorProofs
  let xc ← internExprList ps.xorProofs
  let slc ← internExprList ps.shiftLeftProofs
  let src ← internExprList ps.shiftRightProofs
  internPinSetLits ps ⟨ps.toolchain, dp, mp, gp, lap, lop, xp, slp, srp, mp, mp,
    dc, mc, gc, lac, loc, xc, slc, src, [], [], [],
    [], [], [], [], [], [], [], [], [], [], []⟩

/-- con-leche: ConLeche/Kernel/NatOpPins.lean:77-81 _ — intern the variant
-- con-leche: CHANGED since ae06c0a0 — re-port, re-test, re-prove NatOpPinSet.internPinSets_bridge, then delete this line
LIST, in the order the install gate tries them. -/
def internPinSets : List NatOpPinSet → AM (List INatOpPinSet)
  | [] => pure []
  | ps :: rest => do
    let h ← internPinSet ps
    let hs ← internPinSets rest
    pure (h :: hs)

end ConRon.Arena
