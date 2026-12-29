/-
# `ConRon.Bridge.Checker.Decl` — what each of `checkDecl`'s arms concludes

`Arena/CheckDecl.lean`'s `checkDecl` is its own checks (`checkDeclKind`, a
six-way match) followed by the reserved names' check (`basisNamesOk`).  There is
one bridge theorem per arm of `checkDeclKind`, all with the same conclusion
(`DeclKindOut` below); `Bridge/Checker/Fold.lean`'s `Arena.checkDeclKind_bridge`
is `cases pd` over them, and `Arena.checkDecl_bridge` adds the reserved names'
check, which is what keeps the per-declaration theorem — the one DESIGN §8.2
states — free of arm-specific hypotheses.

## What an arm concludes

`DeclOut` has four clauses; the fourth is §8.2's:

    ∃ env', ConLeche.checkDecl (.verified lim) (pureOps (.verified lim)) s.pins.allowAxioms pinsP env d = .ok env'

The three before it are what the next job on the same worker needs: the store
invariant survives, the arena only grew, the pin table is untouched.  The
environment the arm built is not handed on: a job's environment is dropped with
its scratch tier, and the next record checks at its own view of the stream's
index.

## The pins

`pins : List INatOpPinSet` on the arena side and `pinsP : List NatOpPinSet` on
con-leche's are related by `PinsDenote`, interned once by `internAllPins`
before the fold starts (`Bridge/Checker/Pins.lean`).  They are a PARAMETER of
`checkDecl` on both sides and no arm changes them, so the relation is a
standing hypothesis of every theorem here.

## Where the arms are

The seven arm theorems are in `Bridge/Checker/Arms.lean`, because proving
them needs `Bridge/Checker/Base.lean`, `DeclVal.lean` and `Basis.lean`, all
three of which import THIS module for `DeclOut` and `PinsDenote`.  What each
arm needs:

| arm | what it needs |
|---|---|
| `defn` | `checkConstantVal` + `checkDefnVal` + the two `Nat`-pin gates |
| `thm` / `opaque` | `checkConstantVal` + the value check; `opaque` also the `reduce*` pin gate |
| `axiom` | `Bridge/Checker/Basis.lean`'s `matchesPin` and the four standard/trust shape tests |
| `basis` | `Bridge/Checker/Basis.lean`'s `checkBasisDecl` |
| `ind` | **nothing here** — it is `IndSpec`, the named hypothesis |
| `quot` | `quotPinHit`'s exactness |

Every one of them bottoms out in `checkConstantVal_bridge`
(`Bridge/Checker/Base.lean`), which bottoms out in `KnotSpec`.
-/
module

public import ConLeche.Verify.EnvWF
public import ConRon.Bridge.EnvDenote
public import ConRon.Bridge.StateOK
public import ConLeche.Kernel.CheckDecl

public section

namespace ConRon.Bridge

set_option autoImplicit false

open ConLeche ConRon.Arena

variable {lim : Nat}

/-! ## The interned pin variants denote -/

/-- con-leche: ConLeche/Kernel/NatOpPinSet.lean:35-68 NatOpPinSet — an
interned type-pin list denotes con-leche's, pair by pair and in order. -/
@[expose] def TypePinsDenote (st : EStore) :
    List (NIdx × EIdx) → List (ConLeche.Name × Expr) → Prop
  | [], [] => True
  | p :: ps, q :: qs =>
    denoteN st.ns p.1 = some q.1 ∧ denoteE st p.2 = some q.2 ∧ TypePinsDenote st ps qs
  | _, _ => False

/-- con-leche: none — a type-pin list's denotation transports across an
append. -/
theorem TypePinsDenote.mono {st st' : EStore} (hx : Ext st st') :
    ∀ ps qs, TypePinsDenote st ps qs → TypePinsDenote st' ps qs
  | [], [], _ => trivial
  | _ :: ps, _ :: qs, ⟨h1, h2, h3⟩ =>
    ⟨denoteN_ext h1 hx, denote_ext h2 hx, TypePinsDenote.mono hx ps qs h3⟩
  | [], _ :: _, h => h.elim
  | _ :: _, [], h => h.elim

/-- con-leche: ConLeche/Kernel/NatOpPinSet.lean:35-68 NatOpPinSet — one
interned pin variant denotes con-leche's: the toolchain string is carried
verbatim, each of the sixteen terms denotes its counterpart and each of the
eight type-pin lists its own. -/
structure PinSetDenote (st : EStore) (p : INatOpPinSet) (q : NatOpPinSet) :
    Prop where
  toolchain : p.toolchain = q.toolchain
  divPin : denoteE st p.divPin = some q.divPin
  modPin : denoteE st p.modPin = some q.modPin
  gcdPin : denoteE st p.gcdPin = some q.gcdPin
  landPin : denoteE st p.landPin = some q.landPin
  lorPin : denoteE st p.lorPin = some q.lorPin
  xorPin : denoteE st p.xorPin = some q.xorPin
  shiftLeftPin : denoteE st p.shiftLeftPin = some q.shiftLeftPin
  shiftRightPin : denoteE st p.shiftRightPin = some q.shiftRightPin
  stringPin : denoteE st p.stringPin = some q.stringPin
  ofListPin : denoteE st p.ofListPin = some q.ofListPin
  divProofs : Frontend.denoteEList st p.divProofs = some q.divProofs
  modProofs : Frontend.denoteEList st p.modProofs = some q.modProofs
  gcdProofs : Frontend.denoteEList st p.gcdProofs = some q.gcdProofs
  landProofs : Frontend.denoteEList st p.landProofs = some q.landProofs
  lorProofs : Frontend.denoteEList st p.lorProofs = some q.lorProofs
  xorProofs : Frontend.denoteEList st p.xorProofs = some q.xorProofs
  shiftLeftProofs : Frontend.denoteEList st p.shiftLeftProofs
    = some q.shiftLeftProofs
  shiftRightProofs : Frontend.denoteEList st p.shiftRightProofs
    = some q.shiftRightProofs
  stringProofs : Frontend.denoteEList st p.stringProofs = some q.stringProofs
  ofListProofs : Frontend.denoteEList st p.ofListProofs = some q.ofListProofs
  charOfNatProofs : Frontend.denoteEList st p.charOfNatProofs = some q.charOfNatProofs
  divTypePins : TypePinsDenote st p.divTypePins q.divTypePins
  modTypePins : TypePinsDenote st p.modTypePins q.modTypePins
  gcdTypePins : TypePinsDenote st p.gcdTypePins q.gcdTypePins
  landTypePins : TypePinsDenote st p.landTypePins q.landTypePins
  lorTypePins : TypePinsDenote st p.lorTypePins q.lorTypePins
  xorTypePins : TypePinsDenote st p.xorTypePins q.xorTypePins
  shiftLeftTypePins : TypePinsDenote st p.shiftLeftTypePins q.shiftLeftTypePins
  shiftRightTypePins : TypePinsDenote st p.shiftRightTypePins q.shiftRightTypePins
  stringTypePins : TypePinsDenote st p.stringTypePins q.stringTypePins
  ofListTypePins : TypePinsDenote st p.ofListTypePins q.ofListTypePins
  charOfNatTypePins : TypePinsDenote st p.charOfNatTypePins q.charOfNatTypePins

/-- con-leche: ConLeche/Kernel/NatOpPins.lean:84-90 _ — the interned pin LIST
denotes con-leche's, variant by variant and in order (the order is the order
the install gate tries them, so it is part of the statement). -/
@[expose] def PinsDenote (st : EStore) : List INatOpPinSet → List NatOpPinSet → Prop
  | [], [] => True
  | p :: ps, q :: qs => PinSetDenote st p q ∧ PinsDenote st ps qs
  | _, _ => False

/-- con-leche: none — the pin list's denotation transports across an
append. -/
theorem PinsDenote.mono {st st' : EStore} (hx : Ext st st') :
    ∀ ps qs, PinsDenote st ps qs → PinsDenote st' ps qs := by
  intro ps
  induction ps with
  | nil => intro qs h; cases qs <;> exact h
  | cons a as ih =>
    intro qs h
    cases qs with
    | nil => exact h
    | cons b bs =>
      obtain ⟨h1, h2⟩ := h
      refine ⟨?_, ih bs h2⟩
      exact {
        toolchain := h1.toolchain
        divPin := hx.expr _ _ h1.divPin
        modPin := hx.expr _ _ h1.modPin
        gcdPin := hx.expr _ _ h1.gcdPin
        landPin := hx.expr _ _ h1.landPin
        lorPin := hx.expr _ _ h1.lorPin
        xorPin := hx.expr _ _ h1.xorPin
        shiftLeftPin := hx.expr _ _ h1.shiftLeftPin
        shiftRightPin := hx.expr _ _ h1.shiftRightPin
        stringPin := hx.expr _ _ h1.stringPin
        ofListPin := hx.expr _ _ h1.ofListPin
        divProofs := denoteEList_ext hx _ _ h1.divProofs
        modProofs := denoteEList_ext hx _ _ h1.modProofs
        gcdProofs := denoteEList_ext hx _ _ h1.gcdProofs
        landProofs := denoteEList_ext hx _ _ h1.landProofs
        lorProofs := denoteEList_ext hx _ _ h1.lorProofs
        xorProofs := denoteEList_ext hx _ _ h1.xorProofs
        shiftLeftProofs := denoteEList_ext hx _ _ h1.shiftLeftProofs
        shiftRightProofs := denoteEList_ext hx _ _ h1.shiftRightProofs
        stringProofs := denoteEList_ext hx _ _ h1.stringProofs
        ofListProofs := denoteEList_ext hx _ _ h1.ofListProofs
        charOfNatProofs := denoteEList_ext hx _ _ h1.charOfNatProofs
        divTypePins := TypePinsDenote.mono hx _ _ h1.divTypePins
        modTypePins := TypePinsDenote.mono hx _ _ h1.modTypePins
        gcdTypePins := TypePinsDenote.mono hx _ _ h1.gcdTypePins
        landTypePins := TypePinsDenote.mono hx _ _ h1.landTypePins
        lorTypePins := TypePinsDenote.mono hx _ _ h1.lorTypePins
        xorTypePins := TypePinsDenote.mono hx _ _ h1.xorTypePins
        shiftLeftTypePins := TypePinsDenote.mono hx _ _ h1.shiftLeftTypePins
        shiftRightTypePins := TypePinsDenote.mono hx _ _ h1.shiftRightTypePins
        stringTypePins := TypePinsDenote.mono hx _ _ h1.stringTypePins
        ofListTypePins := TypePinsDenote.mono hx _ _ h1.ofListTypePins
        charOfNatTypePins := TypePinsDenote.mono hx _ _ h1.charOfNatTypePins }

/-! ## What an arm concludes -/

/-- con-leche: ConLeche/Verify/Cached/BridgeC.lean:281 checkDeclStepC_run —
**the per-declaration bridge's conclusion**, at one `checkDecl` call: the store
invariant survives, the arena only grew, the pin table is untouched, and
con-leche's pure `checkDecl` accepts the denoted declaration.

What the environment becomes is not here: con-leche's `checkDecl` pushes what
the declaration says (con-leche's `checkDecl_pushes`, `Verify/Cached/PureRun.lean`), and the next record's view
is read off the stream's index, not off this run's environment. -/
structure DeclOut (lim : Nat) (pinsP : List NatOpPinSet) (env : Env)
    (d : Declaration) (s : AState) (s' : AState) : Prop where
  state : StateOK s'
  ext : Ext s.store s'.store
  pins : s'.pins = s.pins
  run : ∃ env',
    ConLeche.checkDecl (.verified lim) (ConLeche.pureOps (.verified lim)) s.pins.allowAxioms pinsP env d =
      .ok env'

/-- con-leche: ConLeche/Kernel/CheckDecl.lean:27-164 checkDeclKind — **what an
arm concludes**: `DeclOut`'s clauses at the declaration's own checks
(`checkDeclKind`), which `Arena.checkDecl_bridge` composes with the string
literal's gates around it and the reserved names' check after it.  At the
declaration that stores `String` the arm also says that the index it hands back
answers the environment con-leche's step built (`IFEnvOK`): the gate after it
(`strGateAfter`) reads `String`'s table there. -/
structure DeclKindOut (lim : Nat) (pinsP : List NatOpPinSet) (env : Env)
    (d : Declaration) (fe' : IFEnv) (s : AState) (s' : AState) : Prop where
  state : StateOK s'
  ext : Ext s.store s'.store
  pins : s'.pins = s.pins
  run : ∃ env',
    ConLeche.checkDeclKind (ConLeche.pureOps (.verified lim)) s.pins.allowAxioms pinsP env d = .ok env' ∧
      (ConLeche.declStoresString d = true → IFEnvOK env' fe' s')

end ConRon.Bridge
