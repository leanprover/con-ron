/-
# `ConRon.Bridge.Checker.StrCert` — the string literal's gates

The declaration that stores `String` is the string literal's (con-leche task #657):
before its own checks, `strGateBefore` checks the UTF-8 certificates in the
environment before it (`checkStrCertPin`: the certificates' environment, the
pinned statements, the variant loop over the pin sets); after them,
`strGateAfter` checks that `String` is the structure the literal is a value of
(`strGateOk`).  This module is their THEOREM 1, laid out as the `Nat.div`/
`Nat.mod` gate's (`Bridge/Checker/DivMod.lean`): every step of the variant loop
is a boolean decision both sides take alike — the guards are exact, the
attempt's answer is con-leche's — and an accepting arena run is an accepting
pure run.  The statements and the environment reads are
`Bridge/Checker/StrCertStmts.lean`'s.

**Failing gates.**  Both gates throw (a decline, `notImplemented`, or
`strTableError`); THEOREM 1 assumes the arena run accepted, so a throwing branch
is discharged by `AM.Never.fail` inside these proofs and the consumer only ever
sees the accepting conclusion.
-/
module

public import ConRon.Bridge.Checker.DivMod
public import ConRon.Bridge.Checker.StrCertStmts
public import ConRon.Arena.CheckDecl
public import ConRon.Bridge.Checker.TypePins
import ConRon.Bridge.Checker.Base
import ConRon.Bridge.Checker.Names
import ConRon.Bridge.Checker.Readback
import ConRon.Bridge.Core.Walks.Nat
import ConRon.Bridge.Core.Walks.StrLit
import ConRon.Bridge.Core.Walks.ProjLit
import ConRon.Bridge.Specs
import ConRon.Bridge.SpecsL
import ConRon.Bridge.GrindAttr
import ConLeche.Verify.Cached.BridgeCS1
import ConLeche.Verify.BridgeWfImp

public section

open ConLeche ConRon.Arena Std.WP

namespace ConRon.Bridge

set_option autoImplicit false
set_option experimental.vcgen true

open scoped Lean.Order
open ConRon.Bridge.Core

attribute [local bridge_grind =] Core.denoteEView_fvar_map
attribute [local bridge_grind ←] viewOK_fvar

variable {lim : Nat}

/-! ## The applied certificate -/

/-- con-leche: ConLeche/Kernel/Checker.lean:466-476 strCertApplied — **THEOREM 1 for
`strCertApplied`**: the vendored proof applied to the statement's variables and
hypotheses, interned. -/
theorem strCertApplied_spec {knot : KnotInv} {env : Env} {fe : IFEnv} (s₀ : AState)
    (p : EIdx) (vars : Nat) (hs : List EIdx) (P : Expr) (HS : List Expr)
    (hok : CheckOK knot env fe s₀) (hp : denoteE s₀.store p = some P)
    (hh : Frontend.denoteEList s₀.store hs = some HS) :
    ⦃fun s => s = s₀⦄ Arena.strCertApplied p vars hs
    ⦃fun r s' => CheckOK knot env fe s' ∧ Ext s₀.store s'.store ∧ s'.pins = s₀.pins ∧
        denoteE s'.store r = some (ConLeche.strCertApplied P vars HS); ⊤⦄ := by
  match hs, HS, hh with
  | [], HS, hh =>
    obtain rfl := denoteEList_nil_inv hh
    sym only [bridge_grind, ConLeche.strCertApplied, listU8TyE] =>
      vcgen [Arena.strCertApplied, natVar_spec (knot := knot) (env := env) (fe := fe),
        listU8Ty_spec (knot := knot) (env := env) (fe := fe),
        internE_specC (knot := knot) (env := env) (fe := fe)] <;>
      -- `gen := 16`, `ematch := 10`: the applied spine's nodes carried along the
      -- interns' extension chain
      finish (gen := 16) (ematch := 10)
  | [h1], HS, hh =>
    obtain ⟨H1, t, hh1, ht, rfl⟩ := denoteEList_cons_inv hh
    obtain rfl := denoteEList_nil_inv ht
    sym only [bridge_grind, ConLeche.strCertApplied, listU8TyE] =>
      vcgen [Arena.strCertApplied, natVar_spec (knot := knot) (env := env) (fe := fe),
        listU8Ty_spec (knot := knot) (env := env) (fe := fe),
        internE_specC (knot := knot) (env := env) (fe := fe)] <;>
      -- `gen := 16`, `ematch := 10`: the applied spine's nodes carried along the
      -- interns' extension chain
      finish (gen := 16) (ematch := 10)
  | [h1, h2], HS, hh =>
    obtain ⟨H1, t, hh1, ht, rfl⟩ := denoteEList_cons_inv hh
    obtain ⟨H2, t', hh2, ht', rfl⟩ := denoteEList_cons_inv ht
    obtain rfl := denoteEList_nil_inv ht'
    sym only [bridge_grind, ConLeche.strCertApplied, listU8TyE] =>
      vcgen [Arena.strCertApplied, natVar_spec (knot := knot) (env := env) (fe := fe),
        listU8Ty_spec (knot := knot) (env := env) (fe := fe),
        internE_specC (knot := knot) (env := env) (fe := fe)] <;>
      -- `gen := 16`, `ematch := 10`: the applied spine's nodes carried along the
      -- interns' extension chain
      finish (gen := 16) (ematch := 10)
  | h1 :: h2 :: h3 :: t, HS, hh =>
    obtain ⟨H1, t1, hh1, ht1, rfl⟩ := denoteEList_cons_inv hh
    obtain ⟨H2, t2, hh2, ht2, rfl⟩ := denoteEList_cons_inv ht1
    obtain ⟨H3, t3, hh3, ht3, rfl⟩ := denoteEList_cons_inv ht2
    sym only [bridge_grind, ConLeche.strCertApplied, listU8TyE] =>
      vcgen [Arena.strCertApplied, natVar_spec (knot := knot) (env := env) (fe := fe),
        listU8Ty_spec (knot := knot) (env := env) (fe := fe),
        internE_specC (knot := knot) (env := env) (fe := fe)] <;>
      -- `gen := 16`, `ematch := 10`: the applied spine's nodes carried along the
      -- interns' extension chain
      finish (gen := 16) (ematch := 10)

/-! ## The certificates' syntactic guards -/

/-- con-leche: ConLeche/Kernel/Checker.lean:478-482 strCertGuard — the guard in the
twin's grouping: the proof's four ground guards, then the statement's. -/
theorem strCertGuard_eq (env : Env) (hyps : List Expr) (concl proof : Expr) :
    ConLeche.strCertGuard env hyps concl proof =
      ((proof.looseBVarsBounded 0 && (!proof.hasFvar &&
        (proof.allLevelParamsDefined [] && proof.constsResolve env))) &&
        ((hyps.all fun h => h.constsResolve env) && concl.constsResolve env)) := by
  simp only [ConLeche.strCertGuard, Bool.and_assoc]

/-- con-leche: ConLeche/Kernel/Checker.lean:478-482 strCertGuard — **one certificate's
syntactic guards** (`litCertGuard`): the four ground walks on the proof
(`pinGuardWalk_run`), the hypotheses' and the conclusion's constants. -/
theorem litCertGuard_runsC {env : Env} {fe : IFEnv} {hyps : List EIdx} {concl proof : EIdx}
    {HS : List Expr} {C P : Expr} {s : AState} (hck : CheckOK lim env fe s)
    (hh : Frontend.denoteEList s.store hyps = some HS) (hc : denoteE s.store concl = some C)
    (hp : denoteE s.store proof = some P) :
    RunsC lim env fe (Arena.litCertGuard fe hyps concl proof) s
      (ConLeche.strCertGuard env HS C P) := by
  rw [strCertGuard_eq]
  unfold Arena.litCertGuard
  refine RunsC.bind fun {g s1} g1 => ?_
  simp only [Arena.groundGuards] at g1
  obtain ⟨hck1, hx1, hp1, rfl⟩ := pinGuardWalk_run hck (Ext.refl _) rfl hp g1
  have c1 : CoreStep lim env fe s s1 := ⟨hck1, hx1, hp1⟩
  refine ⟨c1, RunsC.guard hck1 rfl fun _ => ?_⟩
  refine RunsC.bindB (constsResolveAll_runsC hyps HS hck1 (denoteEList_ext hx1 _ _ hh))
    fun {s2} c2 => ?_
  exact RunsC.guard c2.ok rfl fun _ => crF_runsC c2.ok (denote_ext hc (hx1.trans c2.ext))

/-- con-leche: ConLeche/Kernel/Checker.lean:528-534 strPinGuard — the certificates'
guards over the zip of the statements and the proofs, as a recursion (con-leche's
`List.all` closure, named). -/
@[expose] def strPinGuardGoP (env : Env) :
    List (Nat × List Expr × Expr) → List Expr → Bool
  | [], _ => true
  | _, [] => true
  | (_, hyps, concl) :: srest, proof :: prest =>
    ConLeche.strCertGuard env hyps concl proof && strPinGuardGoP env srest prest

theorem strPinGuardGoP_eq (env : Env) :
    ∀ (xs : List (Nat × List Expr × Expr)) (ps : List Expr),
      strPinGuardGoP env xs ps =
        (xs.zip ps).all (fun p => ConLeche.strCertGuard env p.1.2.1 p.1.2.2 p.2)
  | [], _ => by simp [strPinGuardGoP]
  | _ :: _, [] => by simp [strPinGuardGoP]
  | (_, _, _) :: xs, _ :: ps => by
    simp only [strPinGuardGoP, List.zip_cons_cons, List.all_cons, strPinGuardGoP_eq env xs ps]

/-- con-leche: ConLeche/Kernel/Checker.lean:528-534 strPinGuard — **the certificates'
guards over the zip** (`strPinGuardGo`), one `litCertGuard_runsC` per pair. -/
theorem strPinGuardGo_runsC {env : Env} {fe : IFEnv} :
    ∀ (stmts : List (Nat × List EIdx × EIdx)) (xs : List (Nat × List Expr × Expr))
      (proofs : List EIdx) (ps : List Expr) (s : AState), CheckOK lim env fe s →
      denoteStmts s.store stmts = some xs → Frontend.denoteEList s.store proofs = some ps →
      RunsC lim env fe (Arena.strPinGuardGo fe stmts proofs) s (strPinGuardGoP env xs ps) := by
  intro stmts
  induction stmts with
  | nil =>
    intro xs proofs ps s hck hd _
    simp only [denoteStmts, Option.some.injEq] at hd
    subst hd
    simp only [Arena.strPinGuardGo, strPinGuardGoP]
    exact RunsC.ret hck
  | cons st srest ih =>
    intro xs proofs ps s hck hd hp
    obtain ⟨v, hyps, concl⟩ := st
    simp only [denoteStmts, denoteStmt, opt2_eq_some_iff] at hd
    obtain ⟨x, xr, ⟨HS, C, hHS, hC, rfl⟩, hxr, rfl⟩ := hd
    cases proofs with
    | nil =>
      obtain rfl := denoteEList_nil_inv hp
      simp only [Arena.strPinGuardGo, strPinGuardGoP]
      exact RunsC.ret hck
    | cons pf prest =>
      obtain ⟨P, pr, hP, hpr, rfl⟩ := denoteEList_cons_inv hp
      simp only [Arena.strPinGuardGo, strPinGuardGoP, stmtE]
      refine RunsC.bindB (litCertGuard_runsC hck hHS hC hP) fun {s1} c1 => ?_
      exact RunsC.guardT c1.ok rfl fun _ =>
        ih xr prest pr s1 c1.ok (denoteStmts_ext c1.ext _ _ hxr) (denoteEList_ext c1.ext _ _ hpr)

/-- con-leche: ConLeche/Kernel/Checker.lean:528-534 strPinGuard — the guard in the
twin's grouping. -/
theorem strPinGuard_eq (env : Env) (ps : NatOpPinSet) :
    ConLeche.strPinGuard env ps =
      (strPinGuardGoP env ConLeche.strCertStmts ps.stringProofs &&
        (typePinsGuardP env ps.stringTypePins &&
          (ps.stringPin.looseBVarsBounded 0 && (!ps.stringPin.hasFvar &&
            (ps.stringPin.allLevelParamsDefined [] && ps.stringPin.constsResolve env))))) := by
  simp only [ConLeche.strPinGuard, strPinGuardGoP_eq, typePinsGuardP_eq, Bool.and_assoc]

/-- con-leche: ConLeche/Kernel/Checker.lean:528-534 strPinGuard — **one variant's
ground guard**: its certificates' (`strPinGuardGo_runsC`), its type pins'
(`typePinsGuard_spec`) and its pin's four (`pinGuardWalk_run`). -/
theorem strPinGuard_runsC {env : Env} {fe : IFEnv} {stmts : List (Nat × List EIdx × EIdx)}
    {ps : INatOpPinSet} {psP : NatOpPinSet} {s : AState} (hck : CheckOK lim env fe s)
    (hst : denoteStmts s.store stmts = some ConLeche.strCertStmts)
    (hps : PinSetDenote s.store ps psP) :
    RunsC lim env fe (Arena.strPinGuard fe stmts ps) s (ConLeche.strPinGuard env psP) := by
  rw [strPinGuard_eq]
  unfold Arena.strPinGuard
  refine RunsC.bindB (strPinGuardGo_runsC stmts _ _ _ s hck hst hps.stringProofs)
    fun {s1} c1 => ?_
  refine RunsC.guard c1.ok rfl fun _ => ?_
  have hps1 := (PinsDenote.mono c1.ext [ps] [psP] ⟨hps, trivial⟩).1
  refine RunsC.bind fun {g s2} g2 => ?_
  obtain ⟨hck2, hx2, hp2, rfl⟩ := AM.of_run (P := fun t => t = s1) rfl g2
    (typePinsGuard_spec _ _ s1 c1.ok hps1.stringTypePins)
  have c2 : CoreStep lim env fe s1 s2 := ⟨hck2, hx2, hp2⟩
  refine ⟨c2, RunsC.guard hck2 rfl fun _ r s' g3 => ?_⟩
  simp only [Arena.groundGuards] at g3
  obtain ⟨hck3, hx3, hp3, rfl⟩ := pinGuardWalk_run hck2 (Ext.refl _) rfl
    (denote_ext hps1.stringPin hx2) g3
  exact ⟨⟨hck3, hx3, hp3⟩, rfl⟩

/-! ## One variant's attempt -/

/-- con-leche: ConLeche/Kernel/Checker.lean:484-496 checkStrCerts — one certificate's
clause. -/
theorem checkStrCerts_cons_pure {cfg : CoreConfig} {env : Env} {vars : Nat}
    {hyps : List Expr} {concl proof tp : Expr} {srest : List (Nat × List Expr × Expr)}
    {prest : List Expr} (hg : ConLeche.strCertGuard env hyps concl proof = true)
    (h2 : ConLeche.inferTypeCore cfg false env 4 (ConLeche.strCertApplied proof vars hyps)
      = .ok tp)
    (h3 : ConLeche.isDefEqCore cfg false env 4 tp concl = .ok true) {r : Bool}
    (h4 : ConLeche.checkStrCerts (ConLeche.pureOps cfg) env srest prest = .ok r) :
    ConLeche.checkStrCerts (ConLeche.pureOps cfg) env ((vars, hyps, concl) :: srest)
      (proof :: prest) = .ok r := by
  simp only [ConLeche.checkStrCerts, hg, ite_true, ConLeche.pureOps, h2, h3, bind,
    Except.bind]
  exact h4

/-- con-leche: ConLeche/Kernel/Checker.lean:484-496 checkStrCerts — one certificate's
comparison fails: so does the loop. -/
theorem checkStrCerts_cons_false_pure {cfg : CoreConfig} {env : Env} {vars : Nat}
    {hyps : List Expr} {concl proof tp : Expr} {srest : List (Nat × List Expr × Expr)}
    {prest : List Expr} (hg : ConLeche.strCertGuard env hyps concl proof = true)
    (h2 : ConLeche.inferTypeCore cfg false env 4 (ConLeche.strCertApplied proof vars hyps)
      = .ok tp)
    (h3 : ConLeche.isDefEqCore cfg false env 4 tp concl = .ok false) :
    ConLeche.checkStrCerts (ConLeche.pureOps cfg) env ((vars, hyps, concl) :: srest)
      (proof :: prest) = .ok false := by
  simp only [ConLeche.checkStrCerts, hg, ite_true, ConLeche.pureOps, h2, h3, bind,
    Except.bind, Bool.false_eq_true, ite_false]
  rfl

/-- con-leche: ConLeche/Kernel/Checker.lean:484-496 checkStrCerts — **the certificate
loop**: per certificate, the guards (`litCertGuard_runsC`), the vendored proof applied
to the statement's variables (`strCertApplied_spec`), its type inferred and compared
with the pinned conclusion, both at depth 4 through `KnotSpec`; the answer is
con-leche's. -/
theorem checkStrCerts_bridge_aux {env : Env} {fe : IFEnv}
    (hk : CoreSpec Arena.checkFuel) (henv : EnvWF env) :
    ∀ (stmts : List (Nat × List EIdx × EIdx)) (xs : List (Nat × List Expr × Expr))
      (proofs : List EIdx) (ps : List Expr) (r : Bool) (s s' : AState),
      CheckOK lim env fe s → denoteStmts s.store stmts = some xs →
      Frontend.denoteEList s.store proofs = some ps →
      (∀ st ∈ xs, (∀ hyp ∈ st.2.1, hyp.wscopedB 2 = true) ∧ st.2.2.wscopedB 4 = true) →
      Arena.checkStrCerts .verified fe stmts proofs s = .ok (r, s') →
      CoreStep lim env fe s s' ∧
        ConLeche.checkStrCerts (ConLeche.pureOps (.verified lim)) env xs ps = .ok r := by
  have hknot := hk.knot lim env fe henv
  intro stmts
  induction stmts with
  | nil =>
    intro xs proofs ps r s s' hck hsd hpr _ hrun
    simp only [denoteStmts, Option.some.injEq] at hsd
    subst hsd
    cases proofs with
    | nil =>
      obtain rfl := denoteEList_nil_inv hpr
      simp only [Arena.checkStrCerts] at hrun
      obtain ⟨rfl, rfl⟩ := AM.pure_ok hrun
      exact ⟨CoreStep.refl hck, rfl⟩
    | cons _ _ =>
      obtain ⟨_, _, _, _, rfl⟩ := denoteEList_cons_inv hpr
      simp only [Arena.checkStrCerts] at hrun
      obtain ⟨rfl, rfl⟩ := AM.pure_ok hrun
      exact ⟨CoreStep.refl hck, rfl⟩
  | cons st srest ih =>
    intro xs proofs ps r s s' hck hsd hpr hwq hrun
    obtain ⟨vars, hyps, concl⟩ := st
    simp only [denoteStmts, denoteStmt, opt2_eq_some_iff] at hsd
    obtain ⟨x, xrest, ⟨HS, C, hHS, hC, rfl⟩, hxr, rfl⟩ := hsd
    cases proofs with
    | nil =>
      obtain rfl := denoteEList_nil_inv hpr
      simp only [Arena.checkStrCerts] at hrun
      obtain ⟨rfl, rfl⟩ := AM.pure_ok hrun
      exact ⟨CoreStep.refl hck, rfl⟩
    | cons pf prest =>
    obtain ⟨P, pxs, hP, hpxs, rfl⟩ := denoteEList_cons_inv hpr
    obtain ⟨hwh, hwc⟩ := hwq (stmtE vars HS C) (by simp)
    simp only [stmtE] at hwh hwc
    simp only [Arena.checkStrCerts] at hrun
    obtain ⟨g, s1, g1, r1⟩ := AM.bind_ok hrun
    obtain ⟨c1, rfl⟩ := litCertGuard_runsC hck hHS hC hP _ _ g1
    rcases AM.ite_ok r1 with ⟨hg, r2⟩ | ⟨hng, r2⟩
    rotate_left
    · obtain ⟨rfl, rfl⟩ := AM.pure_ok r2
      have hgf : ConLeche.strCertGuard env HS C P = false := by simpa using hng
      refine ⟨c1, ?_⟩
      simp only [stmtE, ConLeche.checkStrCerts, hgf, Bool.false_eq_true, ite_false]
      rfl
    -- the applied certificate
    obtain ⟨ap, s2, g2, r3⟩ := AM.bind_ok r2
    obtain ⟨hck2, hx2, hp2, hap⟩ := AM.of_run (P := fun t => t = s1) rfl g2
      (strCertApplied_spec s1 pf vars hyps P HS c1.ok (denote_ext hP c1.ext)
        (denoteEList_ext c1.ext _ _ hHS))
    have c2 : CoreStep lim env fe s1 s2 := ⟨hck2, hx2, hp2⟩
    have c02 := c1.trans c2
    have hwsA : Expr.WScoped 4 (ConLeche.strCertApplied P vars HS) :=
      ConLeche.Cached.strCertApplied_wscoped hwh hg
    -- infer
    obtain ⟨tp, s3, g3, r4⟩ := AM.bind_ok r3
    obtain ⟨hck3, hx3, hp3, hsim3⟩ := AM.of_run (P := fun t => t = s2)
      (Q := fun r t => CheckOK lim env fe t ∧ Ext s2.store t.store ∧ t.pins = s2.pins ∧
        Core.SimE (ConLeche.inferTypeCore (.verified lim) false env) 4 _ t.store r)
      rfl g3 (hknot.infer s2 4 ap _ hck2 hap hwsA)
    obtain ⟨tpx, htp3, hwstp, hF3⟩ := hsim3
    have c3 : CoreStep lim env fe s2 s3 := ⟨hck3, hx3, hp3⟩
    have c03 := c02.trans c3
    -- the comparison
    obtain ⟨b, s4, g4, r5⟩ := AM.bind_ok r4
    obtain ⟨hck4, hx4, hp4, hF4⟩ := AM.of_run (P := fun t => t = s3)
      (Q := fun r t => CheckOK lim env fe t ∧ Ext s3.store t.store ∧ t.pins = s3.pins ∧
        Core.SimV (ConLeche.isDefEqCore (.verified lim) false env) 4 tpx C r)
      rfl g4 (hknot.defeq s3 4 tp concl tpx C hck3 htp3 (denote_ext hC c03.ext) hwstp
        (ConLeche.Expr.WScoped.of_wscopedB hwc))
    have c4 : CoreStep lim env fe s3 s4 := ⟨hck4, hx4, hp4⟩
    have c04 := c03.trans c4
    rcases AM.ite_ok r5 with ⟨hb, r6⟩ | ⟨hnb, r6⟩
    rotate_left
    · obtain ⟨rfl, rfl⟩ := AM.pure_ok r6
      have hbf : b = false := by simpa using hnb
      subst hbf
      exact ⟨c04, checkStrCerts_cons_false_pure hg hF3 hF4⟩
    have hb' : b = true := hb
    subst hb'
    obtain ⟨c5, hF5⟩ := ih xrest prest pxs r s4 s' hck4 (denoteStmts_ext c04.ext _ _ hxr)
      (denoteEList_ext c04.ext _ _ hpxs) (fun q hq => hwq q (List.mem_cons_of_mem _ hq)) r6
    exact ⟨c04.trans c5, checkStrCerts_cons_pure hg hF3 hF4 hF5⟩

/-- con-leche: ConLeche/Kernel/Checker.lean:518-526 checkStrCertsAt — a variant's
type pins fail: so does its attempt. -/
theorem checkStrCertsAt_types_false {cfg : CoreConfig} {env : Env} {psP : NatOpPinSet}
    (h1 : ConLeche.checkTypePins (ConLeche.pureOps cfg) env psP.stringTypePins = .ok false) :
    ConLeche.checkStrCertsAt (ConLeche.pureOps cfg) env psP = .ok false := by
  unfold ConLeche.checkStrCertsAt
  rw [h1]
  rfl

/-- con-leche: ConLeche/Kernel/Checker.lean:518-526 checkStrCertsAt — a variant's type
pins hold and its pin does not: the attempt fails. -/
theorem checkStrCertsAt_pin_false {cfg : CoreConfig} {env : Env} {psP : NatOpPinSet}
    (h1 : ConLeche.checkTypePins (ConLeche.pureOps cfg) env psP.stringTypePins = .ok true)
    (h2 : ConLeche.isDefEqCore cfg false env 0 (ConLeche.utf8EncodeStored env) psP.stringPin
      = .ok false) :
    ConLeche.checkStrCertsAt (ConLeche.pureOps cfg) env psP = .ok false := by
  unfold ConLeche.checkStrCertsAt
  rw [h1]
  simp only [bind, Except.bind, ite_true, ConLeche.pureOps, h2, Bool.false_eq_true,
    ite_false]
  rfl

/-- con-leche: ConLeche/Kernel/Checker.lean:518-526 checkStrCertsAt — the attempt's
clause past its type pins and its pin: the certificates' answer. -/
theorem checkStrCertsAt_pure {cfg : CoreConfig} {env : Env} {psP : NatOpPinSet} {r : Bool}
    (h1 : ConLeche.checkTypePins (ConLeche.pureOps cfg) env psP.stringTypePins = .ok true)
    (h2 : ConLeche.isDefEqCore cfg false env 0 (ConLeche.utf8EncodeStored env) psP.stringPin
      = .ok true)
    (h3 : ConLeche.checkStrCerts (ConLeche.pureOps cfg) env ConLeche.strCertStmts
      psP.stringProofs = .ok r) :
    ConLeche.checkStrCertsAt (ConLeche.pureOps cfg) env psP = .ok r := by
  unfold ConLeche.checkStrCertsAt
  rw [h1]
  simp only [bind, Except.bind, ite_true, ConLeche.pureOps, h2]
  exact h3

/-- con-leche: ConLeche/Kernel/Checker.lean:528-534 strPinGuard — a variant whose
ground guard passed has closed type pins on both sides (`checkTypePins_spec`'s
precondition) and a closed pin. -/
theorem strPinGuard_closed {env : Env} {psP : NatOpPinSet}
    (h : ConLeche.strPinGuard env psP = true) :
    (∀ p ∈ psP.stringTypePins,
      (ConLeche.typePinStored env p.1).hasFvar = false ∧ p.2.hasFvar = false) ∧
      psP.stringPin.hasFvar = false := by
  simp only [ConLeche.strPinGuard, Bool.and_eq_true, List.all_eq_true,
    Bool.not_eq_true'] at h
  exact ⟨fun p hp => ⟨(h.1.1.1.1.2 p hp).1.1.1.2, (h.1.1.1.1.2 p hp).1.2⟩, h.1.1.2⟩

/-- con-leche: ConLeche/Kernel/Checker.lean:518-526 checkStrCertsAt — **one variant's
attempt**: on success the invariant stands, and the answer is con-leche's.

**Proof:** `checkTypePins_spec` (the type pins); on `true`, `utf8EncodeStored_spec`
and one `KnotSpec.defeq` at depth 0 for the pin (both sides closed: `EnvWF` and the
variant's guard), then the certificate loop (`checkStrCerts_bridge_aux`, scoped by
con-leche's `strCertStmts_wscopedB`).

**The statement takes `hpg : strPinGuard env psP = true`**: the pins are compared
through `KnotSpec.defeq`, which needs them closed; the variant loop runs the attempt
only after the guard answered `true`. -/
theorem checkStrCertsAt_bridge {env : Env} {fe : IFEnv}
    {stmts : List (Nat × List EIdx × EIdx)} {ps : INatOpPinSet} {psP : NatOpPinSet}
    {b : Bool} {s s' : AState} (hk : CoreSpec Arena.checkFuel) (henv : EnvWF env)
    (hck : CheckOK lim env fe s) (hps : PinSetDenote s.store ps psP)
    (hst : denoteStmts s.store stmts = some ConLeche.strCertStmts)
    (hpg : ConLeche.strPinGuard env psP = true)
    (hr : Arena.checkStrCertsAt .verified fe stmts ps s = .ok (b, s')) :
    CoreStep lim env fe s s' ∧
      ConLeche.checkStrCertsAt (ConLeche.pureOps (.verified lim)) env psP = .ok b := by
  have hknot := hk.knot lim env fe henv
  obtain ⟨htc, hpc⟩ := strPinGuard_closed hpg
  simp only [Arena.checkStrCertsAt] at hr
  obtain ⟨okT, s1, g1, r1⟩ := AM.bind_ok hr
  obtain ⟨hck1, hx1, hp1, hF1⟩ := AM.of_run (P := fun t => t = s) rfl g1
    (checkTypePins_spec hk henv ps.stringTypePins _ s hck hps.stringTypePins htc)
  simp only [typePinsOp, SimBOp] at hF1
  have c1 : CoreStep lim env fe s s1 := ⟨hck1, hx1, hp1⟩
  cases okT with
  | false =>
    simp only [Bool.not_false, ite_true] at r1
    obtain ⟨rfl, rfl⟩ := AM.pure_ok r1
    exact ⟨c1, checkStrCertsAt_types_false hF1⟩
  | true =>
  simp only [Bool.not_true, Bool.false_eq_true, ite_false] at r1
  obtain ⟨ue, s2, g2, r2⟩ := AM.bind_ok r1
  obtain ⟨hck2, hx2, hp2, hue⟩ := AM.of_run (P := fun t => t = s1) rfl g2
    (utf8EncodeStored_spec (knot := lim) (env := env) (fe := fe) s1 hck1)
  have c2 : CoreStep lim env fe s1 s2 := ⟨hck2, hx2, hp2⟩
  have c02 := c1.trans c2
  obtain ⟨ok, s3, g3, r3⟩ := AM.bind_ok r2
  obtain ⟨hck3, hx3, hp3, hF3⟩ := AM.of_run (P := fun t => t = s2)
    (Q := fun r t => CheckOK lim env fe t ∧ Ext s2.store t.store ∧ t.pins = s2.pins ∧
      Core.SimV (ConLeche.isDefEqCore (.verified lim) false env) 0 (ConLeche.utf8EncodeStored env)
        psP.stringPin r)
    rfl g3 (hknot.defeq s2 0 ue ps.stringPin _ _ hck2 hue
      (denote_ext hps.stringPin c02.ext)
      (ConLeche.Expr.WScoped.of_not_hasFvar (ConLeche.Cached.utf8EncodeStored_hasFvar henv))
      (ConLeche.Expr.WScoped.of_not_hasFvar hpc))
  have c3 : CoreStep lim env fe s2 s3 := ⟨hck3, hx3, hp3⟩
  have c03 := c02.trans c3
  cases ok with
  | false =>
    simp only [Bool.not_false, ite_true] at r3
    obtain ⟨rfl, rfl⟩ := AM.pure_ok r3
    exact ⟨c03, checkStrCertsAt_pin_false hF1 hF3⟩
  | true =>
  simp only [Bool.not_true, Bool.false_eq_true, ite_false] at r3
  obtain ⟨c4, hF4⟩ := checkStrCerts_bridge_aux hk henv stmts _ ps.stringProofs _ b s3 s'
    hck3 (denoteStmts_ext c03.ext _ _ hst)
    (denoteEList_ext c03.ext _ _ hps.stringProofs) ConLeche.strCertStmts_wscopedB r3
  exact ⟨c03.trans c4, checkStrCertsAt_pure hF1 hF3 hF4⟩

/-! ## The variant loop and the gate -/

/-- con-leche: ConLeche/Kernel/Checker.lean:536-551 checkStrCertLoop — **the variant
loop**: an accepting arena loop is an accepting pure loop, whatever the two sides'
decline messages.  Each step is a boolean decision the two sides take alike: the
guard is exact (`strPinGuard_runsC`), the attempt's answer is con-leche's
(`checkStrCertsAt_bridge`), and a declined variant moves both sides on. -/
theorem checkStrCertLoop_bridge {env : Env} {fe : IFEnv}
    {stmts : List (Nat × List EIdx × EIdx)} (hk : CoreSpec Arena.checkFuel)
    (henv : EnvWF env) :
    ∀ (ps : List INatOpPinSet) (psP : List NatOpPinSet) (triedP : List String)
      (s s' : AState),
      CheckOK lim env fe s → PinsDenote s.store ps psP →
      denoteStmts s.store stmts = some ConLeche.strCertStmts →
      Arena.checkStrCertLoop .verified fe stmts ps s = .ok ((), s') →
      CoreStep lim env fe s s' ∧
        ConLeche.checkStrCertLoop (ConLeche.pureOps (.verified lim)) env psP triedP = .ok () := by
  intro ps
  induction ps with
  | nil =>
    intro psP triedP s s' _ _ _ hrun
    simp only [Arena.checkStrCertLoop] at hrun
    exact absurd hrun (AM.Never.fail _ s () s')
  | cons p rest ih =>
    intro psP triedP s s' hck hps hst hrun
    cases psP with
    | nil => exact hps.elim
    | cons q restP =>
    obtain ⟨hq, hrestP⟩ := hps
    simp only [Arena.checkStrCertLoop] at hrun
    obtain ⟨g, s1, g1, r1⟩ := AM.bind_ok hrun
    obtain ⟨c1, rfl⟩ := strPinGuard_runsC hck hst hq _ _ g1
    have recurse : ∀ (t : AState) (trP : List String), CoreStep lim env fe s t →
        Arena.checkStrCertLoop .verified fe stmts rest t = .ok ((), s') →
        CoreStep lim env fe s s' ∧
          ConLeche.checkStrCertLoop (ConLeche.pureOps (.verified lim)) env restP trP = .ok () := by
      intro t trP ct hrt
      obtain ⟨c', hF⟩ := ih restP trP t s' ct.ok (PinsDenote.mono ct.ext _ _ hrestP)
        (denoteStmts_ext ct.ext _ _ hst) hrt
      exact ⟨ct.trans c', hF⟩
    cases hg : ConLeche.strPinGuard env q with
    | false =>
      rw [hg] at r1
      simp only [Bool.false_eq_true, ite_false] at r1
      obtain ⟨c', hF⟩ := recurse s1 _ c1 r1
      refine ⟨c', ?_⟩
      simp only [ConLeche.checkStrCertLoop, hg, Bool.false_eq_true, ite_false]
      exact hF
    | true =>
    rw [hg] at r1
    simp only [ite_true] at r1
    obtain ⟨b, s2, g2, r2⟩ := AM.bind_ok r1
    obtain ⟨c2, hF2⟩ := checkStrCertsAt_bridge hk henv c1.ok
      (PinsDenote.mono c1.ext [p] [q] ⟨hq, trivial⟩).1 (denoteStmts_ext c1.ext _ _ hst) hg g2
    have c02 := c1.trans c2
    cases b with
    | true =>
      simp only [ite_true] at r2
      obtain ⟨-, rfl⟩ := AM.pure_ok r2
      refine ⟨c02, ?_⟩
      simp only [ConLeche.checkStrCertLoop, hg, ite_true, hF2, bind, Except.bind]
      rfl
    | false =>
      simp only [Bool.false_eq_true, ite_false] at r2
      obtain ⟨c', hF⟩ := recurse s2 _ c02 r2
      refine ⟨c', ?_⟩
      simp only [ConLeche.checkStrCertLoop, hg, ite_true, hF2, bind, Except.bind,
        Bool.false_eq_true, ite_false]
      exact hF

/-- con-leche: ConLeche/Kernel/Checker.lean:553-558 checkStrCertPin — **the UTF-8
certificates' gate**, in the environment before the declaration that stores
`String`: the certificates' environment (`strCertEnvGuard_spec`), the pinned
statements, interned once (`strCertStmts_spec`), then the variant loop
(`checkStrCertLoop_bridge`).  An accepting arena gate is an accepting pure gate; the
environment guard's decline is discharged by `AM.Never.fail`. -/
theorem checkStrCertPin_bridge
    {pins : List INatOpPinSet} {pinsP : List NatOpPinSet} {env : Env} {fe : IFEnv}
    {s s' : AState} (hk : CoreSpec Arena.checkFuel) (henv : EnvWF env)
    (hck : CheckOK lim env fe s) (hpins : PinsDenote s.store pins pinsP)
    (hrun : Arena.checkStrCertPin .verified pins fe s = .ok ((), s')) :
    CoreStep lim env fe s s' ∧
      ConLeche.checkStrCertPin (ConLeche.pureOps (.verified lim)) pinsP env = .ok () := by
  simp only [Arena.checkStrCertPin] at hrun
  obtain ⟨g, s1, g1, r1⟩ := AM.bind_ok hrun
  obtain ⟨hck1, hx1, hp1, rfl⟩ := AM.of_run (P := fun t => t = s) rfl g1
    (strCertEnvGuard_spec (knot := lim) (env := env) (fe := fe) s hck)
  have c1 : CoreStep lim env fe s s1 := ⟨hck1, hx1, hp1⟩
  cases hg : ConLeche.strCertEnvGuard env with
  | false =>
    rw [hg] at r1
    simp only [Bool.not_false, ite_true] at r1
    exact absurd r1 (AM.Never.fail _ s1 () s')
  | true =>
  rw [hg] at r1
  simp only [Bool.not_true, Bool.false_eq_true, ite_false] at r1
  obtain ⟨stmts, s2, g2, r2⟩ := AM.bind_ok r1
  obtain ⟨hck2, hx2, hp2, hst⟩ := AM.of_run (P := fun t => t = s1) rfl g2
    (strCertStmts_spec (knot := lim) (env := env) (fe := fe) s1 hck1)
  have c2 : CoreStep lim env fe s1 s2 := ⟨hck2, hx2, hp2⟩
  have c02 := c1.trans c2
  obtain ⟨c3, hF⟩ := checkStrCertLoop_bridge hk henv pins pinsP [] s2 s' hck2
    (PinsDenote.mono c02.ext _ _ hpins) hst r2
  refine ⟨c02.trans c3, ?_⟩
  simp only [ConLeche.checkStrCertPin, hg]
  exact hF

/-! ## The two gates of `checkDecl` -/

/-- con-leche: ConLeche/Kernel/CoreDefs.lean:412-418 declStoresString — `block.any
(·.name == stringName)` over a denoted block: the twin's recursion over the records. -/
theorem blockHasName_eq {st : EStore} (hwf : StoreWF st) {sn : NIdx}
    (hsn : denoteN st.ns sn = some ConLeche.stringName) :
    ∀ (block : List IConstantInfo) (bs : List ConstantInfo),
      Frontend.denoteCIList st block = some bs →
      Arena.blockHasName block sn = bs.any (·.name == ConLeche.stringName) := by
  intro block
  induction block with
  | nil =>
    intro bs h
    simp only [Frontend.denoteCIList, Option.some.injEq] at h
    subst h; rfl
  | cons c cs ih =>
    intro bs h
    simp only [Frontend.denoteCIList] at h
    cases hc : Frontend.denoteCI st c with
    | none => rw [hc] at h; simp at h
    | some x =>
      cases hcs : Frontend.denoteCIList st cs with
      | none => rw [hc, hcs] at h; simp at h
      | some xs =>
        rw [hc, hcs] at h
        simp only [Option.some.injEq] at h
        subst h
        simp only [Arena.blockHasName, List.any_cons,
          beq_handle_eq hwf (denoteCI_name hc) hsn, ih xs hcs]
        cases x.name == ConLeche.stringName <;> rfl

/-- con-leche: ConLeche/Kernel/CoreDefs.lean:412-418 declStoresString — **does the
declaration store `String`**: the twin's answer is con-leche's at the denoted
declaration; the state is untouched. -/
theorem declStoresString_run {pd : IDeclaration} {d : Declaration} {b : Bool}
    {s s' : AState} (hst : StateOK s) (hp : PinsOK s)
    (hd : Frontend.denoteDecl s.store pd = some d)
    (hr : Arena.declStoresString pd s = .ok (b, s')) :
    s' = s ∧ b = ConLeche.declStoresString d := by
  simp only [Arena.declStoresString] at hr
  obtain ⟨sn, s1, g1, r1⟩ := AM.bind_ok hr
  obtain ⟨rfl, hsn⟩ := pinAt_run (x := ConLeche.stringName) hp rfl g1
  cases pd with
  | indDecl block nP =>
    simp only [Frontend.denoteDecl, Option.map_eq_some_iff] at hd
    obtain ⟨bs, hbs, rfl⟩ := hd
    obtain ⟨rfl, rfl⟩ := AM.pure_ok r1
    exact ⟨rfl, blockHasName_eq hst.wf hsn block bs hbs⟩
  | quotDecl k v =>
    simp only [Frontend.denoteDecl, Option.map_eq_some_iff] at hd
    obtain ⟨cv, -, rfl⟩ := hd
    obtain ⟨rfl, rfl⟩ := AM.pure_ok r1
    exact ⟨rfl, rfl⟩
  | axiomDecl v =>
    simp only [Frontend.denoteDecl, Option.map_eq_some_iff] at hd
    obtain ⟨cv, hcv, rfl⟩ := hd
    obtain ⟨rfl, rfl⟩ := AM.pure_ok r1
    exact ⟨rfl, beq_handle_eq hst.wf (denoteCV_name hcv) hsn⟩
  | defnDecl v e h =>
    simp only [Frontend.denoteDecl] at hd
    split at hd
    · next cv x hcv _ =>
      simp only [Option.some.injEq] at hd
      subst hd
      obtain ⟨rfl, rfl⟩ := AM.pure_ok r1
      exact ⟨rfl, beq_handle_eq hst.wf (denoteCV_name hcv) hsn⟩
    · cases hd
  | thmDecl v e =>
    simp only [Frontend.denoteDecl] at hd
    split at hd
    · next cv x hcv _ =>
      simp only [Option.some.injEq] at hd
      subst hd
      obtain ⟨rfl, rfl⟩ := AM.pure_ok r1
      exact ⟨rfl, beq_handle_eq hst.wf (denoteCV_name hcv) hsn⟩
    · cases hd
  | opaqueDecl v e =>
    simp only [Frontend.denoteDecl] at hd
    split at hd
    · next cv x hcv _ =>
      simp only [Option.some.injEq] at hd
      subst hd
      obtain ⟨rfl, rfl⟩ := AM.pure_ok r1
      exact ⟨rfl, beq_handle_eq hst.wf (denoteCV_name hcv) hsn⟩
    · cases hd

/-- con-leche: ConLeche/Kernel/CheckDecl.lean:181-185 strGateBefore — **THEOREM 1 of the
gate before the declaration that stores `String`**: at that declaration the UTF-8
certificates' gate (`checkStrCertPin_bridge`), in the environment before it; at any
other, nothing.  An accepting arena gate is an accepting pure gate. -/
theorem strGateBefore_bridge
    {pins : List INatOpPinSet} {pinsP : List NatOpPinSet} {env : Env} {fe : IFEnv}
    {pd : IDeclaration} {d : Declaration} {s s' : AState}
    (hk : CoreSpec Arena.checkFuel) (henv : EnvWF env)
    (hck : CheckOK lim env fe s) (hpins : PinsDenote s.store pins pinsP)
    (hd : Frontend.denoteDecl s.store pd = some d)
    (hrun : Arena.strGateBefore .verified pins fe pd s = .ok ((), s')) :
    CoreStep lim env fe s s' ∧
      ConLeche.strGateBefore (ConLeche.pureOps (.verified lim)) pinsP env d = .ok () := by
  simp only [Arena.strGateBefore] at hrun
  obtain ⟨b, s1, g1, r1⟩ := AM.bind_ok hrun
  obtain ⟨rfl, rfl⟩ := declStoresString_run hck.state hck.pins hd g1
  cases hb : ConLeche.declStoresString d with
  | false =>
    rw [hb] at r1
    simp only [Bool.false_eq_true, ite_false] at r1
    obtain ⟨-, rfl⟩ := AM.pure_ok r1
    refine ⟨CoreStep.refl hck, ?_⟩
    simp only [ConLeche.strGateBefore, hb, Bool.false_eq_true, ite_false]
    rfl
  | true =>
    rw [hb] at r1
    simp only [ite_true] at r1
    obtain ⟨c, hF⟩ := checkStrCertPin_bridge hk henv hck hpins r1
    refine ⟨c, ?_⟩
    simp only [ConLeche.strGateBefore, hb, ite_true]
    exact hF

/-- con-leche: ConLeche/Kernel/CoreDefs.lean:408-410 strGateOk — **THEOREM 1 for
`strGateOk`** at an index that answers its environment (`IFEnvOK`; the caches play no
part: the test reads two pins, the index's projection table and its flag).  The
state is untouched. -/
theorem strGateOk_run {env₂ : Env} {fe₂ : IFEnv} {b : Bool} {s s' : AState}
    (hst : StateOK s) (hp : PinsOK s) (hie : IFEnvOK env₂ fe₂ s)
    (hr : Arena.strGateOk fe₂ s = .ok (b, s')) :
    s' = s ∧ b = ConLeche.strGateOk env₂ := by
  -- the same store at empty caches is a checking state at `env₂`
  have hck : CheckOK s.pins.maxNatSize env₂ fe₂ { s with caches := Caches.empty } :=
    ⟨⟨hst.wf⟩, CacheOK.of_empty rfl, hp.mono (Ext.refl _) rfl, hie.mono (Ext.refl _), rfl⟩
  simp only [Arena.strGateOk, Arena.strTableOk] at hr
  obtain ⟨t, s1, g1, r1⟩ := AM.bind_ok hr
  obtain ⟨sn, s2, g2, r2⟩ := AM.bind_ok g1
  obtain ⟨hs2, hsn⟩ := pinAt_run (x := ConLeche.stringName) hp rfl g2
  subst hs2
  obtain ⟨ob, s3, g3, r3⟩ := AM.bind_ok r2
  obtain ⟨hs3, hob⟩ := pinAt_run (x := ConLeche.stringOfByteArrayName) hp rfl g3
  subst hs3
  obtain ⟨rfl, hs1⟩ := AM.pure_ok r3
  subst hs1
  obtain ⟨rfl, rfl⟩ := AM.pure_ok r1
  refine ⟨rfl, ?_⟩
  have ht := projTableOk_rel (t := sn) (ctor := ob) (i := 1) (np := 0) (nf := 2) hck
    (Option.isSome_iff_exists.mpr ⟨_, hsn⟩) (Option.isSome_iff_exists.mpr ⟨_, hob⟩)
  dsimp only at ht
  rw [hsn, hob, Option.getD_some, Option.getD_some] at ht
  rw [ht, hie.strLit_eq hst, ConLeche.strGateOk, strTableOk_eq]

/-- con-leche: ConLeche/Kernel/CheckDecl.lean:187-190 strGateAfter — **THEOREM 1 of the
gate after the declaration that stores `String`**: at that declaration `String` is the
structure the literal is a value of and the literal's constants are stored
(`strGateOk_run`, at the index the declaration's own checks produced, which answers
`env₂` there); at any other, nothing.  An accepting arena gate is an accepting pure gate:
the `strTableError` branch is discharged by `AM.Never.fail`.  The state is
untouched. -/
theorem strGateAfter_bridge {env₂ : Env} {fe₂ : IFEnv} {pd : IDeclaration}
    {d : Declaration} {s s' : AState} (hst : StateOK s) (hp : PinsOK s)
    (hie : ConLeche.declStoresString d = true → IFEnvOK env₂ fe₂ s)
    (hd : Frontend.denoteDecl s.store pd = some d)
    (hrun : Arena.strGateAfter fe₂ pd s = .ok ((), s')) :
    s' = s ∧ ConLeche.strGateAfter (m := CheckM) env₂ d = .ok () := by
  simp only [Arena.strGateAfter] at hrun
  obtain ⟨b, s1, g1, r1⟩ := AM.bind_ok hrun
  obtain ⟨rfl, rfl⟩ := declStoresString_run hst hp hd g1
  cases hb : ConLeche.declStoresString d with
  | false =>
    rw [hb] at r1
    simp only [Bool.false_eq_true, ite_false] at r1
    obtain ⟨-, rfl⟩ := AM.pure_ok r1
    refine ⟨rfl, ?_⟩
    simp only [ConLeche.strGateAfter, hb, Bool.false_and, Bool.false_eq_true, ite_false]
    rfl
  | true =>
    rw [hb] at r1
    simp only [ite_true] at r1
    obtain ⟨g, s2, g2, r2⟩ := AM.bind_ok r1
    obtain ⟨rfl, rfl⟩ := strGateOk_run hst hp (hie hb) g2
    cases hg : ConLeche.strGateOk env₂ with
    | false =>
      rw [hg] at r2
      simp only [Bool.false_eq_true, ite_false] at r2
      exact absurd r2 (AM.Never.fail _ _ () s')
    | true =>
      rw [hg] at r2
      simp only [ite_true] at r2
      obtain ⟨-, rfl⟩ := AM.pure_ok r2
      refine ⟨rfl, ?_⟩
      simp only [ConLeche.strGateAfter, hb, hg, Bool.not_true, Bool.and_false,
        Bool.false_eq_true, ite_false]
      rfl

section Census

#print axioms strCertApplied_spec
#print axioms litCertGuard_runsC
#print axioms strPinGuard_runsC
#print axioms checkStrCerts_bridge_aux
#print axioms checkStrCertsAt_bridge
#print axioms checkStrCertLoop_bridge
#print axioms checkStrCertPin_bridge
#print axioms declStoresString_run
#print axioms strGateBefore_bridge
#print axioms strGateOk_run
#print axioms strGateAfter_bridge

end Census

end ConRon.Bridge
