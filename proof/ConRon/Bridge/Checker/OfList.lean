/-
# `ConRon.Bridge.Checker.OfList` — the `String.ofList`/`Char.ofNat` gate

`checkOfListGate` (task #662) runs at every definition and is a no-op unless the
name is `String.ofList` or `Char.ofNat`.  At one of the two it reads the
definition at `fe2 = fe.push ci` (`checkOfListGateAtFe2`), checks the
environment its certificates need (`ofListEnvOk`), for `String.ofList` its bytes
(`ofListBytesEq`, one comparison at depth 1), builds the statements
(`ofListCertStmtsAt`) and runs the variant loop (`checkOfListLoop`).  The loop
follows con-leche's cached tier (`ConLeche/Cached/ParsedC.lean` `checkOfListLoopC`):
each variant's proofs are substituted once (`ofListProofsAt`) and fed to both the
guard and the attempt; the pure tier recomputes the same list, so the two agree
decision by decision, as in `Bridge/Checker/DivMod.lean`.
`Bridge/Checker/Arms.lean`'s `defn` arm consumes `checkOfListGate_bridge`.
-/
module

public import ConRon.Bridge.Checker.DivMod
import ConRon.Bridge.Checker.TypePins
import ConRon.Bridge.Checker.Base
import ConRon.Bridge.Checker.Names
public import ConLeche.Verify.BridgeWfImp
import ConRon.Bridge.Specs
import ConRon.Bridge.ExprOps.Subst
import ConRon.Bridge.Core.Walks.StrLit
public import ConRon.Bridge.Checker.OfListStmts
import ConRon.Bridge.Checker.StrCertStmts
import ConRon.Bridge.Checker.ByteOpCore
import ConRon.Bridge.Core.Walks.ProjLit
import ConRon.Bridge.SpecsL
import ConRon.Bridge.GrindAttr
public import ConRon.Bridge.Core.Walks.Nat

public section

open ConLeche ConRon.Arena

namespace ConRon.Bridge

set_option autoImplicit false

/-! ## The telescope certificates -/

/-- con-leche: none — a `RunsC` read at one successful run. -/
theorem RunsC.run {env : Env} {fe : IFEnv} {m : AM Bool} {s s' : AState} {b r : Bool}
    (h : RunsC env fe m s b) (hr : m s = .ok (r, s')) : CoreStep env fe s s' ∧ r = b :=
  h r s' hr

/-- con-leche: ConLeche/Kernel/Checker.lean:653-656 teleApplied — a proof
applied to its statement's binders, interned. -/
theorem teleApplied_run :
    ∀ (tys : List EIdx) (Tys : List Expr) (e : EIdx) (E : Expr) (i : Nat) {h : EIdx}
      {s s' : AState},
      StateOK s → denoteE s.store e = some E → Frontend.denoteEList s.store tys = some Tys →
      Arena.teleApplied e i tys s = .ok (h, s') →
      Frontend.IStepS s s' ∧ denoteE s'.store h = some (ConLeche.teleApplied E i Tys) := by
  intro tys
  induction tys with
  | nil =>
    intro Tys e E i h s s' hst he ht hr
    simp only [Frontend.denoteEList, Option.some.injEq] at ht
    subst ht
    simp only [Arena.teleApplied] at hr
    obtain ⟨rfl, rfl⟩ := AM.pure_ok hr
    exact ⟨Frontend.IStepS.refl hst, he⟩
  | cons ty tys ih =>
    intro Tys e E i h s s' hst he ht hr
    obtain ⟨T, Ts, hT, hTs, rfl⟩ := denoteEList_cons ht
    simp only [Arena.teleApplied] at hr
    obtain ⟨f, s1, g1, r1⟩ := AM.bind_ok hr
    obtain ⟨hs1, ef⟩ := internFvar_run hst hT g1
    obtain ⟨a, s2, g2, r2⟩ := AM.bind_ok r1
    have he1 := denote_ext he hs1.ext
    obtain ⟨hs2, ea⟩ := Frontend.internE_sstep hs1.ok
      (viewOK_app (by rw [he1]; rfl) (by rw [ef]; rfl)) g2
    have ea' : denoteE s2.store a = some (.app E (.fvar i T)) := by
      rw [ea]; simp only [denoteEView, denote_ext he1 hs2.ext, denote_ext ef hs2.ext, opt2]
    obtain ⟨hs3, e3⟩ := ih Ts a _ (i + 1) hs2.ok ea'
      (denoteEList_ext (hs1.trans hs2).ext _ _ hTs) r2
    refine ⟨(hs1.trans hs2).trans hs3, ?_⟩
    rw [e3]
    rfl

/-- con-leche: ConLeche/Kernel/Checker.lean:658-662 teleCertGuard — the guard
of one certificate (the twin's `litCertGuard`, shared with the UTF-8
certificates): the four ground walks on the proof (`pinGuardWalk_run`), the
binder types' and the conclusion's constants. -/
theorem litCertGuard_run {env : Env} {fe : IFEnv} {tys : List EIdx} {Tys : List Expr}
    {c p : EIdx} {C P : Expr} {r : Bool} {s s' : AState}
    (hck : CheckOK false env fe s) (ht : Frontend.denoteEList s.store tys = some Tys)
    (hc : denoteE s.store c = some C) (hp : denoteE s.store p = some P)
    (hr : Arena.litCertGuard fe tys c p s = .ok (r, s')) :
    CoreStep env fe s s' ∧ r = ConLeche.teleCertGuard env Tys C P := by
  simp only [Arena.litCertGuard] at hr
  obtain ⟨g, s1, g1, r1⟩ := AM.bind_ok hr
  simp only [Arena.groundGuards] at g1
  obtain ⟨hck1, hx1, hp1, hg⟩ := pinGuardWalk_run hck (Ext.refl _) rfl hp g1
  have c1 : CoreStep env fe s s1 := ⟨hck1, hx1, hp1⟩
  have hG : ConLeche.teleCertGuard env Tys C P =
      (g && ((Tys.all fun h => h.constsResolve env) && C.constsResolve env)) := by
    rw [hg]; simp only [ConLeche.teleCertGuard, Bool.and_assoc]
  rw [hG]
  cases g with
  | false =>
    simp only [Bool.not_false, ite_true] at r1
    obtain ⟨rfl, rfl⟩ := AM.pure_ok r1
    exact ⟨c1, rfl⟩
  | true =>
  simp only [Bool.not_true, Bool.false_eq_true, ite_false, Bool.true_and] at r1 ⊢
  obtain ⟨a, s2, g2, r2⟩ := AM.bind_ok r1
  obtain ⟨c2, ha⟩ := (constsResolveAll_runsC tys Tys hck1 (denoteEList_ext hx1 _ _ ht)).run g2
  rw [← ha]
  cases a with
  | false =>
    simp only [Bool.not_false, ite_true] at r2
    obtain ⟨rfl, rfl⟩ := AM.pure_ok r2
    exact ⟨c1.trans c2, by rw [Bool.false_and]⟩
  | true =>
  simp only [Bool.not_true, Bool.false_eq_true, ite_false] at r2
  obtain ⟨c3, rfl⟩ := (crF_runsC c2.ok (denote_ext hc (c1.trans c2).ext)).run r2
  exact ⟨(c1.trans c2).trans c3, rfl⟩

/-- con-leche: ConLeche/Kernel/Checker.lean:664-675 checkTeleCerts — one
certificate's clause. -/
theorem checkTeleCerts_cons_pure {μ : CheckMode} {env : Env} {tys : List Expr}
    {concl proof tp : Expr} {srest : List (List Expr × Expr)} {prest : List Expr}
    (hg : ConLeche.teleCertGuard env tys concl proof = true)
    (h2 : ConLeche.inferTypeCore μ false env tys.length (ConLeche.teleApplied proof 0 tys)
      = .ok tp)
    (h3 : ConLeche.isDefEqCore μ false env tys.length tp concl = .ok true) {r : Bool}
    (h4 : ConLeche.checkTeleCerts (ConLeche.pureOps μ) env srest prest = .ok r) :
    ConLeche.checkTeleCerts (ConLeche.pureOps μ) env ((tys, concl) :: srest)
      (proof :: prest) = .ok r := by
  simp only [ConLeche.checkTeleCerts, hg, ite_true, ConLeche.pureOps, h2, h3,
    bind, Except.bind]
  exact h4

/-- con-leche: ConLeche/Kernel/Checker.lean:664-675 checkTeleCerts — one
certificate's comparison fails: so does the loop. -/
theorem checkTeleCerts_cons_false_pure {μ : CheckMode} {env : Env} {tys : List Expr}
    {concl proof tp : Expr} {srest : List (List Expr × Expr)} {prest : List Expr}
    (hg : ConLeche.teleCertGuard env tys concl proof = true)
    (h2 : ConLeche.inferTypeCore μ false env tys.length (ConLeche.teleApplied proof 0 tys)
      = .ok tp)
    (h3 : ConLeche.isDefEqCore μ false env tys.length tp concl = .ok false) :
    ConLeche.checkTeleCerts (ConLeche.pureOps μ) env ((tys, concl) :: srest)
      (proof :: prest) = .ok false := by
  simp only [ConLeche.checkTeleCerts, hg, ite_true, ConLeche.pureOps, h2, h3,
    bind, Except.bind, Bool.false_eq_true, ite_false]
  rfl

/-- con-leche: ConLeche/Kernel/Checker.lean:664-675 checkTeleCerts — **the
telescope certificate loop**: per certificate the guard (`litCertGuard_run`),
the proof applied to its binders (`teleApplied_run`), its type inferred and
compared with the conclusion at the telescope's depth through `KnotSpec`; the
answer is con-leche's.  The statements are scoped (`teleScopedB`, con-leche's
`ofListCertStmtsAt_wscopedB`); the proofs are closed by their guard. -/
theorem checkTeleCerts_bridge {env : Env} {fe : IFEnv}
    (hk : CoreSpec Arena.checkFuel) (henv : EnvWF env) :
    ∀ (stmts : List (List EIdx × EIdx)) (xs : List (List Expr × Expr))
      (proofs : List EIdx) (ps : List Expr) (r : Bool) (s s' : AState),
      CheckOK false env fe s → StmtsDenote s.store stmts xs →
      Frontend.denoteEList s.store proofs = some ps →
      (∀ q ∈ xs, ConLeche.teleScopedB 0 q.1 = true ∧ q.2.wscopedB q.1.length = true) →
      Arena.checkTeleCerts .verified fe stmts proofs s = .ok (r, s') →
      CoreStep env fe s s' ∧
        ConLeche.checkTeleCerts (ConLeche.pureOps .verified) env xs ps = .ok r := by
  have hknot := hk.knot env fe henv
  intro stmts
  induction stmts with
  | nil =>
    intro xs proofs ps r s s' hck hsd hpr _ hrun
    cases xs with
    | cons _ _ => exact hsd.elim
    | nil =>
      cases proofs with
      | nil =>
        simp only [Frontend.denoteEList, Option.some.injEq] at hpr
        subst hpr
        simp only [Arena.checkTeleCerts] at hrun
        obtain ⟨rfl, rfl⟩ := AM.pure_ok hrun
        exact ⟨CoreStep.refl hck, rfl⟩
      | cons _ _ =>
        simp only [Arena.checkTeleCerts] at hrun
        obtain ⟨rfl, rfl⟩ := AM.pure_ok hrun
        obtain ⟨_, _, _, _, rfl⟩ := denoteEList_cons hpr
        exact ⟨CoreStep.refl hck, rfl⟩
  | cons st srest ih =>
    intro xs proofs ps r s s' hck hsd hpr hwq hrun
    cases xs with
    | nil => exact hsd.elim
    | cons x xrest =>
    obtain ⟨tys, concl⟩ := st
    obtain ⟨Tys, C⟩ := x
    obtain ⟨h1, h2, h3⟩ := hsd
    cases proofs with
    | nil =>
      simp only [Arena.checkTeleCerts] at hrun
      obtain ⟨rfl, rfl⟩ := AM.pure_ok hrun
      simp only [Frontend.denoteEList, Option.some.injEq] at hpr
      subst hpr
      exact ⟨CoreStep.refl hck, rfl⟩
    | cons pf prest =>
    obtain ⟨px, pxs, hpx, hpxs, rfl⟩ := denoteEList_cons hpr
    obtain ⟨hwt, hwc⟩ := hwq (Tys, C) (by simp)
    have hlen : tys.length = Tys.length := (ExprOps.denoteEList_length tys Tys h1).symm
    simp only [Arena.checkTeleCerts] at hrun
    obtain ⟨g, s1, g1, r1⟩ := AM.bind_ok hrun
    obtain ⟨c1, rfl⟩ := litCertGuard_run hck h1 h2 hpx g1
    rcases AM.ite_ok r1 with ⟨hg, r2⟩ | ⟨hng, r2⟩
    rotate_left
    · obtain ⟨rfl, rfl⟩ := AM.pure_ok r2
      have hgf : ConLeche.teleCertGuard env Tys C px = false := by simpa using hng
      refine ⟨c1, ?_⟩
      simp only [ConLeche.checkTeleCerts, hgf, Bool.false_eq_true, ite_false]
      rfl
    have hg' := hg
    simp only [ConLeche.teleCertGuard, Bool.and_eq_true, Bool.not_eq_true'] at hg'
    have hPf : px.hasFvar = false := hg'.1.1.1.1.2
    -- the proof applied to its binders
    obtain ⟨ap0, s4, g4, r5⟩ := AM.bind_ok r2
    obtain ⟨hs4, hap0⟩ := teleApplied_run tys Tys pf px 0 c1.ok.state
      (denote_ext hpx c1.ext) (denoteEList_ext c1.ext _ _ h1) g4
    have c4 := CoreStep.of_istep c1.ok hs4
    have c04 := c1.trans c4
    have hwsA : Expr.WScoped Tys.length (ConLeche.teleApplied px 0 Tys) :=
      ConLeche.Expr.WScoped.of_wscopedB (ConLeche.teleApplied_wscopedB Tys px 0
        (ConLeche.wscopedB_of_not_hasFvar hPf) hwt (by omega))
    have hwsC : Expr.WScoped Tys.length C := ConLeche.Expr.WScoped.of_wscopedB hwc
    -- infer
    obtain ⟨tp, s6, g6, r7⟩ := AM.bind_ok r5
    rw [hlen] at g6
    obtain ⟨hck6, hx6, hp6, hsim6⟩ := AM.of_run (P := fun t => t = s4)
      (Q := fun r t => CheckOK false env fe t ∧ Ext s4.store t.store ∧ t.pins = s4.pins ∧
        Core.SimE (ConLeche.inferTypeCore .verified false env) Tys.length _ t.store r)
      rfl g6 (hknot.infer s4 Tys.length ap0 _ c4.ok hap0 hwsA)
    obtain ⟨tpx, htp6, hwstp, hF6⟩ := hsim6
    have c6 : CoreStep env fe s4 s6 := ⟨hck6, hx6, hp6⟩
    have c06 := c04.trans c6
    -- the comparison
    obtain ⟨b, s8, g8, r9⟩ := AM.bind_ok r7
    rw [hlen] at g8
    obtain ⟨hck8, hx8, hp8, hsim8⟩ := AM.of_run (P := fun t => t = s6)
      (Q := fun r t => CheckOK false env fe t ∧ Ext s6.store t.store ∧ t.pins = s6.pins ∧
        Core.SimV (ConLeche.isDefEqCore .verified false env) Tys.length tpx C r)
      rfl g8 (hknot.defeq s6 Tys.length tp concl tpx C hck6 htp6
        (denote_ext h2 c06.ext) hwstp hwsC)
    have hF8 := hsim8
    have c8 : CoreStep env fe s6 s8 := ⟨hck8, hx8, hp8⟩
    have c08 := c06.trans c8
    rcases AM.ite_ok r9 with ⟨hb, r10⟩ | ⟨hnb, r10⟩
    rotate_left
    · obtain ⟨rfl, rfl⟩ := AM.pure_ok r10
      have hbf : b = false := by simpa using hnb
      subst hbf
      exact ⟨c08, checkTeleCerts_cons_false_pure hg hF6 hF8⟩
    have hb' : b = true := hb
    subst hb'
    obtain ⟨c9, hF9⟩ := ih xrest prest pxs r s8 s' c8.ok
      (StmtsDenote.mono c08.ext _ _ h3)
      (denoteEList_ext c08.ext _ _ hpxs) (fun q hq => hwq q (List.mem_cons_of_mem _ hq)) r10
    exact ⟨c08.trans c9, checkTeleCerts_cons_pure hg hF6 hF8 hF9⟩

/-! ## One variant's proofs and guards -/

/-- con-leche: ConLeche/Kernel/Checker.lean:645-647 ofListProofsOf — the twin's
flag `isOfList` is con-leche's name test. -/
theorem ofListProofsOf_denote {st : EStore} {ps : INatOpPinSet} {psP : NatOpPinSet}
    {isOfList : Bool} {nm : ConLeche.Name} (hps : PinSetDenote st ps psP)
    (hiso : isOfList = true ↔ nm = ConLeche.stringOfListName) :
    Frontend.denoteEList st (Arena.ofListProofsOf ps isOfList)
      = some (ConLeche.ofListProofsOf psP nm) := by
  unfold Arena.ofListProofsOf ConLeche.ofListProofsOf
  cases isOfList with
  | true => rw [ite_eq_left (hiso.mp rfl)]; exact hps.ofListProofs
  | false =>
    rw [ite_eq_right (fun h => absurd (hiso.mpr h) (by simp))]
    exact hps.charOfNatProofs

/-- con-leche: ConLeche/Kernel/Checker.lean:649-651 ofListTypePinsOf — the same
for the type pins. -/
theorem ofListTypePinsOf_denote {st : EStore} {ps : INatOpPinSet} {psP : NatOpPinSet}
    {isOfList : Bool} {nm : ConLeche.Name} (hps : PinSetDenote st ps psP)
    (hiso : isOfList = true ↔ nm = ConLeche.stringOfListName) :
    TypePinsDenote st (Arena.ofListTypePinsOf ps isOfList)
      (ConLeche.ofListTypePinsOf psP nm) := by
  unfold Arena.ofListTypePinsOf ConLeche.ofListTypePinsOf
  cases isOfList with
  | true => rw [ite_eq_left (hiso.mp rfl)]; exact hps.ofListTypePins
  | false =>
    rw [ite_eq_right (fun h => absurd (hiso.mpr h) (by simp))]
    exact hps.charOfNatTypePins

/-- con-leche: ConLeche/Kernel/Checker.lean:677-679 ofListProofsAt — the
proofs, each with `c` replaced by its value (`substConstAll_run`). -/
theorem ofListProofsAt_run {cn : NIdx} {nm : ConLeche.Name} {val : EIdx} {v : Expr} :
    ∀ (ps : List EIdx) (Ps : List Expr) {out : List EIdx} {s s' : AState}, StateOK s →
      PinsOK s → denoteN s.store.ns cn = some nm → denoteE s.store val = some v →
      Frontend.denoteEList s.store ps = some Ps →
      Arena.ofListProofsAt cn val ps s = .ok (out, s') →
      Frontend.IStepS s s' ∧
        Frontend.denoteEList s'.store out = some (Ps.map (Expr.substConstAll nm v)) := by
  intro ps
  induction ps with
  | nil =>
    intro Ps out s s' hst _ _ _ hd hr
    simp only [Frontend.denoteEList, Option.some.injEq] at hd
    subst hd
    simp only [Arena.ofListProofsAt] at hr
    obtain ⟨rfl, rfl⟩ := AM.pure_ok hr
    exact ⟨Frontend.IStepS.refl hst, rfl⟩
  | cons p ps ih =>
    intro Ps out s s' hst hp hn hv hd hr
    obtain ⟨P, Ps', hP, hPs, rfl⟩ := denoteEList_cons hd
    simp only [Arena.ofListProofsAt] at hr
    obtain ⟨p', s1, g1, r1⟩ := AM.bind_ok hr
    obtain ⟨hs1, hp1⟩ := substConstAll_run coreWalkFuel hst hp hn hv hP g1
    obtain ⟨ps', s2, g2, r2⟩ := AM.bind_ok r1
    obtain ⟨hs2, hps2⟩ := ih Ps' hs1.ok (hp.mono hs1.ext hs1.pins) (denoteN_ext hn hs1.ext)
      (denote_ext hv hs1.ext) (denoteEList_ext hs1.ext _ _ hPs) g2
    obtain ⟨rfl, rfl⟩ := AM.pure_ok r2
    refine ⟨hs1.trans hs2, ?_⟩
    simp only [Frontend.denoteEList, denote_ext hp1 hs2.ext, hps2, List.map_cons]

/-- con-leche: ConLeche/Kernel/Checker.lean:693-703 ofListPinGuard — the
certificates' guards over the `zip` of the statements and the substituted
proofs. -/
theorem ofListPinGuardGo_run {env : Env} {fe : IFEnv} :
    ∀ (stmts : List (List EIdx × EIdx)) (xs : List (List Expr × Expr))
      (sps : List EIdx) (Ps : List Expr) {r : Bool} {s s' : AState},
      CheckOK false env fe s → StmtsDenote s.store stmts xs →
      Frontend.denoteEList s.store sps = some Ps →
      Arena.ofListPinGuardGo fe stmts sps s = .ok (r, s') →
      CoreStep env fe s s' ∧
        r = (xs.zip Ps).all (fun p => ConLeche.teleCertGuard env p.1.1 p.1.2 p.2) := by
  intro stmts
  induction stmts with
  | nil =>
    intro xs sps Ps r s s' hck hsd _ hr
    cases xs with
    | cons _ _ => exact hsd.elim
    | nil =>
      simp only [Arena.ofListPinGuardGo] at hr
      obtain ⟨rfl, rfl⟩ := AM.pure_ok hr
      exact ⟨CoreStep.refl hck, rfl⟩
  | cons st srest ih =>
    intro xs sps Ps r s s' hck hsd hsp hr
    cases xs with
    | nil => exact hsd.elim
    | cons x xrest =>
    obtain ⟨tys, concl⟩ := st
    obtain ⟨Tys, C⟩ := x
    obtain ⟨h1, h2, h3⟩ := hsd
    cases sps with
    | nil =>
      simp only [Frontend.denoteEList, Option.some.injEq] at hsp
      subst hsp
      simp only [Arena.ofListPinGuardGo] at hr
      obtain ⟨rfl, rfl⟩ := AM.pure_ok hr
      exact ⟨CoreStep.refl hck, by simp⟩
    | cons sp sprest =>
    obtain ⟨P, Ps', hP, hPs, rfl⟩ := denoteEList_cons hsp
    simp only [Arena.ofListPinGuardGo] at hr
    obtain ⟨g, s1, g1, r1⟩ := AM.bind_ok hr
    obtain ⟨c1, rfl⟩ := litCertGuard_run hck h1 h2 hP g1
    simp only [List.zip_cons_cons, List.all_cons]
    cases hg : ConLeche.teleCertGuard env Tys C P with
    | false =>
      rw [hg] at r1
      simp only [Bool.false_eq_true, ite_false] at r1
      obtain ⟨rfl, rfl⟩ := AM.pure_ok r1
      exact ⟨c1, by rw [Bool.false_and]⟩
    | true =>
      rw [hg] at r1
      simp only [ite_true] at r1
      obtain ⟨c2, hr2⟩ := ih xrest sprest Ps' c1.ok (StmtsDenote.mono c1.ext _ _ h3)
        (denoteEList_ext c1.ext _ _ hPs) r1
      exact ⟨c1.trans c2, by rw [hr2, Bool.true_and]⟩

/-- con-leche: ConLeche/Kernel/Checker.lean:693-703 ofListPinGuard — the type
pins' clause and the pin's, at a guard that has passed the certificates'. -/
theorem ofListPinGuardTail_run {env : Env} {fe : IFEnv} {ps : INatOpPinSet}
    {psP : NatOpPinSet} {isOfList : Bool} {nm : ConLeche.Name} {r : Bool} {s s' : AState}
    (hck : CheckOK false env fe s) (hps : PinSetDenote s.store ps psP)
    (hiso : isOfList = true ↔ nm = ConLeche.stringOfListName)
    (hr : (do
        if !(← typePinsGuard fe (Arena.ofListTypePinsOf ps isOfList)) then pure false
        else if isOfList then groundGuards fe ps.ofListPin
        else pure true : AM Bool) s = .ok (r, s')) :
    CoreStep env fe s s' ∧
      r = ((ConLeche.ofListTypePinsOf psP nm).all (fun p => (env.find? p.1).isSome &&
          !(ConLeche.typePinStored env p.1).hasFvar && p.2.looseBVarsBounded 0 &&
          !p.2.hasFvar && p.2.constsResolve env) &&
        (if nm = ConLeche.stringOfListName then
          psP.ofListPin.looseBVarsBounded 0 && !psP.ofListPin.hasFvar &&
            psP.ofListPin.allLevelParamsDefined [] && psP.ofListPin.constsResolve env
         else true)) := by
  obtain ⟨t, s1, g1, r1⟩ := AM.bind_ok hr
  obtain ⟨hck1, hx1, hp1, rfl⟩ := AM.of_run (P := fun t => t = s) rfl g1
    (typePinsGuard_spec _ _ s hck (ofListTypePinsOf_denote hps hiso))
  have c1 : CoreStep env fe s s1 := ⟨hck1, hx1, hp1⟩
  rw [← typePinsGuardP_eq]
  cases hT : typePinsGuardP env (ConLeche.ofListTypePinsOf psP nm) with
  | false =>
    rw [hT] at r1
    simp only [Bool.not_false, ite_true] at r1
    obtain ⟨rfl, rfl⟩ := AM.pure_ok r1
    exact ⟨c1, by rw [Bool.false_and]⟩
  | true =>
  rw [hT] at r1
  simp only [Bool.not_true, Bool.false_eq_true, ite_false, Bool.true_and] at r1 ⊢
  cases isOfList with
  | true =>
    simp only [ite_true, Arena.groundGuards] at r1
    obtain ⟨hck2, hx2, hp2, hg⟩ := pinGuardWalk_run hck1 (Ext.refl _) rfl
      (denote_ext hps.ofListPin hx1) r1
    refine ⟨⟨hck2, hx1.trans hx2, by rw [hp2, hp1]⟩, ?_⟩
    rw [ite_eq_left (hiso.mp rfl), hg, Bool.and_assoc, Bool.and_assoc]
  | false =>
    simp only [Bool.false_eq_true, ite_false] at r1
    obtain ⟨rfl, rfl⟩ := AM.pure_ok r1
    exact ⟨c1, by rw [ite_eq_right (fun h => absurd (hiso.mpr h) (by simp))]⟩

/-- con-leche: ConLeche/Kernel/Checker.lean:693-703 ofListPinGuard — **one
variant's ground guard**, at the substituted proofs: the answer is con-leche's
`ofListPinGuard`. -/
theorem ofListPinGuard_run {env : Env} {fe : IFEnv} {ps : INatOpPinSet}
    {psP : NatOpPinSet} {isOfList : Bool} {nm : ConLeche.Name} {v : Expr}
    {stmts : List (List EIdx × EIdx)} {sps : List EIdx} {r : Bool} {s s' : AState}
    (hck : CheckOK false env fe s) (hps : PinSetDenote s.store ps psP)
    (hiso : isOfList = true ↔ nm = ConLeche.stringOfListName)
    (hsd : StmtsDenote s.store stmts (ConLeche.ofListCertStmtsAt nm v))
    (hsp : Frontend.denoteEList s.store sps = some (ConLeche.ofListProofsAt psP nm v))
    (hr : Arena.ofListPinGuard fe isOfList stmts ps sps s = .ok (r, s')) :
    CoreStep env fe s s' ∧ r = ConLeche.ofListPinGuard env nm v psP := by
  simp only [Arena.ofListPinGuard] at hr
  obtain ⟨g, s1, g1, r1⟩ := AM.bind_ok hr
  obtain ⟨c1, rfl⟩ := ofListPinGuardGo_run stmts _ sps _ hck hsd hsp g1
  unfold ConLeche.ofListPinGuard
  cases hg : ((ConLeche.ofListCertStmtsAt nm v).zip (ConLeche.ofListProofsAt psP nm v)).all
      (fun p => ConLeche.teleCertGuard env p.1.1 p.1.2 p.2) with
  | false =>
    rw [hg] at r1
    simp only [Bool.not_false, ite_true] at r1
    obtain ⟨rfl, rfl⟩ := AM.pure_ok r1
    exact ⟨c1, by rw [Bool.false_and, Bool.false_and]⟩
  | true =>
    rw [hg] at r1
    simp only [Bool.not_true, Bool.false_eq_true, ite_false] at r1
    obtain ⟨c2, rfl⟩ := ofListPinGuardTail_run c1.ok
      ((PinsDenote.mono c1.ext [ps] [psP] ⟨hps, trivial⟩).1) hiso r1
    exact ⟨c1.trans c2, by rw [Bool.true_and]⟩

/-! ## One variant's attempt -/

/-- con-leche: ConLeche/Kernel/Checker.lean:513-516 utf8EncodeStored — the
stored `List.utf8Encode` is closed: a stored definition's value is
(`EnvWF`), and the fallback `Sort 0` is. -/
theorem utf8EncodeStored_wscoped {env : Env} (henv : EnvWF env) :
    Expr.WScoped 0 (ConLeche.utf8EncodeStored env) := by
  unfold ConLeche.utf8EncodeStored
  split
  · rename_i cv v hint hf
    have hwc := henv.consts _ (List.mem_of_find?_eq_some hf)
    obtain ⟨hf1, -, -, -⟩ := hwc.2.2.2.2.1 cv v hint rfl
    exact ConLeche.Expr.WScoped.of_not_hasFvar hf1
  · simp [Expr.WScoped]

/-- con-leche: ConLeche/Kernel/Checker.lean:693-703 ofListPinGuard — a variant
whose guard passed has closed type pins on both sides (the precondition of
`checkTypePins_spec`), and for `String.ofList` a closed pin. -/
theorem ofListPinGuard_closed {env : Env} {nm : ConLeche.Name} {v : Expr}
    {psP : NatOpPinSet} (h : ConLeche.ofListPinGuard env nm v psP = true) :
    (∀ p ∈ ConLeche.ofListTypePinsOf psP nm,
      (ConLeche.typePinStored env p.1).hasFvar = false ∧ p.2.hasFvar = false) ∧
    (nm = ConLeche.stringOfListName → psP.ofListPin.hasFvar = false) := by
  simp only [ConLeche.ofListPinGuard, Bool.and_eq_true, List.all_eq_true,
    Bool.not_eq_true'] at h
  refine ⟨fun p hp => ?_, fun hnm => ?_⟩
  · have hp' := h.1.2 p hp
    exact ⟨hp'.1.1.1.2, hp'.1.2⟩
  · have h2 := h.2
    rw [ite_eq_left hnm] at h2
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at h2
    exact h2.1.1.2

/-- con-leche: ConLeche/Kernel/Checker.lean:681-691 checkOfListCertsAt — **one
variant's attempt**, at the substituted proofs: on success the invariant stands
and the answer is con-leche's.

**Proof:** `checkTypePins_spec` (the type pins, closed by the guard); for
`String.ofList` the stored `List.utf8Encode` (`hue`, the run of
`utf8EncodeStored`) against the pin by one `KnotSpec.defeq` at depth 0; then
`checkTeleCerts_bridge` over the statements, scoped by con-leche's
`ofListCertStmtsAt_wscopedB` at the closed value. -/
theorem checkOfListCertsAt_bridge {env : Env} {fe : IFEnv}
    {ps : INatOpPinSet} {psP : NatOpPinSet} {isOfList : Bool} {nm : ConLeche.Name}
    {v : Expr} {stmts : List (List EIdx × EIdx)} {sps : List EIdx} {b : Bool} {s s' : AState}
    (hk : CoreSpec Arena.checkFuel) (henv : EnvWF env) (hck : CheckOK false env fe s)
    (hps : PinSetDenote s.store ps psP)
    (hiso : isOfList = true ↔ nm = ConLeche.stringOfListName)
    (hvf : v.hasFvar = false)
    (hsd : StmtsDenote s.store stmts (ConLeche.ofListCertStmtsAt nm v))
    (hsp : Frontend.denoteEList s.store sps = some (ConLeche.ofListProofsAt psP nm v))
    (hpg : ConLeche.ofListPinGuard env nm v psP = true)
    (hue : ∀ {u : EIdx} {t t' : AState}, CheckOK false env fe t →
      Arena.utf8EncodeStored fe t = .ok (u, t') →
      CoreStep env fe t t' ∧ denoteE t'.store u = some (ConLeche.utf8EncodeStored env))
    (hr : Arena.checkOfListCertsAt .verified fe isOfList stmts ps sps s = .ok (b, s')) :
    CoreStep env fe s s' ∧
      ConLeche.checkOfListCertsAt (ConLeche.pureOps .verified) env nm v psP = .ok b := by
  have hknot := hk.knot env fe henv
  obtain ⟨hcl, hpcl⟩ := ofListPinGuard_closed hpg
  have hws := ConLeche.ofListCertStmtsAt_wscopedB (c := nm) hvf
  simp only [Arena.checkOfListCertsAt] at hr
  obtain ⟨okT, s1, g1, r1⟩ := AM.bind_ok hr
  obtain ⟨hck1, hx1, hp1, hF1⟩ := AM.of_run (P := fun t => t = s) rfl g1
    (checkTypePins_spec hk henv _ _ s hck (ofListTypePinsOf_denote hps hiso) hcl)
  simp only [typePinsOp, Core.SimBOp] at hF1
  have c1 : CoreStep env fe s s1 := ⟨hck1, hx1, hp1⟩
  -- the certificates, from a state past the type pins (and the pin)
  have certs : ∀ {t : AState}, CoreStep env fe s t →
      Arena.checkTeleCerts .verified fe stmts sps t = .ok (b, s') →
      CoreStep env fe s s' ∧ ConLeche.checkTeleCerts (ConLeche.pureOps .verified) env
        (ConLeche.ofListCertStmtsAt nm v) (ConLeche.ofListProofsAt psP nm v) = .ok b := by
    intro t ct hrt
    obtain ⟨c2, hF⟩ := checkTeleCerts_bridge hk henv stmts _ sps _ b t s' ct.ok
      (StmtsDenote.mono ct.ext _ _ hsd) (denoteEList_ext ct.ext _ _ hsp) hws hrt
    exact ⟨ct.trans c2, hF⟩
  cases okT with
  | false =>
    simp only [Bool.not_false, ite_true] at r1
    obtain ⟨rfl, rfl⟩ := AM.pure_ok r1
    refine ⟨c1, ?_⟩
    simp only [ConLeche.checkOfListCertsAt, hF1, bind, Except.bind, Bool.false_eq_true,
      ite_false]
    rfl
  | true =>
  simp only [Bool.not_true, Bool.false_eq_true, ite_false] at r1
  cases isOfList with
  | false =>
    have hnm : ¬ nm = ConLeche.stringOfListName := fun h => absurd (hiso.mpr h) (by simp)
    simp only [Bool.false_eq_true, ite_false] at r1
    obtain ⟨c2, hF⟩ := certs c1 r1
    refine ⟨c2, ?_⟩
    simp only [ConLeche.checkOfListCertsAt, hF1, bind, Except.bind, ite_true, hnm, ite_false]
    exact hF
  | true =>
  have hnm : nm = ConLeche.stringOfListName := hiso.mp rfl
  simp only [ite_true] at r1
  obtain ⟨ue, s2, g2, r2⟩ := AM.bind_ok r1
  obtain ⟨c2, hue2⟩ := hue hck1 g2
  have c02 := c1.trans c2
  obtain ⟨ok, s3, g3, r3⟩ := AM.bind_ok r2
  obtain ⟨hck3, hx3, hp3, hsim3⟩ := AM.of_run (P := fun t => t = s2)
    (Q := fun r t => CheckOK false env fe t ∧ Ext s2.store t.store ∧ t.pins = s2.pins ∧
      Core.SimV (ConLeche.isDefEqCore .verified false env) 0 (ConLeche.utf8EncodeStored env)
        psP.ofListPin r)
    rfl g3 (hknot.defeq s2 0 ue ps.ofListPin _ _ c2.ok hue2
      (denote_ext hps.ofListPin c02.ext) (utf8EncodeStored_wscoped henv)
      (ConLeche.Expr.WScoped.of_not_hasFvar (hpcl hnm)))
  have hF3 : (ConLeche.pureOps .verified).isDefEq env 0 (ConLeche.utf8EncodeStored env)
      psP.ofListPin = .ok ok := hsim3
  have c3 : CoreStep env fe s2 s3 := ⟨hck3, hx3, hp3⟩
  cases ok with
  | false =>
    simp only [Bool.not_false, ite_true] at r3
    obtain ⟨rfl, rfl⟩ := AM.pure_ok r3
    refine ⟨c02.trans c3, ?_⟩
    subst hnm
    simp only [ConLeche.checkOfListCertsAt, hF1, bind, Except.bind, ite_true, hF3,
      Bool.false_eq_true, ite_false]
    rfl
  | true =>
    simp only [Bool.not_true, Bool.false_eq_true, ite_false] at r3
    obtain ⟨c4, hF⟩ := certs (c02.trans c3) r3
    refine ⟨c4, ?_⟩
    subst hnm
    simp only [ConLeche.checkOfListCertsAt, hF1, bind, Except.bind, ite_true, hF3]
    exact hF

/-! ## The variant loop -/

/-- con-leche: ConLeche/Kernel/Checker.lean:705-720 checkOfListLoop — **the
variant loop**: an accepting arena loop is an accepting pure loop, whatever the
two sides' decline messages.  Per variant the proofs are substituted once
(`ofListProofsAt_run`, the cached tier's `sps`), the guard is exact
(`ofListPinGuard_run`), the attempt's answer is con-leche's
(`checkOfListCertsAt_bridge`), and a declined variant moves both sides on. -/
theorem checkOfListLoop_bridge {env : Env} {fe : IFEnv}
    {cn : NIdx} {nm : ConLeche.Name} {val : EIdx} {v : Expr} {isOfList : Bool}
    {stmts : List (List EIdx × EIdx)}
    (hk : CoreSpec Arena.checkFuel) (henv : EnvWF env) (hvf : v.hasFvar = false)
    (hiso : isOfList = true ↔ nm = ConLeche.stringOfListName)
    (hue : ∀ {u : EIdx} {t t' : AState}, CheckOK false env fe t →
      Arena.utf8EncodeStored fe t = .ok (u, t') →
      CoreStep env fe t t' ∧ denoteE t'.store u = some (ConLeche.utf8EncodeStored env)) :
    ∀ (ps : List INatOpPinSet) (psP : List NatOpPinSet) (triedP : List String)
      (s s' : AState),
      CheckOK false env fe s → PinsDenote s.store ps psP →
      denoteN s.store.ns cn = some nm → denoteE s.store val = some v →
      StmtsDenote s.store stmts (ConLeche.ofListCertStmtsAt nm v) →
      Arena.checkOfListLoop .verified fe cn val isOfList stmts ps s = .ok ((), s') →
      CoreStep env fe s s' ∧
        ConLeche.checkOfListLoop (ConLeche.pureOps .verified) env nm v psP triedP = .ok () := by
  intro ps
  induction ps with
  | nil =>
    intro psP triedP s s' _ _ _ _ _ hrun
    simp only [Arena.checkOfListLoop] at hrun
    split at hrun <;> exact absurd hrun (AM.Never.fail _ s () s')
  | cons p rest ih =>
    intro psP triedP s s' hck hps hn hv hsd hrun
    cases psP with
    | nil => exact hps.elim
    | cons q restP =>
    obtain ⟨hq, hrestP⟩ := hps
    -- the rest of the loop, from a state the step left, at a declined variant
    have recurse : ∀ (t : AState) (trP : List String), CoreStep env fe s t →
        Arena.checkOfListLoop .verified fe cn val isOfList stmts rest t = .ok ((), s') →
        CoreStep env fe s s' ∧
          ConLeche.checkOfListLoop (ConLeche.pureOps .verified) env nm v restP trP
            = .ok () := by
      intro t trP ct hrt
      obtain ⟨c', hF⟩ := ih restP trP t s' ct.ok (PinsDenote.mono ct.ext _ _ hrestP)
        (denoteN_ext hn ct.ext) (denote_ext hv ct.ext) (StmtsDenote.mono ct.ext _ _ hsd) hrt
      exact ⟨ct.trans c', hF⟩
    simp only [Arena.checkOfListLoop] at hrun
    obtain ⟨sps, s1, g1, r1⟩ := AM.bind_ok hrun
    obtain ⟨hs1, hsp⟩ := ofListProofsAt_run _ _ hck.state hck.pins hn hv
      (ofListProofsOf_denote hq hiso) g1
    have c1 := CoreStep.of_istep hck hs1
    obtain ⟨g, s2, g2, r2⟩ := AM.bind_ok r1
    obtain ⟨c2, rfl⟩ := ofListPinGuard_run c1.ok
      ((PinsDenote.mono c1.ext [p] [q] ⟨hq, trivial⟩).1) hiso
      (StmtsDenote.mono c1.ext _ _ hsd) hsp g2
    have c02 := c1.trans c2
    cases hg : ConLeche.ofListPinGuard env nm v q with
    | false =>
      rw [hg] at r2
      simp only [Bool.false_eq_true, ite_false] at r2
      obtain ⟨c', hF⟩ := recurse s2 _ c02 r2
      refine ⟨c', ?_⟩
      simp only [ConLeche.checkOfListLoop, hg, Bool.false_eq_true, ite_false]
      exact hF
    | true =>
    rw [hg] at r2
    simp only [ite_true] at r2
    obtain ⟨b, s3, g3, r3⟩ := AM.bind_ok r2
    obtain ⟨c3, hF1⟩ := checkOfListCertsAt_bridge hk henv c02.ok
      ((PinsDenote.mono c02.ext [p] [q] ⟨hq, trivial⟩).1) hiso hvf
      (StmtsDenote.mono c02.ext _ _ hsd) (denoteEList_ext c2.ext _ _ hsp) hg hue g3
    cases b with
    | true =>
      simp only [ite_true] at r3
      obtain ⟨-, rfl⟩ := AM.pure_ok r3
      refine ⟨c02.trans c3, ?_⟩
      simp only [ConLeche.checkOfListLoop, hg, ite_true, hF1, bind, Except.bind]
      rfl
    | false =>
      simp only [Bool.false_eq_true, ite_false] at r3
      obtain ⟨c', hF⟩ := recurse s3 _ (c02.trans c3) r3
      refine ⟨c', ?_⟩
      simp only [ConLeche.checkOfListLoop, hg, ite_true, hF1, bind, Except.bind,
        Bool.false_eq_true, ite_false]
      exact hF

/-! ## The reads at `fe2` -/

/-- con-leche: ConLeche/Verify/SimI.lean:54 ISOK — `OptCI` at one handle, from
the index's invariant alone (`Core.optCI_find` asks the whole `CheckOK`). -/
theorem optCI_of_ienv {env2 : Env} {fe2 : IFEnv} {s : AState} (hst : StateOK s)
    (hie : IFEnvOK env2 fe2 s) {n : NIdx} {nm : ConLeche.Name}
    (hn : denoteN s.store.ns n = some nm) :
    Core.OptCI s.store (fe2.find? n) (env2.find? nm) := by
  cases hf : fe2.find? n with
  | none => exact IFEnvOK.miss hst hie hn hf
  | some ci =>
    obtain ⟨nm', c, hn', hci, hfind⟩ := hie.hit n ci hf
    obtain rfl := Option.some.inj (hn'.symm.trans hn)
    exact ⟨c, hci, hfind⟩

/-- con-leche: ConLeche/Kernel/Checker.lean:746-762 checkOfListGate — the
stored definition's value at `fe2` (`Arena.defnValue`) denotes con-leche's
`match env2.find? c with | some (.defnInfo _ value' _)`, and is closed
(`EnvWF env2`). -/
theorem defnValue_rel {env2 : Env} {fe2 : IFEnv} {s : AState}
    (hok2 : StepOK env2 fe2 s) {cn : NIdx} {nm : ConLeche.Name}
    (hn : denoteN s.store.ns cn = some nm) {val : EIdx}
    (hv : Arena.defnValue fe2 cn = some val) :
    ∃ cv' v' hint', env2.find? nm = some (.defnInfo cv' v' hint') ∧
      denoteE s.store val = some v' ∧ v'.hasFvar = false := by
  unfold Arena.defnValue at hv
  split at hv
  · rename_i cvI value' hint' hfind
    obtain rfl := Option.some.inj hv
    obtain ⟨nm0, c, hn0, hci, hfindP⟩ := hok2.ienv.hit cn _ hfind
    rw [hn] at hn0
    obtain rfl := Option.some.inj hn0
    simp only [Frontend.denoteCI] at hci
    cases hcv : Frontend.denoteCV s.store cvI with
    | none => rw [hcv] at hci; simp at hci
    | some cv' =>
    cases hvv : denoteE s.store value' with
    | none => rw [hcv, hvv] at hci; simp at hci
    | some v' =>
    rw [hcv, hvv] at hci
    simp only [Option.some.injEq] at hci
    subst hci
    have hwc := hok2.envWF.consts _ (List.mem_of_find?_eq_some hfindP)
    obtain ⟨hf1, -, -, -⟩ := hwc.2.2.2.2.1 cv' v' hint' rfl
    exact ⟨cv', v', hint', hfindP, rfl, hf1⟩
  · exact absurd hv (by simp)

/-- con-leche: ConLeche/Kernel/Checker.lean:728-737 ofListEnvOk — the reads
at `fe2` (`Arena.checkOfListGateAtFe2`): the definition's own shape
(`stringOfListOk_spec`, `charOfNatOk_spec`) and its stored value. -/
theorem checkOfListGateAtFe2_bridge {env env2 : Env} {fe fe2 : IFEnv} {cn : NIdx}
    {nm : ConLeche.Name} {isOfList ok2 : Bool} {value2 : Option EIdx} {s s' : AState}
    (hck : CheckOK false env fe s) (hok2 : StepOK env2 fe2 s)
    (hn : denoteN s.store.ns cn = some nm)
    (hiso : isOfList = true ↔ nm = ConLeche.stringOfListName)
    (hrun : checkOfListGateAtFe2 fe2 cn isOfList s = .ok ((ok2, value2), s')) :
    CoreStep env fe s s' ∧
      ok2 = (if nm = ConLeche.stringOfListName then ConLeche.stringOfListOk (env2.find? nm)
        else ConLeche.charOfNatOk (env2.find? nm)) ∧
      ∀ val, value2 = some val → ∃ cv' v' hint',
        env2.find? nm = some (.defnInfo cv' v' hint') ∧
        denoteE s'.store val = some v' ∧ v'.hasFvar = false := by
  have hrel := optCI_of_ienv hck.state hok2.ienv hn
  have hval : ∀ (t : AState), Ext s.store t.store → ∀ val,
      Arena.defnValue fe2 cn = some val → ∃ cv' v' hint',
        env2.find? nm = some (.defnInfo cv' v' hint') ∧
        denoteE t.store val = some v' ∧ v'.hasFvar = false := by
    intro t hx val hv
    obtain ⟨cv', v', hint', h1, h2, h3⟩ := defnValue_rel hok2 hn hv
    exact ⟨cv', v', hint', h1, denote_ext h2 hx, h3⟩
  simp only [Arena.checkOfListGateAtFe2] at hrun
  cases isOfList with
  | true =>
    simp only [ite_true] at hrun
    obtain ⟨o, s1, g1, r1⟩ := AM.bind_ok hrun
    obtain ⟨hpr, rfl⟩ := AM.pure_ok r1
    simp only [Prod.mk.injEq] at hpr
    obtain ⟨rfl, rfl⟩ := hpr
    obtain ⟨hck1, hx1, hp1, rfl⟩ := AM.of_run (P := fun t => t = s) rfl g1
      (Core.stringOfListOk_spec s _ _ hck hrel)
    exact ⟨⟨hck1, hx1, hp1⟩, by rw [ite_eq_left (hiso.mp rfl)], hval _ hx1⟩
  | false =>
    simp only [Bool.false_eq_true, ite_false] at hrun
    obtain ⟨o, s1, g1, r1⟩ := AM.bind_ok hrun
    obtain ⟨hpr, rfl⟩ := AM.pure_ok r1
    simp only [Prod.mk.injEq] at hpr
    obtain ⟨rfl, rfl⟩ := hpr
    obtain ⟨hck1, hx1, hp1, rfl⟩ := AM.of_run (P := fun t => t = s) rfl g1
      (Core.charOfNatOk_spec s _ _ hck hrel)
    exact ⟨⟨hck1, hx1, hp1⟩,
      by rw [ite_eq_right (fun h => absurd (hiso.mpr h) (by simp))], hval _ hx1⟩

/-! ## `String.ofList`'s bytes -/

/-- con-leche: ConLeche/Kernel/Checker.lean:739-744 ofListBytesEq — the two
sides of the bytes' comparison, interned at the value `v`. -/
theorem ofListBytesEq_run {env : Env} {fe : IFEnv} {val : EIdx} {v : Expr}
    {lhs rhs : EIdx} {s s' : AState}
    (hck : CheckOK false env fe s) (hv : denoteE s.store val = some v)
    (hr : Arena.ofListBytesEq val s = .ok ((lhs, rhs), s')) :
    CoreStep env fe s s' ∧ denoteE s'.store lhs = some (ConLeche.ofListBytesEq v).1 ∧
      denoteE s'.store rhs = some (ConLeche.ofListBytesEq v).2 := by
  simp only [Arena.ofListBytesEq] at hr
  obtain ⟨lct, s1, g1, r1⟩ := AM.bind_ok hr
  obtain ⟨hck1, hx1, hp1, hlct⟩ := AM.of_run (P := fun t => t = s) rfl g1
    (Core.listCharTy_spec s hck)
  have c1 : CoreStep env fe s s1 := ⟨hck1, hx1, hp1⟩
  obtain ⟨l, s2, g2, r2⟩ := AM.bind_ok r1
  obtain ⟨hs2, hl⟩ := internFvar_run hck1.state hlct g2
  have c2 := CoreStep.of_istep hck1 hs2
  have hv2 := denote_ext hv (c1.trans c2).ext
  obtain ⟨vl, s3, g3, r3⟩ := AM.bind_ok r2
  obtain ⟨hs3, hvl⟩ := Frontend.internE_sstep hs2.ok
    (viewOK_app (by rw [hv2]; rfl) (by rw [hl]; rfl)) g3
  have hvl' : denoteE s3.store vl = some (.app v (.fvar 0 ConLeche.listCharTy)) := by
    rw [hvl]; simp only [denoteEView, denote_ext hv2 hs3.ext, denote_ext hl hs3.ext, opt2]
  have c3 := CoreStep.of_istep c2.ok hs3
  obtain ⟨sn, s4, g4, r4⟩ := AM.bind_ok r3
  obtain ⟨rfl, dsn⟩ := pinAt_run (x := ConLeche.stringName) c3.ok.pins rfl g4
  obtain ⟨lh, s5, g5, r5⟩ := AM.bind_ok r4
  obtain ⟨hs5, hlh⟩ := Frontend.internE_sstep hs3.ok
    (viewOK_proj (nview_isSome_of_denote dsn) (by rw [hvl']; rfl)) g5
  have hlh' : denoteE s5.store lh =
      some (.proj ConLeche.stringName 0 (.app v (.fvar 0 ConLeche.listCharTy))) := by
    rw [hlh]
    simp only [denoteEView, denoteN_ext dsn hs5.ext, denote_ext hvl' hs5.ext]
    rfl
  have c5 := CoreStep.of_istep c3.ok hs5
  obtain ⟨ue, s6, g6, r6⟩ := AM.bind_ok r5
  obtain ⟨rfl, due⟩ := pinAt_run (x := ConLeche.listUtf8EncodeName) c5.ok.pins rfl g6
  obtain ⟨rh, s7, g7, r7⟩ := AM.bind_ok r6
  obtain ⟨hs7, hrh⟩ := natAp1_run c5.ok.state c5.ok.pins due
    (denote_ext hl (hs3.trans hs5).ext) g7
  obtain ⟨hpr, rfl⟩ := AM.pure_ok r7
  simp only [Prod.mk.injEq] at hpr
  obtain ⟨rfl, rfl⟩ := hpr
  refine ⟨(((c1.trans c2).trans c3).trans c5).trans (CoreStep.of_istep c5.ok hs7),
    denote_ext hlh' hs7.ext, ?_⟩
  rw [hrh]
  rfl

/-! ## The gate past the reads at `fe2` -/

/-- con-leche: ConLeche/Kernel/Checker.lean:739-744 ofListBytesEq — both sides
are scoped at depth 1 over a closed value (`l` is `fvar 0`). -/
theorem ofListBytesEq_wscoped {v : Expr} (hvf : v.hasFvar = false) :
    Expr.WScoped 1 (ConLeche.ofListBytesEq v).1 ∧
      Expr.WScoped 1 (ConLeche.ofListBytesEq v).2 := by
  have hv1 : Expr.WScoped 1 v := ConLeche.Expr.WScoped.of_not_hasFvar hvf
  simp only [ConLeche.ofListBytesEq, ConLeche.listCharTy, Expr.WScoped]
  exact ⟨⟨hv1, by omega, trivial, trivial⟩, trivial, by omega, trivial, trivial⟩

/-- con-leche: ConLeche/Kernel/Checker.lean:746-762 checkOfListGate — **the
gate past the reads at `fe2`** (`Arena.checkOfListGateAt`), at a name of
`ofListGateNames`: the environment (`henvok`, `ofListEnvOk`'s run), the
stored value (`hval`, `checkOfListGateAtFe2_bridge`'s), for `String.ofList`
its bytes by one `KnotSpec.defeq` at depth 1 (`ofListBytesEq_run`), the
statements (`hstmts`) and the variant loop (`checkOfListLoop_bridge`). -/
theorem checkOfListGateAt_bridge
    {pins : List INatOpPinSet} {pinsP : List NatOpPinSet} {env env2 : Env}
    {fe : IFEnv} {cn : NIdx} {nm : ConLeche.Name} {isOfList ok2 : Bool}
    {value2 : Option EIdx} {s s' : AState}
    (hk : CoreSpec Arena.checkFuel) (hck : CheckOK false env fe s) (henv : EnvWF env)
    (hpins : PinsDenote s.store pins pinsP)
    (hn : denoteN s.store.ns cn = some nm)
    (hiso : isOfList = true ↔ nm = ConLeche.stringOfListName)
    (hgs : ConLeche.ofListGateNames.contains nm = true)
    (hval : ∀ val, value2 = some val → ∃ cv' v' hint',
        env2.find? nm = some (.defnInfo cv' v' hint') ∧
        denoteE s.store val = some v' ∧ v'.hasFvar = false)
    (henvok : ∀ {r : Bool} {t t' : AState}, CheckOK false env fe t →
      Arena.ofListEnvOk fe isOfList ok2 t = .ok (r, t') →
      CoreStep env fe t t' ∧ r = ConLeche.ofListEnvOk env env2 nm)
    (hstmts : ∀ {val : EIdx} {v : Expr} {st : List (List EIdx × EIdx)} {t t' : AState},
      CheckOK false env fe t → denoteN t.store.ns cn = some nm →
      denoteE t.store val = some v →
      Arena.ofListCertStmtsAt cn val t = .ok (st, t') →
      CoreStep env fe t t' ∧ StmtsDenote t'.store st (ConLeche.ofListCertStmtsAt nm v))
    (hue : ∀ {u : EIdx} {t t' : AState}, CheckOK false env fe t →
      Arena.utf8EncodeStored fe t = .ok (u, t') →
      CoreStep env fe t t' ∧ denoteE t'.store u = some (ConLeche.utf8EncodeStored env))
    (hrun : Arena.checkOfListGateAt .verified pins fe cn isOfList ok2 value2 s = .ok ((), s')) :
    CoreStep env fe s s' ∧
      ConLeche.checkOfListGate (ConLeche.pureOps .verified) pinsP env env2 nm = .ok () := by
  have hknot := hk.knot env fe henv
  simp only [Arena.checkOfListGateAt] at hrun
  obtain ⟨eok, s1, g1, r1⟩ := AM.bind_ok hrun
  obtain ⟨c1, rfl⟩ := henvok hck g1
  cases hE : ConLeche.ofListEnvOk env env2 nm with
  | false =>
    rw [hE] at r1
    simp only [Bool.not_false, ite_true] at r1
    split at r1 <;> exact absurd r1 (AM.Never.fail _ _ _ _)
  | true =>
  rw [hE] at r1
  simp only [Bool.not_true, Bool.false_eq_true, ite_false] at r1
  cases hv2 : value2 with
  | none =>
    rw [hv2] at r1
    exact absurd r1 (AM.Never.fail _ _ _ _)
  | some val =>
  rw [hv2] at r1
  obtain ⟨cv', v', hint', hfind, hdv, hvf⟩ := hval val hv2
  have hdv1 := denote_ext hdv c1.ext
  simp only at r1
  -- the statements and the loop, from past the bytes
  have tail : ∀ {t : AState}, CoreStep env fe s1 t →
      (do
        let stmts ← Arena.ofListCertStmtsAt cn val
        Arena.checkOfListLoop .verified fe cn val isOfList stmts pins : AM Unit) t
        = .ok ((), s') →
      CoreStep env fe s s' ∧
        ConLeche.checkOfListLoop (ConLeche.pureOps .verified) env nm v' pinsP [] = .ok () := by
    intro t ct hrt
    have c0t := c1.trans ct
    obtain ⟨st, s3, g3, r3⟩ := AM.bind_ok hrt
    obtain ⟨c3, hsd⟩ := hstmts ct.ok (denoteN_ext hn c0t.ext) (denote_ext hdv c0t.ext) g3
    have c03 := c0t.trans c3
    obtain ⟨c4, hF⟩ := checkOfListLoop_bridge hk henv hvf hiso hue pins pinsP [] s3 s' c3.ok
      (PinsDenote.mono c03.ext _ _ hpins) (denoteN_ext hn c03.ext) (denote_ext hdv c03.ext)
      hsd r3
    exact ⟨c03.trans c4, hF⟩
  cases isOfList with
  | false =>
    have hsl : ¬ nm = ConLeche.stringOfListName := fun h => absurd (hiso.mpr h) (by simp)
    simp only [Bool.false_eq_true, ite_false] at r1
    replace r1 := AM.pure_bind_ok r1
    simp only [Bool.not_true, Bool.false_eq_true, ite_false] at r1
    obtain ⟨c4, hF⟩ := tail (CoreStep.refl c1.ok) r1
    refine ⟨c4, ?_⟩
    unfold ConLeche.checkOfListGate
    simp only [hgs, ite_true, hE, hfind, hsl, ite_false]
    exact hF
  | true =>
    have hsl : nm = ConLeche.stringOfListName := hiso.mp rfl
    simp only [ite_true] at r1
    obtain ⟨pr, s3, g3, r3⟩ := AM.bind_ok r1
    obtain ⟨lhs, rhs⟩ := pr
    obtain ⟨c3, hl, hr⟩ := ofListBytesEq_run c1.ok hdv1 g3
    obtain ⟨hw1, hw2⟩ := ofListBytesEq_wscoped hvf
    obtain ⟨bok, s4, g4, r4⟩ := AM.bind_ok r3
    obtain ⟨hck4, hx4, hp4, hsim4⟩ := AM.of_run (P := fun t => t = s3)
      (Q := fun r t => CheckOK false env fe t ∧ Ext s3.store t.store ∧ t.pins = s3.pins ∧
        Core.SimV (ConLeche.isDefEqCore .verified false env) 1
          (ConLeche.ofListBytesEq v').1 (ConLeche.ofListBytesEq v').2 r)
      rfl g4 (hknot.defeq s3 1 lhs rhs _ _ c3.ok hl hr hw1 hw2)
    have hbS : (ConLeche.pureOps .verified).isDefEq env 1 (ConLeche.ofListBytesEq v').1
        (ConLeche.ofListBytesEq v').2 = .ok bok := hsim4
    cases bok with
    | false =>
      simp only [Bool.not_false, ite_true] at r4
      exact absurd r4 (AM.Never.fail _ _ _ _)
    | true =>
      simp only [Bool.not_true, Bool.false_eq_true, ite_false] at r4
      obtain ⟨c5, hF⟩ := tail (c3.trans ⟨hck4, hx4, hp4⟩) r4
      refine ⟨c5, ?_⟩
      unfold ConLeche.checkOfListGate
      subst hsl
      simp only [hgs, ite_true, hE, hfind, hbS]
      exact hF

/-! ## The statements and the environment -/

/-- con-leche: ConLeche/Kernel/Checker.lean:640-643 ofListCertStmtsAt — the
statements at the definition of `c` (`Core.ofListCertStmts_spec`,
`Core.charOfNatCertStmts_spec`), read as `StmtsDenote`. -/
theorem ofListCertStmtsAt_run {env : Env} {fe : IFEnv} {cn : NIdx} {nm : ConLeche.Name}
    {val : EIdx} {v : Expr} {st : List (List EIdx × EIdx)} {s s' : AState}
    (hck : CheckOK false env fe s) (hn : denoteN s.store.ns cn = some nm)
    (hv : denoteE s.store val = some v)
    (hr : Arena.ofListCertStmtsAt cn val s = .ok (st, s')) :
    CoreStep env fe s s' ∧ StmtsDenote s'.store st (ConLeche.ofListCertStmtsAt nm v) := by
  simp only [Arena.ofListCertStmtsAt] at hr
  obtain ⟨sl, s1, g1, r1⟩ := AM.bind_ok hr
  obtain ⟨hs1, dsl⟩ := pinAt_run (x := ConLeche.stringOfListName) hck.pins rfl g1
  rw [hs1] at r1
  have hb := beq_handle_iff hck.state.wf hn dsl
  unfold ConLeche.ofListCertStmtsAt
  rcases AM.ite_ok r1 with ⟨hy, r2⟩ | ⟨hno, r2⟩
  · obtain ⟨hck2, hx2, hp2, hd⟩ := AM.of_run (P := fun t => t = s) rfl r2
      (Core.ofListCertStmts_spec s val v hck hv)
    rw [ite_eq_left (hb.mp hy)]
    exact ⟨⟨hck2, hx2, hp2⟩, stmtsDenote_of_denoteTele _ _ hd⟩
  · obtain ⟨hck2, hx2, hp2, hd⟩ := AM.of_run (P := fun t => t = s) rfl r2
      (Core.charOfNatCertStmts_spec s val v hck hv)
    rw [ite_eq_right (fun h => hno (hb.mpr h))]
    exact ⟨⟨hck2, hx2, hp2⟩, stmtsDenote_of_denoteTele _ _ hd⟩

/-- con-leche: ConLeche/Kernel/Checker.lean:722-726 charOfNatEnvGuard — the
`Nat` literal's support (`natLitSupported_specI`) and the four names stored
(`charOfNatEnvNames_run`, `namesStored_eq`). -/
theorem charOfNatEnvGuard_run {env : Env} {fe : IFEnv} {r : Bool} {s s' : AState}
    (hck : CheckOK false env fe s) (hr : Arena.charOfNatEnvGuard fe s = .ok (r, s')) :
    CoreStep env fe s s' ∧ r = ConLeche.charOfNatEnvGuard env := by
  simp only [Arena.charOfNatEnvGuard] at hr
  obtain ⟨a, s1, g1, r1⟩ := AM.bind_ok hr
  obtain ⟨hck1, hx1, hp1, rfl⟩ := AM.of_run (P := fun t => t = s) rfl g1
    (Core.natLitSupported_specI s hck hck.ienv)
  have c1 : CoreStep env fe s s1 := ⟨hck1, hx1, hp1⟩
  unfold ConLeche.charOfNatEnvGuard
  cases hN : ConLeche.natLitSupported env with
  | false =>
    rw [hN] at r1
    simp only [Bool.not_false, ite_true] at r1
    obtain ⟨rfl, rfl⟩ := AM.pure_ok r1
    exact ⟨c1, rfl⟩
  | true =>
    rw [hN] at r1
    simp only [Bool.not_true, Bool.false_eq_true, ite_false] at r1
    obtain ⟨ns, s2, g2, r2⟩ := AM.bind_ok r1
    obtain ⟨rfl, hns⟩ := Core.charOfNatEnvNames_run hck1.pins g2
    obtain ⟨rfl, rfl⟩ := AM.pure_ok r2
    refine ⟨c1, ?_⟩
    rw [Core.namesStored_eq hck1 ns _ hns, Core.namesStoredP_eq, Bool.true_and]

/-- con-leche: ConLeche/Kernel/Checker.lean:728-737 ofListEnvOk — **what the
certificates need**: `Char : Type` (`charTyOk_spec`), the code point's
projections (`charTowerOk_spec`), the definition's own shape (`ok2`, read at
`fe2`), and for `String.ofList` `String`'s structure and the UTF-8
certificates' constants (`strTableOk_spec`, `strCertEnvGuard_spec`), for
`Char.ofNat` its statements' (`charOfNatEnvGuard_run`). -/
theorem ofListEnvOk_run {env env2 : Env} {fe : IFEnv} {nm : ConLeche.Name}
    {isOfList ok2 r : Bool} {s s' : AState}
    (hck : CheckOK false env fe s)
    (hiso : isOfList = true ↔ nm = ConLeche.stringOfListName)
    (hok2 : ok2 = (if nm = ConLeche.stringOfListName then
      ConLeche.stringOfListOk (env2.find? nm) else ConLeche.charOfNatOk (env2.find? nm)))
    (hr : Arena.ofListEnvOk fe isOfList ok2 s = .ok (r, s')) :
    CoreStep env fe s s' ∧ r = ConLeche.ofListEnvOk env env2 nm := by
  simp only [Arena.ofListEnvOk] at hr
  obtain ⟨ch, s0, g0, r0⟩ := AM.bind_ok hr
  obtain ⟨hs0, dch⟩ := pinAt_run (x := ConLeche.charName) hck.pins rfl g0
  rw [hs0] at r0
  obtain ⟨a, s1, g1, r1⟩ := AM.bind_ok r0
  obtain ⟨hck1, hx1, hp1, rfl⟩ := AM.of_run (P := fun t => t = s) rfl g1
    (Core.charTyOk_spec s _ _ hck (optCI_of_ienv hck.state hck.ienv dch))
  have c1 : CoreStep env fe s s1 := ⟨hck1, hx1, hp1⟩
  unfold ConLeche.ofListEnvOk
  cases hA : ConLeche.charTyOk (env.find? ConLeche.charName) with
  | false =>
    rw [hA] at r1
    simp only [Bool.not_false, ite_true] at r1
    obtain ⟨rfl, rfl⟩ := AM.pure_ok r1
    exact ⟨c1, rfl⟩
  | true =>
  rw [hA] at r1
  simp only [Bool.not_true, Bool.false_eq_true, ite_false, Bool.true_and] at r1 ⊢
  obtain ⟨b, s2, g2, r2⟩ := AM.bind_ok r1
  obtain ⟨hck2, hx2, hp2, rfl⟩ := AM.of_run (P := fun t => t = s1) rfl g2
    (Core.charTowerOk_spec s1 hck1)
  have c2 := c1.trans ⟨hck2, hx2, hp2⟩
  cases hB : ConLeche.charTowerOk env with
  | false =>
    rw [hB] at r2
    simp only [Bool.not_false, ite_true] at r2
    obtain ⟨rfl, rfl⟩ := AM.pure_ok r2
    exact ⟨c2, rfl⟩
  | true =>
  rw [hB] at r2
  simp only [Bool.not_true, Bool.false_eq_true, ite_false, Bool.true_and] at r2 ⊢
  subst hok2
  cases isOfList with
  | true =>
    have hsl : nm = ConLeche.stringOfListName := hiso.mp rfl
    rw [ite_eq_left hsl] at r2 ⊢
    cases hC : ConLeche.stringOfListOk (env2.find? nm) with
    | false =>
      rw [hC] at r2
      simp only [Bool.not_false, ite_true] at r2
      obtain ⟨rfl, rfl⟩ := AM.pure_ok r2
      exact ⟨c2, rfl⟩
    | true =>
    rw [hC] at r2
    simp only [Bool.not_true, Bool.false_eq_true, ite_false, ite_true, Bool.true_and] at r2 ⊢
    obtain ⟨t, s3, g3, r3⟩ := AM.bind_ok r2
    obtain ⟨rfl, rfl⟩ := AM.of_run (P := fun t => t = s2) rfl g3 (Core.strTableOk_spec s2 hck2)
    cases hT : ConLeche.strTableOk env with
    | false =>
      rw [hT] at r3
      simp only [Bool.not_false, ite_true] at r3
      obtain ⟨rfl, rfl⟩ := AM.pure_ok r3
      exact ⟨c2, rfl⟩
    | true =>
      rw [hT] at r3
      simp only [Bool.not_true, Bool.false_eq_true, ite_false] at r3
      obtain ⟨hck4, hx4, hp4, rfl⟩ := AM.of_run (P := fun t => t = s3) rfl r3
        (Core.strCertEnvGuard_spec s3 hck2)
      exact ⟨c2.trans ⟨hck4, hx4, hp4⟩, rfl⟩
  | false =>
    have hsl : ¬ nm = ConLeche.stringOfListName := fun h => absurd (hiso.mpr h) (by simp)
    rw [ite_eq_right hsl] at r2 ⊢
    cases hC : ConLeche.charOfNatOk (env2.find? nm) with
    | false =>
      rw [hC] at r2
      simp only [Bool.not_false, ite_true] at r2
      obtain ⟨rfl, rfl⟩ := AM.pure_ok r2
      exact ⟨c2, rfl⟩
    | true =>
    rw [hC] at r2
    simp only [Bool.not_true, Bool.false_eq_true, ite_false, Bool.true_and] at r2 ⊢
    obtain ⟨c3, rfl⟩ := charOfNatEnvGuard_run c2.ok r2
    exact ⟨c2.trans c3, rfl⟩

/-! ## The gate -/

/-- con-leche: ConLeche/Kernel/CoreDefs.lean:482-484 ofListGateNames — the twin's
name list, run, and its `contains` at a denoted handle is con-leche's. -/
theorem ofListGateNames_contains {cn : NIdx} {nm : ConLeche.Name} {gs : List NIdx}
    {s s' : AState} (hst : StateOK s) (hp : PinsOK s) (hn : denoteN s.store.ns cn = some nm)
    (hr : Arena.ofListGateNames s = .ok (gs, s')) :
    s' = s ∧ gs.contains cn = ConLeche.ofListGateNames.contains nm := by
  simp only [Arena.ofListGateNames] at hr
  obtain ⟨a, sa, ga, ra⟩ := AM.bind_ok hr
  obtain ⟨hsa, da⟩ := pinAt_run (x := ConLeche.stringOfListName) hp rfl ga
  rw [hsa] at ra
  obtain ⟨b, sb, gb, rb⟩ := AM.bind_ok ra
  obtain ⟨hsb, db⟩ := pinAt_run (x := ConLeche.charOfNatName) hp rfl gb
  obtain ⟨rfl, rfl⟩ := AM.pure_ok rb
  refine ⟨hsb, ?_⟩
  refine denoteNList_contains hst.wf [a, b] _ ?_ cn nm hn
  simp [Frontend.denoteNList, da, db, ConLeche.ofListGateNames]

/-- con-leche: ConLeche/Kernel/Checker.lean:746-762 checkOfListGate — **the old
string-literal rule's gate at a definition** (task #662): at `String.ofList` or
`Char.ofNat` its certificates at its stored value, in the environment before it;
at any other name a no-op (`fe' = fe`, `s' = s`).  On an accepting run
con-leche's gate accepts.

**Proof:** the name test (`ofListGateNames_contains`); past it the reads at
`fe.push ci` (`checkOfListGateAtFe2_bridge`), then the rest at the popped index,
which answers as `fe` (`IFEnv.sameView_popTemp`): `checkOfListGateAt_bridge`
over `ofListEnvOk_run`, `ofListCertStmtsAt_run` and `utf8EncodeStored_spec`. -/
theorem checkOfListGate_bridge
    {pins : List INatOpPinSet} {pinsP : List NatOpPinSet} {env env2 : Env}
    {fe fe' : IFEnv} {ci : IConstantInfo} {cn : NIdx} {nm : ConLeche.Name} {s s' : AState}
    (hk : CoreSpec Arena.checkFuel)
    (hck : CheckOK false env fe s) (henv : EnvWF env)
    (hok2 : StepOK env2 (fe.push ci) s) (hcn : ci.name = cn)
    (hpins : PinsDenote s.store pins pinsP)
    (hn : denoteN s.store.ns cn = some nm)
    (hrun : checkOfListGate .verified pins fe ci cn s = .ok (fe', s')) :
    CoreStep env fe s s' ∧ IFEnv.SameView fe' fe ∧
      ConLeche.checkOfListGate (ConLeche.pureOps .verified) pinsP env env2 nm = .ok () := by
  subst hcn
  simp only [Arena.checkOfListGate] at hrun
  obtain ⟨gs, s1, g1, r1⟩ := AM.bind_ok hrun
  obtain ⟨hs1, hcont⟩ := ofListGateNames_contains hck.state hck.pins hn g1
  rw [hs1] at r1
  cases hG : ConLeche.ofListGateNames.contains nm with
  | false =>
    rw [hcont, hG] at r1
    simp only [Bool.not_false, ite_true] at r1
    obtain ⟨rfl, rfl⟩ := AM.pure_ok r1
    refine ⟨CoreStep.refl hck, ⟨fun _ => rfl, fun _ => rfl, rfl, rfl, rfl, id⟩, ?_⟩
    simp only [ConLeche.checkOfListGate, hG, Bool.false_eq_true, ite_false]
    rfl
  | true =>
  rw [hcont, hG] at r1
  simp only [Bool.not_true, Bool.false_eq_true, ite_false] at r1
  obtain ⟨sl, s2, g2, r2⟩ := AM.bind_ok r1
  obtain ⟨hs2, dsl⟩ := pinAt_run (x := ConLeche.stringOfListName) hck.pins rfl g2
  rw [hs2] at r2
  have hiso : (ci.name == sl) = true ↔ nm = ConLeche.stringOfListName :=
    beq_handle_iff hck.state.wf hn dsl
  have hsv := IFEnv.sameView_popTemp fe ci
  obtain ⟨pr, s3, g3, r3⟩ := AM.bind_ok r2
  obtain ⟨ok2, value2⟩ := pr
  obtain ⟨c3, hok2eq, hval⟩ := checkOfListGateAtFe2_bridge hck hok2 hn hiso g3
  simp only at r3
  obtain ⟨u, s4, g4, r4⟩ := AM.bind_ok r3
  obtain ⟨rfl, rfl⟩ := AM.pure_ok r4
  -- the rest runs at the popped index, which answers as `fe`
  have hck3 := c3.ok.congr_find hsv.find hsv.tbls hsv.base (hsv.flags hck.ienv.flags)
  obtain ⟨c4, hF⟩ := checkOfListGateAt_bridge hk hck3 henv (PinsDenote.mono c3.ext _ _ hpins)
    (denoteN_ext hn c3.ext) hiso hG hval
    (fun hckt hr => ofListEnvOk_run hckt hiso hok2eq hr)
    (fun hckt hnt hvt hr => ofListCertStmtsAt_run hckt hnt hvt hr)
    (fun hckt hr => by
      obtain ⟨h1, h2, h3, h4⟩ := AM.of_run (P := fun t => t = _) rfl hr
        (Core.utf8EncodeStored_spec _ hckt)
      exact ⟨⟨h1, h2, h3⟩, h4⟩)
    g4
  have hck4 := c4.ok.congr_find (fun n => (hsv.find n).symm) hsv.tbls.symm hsv.base.symm
    hck.ienv.flags
  exact ⟨c3.trans ⟨hck4, c4.ext, c4.pins⟩, hsv, hF⟩

end ConRon.Bridge
