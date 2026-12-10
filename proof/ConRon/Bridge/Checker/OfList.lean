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

end ConRon.Bridge
