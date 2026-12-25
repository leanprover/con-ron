/-
# `ConRon.Bridge.Compare.StagesOleans` — THEOREM 1 at the compared `--olean` run's pipeline

The binary's `--olean --compare -- C S` (`crates/con-ron/src/compare.rs` `compare_oleans`, the
twin's `Arena/Main.lean` `compareOleanPipeline`), without `--constant`, runs on one state

    internReservedPins → builtinPreludeE → internName C → internName S
      → readOleans at the challenge's lookup `cr` (lenient, homes) → prepareD
      → readOleans at the solution's lookup `sr` (lenient) → prepareD → internAllPins
      → the solution's `--olean` check phase (no solution) → sideRecordsGo
      → the challenge's `--olean` check phase at `solutionOf`

`stagesOC_accept`: con-leche's specification accepts the solution's filled stream, and the
challenge's filled records have an accepting run of it with the solution.  `stagesOC_model`: the
challenge's checked records, each reference filled with the snapshot's value, have an environment
with a model; `stagesOC_no_False`: no theorem of the challenge's closure (read through `cr`, by the
specification `InClosure`/`ViewOf`) has type `False`.  Nothing is concluded about the solution.

It is `Bridge/Stages.lean`'s `stagesO_frame` with the second read, the holes (`Compare/Holes.lean`)
and two check phases, both `Arena.pooledOleanAccepts_bridge`, the challenge's at the solution.
-/
module

public import ConRon.Bridge.Compare.Holes
public import ConRon.Bridge.Compare.Stages
public import ConLeche.Verify.Driver.CompareRun
import ConRon.Bridge.Specs
import ConRon.Bridge.Checker.Install
import ConLeche.Verify.Frontend.Prepare
import ConLeche.Verify.Driver.Reach
import ConLeche.Verify.Driver.Copies
import ConLeche.Verify.Cached.Fill
import ConLeche.Verify.CheckDecls
import ConLeche.Verify.CheckerF
import ConLeche.Verify.Cached.Cone
import ConLeche.Verify.Cached.DeclsComplete
import ConLeche.Verify.Cached.PureRun
import ConLeche.Semantics.DeclWF
import ConLeche.Model.Solution

public section

namespace ConRon.Bridge

set_option autoImplicit false

open ConLeche ConRon.Arena ConRon.Arena.Frontend
open ConRon.Bridge.Frontend

universe w

/-- con-leche: ConLeche/Kernel/Justify.lean Solution.mates — filling theorem values changes no mates
(`fillDecl` keeps every inductive block). -/
theorem mates_fillDecl (f : Expr → Expr) (E : Env) (ds : List Declaration) :
    ConLeche.Solution.mates ⟨E, ds.map (ConLeche.Cached.fillDecl f)⟩ =
      ConLeche.Solution.mates ⟨E, ds⟩ := by
  funext n
  simp only [ConLeche.Solution.mates, List.flatMap_map]
  congr 1
  funext d
  cases d <;> rfl

/-- con-leche: ConLeche/Driver/Compare.lean:132-138 chalRecords — **a theorem of type `False`
stays one through the challenge's records**: its hole (the axiom of its statement, or itself),
its side record (a reference uses no `sorryAx`) and its fill all install a constant of its
statement's type. -/
theorem false_const_of_thm (holes : Std.HashSet Nat) (f : Expr → Expr)
    {cv : ConstantVal} (code : Nat) (hty : cv.type = .const falseName []) :
    ∃ c ∈ ConLeche.declConstants (ConLeche.Cached.fillDecl f (ConLeche.sideRecord
      (ConLeche.Driver.holeRecord holes (.thmDecl cv (.bvar code))))),
      c.toConstantVal.type = .const falseName [] := by
  simp only [ConLeche.Driver.holeRecord]
  split
  · next hb =>
    have hbi : ConLeche.builtinAxiomName cv.name = false := by
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hb; exact hb.1
    have hq : cv.name ≠ quotSoundName := fun h => by
      simp [ConLeche.builtinAxiomName, h] at hbi
    have hs : cv.name ≠ sorryAxName := fun h => by
      simp [ConLeche.builtinAxiomName, h] at hbi
    exact ⟨.axiomInfo cv, by
      simp [ConLeche.sideRecord, ConLeche.Cached.fillDecl, ConLeche.declConstants, hq, hs],
      hty⟩
  · have hm : ConLeche.Expr.mentionsAnyConst [ConLeche.sorryAxName] (.bvar code) = false := rfl
    exact ⟨.thmInfo cv, by
      simp [ConLeche.sideRecord, hm, ConLeche.Cached.fillDecl, ConLeche.declConstants],
      hty⟩

/-- con-leche: ConLeche/Driver/Compare.lean:141-208 compareG — **the compared `--olean` run,
read**: everything up to the two check phases, at the twin, with what they need. -/
theorem stagesOC_frame {F : FS} {cr sr : ConLeche.Frontend.Olean.Roots}
    (hcr : cr.bare = cr) (hsr : sr.bare = sr)
    {c s : ConLeche.Name} {pins : List NatOpPinSet} {cfg : ConLeche.Cached.Config}
    {sA sB sB₁ sB₂ sC sD sC₂ sD₂ sE : AState} {pre : PreludeIx} {ch sh : NIdx}
    {rdC rdS : ConRon.Arena.Frontend.Olean.OleanRead} {prepC prepS : Prepared}
    {ipins : List INatOpPinSet}
    (hA : internReservedPins (AState.init EStore.empty) = .ok ((), sA))
    (hB : builtinPreludeE sA = .ok (.ok pre, sB))
    (hRC : ConRon.Arena.internName c sB = .ok (ch, sB₁))
    (hRS : ConRon.Arena.internName s sB₁ = .ok (sh, sB₂))
    (hC : ConRon.Arena.Frontend.Olean.readOleans (Olean.modelFs F) cr #[ch] none true true sB₂ =
      .ok (.ok rdC, sC))
    (hD : prepareD pre rdC.decls rdC.usedOf sC = .ok (prepC, sD))
    (hCS : ConRon.Arena.Frontend.Olean.readOleans (Olean.modelFs F) sr #[sh] none true false sD =
      .ok (.ok rdS, sC₂))
    (hDS : prepareD pre rdS.decls rdS.usedOf sC₂ = .ok (prepS, sD₂))
    (hE : internAllPins pins cfg sD₂ = .ok (ipins, sE)) :
    sE.store.scratchOn = false ∧ DriverOK sE ∧ PersPins sE ∧
      sE.pins.allowAxioms = cfg.allowAxioms ∧ sE.pins.maxNatSize = cfg.maxNatSize ∧
      PinsDenote sE.store ipins pins ∧ PersPinSets ipins ∧
      (∀ x ∈ prepS.decls.toList, PersDecl x) ∧ (∀ x ∈ prepC.decls.toList, PersDecl x) ∧
      StoreWF sC.store ∧ sC.store.scratchOn = false ∧ Ext sC.store sE.store ∧
      Olean.NullsRel sC.store rdC.pins ∧
      StoreWF sC₂.store ∧ sC₂.store.scratchOn = false ∧ PExt sC₂.store sE.store ∧
      Olean.NullsRel sC₂.store rdS.pins ∧
      ∃ preC rdPC rdPS,
        Olean.ValuesRel cr F sC.store rdC.values rdPC.values ∧
        Olean.ValuesRel sr F sC₂.store rdS.values rdPS.values ∧
        UsedRel sC.store rdC.usedOf (ConLeche.Driver.usedOf (some (cr, rdPC))) ∧
        denoteDecls sE.store prepC.decls.toList =
          some (ConLeche.Frontend.prepareD preC rdPC.decls
          (ConLeche.Driver.usedOf (some (cr, rdPC)))).decls.toList ∧
        denoteDecls sE.store prepS.decls.toList =
          some (ConLeche.Frontend.prepareD preC rdPS.decls
          (ConLeche.Driver.usedOf (some (sr, rdPS)))).decls.toList ∧
        (∀ {m : ConLeche.Name} {d : ConLeche.Frontend.Olean.ModDecoded}
          {cc : ConLeche.Frontend.Olean.CEntryF ConLeche.Name Expr} {v : Expr}
          {all : List ConLeche.Name}, ConLeche.Frontend.Olean.InClosure cr F #[c] m →
          ConLeche.Frontend.Olean.ViewOf cr F m d → cc ∈ d.constants → cc.kind = .thm v all →
          ∃ code, Declaration.thmDecl ⟨cc.name, cc.levelParams, cc.type⟩ (.bvar code) ∈ rdPC.decls) ∧
        (∀ r, ConLeche.Frontend.Olean.closureConstants cr F #[c] r →
          ConLeche.Frontend.Olean.CoveredBy rdPC.decls r) ∧
        ((∀ code ∈ rdC.valueCodes, ∃ e, ConLeche.Frontend.Olean.ValueAt cr F rdPC.values code e) →
          ∀ m, ConLeche.Frontend.Olean.InClosure cr F #[c] m →
            ∃ d, ConLeche.Frontend.Olean.ViewOf cr F m d) ∧
        ((∀ code ∈ rdS.valueCodes,
            ∃ e, ConLeche.Frontend.Olean.ValueAt sr F rdPS.values code e) →
          ∀ m, ConLeche.Frontend.Olean.InClosure sr F #[s] m →
            ∃ d, ConLeche.Frontend.Olean.ViewOf sr F m d) ∧
        (∀ d ∈ preC.decls.toList, ∃ n ∈ d.names, n ∈ ConLeche.builtinNames) ∧
        ((∀ m, ConLeche.Frontend.Olean.InClosure cr F #[c] m →
            ∃ d, ConLeche.Frontend.Olean.ViewOf cr F m d) →
          ConLeche.Frontend.Olean.ClosureRead cr F #[c] rdPC) ∧
        ((∀ m, ConLeche.Frontend.Olean.InClosure sr F #[s] m →
            ∃ d, ConLeche.Frontend.Olean.ViewOf sr F m d) →
          ConLeche.Frontend.Olean.ClosureRead sr F #[s] rdPS) := by
  have hok0 : StateOK (AState.init EStore.empty) := ⟨EStore.empty_wf⟩
  have hoff0 : (AState.init EStore.empty).store.scratchOn = false := rfl
  have hc0 : (AState.init EStore.empty).caches = Caches.empty := rfl
  obtain ⟨hokA, -, hpinsA, hppA, hoffA, -, hcachesA⟩ := internReservedPins_run hok0 hoff0 hA
  obtain ⟨hstep1, hpersPre, preC, hrelPre, hknown⟩ := builtinPreludeE_run hokA hoffA hpinsA hB
  have hoffB : sB.store.scratchOn = false := by rw [hstep1.scratch]; exact hoffA
  -- the two names
  obtain ⟨hn1, hdc⟩ := internName_sstep hstep1.ok hRC
  have hn1' := (hn1.toIStep hoffB).toParse hoffB
  have hoffB₁ : sB₁.store.scratchOn = false := by rw [hn1'.scratch]; exact hoffB
  obtain ⟨hn2, hds⟩ := internName_sstep hn1'.ok hRS
  have hn2' := (hn2.toIStep hoffB₁).toParse hoffB₁
  have hoffB₂ : sB₂.store.scratchOn = false := by rw [hn2'.scratch]; exact hoffB₁
  have hdc₂ := denoteN_ext hdc hn2'.ext
  have h12 := (hstep1.trans hn1').trans hn2'
  -- the challenge's read and preparation
  obtain ⟨hstC, hpersR, hpk, rdPC, hU, hvals, hdenR, hthm, hcovR, -, _, _, _, -, -,
    -, -, hcodesEq, hviewsI, hreadC⟩ :=
    Olean.readOleans_run (roots := #[ch]) (rootsC := #[c]) hcr hn2'.ok hoffB₂
      (hpinsA.mono h12.ext h12.pins) (by simpa using (show ListRel (Olean.NR sB₂.store) [ch] [c] from .cons hdc₂ .nil)) hC
  have h13 := h12.trans hstC
  have hoffC : sC.store.scratchOn = false := by rw [h13.scratch]; exact hoffA
  obtain ⟨hstD, hpersDC, hclPrepC⟩ :=
    prepareD_run (preC := preC) hstC.ok hoffC (hpinsA.mono h13.ext h13.pins)
      (denoteDeclArray_ext (hn1'.ext.trans (hn2'.ext.trans hstC.ext)) hrelPre) hpersPre
      hdenR hpersR hU hD
  have h14 := h13.trans hstD
  have hoffD : sD.store.scratchOn = false := by rw [h14.scratch]; exact hoffA
  -- the solution's read and preparation
  obtain ⟨hstC₂, hpersRS, hpkS, rdPS, hUS, hvalsS, hdenRS, -, -, -, _, _, _, -, -,
    -, -, hcodesEqS, hviewsS, hreadS⟩ :=
    Olean.readOleans_run (roots := #[sh]) (rootsC := #[s]) hsr hstD.ok hoffD
      (hpinsA.mono h14.ext h14.pins)
      (by simpa using (show ListRel (Olean.NR sD.store) [sh] [s] from
        .cons (denoteN_ext hds (hstC.ext.trans hstD.ext)) .nil)) hCS
  have h16 := h14.trans hstC₂
  have hoffC₂ : sC₂.store.scratchOn = false := by rw [h16.scratch]; exact hoffA
  obtain ⟨hstD₂, hpersDS, hclPrepS⟩ :=
    prepareD_run (preC := preC) hstC₂.ok hoffC₂ (hpinsA.mono h16.ext h16.pins)
      (denoteDeclArray_ext
        ((hn1'.ext.trans hn2'.ext).trans ((hstC.ext.trans hstD.ext).trans hstC₂.ext)) hrelPre) hpersPre hdenRS hpersRS hUS hDS
  have h17 := h16.trans hstD₂
  have hoffD₂ : sD₂.store.scratchOn = false := by rw [h17.scratch]; exact hoffA
  -- the pins
  obtain ⟨hokP, hxP, hpinsP, hppP, hipins, hpps, hoffP, hcachesP, -, halP, hlimP⟩ :=
    internAllPins_run hstD₂.ok (hpinsA.mono h17.ext h17.pins) (hppA.mono h17.pins) hoffD₂ hE
  have hxCE : Ext sC.store sE.store :=
    (hstD.ext.trans (hstC₂.ext.trans hstD₂.ext)).trans hxP
  have hxC₂E : Ext sC₂.store sE.store := hstD₂.ext.trans hxP
  refine ⟨hoffP, DriverOK.start hokP hpinsP
      (((CacheOK.of_empty (s := sA) (by rw [hcachesA]; exact hc0)).monoF
            h17.ext h17.cframe).mono hxP hcachesP),
    hppP, halP, hlimP, hipins, hpps, fun x hx => hpersDS x (by simpa using hx),
    fun x hx => hpersDC x (by simpa using hx),
    hstC.ok.wf, hoffC, hxCE, hpk.nulls,
    hstC₂.ok.wf, hoffC₂, PExt.of_ext hxC₂E, hpkS.nulls,
    preC, rdPC, rdPS, hvals, hvalsS, hU,
    denoteDeclArray_iff.mp (denoteDeclArray_ext ((hstC₂.ext.trans hstD₂.ext).trans hxP) hclPrepC),
    denoteDeclArray_iff.mp (denoteDeclArray_ext hxP hclPrepS), hthm, hcovR,
    fun hv => hviewsI (by rw [← hcodesEq]; exact hv),
    fun hv => hviewsS (by rw [← hcodesEqS]; exact hv), hknown, hreadC, hreadS⟩

/-- con-leche: ConLeche/Driver/Compare.lean:205-226 compareG — **the challenge's records once the
solution is accepted**: the solution's values no check reads, the holes of the challenge and its
side records, from the state `sF` after the solution's index.  The records denote con-leche's
records at the same holes, every hole's value was read and uses `sorryAx`, and every value of the
solution was read, or is a checked theorem's. -/
theorem challengeRecords_run {F : FS} {cr sr : ConLeche.Frontend.Olean.Roots}
    (hcr : cr.bare = cr) (hsr : sr.bare = sr) {sC sC₂ sE sF sF' sS sJ sD' sH : AState}
    {rdC rdS : ConRon.Arena.Frontend.Olean.OleanRead} {prepC prepS : Prepared}
    {holed recsC : List IDeclaration} {holes : Std.HashSet Nat}
    {valuesC valuesS : Array ConLeche.Frontend.Olean.ModRef} {dsC dsS : List Declaration}
    {usedC : Declaration → Array ConLeche.Name}
    (hstF : DriverOK sF) (hoffF : sF.store.scratchOn = false) (hxF : Ext sE.store sF.store)
    (hU : UsedRel sC.store rdC.usedOf usedC)
    (hpdC : ∀ x ∈ prepC.decls.toList, PersDecl x)
    (hdenC : denoteDecls sE.store prepC.decls.toList = some dsC)
    (hdenS : denoteDecls sE.store prepS.decls.toList = some dsS)
    (hxC : Ext sC.store sE.store)
    (hnu : Olean.NullsRel sC.store rdC.pins) (hvals : Olean.ValuesRel cr F sC.store rdC.values valuesC)
    (hwfC₂ : StoreWF sC₂.store) (hoffC₂ : sC₂.store.scratchOn = false)
    (hxC₂ : PExt sC₂.store sE.store)
    (hnuS : Olean.NullsRel sC₂.store rdS.pins)
    (hvalsS : Olean.ValuesRel sr F sC₂.store rdS.values valuesS)
    (hotherS : ConRon.Arena.Frontend.Olean.readOtherValues (Olean.modelFs F) rdS.pins sr rdS.values
      {} prepS.decls rdS.valueCodes sF = .ok (.ok (), sF'))
    (hsorry : firstUndeclaredSorry rdC.usedOf prepC.decls sF' = .ok (none, sS))
    (hholes : ConRon.Arena.Frontend.readHoles (Olean.modelFs F) rdC.pins cr rdC.values rdC.usedOf {}
      prepC.decls.toList {} sS = .ok (.ok holes, sJ))
    (hhole : holeRecordsGo holes [] prepC.decls.toList sJ = .ok (holed, sD'))
    (hside : sideRecordsGo [] holed sD' = .ok (recsC, sH)) :
    DriverOK sH ∧ sH.pins = sF.pins ∧ sH.store.scratchOn = false ∧ Ext sF.store sH.store ∧
      denoteDecls sH.store recsC = some ((dsC.map (ConLeche.Driver.holeRecord holes)).map
        ConLeche.sideRecord) ∧
      (∀ x ∈ recsC, PersDecl x) ∧
      (∀ code, holes.contains code = true → ∃ e, ConLeche.Frontend.Olean.ValueAt cr F valuesC code e ∧
        Expr.mentionsAnyConstC [ConLeche.sorryAxName] e = true) ∧
      ∀ code ∈ rdS.valueCodes, (∃ cv, Declaration.thmDecl cv (.bvar code) ∈ dsS) ∨
        ∃ e, ConLeche.Frontend.Olean.ValueAt sr F valuesS code e := by
  have hxSF : PExt sC₂.store sF.store := hxC₂.trans (PExt.of_ext hxF)
  obtain ⟨hst1, hotherS⟩ := Olean.readOtherValues_run (checkedC := dsS) hsr hstF.state
    (hnuS.pmono hwfC₂ hoffC₂ hxSF) (hvalsS.pmono hwfC₂ hoffC₂ hxSF)
    (Olean.CacheOK.empty _ F valuesS) (denoteDecls_ext hxF _ _ hdenS) hotherS
  have hxCF := (hxC.trans hxF).trans hst1.ext
  have hoff1 : sF'.store.scratchOn = false := by rw [hst1.scratch]; exact hoffF
  have hstS := firstUndeclaredSorry_run hU hxCF hst1.ok hoff1
    (denoteDecls_ext (hxF.trans hst1.ext) _ _ hdenC) hsorry
  have hxCF := hxCF.trans hstS.ext
  have hst1 := hst1.trans hstS
  have hoff1 : sS.store.scratchOn = false := by rw [hstS.scratch]; exact hoff1
  have hden1 := denoteDecls_ext (hxF.trans hst1.ext) _ _ hdenC
  obtain ⟨hst2, hread⟩ := readHoles_run hcr hU hxCF hst1.ok hoff1
    (hstF.pins.mono hst1.ext hst1.pins) (hnu.ext hxCF) (hvals.ext hxCF)
    (Olean.CacheOK.empty _ F valuesC) hden1 hholes
  have hst := hst1.trans hst2
  have hstJ : DriverOK sJ := DriverOK.of_parse hstF hst
  obtain ⟨rfl, hdenH, hpersH⟩ := holeRecordsGo_run prepC.decls.toList [] holed _ [] hstJ.state
    hstJ.pins rfl (denoteDecls_ext hst2.ext _ _ hden1) hhole
  obtain ⟨rfl, hdenR, hpersR⟩ := sideRecordsGo_run hstJ.state hstJ.pins holed [] recsC _ [] rfl
    hdenH hside
  exact ⟨hstJ, hst.pins, by rw [hst.scratch]; exact hoffF, hst.ext, by simpa using hdenR,
    hpersR (fun _ h => nomatch h) (hpersH (fun _ h => nomatch h) hpdC),
    fun code hc => (hread code hc).resolve_left (by simp), hotherS⟩

/-- con-leche: ConLeche/Kernel/CheckDecls.lean:53-61 CheckRun
con-leche: ConLeche/Verify/Driver/CompareRun.lean solChecked, chalChecked — **THEOREM 1 at the compared
run's pipeline, on `--olean`**: with each reference filled with the snapshot's value there, con-leche's
specification accepts the solution's stream, and the challenge's checked records, in which each hole is
the axiom of its statement, have an accepting run of it with that solution; where axioms are allowed,
none is behind what the checker computes with in the challenge either.  Beside it, what the reader puts
in the challenge's records, which cover the closure's constants, and the closures' views. -/
theorem stagesOC_accept (hk : CoreSpec Arena.checkFuel) (hind : IndSpec)
    {F : FS} {cr sr : ConLeche.Frontend.Olean.Roots}
    (hcr : cr.bare = cr) (hsr : sr.bare = sr)
    {c s : ConLeche.Name} {pins : List NatOpPinSet} {cfg : ConLeche.Cached.Config}
    {sA sB sB₁ sB₂ sC sD sC₂ sD₂ sE sF sR sF' sS sJ sD' sH sH' sH'' sI sZ : AState} {pre : PreludeIx} {ch sh : NIdx}
    {rdC rdS : ConRon.Arena.Frontend.Olean.OleanRead} {prepC prepS : Prepared}
    {holed recsC : List IDeclaration} {ipins : List INatOpPinSet} {IS IC : IStreamIndex}
    {holes : Std.HashSet Nat}
    (hA : internReservedPins (AState.init EStore.empty) = .ok ((), sA))
    (hB : builtinPreludeE sA = .ok (.ok pre, sB))
    (hRC : ConRon.Arena.internName c sB = .ok (ch, sB₁))
    (hRS : ConRon.Arena.internName s sB₁ = .ok (sh, sB₂))
    (hC : ConRon.Arena.Frontend.Olean.readOleans (Olean.modelFs F) cr #[ch] none true true sB₂ =
      .ok (.ok rdC, sC))
    (hD : prepareD pre rdC.decls rdC.usedOf sC = .ok (prepC, sD))
    (hCS : ConRon.Arena.Frontend.Olean.readOleans (Olean.modelFs F) sr #[sh] none true false sD =
      .ok (.ok rdS, sC₂))
    (hDS : prepareD pre rdS.decls rdS.usedOf sC₂ = .ok (prepS, sD₂))
    (hE : internAllPins pins cfg sD₂ = .ok (ipins, sE))
    (hFS : Arena.PooledOleanAccepts (Olean.modelFs F) rdS.pins sr rdS.values .verified ipins
      prepS.decls sE IS sF)
    (hruleS : axiomRule (oleanValue (Olean.modelFs F) rdS.pins sr rdS.values) {} cfg.allowAxioms ipins
      prepS.decls sF = .ok ((), sR))
    (hotherS : ConRon.Arena.Frontend.Olean.readOtherValues (Olean.modelFs F) rdS.pins sr rdS.values
      {} prepS.decls rdS.valueCodes sR = .ok (.ok (), sF'))
    (hsorry : firstUndeclaredSorry rdC.usedOf prepC.decls sF' = .ok (none, sS))
    (hholes : ConRon.Arena.Frontend.readHoles (Olean.modelFs F) rdC.pins cr rdC.values rdC.usedOf {}
      prepC.decls.toList {} sS = .ok (.ok holes, sJ))
    (hhole : holeRecordsGo holes [] prepC.decls.toList sJ = .ok (holed, sD'))
    (hside : sideRecordsGo [] holed sD' = .ok (recsC, sH))
    (hOC : ConRon.Arena.Frontend.Olean.readOtherValues (Olean.modelFs F) rdC.pins cr rdC.values {}
      recsC.toArray (otherCodes holes rdC.valueCodes) sH = .ok (.ok (), sH'))
    (hinst : challengeInstalls sH' = .ok ((), sH''))
    (hFC : Arena.PooledOleanAcceptsJ (Olean.modelFs F) rdC.pins cr rdC.values .verified ipins
      (some (solutionOf IS recsC)) recsC.toArray sH'' IC sI)
    (hruleC : axiomRule (oleanValue (Olean.modelFs F) rdC.pins cr rdC.values) {} cfg.allowAxioms ipins
      recsC.toArray sI = .ok ((), sZ)) :
    StoreWF sH.store ∧ ∃ (preC : ConLeche.Frontend.PreludeIx)
      (rdPC rdPS : ConLeche.Frontend.Olean.OleanRead),
      (∀ {m : ConLeche.Name} {d : ConLeche.Frontend.Olean.ModDecoded}
        {cc : ConLeche.Frontend.Olean.CEntryF ConLeche.Name Expr} {v : Expr}
        {all : List ConLeche.Name}, ConLeche.Frontend.Olean.InClosure cr F #[c] m →
        ConLeche.Frontend.Olean.ViewOf cr F m d → cc ∈ d.constants → cc.kind = .thm v all →
        ∃ code, Declaration.thmDecl ⟨cc.name, cc.levelParams, cc.type⟩ (.bvar code) ∈ rdPC.decls) ∧
      (∀ r, ConLeche.Frontend.Olean.closureConstants cr F #[c] r →
        ConLeche.Frontend.Olean.CoveredBy rdPC.decls r) ∧
      (∀ m, ConLeche.Frontend.Olean.InClosure cr F #[c] m →
        ∃ d, ConLeche.Frontend.Olean.ViewOf cr F m d) ∧
      (∀ m, ConLeche.Frontend.Olean.InClosure sr F #[s] m →
        ∃ d, ConLeche.Frontend.Olean.ViewOf sr F m d) ∧
      ConLeche.Frontend.Olean.ClosureRead cr F #[c] rdPC ∧
      ConLeche.Frontend.Olean.ClosureRead sr F #[s] rdPS ∧
      ConLeche.Driver.HolesRead cr F rdPC.values holes ∧
      (∀ d ∈ preC.decls.toList, ∃ n ∈ d.names, n ∈ ConLeche.builtinNames) ∧
      denoteDecls sH.store recsC = some (((ConLeche.Frontend.prepareD preC rdPC.decls
          (ConLeche.Driver.usedOf (some (cr, rdPC)))).decls.toList.map
        (ConLeche.Driver.holeRecord holes)).map ConLeche.sideRecord) ∧
      let dsS := (ConLeche.Driver.solChecked preC sr F rdPS).toList
      let envS := streamEnv dsS (allowAxioms := cfg.allowAxioms)
      let rs := (ConLeche.Driver.chalChecked preC envS holes cr F rdPC).toList
      checkDeclsPure (verifiedCfg cfg).toCheckConfig pins dsS = .ok envS ∧
      CheckRun (verifiedCfg cfg).toCheckConfig pins (some ⟨envS, rs⟩) rs Env.empty (streamEnv rs) ∧
      (cfg.allowAxioms = true → axiomBehind pins rs = none) := by
  obtain ⟨hoff, hst, hpp, hal, hlim, hipins, hpps, hpdS, hpdH, hwfC, hoffC, hxC, hnu, hwfC₂, hoffC₂, hxC₂,
    hnuS, preC, rdPC, rdPS, hvals, hvalsS, hU, hdenC, hdenS, hthm,
    hcov, hviews, hviewsS, hknown, hreadC, hreadS⟩ := stagesOC_frame hcr hsr hA hB hRC hRS hC hD hCS hDS hE
  -- the records are con-leche's
  have eS : fillStream sr F rdPS.values (ConLeche.Frontend.prepareD preC rdPS.decls
      (ConLeche.Driver.usedOf (some (sr, rdPS)))).decls.toList =
        (ConLeche.Driver.solChecked preC sr F rdPS).toList := by
    simp only [fillStream, fillRef_valueOf, ConLeche.Driver.solChecked, Array.toList_map]
    rfl
  let envS := streamEnv (ConLeche.Driver.solChecked preC sr F rdPS).toList
    (allowAxioms := cfg.allowAxioms)
  have eC : fillStream cr F rdPC.values (((ConLeche.Frontend.prepareD preC rdPC.decls
      (ConLeche.Driver.usedOf (some (cr, rdPC)))).decls.toList.map
        (ConLeche.Driver.holeRecord holes)).map ConLeche.sideRecord) =
        (ConLeche.Driver.chalChecked preC envS holes cr F rdPC).toList := by
    simp only [fillStream, fillRef_valueOf, ConLeche.Driver.chalChecked, ConLeche.Driver.chalRecords,
      Array.toList_map, ConLeche.Cached.sideRecordsC_toList, ConLeche.sideRecords]
    rfl
  -- the solution's check phase
  obtain ⟨hrunS, hvfS⟩ := Arena.pooledOleanAccepts_bridge (cfg := (verifiedCfg cfg).toCheckConfig)
    (J := none) (S := none) hk hind rfl hlim hal hst hoff hpp hpps hipins trivial hpdS hdenS hwfC₂
    hoffC₂ hxC₂ hvalsS hnuS hsr (pooledOleanAccepts_eq_J .. ▸ hFS)
  rw [eS] at hrunS
  obtain ⟨partsS, hidxS, -⟩ := hFS
  obtain ⟨hstF, hxF, hpF, hoffF, hIS, hpIS⟩ :=
    buildIndex_run constsSpec tablesSpec hst hpp hoff hpdS hdenS hidxS
  rw [hal] at hIS
  -- the axioms' check of the solution
  have hxSF : PExt sC₂.store sF.store := hxC₂.trans (PExt.of_ext hxF)
  obtain ⟨hstR, haxS⟩ := axiomRule_run
    (oleanValue_spec hsr (hnuS.pmono hwfC₂ hoffC₂ hxSF) (hvalsS.pmono hwfC₂ hoffC₂ hxSF))
    (Olean.CacheOK.empty _ F rdPS.values) (Ext.refl _) hstF.state hoffF hstF.pins
    (PinsDenote.mono hxF _ _ hipins)
    (denoteDecls_ext hxF _ _ hdenS) hruleS
  have hstF := DriverOK.of_parse hstF hstR
  have hxF := hxF.trans hstR.ext
  have hpF := hstR.pins.trans hpF
  have hoffF : sR.store.scratchOn = false := by rw [hstR.scratch]; exact hoffF
  have hIS := hIS.pmono hpIS (PExt.of_ext hstR.ext)
  obtain ⟨hstF₂, hpF₂, hoffF₂, hxF₂, hdenR, hpR, hread, hotherS'⟩ := challengeRecords_run hcr hsr hstF hoffF hxF
    hU hpdH hdenC hdenS hxC hnu hvals hwfC₂ hoffC₂ hxC₂ hnuS hvalsS hotherS hsorry hholes hhole
    hside
  -- the values no check of the challenge reads
  have hxCF : PExt sC.store sH.store := PExt.of_ext (hxC.trans (hxF.trans hxF₂))
  let dsP := (((ConLeche.Frontend.prepareD preC rdPC.decls
          (ConLeche.Driver.usedOf (some (cr, rdPC)))).decls.toList.map
    (ConLeche.Driver.holeRecord holes)).map ConLeche.sideRecord)
  obtain ⟨hstO, hother⟩ := Olean.readOtherValues_run (checkedC := dsP) hcr hstF₂.state
    (hnu.pmono hwfC hoffC hxCF) (hvals.pmono hwfC hoffC hxCF) (Olean.CacheOK.empty _ F rdPC.values)
    (by rw [List.toList_toArray]; exact hdenR) hOC
  have hstF' : DriverOK sH' := DriverOK.of_parse hstF₂ hstO
  have hoffF' : sH'.store.scratchOn = false := by rw [hstO.scratch]; exact hoffF₂
  have hxFO := hxF₂.trans hstO.ext
  obtain ⟨hstI, hsI, -, halI, hlimI, hppI⟩ := challengeInstalls_run hinst hstF'
  -- the challenge's check phase
  have hIS' : IndexDenotes sH''.store IS (ConLeche.Cached.buildIndex cfg.allowAxioms
      (ConLeche.Driver.solChecked preC sr F rdPS).toList.toArray) := by
    rw [Array.toArray_toList, ConLeche.Driver.solChecked, ConLeche.Cached.buildIndex_fill, hsI,
      ← Array.toArray_toList (xs := (ConLeche.Frontend.prepareD _ _ _).decls)]
    exact hIS.pmono hpIS (PExt.of_ext hxFO)
  have hmates : MatesRel sH''.store (Arena.solutionOf IS recsC).mates
      (ConLeche.Solution.mates ⟨envS, (ConLeche.Driver.chalChecked preC envS holes cr F rdPC).toList⟩) := by
    rw [hsI, ← eC, fillStream, mates_fillDecl]
    exact (solutionOf_mates hstF₂.state.wf _ hdenR hpR).mono hstO.ext
  obtain ⟨hrunC, hvf⟩ := Arena.pooledOleanAccepts_bridge (cfg := (verifiedCfg cfg).toCheckConfig)
    (J := some (Arena.solutionOf IS recsC))
    (S := some ⟨envS, (ConLeche.Driver.chalChecked preC envS holes cr F rdPC).toList⟩) (dsP := dsP)
    hk hind rfl (by rw [hlimI, hstO.pins, hpF₂, hpF]; exact hlim) halI hstI
    (by rw [hsI]; exact hoffF')
    (hppI ((hpp.mono hpF).mono (hstO.pins.trans hpF₂))) hpps
    (by rw [hsI]; exact PinsDenote.mono (hxF.trans hxFO) ipins pins hipins)
    ⟨⟨_, _, rfl, hIS', hpIS, recsConsts_nodup (hrunS.nodup rfl)⟩, hmates⟩
    (by simpa using hpR) (by rw [hsI]; exact denoteDecls_ext hstO.ext _ _ hdenR) hwfC hoffC
    (by rw [hsI]; exact hxCF.trans (PExt.of_ext hstO.ext)) hvals hnu hcr hFC
  rw [eC] at hrunC
  -- the challenge's views: every value its read lists is a checked theorem's, read by its job, or
  -- a hole's, or read by the pass over the others (upstream's `compareG_accept`)
  have hviewsC := hviews fun code hc => by
    by_cases hcH : holes.contains code = true
    · exact (hread code hcH).imp fun _ h => h.1
    rcases hother code (by simp [ConRon.Arena.Frontend.otherCodes, hc, hcH]) with ⟨cv, hm⟩ | hv
    · exact valueFact_mem hvf hm
    · exact hv
  have hviewsS := hviewsS fun code hc => (hotherS' code hc).elim
    (fun ⟨_, hm⟩ => valueFact_mem hvfS hm) id
  -- the axioms' check of the challenge
  obtain ⟨_, hidxC, -⟩ := hFC
  have hoffI : sH''.store.scratchOn = false := by rw [hsI]; exact hoffF'
  have hdenI : denoteDecls sH''.store recsC.toArray.toList = some dsP := by
    rw [hsI, List.toList_toArray]; exact denoteDecls_ext hstO.ext _ _ hdenR
  obtain ⟨hstZ, hxZ, -, hoffZ, -, -⟩ := buildIndex_run constsSpec tablesSpec hstI
    (hppI ((hpp.mono hpF).mono (hstO.pins.trans hpF₂))) hoffI (by simpa using hpR) hdenI hidxC
  have hxCZ : PExt sC.store sI.store :=
    (hxCF.trans (PExt.of_ext hstO.ext)).trans (hsI ▸ PExt.of_ext hxZ)
  obtain ⟨-, haxC⟩ := axiomRule_run
    (oleanValue_spec hcr (hnu.pmono hwfC hoffC hxCZ) (hvals.pmono hwfC hoffC hxCZ))
    (Olean.CacheOK.empty _ F rdPC.values) (Ext.refl _) hstZ.state hoffZ hstZ.pins
    (PinsDenote.mono ((hxF.trans hxFO).trans (hsI ▸ hxZ)) _ _ hipins)
    (denoteDecls_ext hxZ _ _ hdenI) hruleC
  exact ⟨hstF₂.state.wf, preC, rdPC, rdPS, hthm, hcov, hviewsC, hviewsS, hreadC hviewsC,
    hreadS hviewsS, hread, hknown, hdenR, checkDeclsPureWith_ok.mpr ⟨hrunS, fun ha => eS ▸ haxS ha⟩,
    hrunC, fun ha => eC ▸ haxC ha⟩

/-- con-leche: ConLeche/MainTheorem.lean:93 main_compare_model — **the compared `--olean` run's
challenge, at the pipeline**: what the reader puts in its records, and: the challenge's checked records, each reference
filled with a value, denote a stream whose environment has a model.  The solution's check
phase is a premise; nothing is concluded about the solution. -/
theorem stagesOC_core (V : Type w) [ConLeche.SetTheory V]
    (hk : CoreSpec Arena.checkFuel) (hind : IndSpec)
    {F : FS} {cr sr : ConLeche.Frontend.Olean.Roots}
    (hcr : cr.bare = cr) (hsr : sr.bare = sr)
    {c s : ConLeche.Name} {pins : List NatOpPinSet} {cfg : ConLeche.Cached.Config}
    {sA sB sB₁ sB₂ sC sD sC₂ sD₂ sE sF sF' sS sJ sD' sH sH' sH'' sI : AState} {pre : PreludeIx} {ch sh : NIdx}
    {rdC rdS : ConRon.Arena.Frontend.Olean.OleanRead} {prepC prepS : Prepared}
    {holed recsC : List IDeclaration} {ipins : List INatOpPinSet} {IS IC : IStreamIndex}
    {holes : Std.HashSet Nat}
    (hA : internReservedPins (AState.init EStore.empty) = .ok ((), sA))
    (hB : builtinPreludeE sA = .ok (.ok pre, sB))
    (hRC : ConRon.Arena.internName c sB = .ok (ch, sB₁))
    (hRS : ConRon.Arena.internName s sB₁ = .ok (sh, sB₂))
    (hC : ConRon.Arena.Frontend.Olean.readOleans (Olean.modelFs F) cr #[ch] none true true sB₂ =
      .ok (.ok rdC, sC))
    (hD : prepareD pre rdC.decls rdC.usedOf sC = .ok (prepC, sD))
    (hCS : ConRon.Arena.Frontend.Olean.readOleans (Olean.modelFs F) sr #[sh] none true false sD =
      .ok (.ok rdS, sC₂))
    (hDS : prepareD pre rdS.decls rdS.usedOf sC₂ = .ok (prepS, sD₂))
    (hE : internAllPins pins cfg sD₂ = .ok (ipins, sE))
    (hcfg : cfg.allowAxioms = false)
    (hFS : Arena.PooledOleanAccepts (Olean.modelFs F) rdS.pins sr rdS.values .verified ipins
      prepS.decls sE IS sF)
    (hotherS : ConRon.Arena.Frontend.Olean.readOtherValues (Olean.modelFs F) rdS.pins sr rdS.values
      {} prepS.decls rdS.valueCodes sF = .ok (.ok (), sF'))
    (hsorry : firstUndeclaredSorry rdC.usedOf prepC.decls sF' = .ok (none, sS))
    (hholes : ConRon.Arena.Frontend.readHoles (Olean.modelFs F) rdC.pins cr rdC.values rdC.usedOf {}
      prepC.decls.toList {} sS = .ok (.ok holes, sJ))
    (hhole : holeRecordsGo holes [] prepC.decls.toList sJ = .ok (holed, sD'))
    (hside : sideRecordsGo [] holed sD' = .ok (recsC, sH))
    (hOC : ConRon.Arena.Frontend.Olean.readOtherValues (Olean.modelFs F) rdC.pins cr rdC.values {}
      recsC.toArray (otherCodes holes rdC.valueCodes) sH = .ok (.ok (), sH'))
    (hinst : challengeInstalls sH' = .ok ((), sH''))
    (hFC : Arena.PooledOleanAcceptsJ (Olean.modelFs F) rdC.pins cr rdC.values .verified ipins
      (some (solutionOf IS recsC)) recsC.toArray sH'' IC sI) :
    StoreWF sH.store ∧ ∃ (preC : ConLeche.Frontend.PreludeIx) (dsR : Array Declaration)
      (usedC : Declaration → Array ConLeche.Name) (val : Nat → Expr),
      (∀ {m : ConLeche.Name} {d : ConLeche.Frontend.Olean.ModDecoded}
        {cc : ConLeche.Frontend.Olean.CEntryF ConLeche.Name Expr} {v : Expr}
        {all : List ConLeche.Name}, ConLeche.Frontend.Olean.InClosure cr F #[c] m →
        ConLeche.Frontend.Olean.ViewOf cr F m d → cc ∈ d.constants → cc.kind = .thm v all →
        ∃ code, Declaration.thmDecl ⟨cc.name, cc.levelParams, cc.type⟩ (.bvar code) ∈ dsR) ∧
      denoteDecls sH.store recsC = some (((ConLeche.Frontend.prepareD preC dsR usedC).decls.toList.map
        (ConLeche.Driver.holeRecord holes)).map ConLeche.sideRecord) ∧
      Nonempty (ConLeche.Model.EnvModel V
        (ConLeche.streamEnv ((((ConLeche.Frontend.prepareD preC dsR usedC).decls.toList.map
          (ConLeche.Driver.holeRecord holes)).map ConLeche.sideRecord).map
          (ConLeche.Cached.fillDecl (fillRef val))))) ∧
      ConLeche.NodupNames
        (ConLeche.streamEnv ((((ConLeche.Frontend.prepareD preC dsR usedC).decls.toList.map
          (ConLeche.Driver.holeRecord holes)).map ConLeche.sideRecord).map
          (ConLeche.Cached.fillDecl (fillRef val)))) := by
  obtain ⟨hwf, preC, rdPC, rdPS, hthm, -, -, -, -, -, -, -, hden, hS, hrun, -⟩ :=
    stagesOC_accept hk hind hcr hsr hA hB hRC hRS hC hD hCS hDS hE hFS (axiomRule_off hcfg) hotherS hsorry
      hholes hhole hside hOC hinst hFC (axiomRule_off hcfg)
  have hm := ConLeche.Model.Solution.solution_envModel_run (V := V) (cfg := verifiedCfg cfg) rfl hcfg
    (dsS := ConLeche.Driver.solChecked preC sr F rdPS)
    (rs := ConLeche.Driver.chalChecked preC _ holes cr F rdPC)
    ((ConLeche.Cached.checkDecls_iff rfl).mpr hS)
    (.of_checkRun rfl (ConLeche.Cached.solutionOfC_ofOption _ _) hrun ConLeche.Semantics.EnvWF.empty 0)
  have hnd := hrun.nodup rfl
  have eC : ∀ envS, (ConLeche.Driver.chalChecked preC envS holes cr F rdPC).toList =
      (((ConLeche.Frontend.prepareD preC rdPC.decls
        (ConLeche.Driver.usedOf (some (cr, rdPC)))).decls.toList.map
          (ConLeche.Driver.holeRecord holes)).map ConLeche.sideRecord).map
        (ConLeche.Cached.fillDecl (fillRef (valueOf cr F rdPC.values))) := fun envS => by
    simp only [fillRef_valueOf, ConLeche.Driver.chalChecked, ConLeche.Driver.chalRecords,
      Array.toList_map, ConLeche.Cached.sideRecordsC_toList, ConLeche.sideRecords]
    rfl
  rw [mkFEnv_env, eC] at hm
  rw [eC] at hnd
  exact ⟨hwf, preC, rdPC.decls, _, _, hthm, hden, hm, hnd⟩

/-- con-leche: ConLeche/MainTheorem.lean:93 main_compare_model — **the compared `--olean` run's
challenge has a model, at the pipeline**: the challenge's checked records, each reference
filled with a value, denote a stream whose environment has a model.  The solution's check
phase is a premise; nothing is concluded about the solution. -/
theorem stagesOC_model (V : Type w) [ConLeche.SetTheory V]
    (hk : CoreSpec Arena.checkFuel) (hind : IndSpec)
    {F : FS} {cr sr : ConLeche.Frontend.Olean.Roots}
    (hcr : cr.bare = cr) (hsr : sr.bare = sr)
    {c s : ConLeche.Name} {pins : List NatOpPinSet} {cfg : ConLeche.Cached.Config}
    {sA sB sB₁ sB₂ sC sD sC₂ sD₂ sE sF sF' sS sJ sD' sH sH' sH'' sI : AState} {pre : PreludeIx} {ch sh : NIdx}
    {rdC rdS : ConRon.Arena.Frontend.Olean.OleanRead} {prepC prepS : Prepared}
    {holed recsC : List IDeclaration} {ipins : List INatOpPinSet} {IS IC : IStreamIndex}
    {holes : Std.HashSet Nat}
    (hA : internReservedPins (AState.init EStore.empty) = .ok ((), sA))
    (hB : builtinPreludeE sA = .ok (.ok pre, sB))
    (hRC : ConRon.Arena.internName c sB = .ok (ch, sB₁))
    (hRS : ConRon.Arena.internName s sB₁ = .ok (sh, sB₂))
    (hC : ConRon.Arena.Frontend.Olean.readOleans (Olean.modelFs F) cr #[ch] none true true sB₂ =
      .ok (.ok rdC, sC))
    (hD : prepareD pre rdC.decls rdC.usedOf sC = .ok (prepC, sD))
    (hCS : ConRon.Arena.Frontend.Olean.readOleans (Olean.modelFs F) sr #[sh] none true false sD =
      .ok (.ok rdS, sC₂))
    (hDS : prepareD pre rdS.decls rdS.usedOf sC₂ = .ok (prepS, sD₂))
    (hE : internAllPins pins cfg sD₂ = .ok (ipins, sE))
    (hcfg : cfg.allowAxioms = false)
    (hFS : Arena.PooledOleanAccepts (Olean.modelFs F) rdS.pins sr rdS.values .verified ipins
      prepS.decls sE IS sF)
    (hotherS : ConRon.Arena.Frontend.Olean.readOtherValues (Olean.modelFs F) rdS.pins sr rdS.values
      {} prepS.decls rdS.valueCodes sF = .ok (.ok (), sF'))
    (hsorry : firstUndeclaredSorry rdC.usedOf prepC.decls sF' = .ok (none, sS))
    (hholes : ConRon.Arena.Frontend.readHoles (Olean.modelFs F) rdC.pins cr rdC.values rdC.usedOf {}
      prepC.decls.toList {} sS = .ok (.ok holes, sJ))
    (hhole : holeRecordsGo holes [] prepC.decls.toList sJ = .ok (holed, sD'))
    (hside : sideRecordsGo [] holed sD' = .ok (recsC, sH))
    (hOC : ConRon.Arena.Frontend.Olean.readOtherValues (Olean.modelFs F) rdC.pins cr rdC.values {}
      recsC.toArray (otherCodes holes rdC.valueCodes) sH = .ok (.ok (), sH'))
    (hinst : challengeInstalls sH' = .ok ((), sH''))
    (hFC : Arena.PooledOleanAcceptsJ (Olean.modelFs F) rdC.pins cr rdC.values .verified ipins
      (some (solutionOf IS recsC)) recsC.toArray sH'' IC sI) :
    StoreWF sH.store ∧ ∃ (dsP : List Declaration) (val : Nat → Expr),
      denoteDecls sH.store recsC = some dsP ∧
      Nonempty (ConLeche.Model.EnvModel V
        (ConLeche.streamEnv (dsP.map (ConLeche.Cached.fillDecl (fillRef val))))) := by
  obtain ⟨hwf, preC, dsR, usedC, val, -, hden, hmod, -⟩ :=
    stagesOC_core V hk hind hcr hsr hA hB hRC hRS hC hD hCS hDS hE hcfg hFS hotherS hsorry
      hholes hhole hside hOC hinst hFC
  exact ⟨hwf, _, val, hden, hmod⟩

/-- con-leche: ConLeche/MainTheorem.lean:93 main_compare_model — **a compared `--olean` run
accepting a challenge whose closure holds a theorem of type `False` is impossible**: the reader
puts the theorem in the challenge's records with a reference (`readOleans_run`), its hole, side
record and fill install a constant of its type (`false_const_of_thm`), and the challenge's
environment has a model. -/
theorem stagesOC_no_False (V : Type w) [ConLeche.SetTheory V]
    (hk : CoreSpec Arena.checkFuel) (hind : IndSpec)
    {F : FS} {cr sr : ConLeche.Frontend.Olean.Roots}
    (hcr : cr.bare = cr) (hsr : sr.bare = sr)
    {c s : ConLeche.Name}
    {m : ConLeche.Name} {d : ConLeche.Frontend.Olean.ModDecoded}
    {cc : ConLeche.Frontend.Olean.CEntryF ConLeche.Name Expr} {v : Expr}
    {all : List ConLeche.Name}
    (hcl : ConLeche.Frontend.Olean.InClosure cr F #[c] m)
    (hv : ConLeche.Frontend.Olean.ViewOf cr F m d) (hmem : cc ∈ d.constants)
    (hkind : cc.kind = .thm v all) (hty : cc.type = .const ConLeche.falseName [])
    {pins : List NatOpPinSet} {cfg : ConLeche.Cached.Config}
    {sA sB sB₁ sB₂ sC sD sC₂ sD₂ sE sF sF' sS sJ sD' sH sH' sH'' sI : AState} {pre : PreludeIx} {ch sh : NIdx}
    {rdC rdS : ConRon.Arena.Frontend.Olean.OleanRead} {prepC prepS : Prepared}
    {holed recsC : List IDeclaration} {ipins : List INatOpPinSet} {IS IC : IStreamIndex}
    {holes : Std.HashSet Nat}
    (hA : internReservedPins (AState.init EStore.empty) = .ok ((), sA))
    (hB : builtinPreludeE sA = .ok (.ok pre, sB))
    (hRC : ConRon.Arena.internName c sB = .ok (ch, sB₁))
    (hRS : ConRon.Arena.internName s sB₁ = .ok (sh, sB₂))
    (hC : ConRon.Arena.Frontend.Olean.readOleans (Olean.modelFs F) cr #[ch] none true true sB₂ =
      .ok (.ok rdC, sC))
    (hD : prepareD pre rdC.decls rdC.usedOf sC = .ok (prepC, sD))
    (hCS : ConRon.Arena.Frontend.Olean.readOleans (Olean.modelFs F) sr #[sh] none true false sD =
      .ok (.ok rdS, sC₂))
    (hDS : prepareD pre rdS.decls rdS.usedOf sC₂ = .ok (prepS, sD₂))
    (hE : internAllPins pins cfg sD₂ = .ok (ipins, sE))
    (hcfg : cfg.allowAxioms = false)
    (hFS : Arena.PooledOleanAccepts (Olean.modelFs F) rdS.pins sr rdS.values .verified ipins
      prepS.decls sE IS sF)
    (hotherS : ConRon.Arena.Frontend.Olean.readOtherValues (Olean.modelFs F) rdS.pins sr rdS.values
      {} prepS.decls rdS.valueCodes sF = .ok (.ok (), sF'))
    (hsorry : firstUndeclaredSorry rdC.usedOf prepC.decls sF' = .ok (none, sS))
    (hholes : ConRon.Arena.Frontend.readHoles (Olean.modelFs F) rdC.pins cr rdC.values rdC.usedOf {}
      prepC.decls.toList {} sS = .ok (.ok holes, sJ))
    (hhole : holeRecordsGo holes [] prepC.decls.toList sJ = .ok (holed, sD'))
    (hside : sideRecordsGo [] holed sD' = .ok (recsC, sH))
    (hOC : ConRon.Arena.Frontend.Olean.readOtherValues (Olean.modelFs F) rdC.pins cr rdC.values {}
      recsC.toArray (otherCodes holes rdC.valueCodes) sH = .ok (.ok (), sH'))
    (hinst : challengeInstalls sH' = .ok ((), sH''))
    (hFC : Arena.PooledOleanAcceptsJ (Olean.modelFs F) rdC.pins cr rdC.values .verified ipins
      (some (solutionOf IS recsC)) recsC.toArray sH'' IC sI) :
    False := by
  obtain ⟨-, preC, dsR, usedC, val, hthm, -, ⟨mp⟩, hnd⟩ :=
    stagesOC_core V hk hind hcr hsr hA hB hRC hRS hC hD hCS hDS hE hcfg hFS hotherS hsorry
      hholes hhole hside hOC hinst hFC
  obtain ⟨code, hd⟩ := hthm hcl hv hmem hkind
  have hmem' : Declaration.thmDecl ⟨cc.name, cc.levelParams, cc.type⟩ (.bvar code) ∈
      (ConLeche.Frontend.prepareD preC dsR usedC).decls.toList :=
    Array.mem_toList_iff.mpr (ConLeche.Frontend.mem_prepareD (pre := preC) (used := usedC) hd)
  obtain ⟨k, hk', hkty⟩ := false_const_of_thm holes (fillRef val) (cv := ⟨cc.name, cc.levelParams,
    cc.type⟩) code hty
  have hcs : k ∈ (ConLeche.streamEnv (((((ConLeche.Frontend.prepareD preC dsR usedC).decls.toList.map
      (ConLeche.Driver.holeRecord holes)).map ConLeche.sideRecord)).map
        (ConLeche.Cached.fillDecl (fillRef val)))).consts :=
    (ConLeche.Driver.mem_streamEnv_consts _ _).2
      (.inl ⟨_, List.mem_map_of_mem (List.mem_map_of_mem (List.mem_map_of_mem hmem')), hk'⟩)
  exact no_False_constant mp hnd hcs hkty

end ConRon.Bridge
