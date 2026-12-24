import ConRon.Bridge.Stages
import ConRon.Bridge.RecordsStored
import ConRon.Bridge.Compare.Stages
import ConRon.Bridge.Compare.StagesOleans
import ConLeche.Model.IsModelJson
import ConLeche.Model.IsModelBridge
import ConLeche.Verify.IsModelRecords
import ConLeche.Verify.IsModelSide
import ConLeche.Verify.OleanInput
import ConLeche.Verify.CompareInput
import ConLeche.Verify.Cached.PureRun
import ConLeche.Verify.Frontend.FileFalse
import ConLeche.Verify.Frontend.Prepare
import ConLeche.Verify.Driver.Reach
import ConLeche.Verify.Driver.Copies
import ConLeche.Verify.Inductives.IotaRead
import ConLeche.Verify.Cached.DeclPushes
import ConLeche.Verify.CheckDeclInv
import ConLeche.Model.Fold
import ConLeche.Model.IndTier
import ConRon.Bridge.Specs
import ConRon.Bridge.Checker.Install
import ConLeche.Verify.Driver.SeesMoves

/-!
# `ConRon.MainTheorem.PureStored` — what the PURE accept stores, and the stages in con-leche's words

con-leche's main theorems reach `IsModel` (`ConLeche/IsModel.lean`) from the CACHED checker's
accept: the fold's model (`Cached.checkDecls_sound`) and that the fold stores every record it
read (`Cached.checkDecls_recordsStored`, `Olean.checkDecls_inputStored`), joined by
`isModel_of_envModelS'`.  Theorem 1 ends instead at the PURE fold (`checkDeclsPure`, the pure run
`PureRun`) and, for a comparison's challenge, at the mixed run (`Compare.MixedRun`).  The
storing half for those two runs is `Bridge/RecordsStored.lean` (`pureRun_recordsStored`,
`mixedRun_recordsStored`, a `module`, so that downstream modules can import it); this file states
the `.olean` input's half and the stages' conclusions in con-leche's words:

| here | con-leche, at the cached accept |
|---|---|
| `inputStored_of_covered` | `Olean.inputStored_of`, the reader's cover a premise |
| `stages_isModel` | `json_isModel` |
| `stagesC_isModel` | `compare_json_isModel` |
| `stagesO_isModel` | `oleans_isModel` |
| `stagesOC_isModel` | `compare_isModel` |

Each is upstream's proof with the pure run's facts (`PureRun.env`, `.chain`, `.blockRead`,
`.reads`, `.basisNamesOk`) in place of the cached run's.
-/

namespace ConRon.Bridge

set_option autoImplicit false

open ConLeche ConLeche.Cached ConRon.Arena ConRon.Arena.Frontend
open ConRon.Bridge.Frontend

universe w

/-! ## The `.olean` input, stored -/

/-- con-leche: ConLeche/Verify/OleanInput.lean:615 inputStored_of — **a read's closure is stored
where records standing for the read's records are stored**, the read's cover of the closure
(`readOleans_run`'s, `Olean/Covers.lean`) a premise in place of upstream's `ModelIO` run. -/
theorem inputStored_of_covered {sp : ConLeche.Frontend.Olean.Roots} {fs : FS}
    {roots : Array ConLeche.Name} {rdecls : Array Declaration}
    (hcov : ∀ r, ConLeche.Frontend.Olean.closureConstants sp fs roots r →
      ConLeche.Frontend.Olean.CoveredBy rdecls r)
    {pre : ConLeche.Frontend.PreludeIx} {used : Declaration → Array ConLeche.Name}
    {g : Declaration → Declaration}
    {D : List Declaration} {env : Env} (hst : RecordsStored (· ∈ constantsOf D) env)
    (hmem : ∀ d ∈ (ConLeche.Frontend.prepareD pre rdecls used).decls, g d ∈ D)
    (hb : ∀ d ∈ D, basisNamesOk d = true) (hg : ∀ d, basisNamesOk (g d) = basisNamesOk d)
    (hcov' : ∀ d, ∀ c ∈ d.constants, ∃ c' ∈ (g d).constants, StoredAs c' c) :
    RecordsStored (ConLeche.Frontend.Olean.closureConstants sp fs roots) env := by
  refine hst.mono fun r hr => ?_
  obtain ⟨d, hd, hcv⟩ := hcov r hr
  have hd' := hmem _ (ConLeche.Frontend.mem_prepareD (used := used) (pre := pre) hd)
  obtain ⟨c', hc', hs⟩ := hcv (hg d ▸ hb _ hd')
  obtain ⟨c'', hc'', hs''⟩ := hcov' d c' hc'
  exact ⟨c'', mem_constantsOf.2 ⟨_, hd', hc''⟩, hs''.trans hs⟩

theorem fillDecl_constants (f : Expr → Expr) (d : Declaration) :
    (fillDecl f d).constants = d.constants := by
  cases d <;> rfl

theorem fillDecl_basisNamesOk (f : Expr → Expr) (d : Declaration) :
    basisNamesOk (fillDecl f d) = basisNamesOk d := by
  cases d <;> rfl

/-! ## The stages, in con-leche's words -/

/-- con-leche: ConLeche/Model/IsModelJson.lean:43 json_isModel — **the stream's records have a
model, at (B)**: the check phase accepting, the chunks parse (`parseChunks`) to records that
have a model in every set theory.  `stages_frame`, `Arena.pooledAccepts_bridge`, then
`model_exists`'s proof at the pure accept (`pureRun_recordsStored`). -/
theorem stages_isModel (V : Type w) [ConLeche.SetTheory V]
    (hk : CoreSpec Arena.checkFuel) (hind : IndSpec)
    {chunks : List ByteArray} {pins : List NatOpPinSet} {maxNatSize : Nat}
    {sA sB sC sD sE sF : AState} {pre : PreludeIx} {r : ParseResultD}
    {ds : Array IDeclaration} {ipins : List INatOpPinSet} {I : IStreamIndex}
    (hA : internReservedPins (AState.init EStore.empty) = .ok ((), sA))
    (hB : builtinPreludeE sA = .ok (.ok pre, sB))
    (hC : parseChunks chunks sB = .ok (.ok r, sC))
    (hD : preparePrelude pre r.decls sC = .ok (ds, sD))
    (hE : internAllPins pins maxNatSize sD = .ok (ipins, sE))
    (hF : Arena.PooledAccepts .verified ipins ds sE I sF) :
    ∃ rc, ConLeche.Frontend.parseChunks chunks = .ok rc ∧
      ∃ model, IsModel V model (· ∈ constantsOf rc.decls.toList) := by
  obtain ⟨hoff, hst, hpp, hipins, hpps, hpd, rc, preC, hclR, hden⟩ :=
    stages_frame hA hB hC hD hE
  have hpure :=
    Arena.pooledAccepts_bridge hk hind hst hoff hpp hpps hipins hpd hden hF
  have hrun := PureRun.of_foldlM (pins := pins) _ hpure
  obtain ⟨m⟩ := ((ConLeche.Model.checkDeclsPure_inv (V := V) (pins := pins) hpure).1.elim fun _ h => h.nonempty)
  obtain ⟨model, hI⟩ := isModel_of_envModelS' m (pureRun_recordsStored hrun)
  exact ⟨rc, hclR, model, hI.anti fun _ => constantsOf_preparePrelude⟩

/-- con-leche: ConLeche/Model/IsModelJson.lean:64 compare_json_isModel — **a compared run's
challenge has a model, at (B)**: the challenge's chunks parse to records that have a model in
every set theory.  `stagesC_model`'s proof, with the challenge's mixed run storing its records
(`mixedRun_recordsStored`) and `isModel_sideRecords` reading the side records as the
challenge's own. -/
theorem stagesC_isModel (V : Type w) [ConLeche.SetTheory V]
    (hk : CoreSpec Arena.checkFuel) (hind : IndSpec)
    {chunksC chunksS : List ByteArray} {pins : List NatOpPinSet} {maxNatSize : Nat}
    {sA sB sC sC' sD sE sF sG sH sI : AState} {pre : PreludeIx} {rC rS : ParseResultD}
    {dsS dsC : Array IDeclaration} {recsC : List IDeclaration} {ipins : List INatOpPinSet}
    {IS IC : IStreamIndex}
    (hA : internReservedPins (AState.init EStore.empty) = .ok ((), sA))
    (hB : builtinPreludeE sA = .ok (.ok pre, sB))
    (hC : parseChunks chunksC sB = .ok (.ok rC, sC))
    (hCS : parseChunks chunksS sC = .ok (.ok rS, sC'))
    (hDS : preparePrelude pre rS.decls sC' = .ok (dsS, sD))
    (hE : internAllPins pins maxNatSize sD = .ok (ipins, sE))
    (hFS : Arena.PooledAccepts .verified ipins dsS sE IS sF)
    (hDC : preparePrelude pre rC.decls sF = .ok (dsC, sG))
    (hside : sideRecordsGo [] dsC.toList sG = .ok (recsC, sH))
    (hFC : ∃ (parts : List (List Nat)),
      buildIndex recsC.toArray sH = .ok (.ok IC, sI) ∧
      (∀ t < recsC.toArray.size, ∃ w ∈ parts, t ∈ w) ∧
      (∀ w ∈ parts, ∀ t ∈ w, t < recsC.toArray.size) ∧
      (∀ w ∈ parts, w.Pairwise (· < ·)) ∧
      (∀ w ∈ parts, ∃ s'', checkJobList .verified ipins (some (solutionOf IS recsC)) IC
        recsC.toArray w sI.worker = .ok (.ok (), s''))) :
    ∃ rcC, ConLeche.Frontend.parseChunks chunksC = .ok rcC ∧
      ∃ model, IsModel V model (· ∈ constantsOf rcC.decls.toList) := by
  obtain ⟨hoff, hst, hpp, hipins, hpps, hpd, hpersPre, hpersRC, rcC, rcS, preC, hclC, -,
    hrelPre, hrelC, hdenS⟩ := stagesC_frame hA hB hC hCS hDS hE
  -- the solution: the pure fold accepts it
  have hpure :=
    Arena.pooledAccepts_bridge hk hind hst hoff hpp hpps hipins hpd hdenS hFS
  obtain ⟨partsS, hidxS, -⟩ := hFS
  obtain ⟨hstF, hxF, hpF, hoffF, hIS, hpIS⟩ :=
    buildIndex_run constsSpec tablesSpec hst hpp hoff hpd hdenS hidxS
  -- the challenge's preparation and its records
  obtain ⟨hstepG, hpersC, hclPrepC⟩ :=
    preparePrelude_run (preC := preC) hstF.state hoffF (hstF.pins)
      (denoteDeclArray_ext hxF hrelPre) hpersPre (denoteDeclArray_ext hxF hrelC) hpersRC hDC
  have hdenC : denoteDecls sG.store dsC.toList =
      some (ConLeche.Frontend.preparePrelude preC rcC.decls).toList :=
    denoteDeclArray_iff.mp hclPrepC
  obtain ⟨rfl, hdenR, hpersR⟩ := sideRecordsGo_run hstepG.ok (hstF.pins.mono hstepG.ext hstepG.pins)
    dsC.toList [] recsC _ [] rfl hdenC hside
  simp only [List.nil_append] at hdenR
  have hpR : ∀ x ∈ recsC, PersDecl x :=
    hpersR (fun _ h => nomatch h) (fun x hx => hpersC x (by simpa using hx))
  -- the challenge's check phase
  have hstG : DriverOK sG := DriverOK.of_check
    (hstF.monoF hstepG.ok hstepG.ext hstepG.cframe hstepG.pins) hstepG.pins
  have hxEG : Ext sE.store sG.store := hxF.trans hstepG.ext
  have hrun := Arena.pooledAcceptsJ_bridge (pinsP := pins) (dsS :=
      (ConLeche.Frontend.preparePrelude preC rcS.decls).toList)
    (matesU := ConLeche.Cached.recordMates
      ((ConLeche.Frontend.preparePrelude preC rcC.decls).toList.map
        ConLeche.Cached.sideRecord).toArray)
    hk hind hstG (by rw [hstepG.scratch]; exact hoffF)
    (hpp.mono (by rw [hstepG.pins, hpF])) hpps (PinsDenote.mono hxEG ipins pins hipins)
    (by simpa using hpR) (by simpa using hdenR)
    (hIS.pmono hpIS (PExt.of_ext hstepG.ext)) hpIS (pure_nodup hpure)
    (solutionOf_mates hstepG.ok.wf hdenR hpR) hFC
  obtain ⟨m⟩ := Compare.mixed_model (pinsP := pins) V hpure hrun
  obtain ⟨model, hI⟩ : ∃ model, IsModel V model (· ∈ constantsOf
      ((ConLeche.Frontend.preparePrelude preC rcC.decls).toList.map ConLeche.Cached.sideRecord)) :=
    isModel_of_envModelS' m (mixedRun_recordsStored hrun rfl)
  have he : (ConLeche.Frontend.preparePrelude preC rcC.decls).toList.map
      ConLeche.Cached.sideRecord =
      (sideRecords (some Env.empty) (ConLeche.Frontend.preparePrelude preC rcC.decls)).toList := by
    simp [sideRecords]
  rw [he] at hI
  exact ⟨rcC, hclC, model, ((isModel_sideRecords _ _ _).mp hI).anti
    fun _ => constantsOf_preparePrelude⟩

/-- con-leche: ConLeche/Model/IsModelOlean.lean:31 oleans_isModel — **the closure's views, and its
constants have a model, at (B), on `--olean`**: the values no check reads read (`hO`) and the
check phase accepting, every module of the closure of the roots has its private view by the
specification (`ViewOf`: malformed is not empty, con-leche task #651), and every constant of
those views (`closureConstants`) is in a model.  `stagesO_frame` (the reader's cover of the
closure, the pass over the other values, the views where the listed values read),
`Arena.pooledOleanAccepts_bridge` (the pure accept, and the values its jobs read), then
`oleans_isModel`'s proof at the pure accept (`inputStored_of_covered`). -/
theorem stagesO_isModel (V : Type w) [ConLeche.SetTheory V]
    (hk : CoreSpec Arena.checkFuel) (hind : IndSpec)
    {F : FS} {sp : ConLeche.Frontend.Olean.SearchPath} {names : List ConLeche.Name}
    {pins : List NatOpPinSet} {maxNatSize : Nat} {roots : List NIdx}
    {sA sB sB' sC sD sD' sE sF : AState} {pre : PreludeIx}
    {rd : ConRon.Arena.Frontend.Olean.OleanRead} {prep : Prepared} {ipins : List INatOpPinSet}
    {I : IStreamIndex}
    (hA : internReservedPins (AState.init EStore.empty) = .ok ((), sA))
    (hB : builtinPreludeE sA = .ok (.ok pre, sB))
    (hR : names.mapM ConRon.Arena.internName sB = .ok (roots, sB'))
    (hC : ConRon.Arena.Frontend.Olean.readOleans (Olean.modelFs F) sp roots.toArray none false false sB' =
      .ok (.ok rd, sC))
    (hD : prepareD pre rd.decls rd.usedOf sC = .ok (prep, sD))
    (hO : ConRon.Arena.Frontend.Olean.readOtherValues (Olean.modelFs F) rd.pins sp rd.values {}
      prep.decls rd.valueCodes sD = .ok (.ok (), sD'))
    (hE : internAllPins pins maxNatSize sD' = .ok (ipins, sE))
    (hF : Arena.PooledOleanAccepts (Olean.modelFs F) rd.pins sp rd.values .verified ipins
      prep.decls sE I sF) :
    (∀ m, ConLeche.Frontend.Olean.InClosure sp F names.toArray m →
      ∃ d, ConLeche.Frontend.Olean.ViewOf sp F m d) ∧
    ∃ model, IsModel V model (ConLeche.Frontend.Olean.closureConstants sp F names.toArray) := by
  obtain ⟨hoff, hst, hpp, hipins, hpps, hpd, hwfC, hoffC, hxC, hnu, valuesP, dsR, preC, usedC,
    hvals, hden, -, hcov, hother, hviews⟩ := stagesO_frame hA hB hR hC hD hO hE
  obtain ⟨hpure, hvf⟩ := Arena.pooledOleanAccepts_bridge hk hind hst hoff hpp hpps hipins hpd
    hden hwfC hoffC hxC hvals hnu rfl hF
  -- the closure's views: every value the read lists is a checked theorem's, read by its job,
  -- or read by the pass over the others (upstream's `checkMainG_oleans_accept`)
  refine ⟨hviews fun code hc => ?_, ?_⟩
  · rcases hother code hc with ⟨cv, hm⟩ | hv
    · exact valueFact_mem hvf hm
    · exact hv
  have hrun := PureRun.of_foldlM (pins := pins) _ hpure
  obtain ⟨m⟩ := ((ConLeche.Model.checkDeclsPure_inv (V := V) (pins := pins) hpure).1.elim fun _ h => h.nonempty)
  exact isModel_of_envModelS' m (inputStored_of_covered hcov (pre := preC) (used := usedC)
    (g := fillDecl (fillRef (valueOf sp F valuesP))) (pureRun_recordsStored hrun)
    (fun d hd => List.mem_map_of_mem (Array.mem_toList_iff.mpr hd)) hrun.basisNamesOk
    (fillDecl_basisNamesOk _) (fun d c hc => ⟨c, (fillDecl_constants _ d).symm ▸ hc,
      StoredAs.refl c⟩))

/-- con-leche: ConLeche/Model/IsModelCompare.lean:31 compare_isModel — **a compared `--olean`
run's challenge closure has its views and a model, at (B), on every snapshot that agrees with the
run's under the challenge's lookup**: `stagesOC_core`'s proof, with the challenge's cover of its
closure (`stagesOC_frame`), the pass over its values no check reads (`hOC`), its mixed run
storing its records and reading its theorems' values, and `chalChecked_inputStored`'s reading of
a hole and a side record by its statement; then `views_of_agree` and `closureConstants_local`. -/
theorem stagesOC_isModel (V : Type w) [ConLeche.SetTheory V]
    (hk : CoreSpec Arena.checkFuel) (hind : IndSpec)
    {F : FS} {crp : ConLeche.Frontend.Olean.SearchPath} {sr : ConLeche.Frontend.Olean.Roots}
    (hsr : sr.bare = sr)
    {c s : ConLeche.Name} {pins : List NatOpPinSet} {maxNatSize : Nat}
    {sA sB sB₁ sB₂ sC sD sC₂ sD₂ sE sF sF' sJ sD' sH sH' sI : AState} {pre : PreludeIx} {ch sh : NIdx}
    {rdC rdS : ConRon.Arena.Frontend.Olean.OleanRead} {prepC prepS : Prepared}
    {holed recsC : List IDeclaration} {ipins : List INatOpPinSet} {IS IC : IStreamIndex}
    {holes : Std.HashSet Nat}
    (hA : internReservedPins (AState.init EStore.empty) = .ok ((), sA))
    (hB : builtinPreludeE sA = .ok (.ok pre, sB))
    (hRC : ConRon.Arena.internName c sB = .ok (ch, sB₁))
    (hRS : ConRon.Arena.internName s sB₁ = .ok (sh, sB₂))
    (hC : ConRon.Arena.Frontend.Olean.readOleans (Olean.modelFs F) crp #[ch] none true true sB₂ =
      .ok (.ok rdC, sC))
    (hD : prepareD pre rdC.decls rdC.usedOf sC = .ok (prepC, sD))
    (hcs : ConLeche.Frontend.Olean.safeModName c = true)
    (hCS : ConRon.Arena.Frontend.Olean.readOleans (Olean.modelFs F) sr #[sh] none true false sD =
      .ok (.ok rdS, sC₂))
    (hDS : prepareD pre rdS.decls rdS.usedOf sC₂ = .ok (prepS, sD₂))
    (hE : internAllPins pins maxNatSize sD₂ = .ok (ipins, sE))
    (hFS : Arena.PooledOleanAccepts (Olean.modelFs F) rdS.pins sr rdS.values .verified ipins
      prepS.decls sE IS sF)
    (hotherS : ConRon.Arena.Frontend.Olean.readOtherValues (Olean.modelFs F) rdS.pins sr rdS.values
      {} prepS.decls rdS.valueCodes sF = .ok (.ok (), sF'))
    (hholes : ConRon.Arena.Frontend.readHoles (Olean.modelFs F) rdC.pins crp rdC.values rdC.usedOf {}
      prepC.decls.toList {} sF' = .ok (.ok holes, sJ))
    (hhole : holeRecordsGo holes [] prepC.decls.toList sJ = .ok (holed, sD'))
    (hside : sideRecordsGo [] holed sD' = .ok (recsC, sH))
    (hOC : ConRon.Arena.Frontend.Olean.readOtherValues (Olean.modelFs F) rdC.pins crp rdC.values {}
      recsC.toArray (otherCodes holes rdC.valueCodes) sH = .ok (.ok (), sH'))
    (hFC : Arena.PooledOleanAcceptsJ (Olean.modelFs F) rdC.pins crp rdC.values .verified ipins
      (some (solutionOf IS recsC)) recsC.toArray sH' IC sI) :
    ∀ fs', FS.AgreeUnder crp F fs' →
      (∀ m, ConLeche.Frontend.Olean.InClosure crp fs' #[c] m →
        ∃ d, ConLeche.Frontend.Olean.ViewOf crp fs' m d) ∧
      ∃ model, IsModel V model (ConLeche.Frontend.Olean.closureConstants crp fs' #[c]) := by
  have hcr : (crp : ConLeche.Frontend.Olean.Roots).bare = crp := rfl
  obtain ⟨hoff, hst, hpp, hipins, hpps, hpdS, hpdH, hwfC, hoffC, hxC, hnu, hwfC₂, hoffC₂, hxC₂,
    hnuS, valuesC, valuesS, dsR, dsRS, preC, usedC, usedS, hvals, hvalsS, hU, hdenC, hdenS, -,
    hcov, hviewsC⟩ := stagesOC_frame hcr hsr hA hB hRC hRS hC hD hCS hDS hE
  -- the solution: the pure fold accepts its filled stream
  have hpure := (Arena.pooledOleanAccepts_bridge hk hind hst hoff hpp hpps hipins hpdS
    hdenS hwfC₂ hoffC₂ hxC₂ hvalsS hnuS hsr hFS).1
  obtain ⟨partsS, hidxS, -⟩ := hFS
  obtain ⟨hstF, hxF, hpF, hoffF, hIS, hpIS⟩ :=
    buildIndex_run constsSpec tablesSpec hst hpp hoff hpdS hdenS hidxS
  obtain ⟨hstF₂, hpF₂, hoffF₂, hxF₂, hdenR, hpR, hread⟩ := challengeRecords_run hcr hsr hstF hoffF
    hxF hU hpdH hdenC hdenS hxC hnu hvals hwfC₂ hoffC₂ hxC₂ hnuS hvalsS hotherS hholes
    hhole hside
  -- the challenge's check phase
  let dsP := (((ConLeche.Frontend.prepareD preC dsR usedC).decls.toList.map
    (ConLeche.Driver.holeRecord holes)).map ConLeche.Cached.sideRecord)
  -- the values no check of the challenge reads
  have hxCF : PExt sC.store sH.store := PExt.of_ext (hxC.trans (hxF.trans hxF₂))
  obtain ⟨hstO, hother⟩ := Olean.readOtherValues_run (checkedC := dsP) hcr hstF₂.state
    (hnu.pmono hwfC hoffC hxCF) (hvals.pmono hwfC hoffC hxCF) (Olean.CacheOK.empty _ F valuesC)
    (by rw [List.toList_toArray]; exact hdenR) hOC
  have hstF' : DriverOK sH' := DriverOK.of_parse hstF₂ hstO
  have hoffF' : sH'.store.scratchOn = false := by rw [hstO.scratch]; exact hoffF₂
  have hxFO := hxF₂.trans hstO.ext
  let fS := fillStream sr F valuesS (ConLeche.Frontend.prepareD preC dsRS usedS).decls.toList
  have hIS' : IndexDenotes sH'.store IS (ConLeche.Cached.buildIndex false fS.toArray) := by
    simp only [fS, fillStream, ← List.map_toArray, ConLeche.Cached.buildIndex_fill]
    exact hIS.pmono hpIS (PExt.of_ext hxFO)
  have hmates : MatesRel sH'.store (solutionOf IS recsC).mates
      (ConLeche.Cached.recordMates (fillStream crp F valuesC dsP).toArray) := by
    rw [fillStream, recordMates_fillDecl]
    exact (solutionOf_mates hstF₂.state.wf hdenR hpR).mono hstO.ext
  obtain ⟨hrun, hvf⟩ := Arena.pooledOleanAcceptsJ_bridge (pinsP := pins) (dsS := fS) (dsP := dsP)
    hk hind hstF' hoffF' ((hpp.mono hpF).mono (hstO.pins.trans hpF₂)) hpps
    (PinsDenote.mono (hxF.trans hxFO) ipins pins hipins)
    (by simpa using hpR) (by simp only; exact denoteDecls_ext hstO.ext _ _ hdenR) hwfC hoffC
    (hxCF.trans (PExt.of_ext hstO.ext)) hvals
    hnu hcr hIS' hpIS (pure_nodup hpure) hmates hFC
  -- the challenge's views on the run's snapshot: every value its read lists is a checked
  -- theorem's, read by its job, or a hole's, or read by the pass over the others (upstream's
  -- `compareG_accept`)
  have hviews := hviewsC fun code hc => by
    by_cases hcH : holes.contains code = true
    · exact hread code hcH
    rcases hother code (by simp [ConRon.Arena.Frontend.otherCodes, hc, hcH]) with ⟨cv, hm⟩ | hv
    · exact valueFact_mem hvf hm
    · exact hv
  obtain ⟨m⟩ := Compare.mixed_model (pinsP := pins) V hpure hrun
  have hstored : RecordsStored (ConLeche.Frontend.Olean.closureConstants crp F #[c])
      (ConLeche.streamEnv (fillStream crp F valuesC dsP)) :=
    inputStored_of_covered hcov (pre := preC) (used := usedC)
      (g := fun d => fillDecl (fillRef (valueOf crp F valuesC))
        (sideRecord (ConLeche.Driver.holeRecord holes d)))
      (mixedRun_recordsStored hrun rfl)
      (fun d hd => List.mem_map_of_mem (List.mem_map_of_mem (List.mem_map_of_mem
        (Array.mem_toList_iff.mpr hd))))
      (mixedRun_basisNamesOk hrun)
      (fun d => by
        rw [fillDecl_basisNamesOk, basisNamesOk_sideRecord, basisNamesOk_holeRecord])
      (fun d => StoredAs.covers_trans (covers_stmt (holeRecord_constants holes d))
        (by rw [fillDecl_constants]; exact covers_stmt (constants_sideRecord _)))
  intro fs' hag
  have hsafe : ∀ r ∈ #[c], ConLeche.Frontend.Olean.safeModName r = true := by simpa using hcs
  refine ⟨ConLeche.Driver.Compose.views_of_agree hag hsafe hviews, ?_⟩
  rw [← closureConstants_local hag hsafe]
  exact isModel_of_envModelS' m hstored

end ConRon.Bridge
