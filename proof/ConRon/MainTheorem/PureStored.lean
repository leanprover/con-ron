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
    {chunks : List ByteArray} {pins : List NatOpPinSet} {cfg : ConLeche.Cached.Config}
    {sA sB sC sD sE sF : AState} {pre : PreludeIx} {r : ParseResultD}
    {ds : Array IDeclaration} {ipins : List INatOpPinSet} {I : IStreamIndex}
    (hA : internReservedPins (AState.init EStore.empty) = .ok ((), sA))
    (hB : builtinPreludeE sA = .ok (.ok pre, sB))
    (hC : parseChunks chunks sB = .ok (.ok r, sC))
    (hD : preparePrelude pre r.decls sC = .ok (ds, sD))
    (hE : internAllPins pins cfg sD = .ok (ipins, sE))
    (hcfg : cfg.allowAxioms = false)
    (hF : Arena.PooledAccepts .verified ipins ds sE I sF) :
    ∃ rc, ConLeche.Frontend.parseChunks chunks = .ok rc ∧
      ∃ model, IsModel V model (· ∈ constantsOf rc.decls.toList) := by
  obtain ⟨hoff, hst, hpp, hal, hipins, hpps, hpd, rc, preC, hclR, -, hden⟩ :=
    stages_frame hA hB hC hD hE
  have hpure :=
    Arena.pooledAccepts_bridge hk hind hst hoff hpp hpps hipins hpd hden hF
  rw [hal, hcfg] at hpure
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
    {chunksC chunksS : List ByteArray} {pins : List NatOpPinSet} {cfg : ConLeche.Cached.Config}
    {sA sB sC sC' sD sE sF sG sG' sH sH' sI : AState} {pre : PreludeIx} {rC rS : ParseResultD}
    {dsS dsC : Array IDeclaration} {recsC : List IDeclaration} {ipins : List INatOpPinSet}
    {IS IC : IStreamIndex}
    (hA : internReservedPins (AState.init EStore.empty) = .ok ((), sA))
    (hB : builtinPreludeE sA = .ok (.ok pre, sB))
    (hC : parseChunks chunksC sB = .ok (.ok rC, sC))
    (hCS : parseChunks chunksS sC = .ok (.ok rS, sC'))
    (hDS : preparePrelude pre rS.decls sC' = .ok (dsS, sD))
    (hE : internAllPins pins cfg sD = .ok (ipins, sE))
    (hcfg : cfg.allowAxioms = false)
    (hFS : Arena.PooledAccepts .verified ipins dsS sE IS sF)
    (hDC : preparePrelude pre rC.decls sF = .ok (dsC, sG))
    (hsorry : firstUndeclaredSorry IDeclaration.usedConsts dsC sG = .ok (none, sG'))
    (hside : sideRecordsGo [] dsC.toList sG' = .ok (recsC, sH))
    (hinst : challengeInstalls sH = .ok ((), sH'))
    (hFC : ∃ (parts : List (List Nat)),
      buildIndex recsC.toArray sH' = .ok (.ok IC, sI) ∧
      (∀ t < recsC.toArray.size, ∃ w ∈ parts, t ∈ w) ∧
      (∀ w ∈ parts, ∀ t ∈ w, t < recsC.toArray.size) ∧
      (∀ w ∈ parts, w.Pairwise (· < ·)) ∧
      (∀ w ∈ parts, ∃ s'', checkJobList .verified ipins (some (solutionOf IS recsC)) IC
        recsC.toArray w sI.worker = .ok (.ok (), s''))) :
    ∃ rcC, ConLeche.Frontend.parseChunks chunksC = .ok rcC ∧
      ∃ model, IsModel V model (· ∈ constantsOf rcC.decls.toList) := by
  obtain ⟨-, rcC, rcS, preC, hclC, -, -, hpure, -, hrun, -⟩ :=
    stagesC_runs hk hind hA hB hC hCS hDS hE hFS (axiomRule_off hcfg) hDC hsorry hside hinst hFC
      (axiomRule_off hcfg)
  rw [show cfg.allowAxioms = false from hcfg] at hpure hrun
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
    {pins : List NatOpPinSet} {cfg : ConLeche.Cached.Config} {roots : List NIdx}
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
    (hE : internAllPins pins cfg sD' = .ok (ipins, sE))
    (hcfg : cfg.allowAxioms = false)
    (hF : Arena.PooledOleanAccepts (Olean.modelFs F) rd.pins sp rd.values .verified ipins
      prep.decls sE I sF) :
    (∀ m, ConLeche.Frontend.Olean.InClosure sp F names.toArray m →
      ∃ d, ConLeche.Frontend.Olean.ViewOf sp F m d) ∧
    ∃ model, IsModel V model (ConLeche.Frontend.Olean.closureConstants sp F names.toArray) := by
  obtain ⟨hoff, hst, hpp, hal, hipins, hpps, hpd, hwfC, hoffC, hxC, hnu, preC, rdP,
    hvals, hden, -, hcov, hother, hviews, -⟩ := stagesO_frame hA hB hR hC hD hO hE
  obtain ⟨hpure, hvf⟩ := Arena.pooledOleanAccepts_bridge hk hind hst hoff hpp hpps hipins hpd
    hden hwfC hoffC hxC hvals hnu rfl hF
  rw [hal, hcfg] at hpure
  -- the closure's views: every value the read lists is a checked theorem's, read by its job,
  -- or read by the pass over the others (upstream's `checkMainG_oleans_accept`)
  refine ⟨hviews fun code hc => ?_, ?_⟩
  · rcases hother code hc with ⟨cv, hm⟩ | hv
    · exact valueFact_mem hvf hm
    · exact hv
  have hrun := PureRun.of_foldlM (pins := pins) _ hpure
  obtain ⟨m⟩ := ((ConLeche.Model.checkDeclsPure_inv (V := V) (pins := pins) hpure).1.elim fun _ h => h.nonempty)
  exact isModel_of_envModelS' m (inputStored_of_covered hcov (pre := preC) (used := ConLeche.Driver.usedOf (some (sp, rdP)))
    (g := fillDecl (fillRef (valueOf sp F rdP.values))) (pureRun_recordsStored hrun)
    (fun d hd => List.mem_map_of_mem (Array.mem_toList_iff.mpr hd)) hrun.basisNamesOk
    (fillDecl_basisNamesOk _) (fun d c hc => ⟨c, (fillDecl_constants _ d).symm ▸ hc,
      StoredAs.refl c⟩))

/-- con-leche: ConLeche/Model/IsModelCompare.lean:31 compare_isModel — **a compared `--olean`
run's challenge closure has its views and a model, at (B), on every snapshot that agrees with the
run's under the challenge's lookup**: `stagesOC_runs`, its mixed run storing its records, and
`chalChecked_inputStored`'s reading of a hole and a side record by its statement; then `views_of_agree` and `closureConstants_local`. -/
theorem stagesOC_isModel (V : Type w) [ConLeche.SetTheory V]
    (hk : CoreSpec Arena.checkFuel) (hind : IndSpec)
    {F : FS} {crp : ConLeche.Frontend.Olean.SearchPath} {sr : ConLeche.Frontend.Olean.Roots}
    (hsr : sr.bare = sr)
    {c s : ConLeche.Name} {pins : List NatOpPinSet} {cfg : ConLeche.Cached.Config}
    {sA sB sB₁ sB₂ sC sD sC₂ sD₂ sE sF sF' sS sJ sD' sH sH' sH'' sI : AState} {pre : PreludeIx} {ch sh : NIdx}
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
    (hE : internAllPins pins cfg sD₂ = .ok (ipins, sE))
    (hcfg : cfg.allowAxioms = false)
    (hFS : Arena.PooledOleanAccepts (Olean.modelFs F) rdS.pins sr rdS.values .verified ipins
      prepS.decls sE IS sF)
    (hotherS : ConRon.Arena.Frontend.Olean.readOtherValues (Olean.modelFs F) rdS.pins sr rdS.values
      {} prepS.decls rdS.valueCodes sF = .ok (.ok (), sF'))
    (hsorry : firstUndeclaredSorry rdC.usedOf prepC.decls sF' = .ok (none, sS))
    (hholes : ConRon.Arena.Frontend.readHoles (Olean.modelFs F) rdC.pins crp rdC.values rdC.usedOf {}
      prepC.decls.toList {} sS = .ok (.ok holes, sJ))
    (hhole : holeRecordsGo holes [] prepC.decls.toList sJ = .ok (holed, sD'))
    (hside : sideRecordsGo [] holed sD' = .ok (recsC, sH))
    (hOC : ConRon.Arena.Frontend.Olean.readOtherValues (Olean.modelFs F) rdC.pins crp rdC.values {}
      recsC.toArray (otherCodes holes rdC.valueCodes) sH = .ok (.ok (), sH'))
    (hinst : challengeInstalls sH' = .ok ((), sH''))
    (hFC : Arena.PooledOleanAcceptsJ (Olean.modelFs F) rdC.pins crp rdC.values .verified ipins
      (some (solutionOf IS recsC)) recsC.toArray sH'' IC sI) :
    ∀ fs', FS.AgreeUnder crp F fs' →
      (∀ m, ConLeche.Frontend.Olean.InClosure crp fs' #[c] m →
        ∃ d, ConLeche.Frontend.Olean.ViewOf crp fs' m d) ∧
      ∃ model, IsModel V model (ConLeche.Frontend.Olean.closureConstants crp fs' #[c]) := by
  obtain ⟨-, preC, rdPC, rdPS, -, hcov, hviews, -, -, -, -, -, hpure, -, hrun, -⟩ :=
    stagesOC_runs hk hind (cr := crp) rfl hsr hA hB hRC hRS hC hD hCS hDS hE hFS (axiomRule_off hcfg)
      hotherS hsorry hholes hhole hside hOC hinst hFC (axiomRule_off hcfg)
  rw [show cfg.allowAxioms = false from hcfg] at hpure hrun
  obtain ⟨m⟩ := Compare.mixed_model (pinsP := pins) V hpure hrun
  have hstored : RecordsStored (ConLeche.Frontend.Olean.closureConstants crp F #[c])
      (ConLeche.streamEnv ((((ConLeche.Frontend.prepareD preC rdPC.decls
        (ConLeche.Driver.usedOf (some ((crp : ConLeche.Frontend.Olean.Roots), rdPC)))).decls.toList.map
        (ConLeche.Driver.holeRecord holes)).map ConLeche.Cached.sideRecord).map
        (ConLeche.Cached.fillDecl (fillRef (valueOf crp F rdPC.values))))) :=
    inputStored_of_covered hcov (pre := preC) (used := ConLeche.Driver.usedOf (some (crp, rdPC)))
      (g := fun d => fillDecl (fillRef (valueOf crp F rdPC.values))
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
