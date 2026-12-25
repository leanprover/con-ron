import ConRon.Bridge.Stages
import ConRon.Bridge.Compare.Stages
import ConRon.Bridge.Compare.StagesOleans
import ConLeche.Model.IsModelJson
import ConLeche.Model.IsModelBridge
import ConLeche.Model.PureChecker
import ConLeche.Model.Solution
import ConLeche.Verify.IsModelRecords
import ConLeche.Verify.IsModelSide
import ConLeche.Verify.OleanInput
import ConLeche.Verify.CompareInput
import ConLeche.Verify.Cached.Cone
import ConLeche.Verify.Cached.DeclsComplete
import ConLeche.Verify.Cached.MainC
import ConLeche.Verify.Cached.PureRun
import ConLeche.Verify.Driver.SeesMoves
import ConLeche.Semantics.DeclWF
import ConRon.Bridge.Specs

/-!
# `ConRon.MainTheorem.PureStored` — the stages in con-leche's words

Theorem 1 ends at con-leche's specification (`stages_accept` and its siblings: `checkDeclsPure`,
`checkChallengePure`, `CheckRun`).  con-leche's checker accepts exactly what the specification does
(`checkDecls_iff`, `checkChallenge_iff`), so its theorems about what the checker accepts apply, and
give the conclusions of its main theorems:

| here | con-leche |
|---|---|
| `stages_isModel` | `json_isModel`, from `model_exists` |
| `stagesC_isModel` | `compare_json_isModel`, from `solution_model_exists` |
| `stagesO_isModel` | `oleans_isModel`, from `checkDecls_sound` and `checkDecls_recordsStored` |
| `stagesOC_isModel` | `compare_isModel`, from `solution_envModel_run` and `declsRun_recordsStored` |

For an `.olean` input con-leche's proof also reads its own reader's run; the twin's reader gives what is
needed of it, that the records cover the closure (`inputStored_of_covered` in place of
`Olean.inputStored_of`).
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
have a model in every set theory.  `stages_accept`, then con-leche's `model_exists`. -/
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
  obtain ⟨-, rc, preC, hclR, -, -, h⟩ := stages_accept hk hind hA hB hC hD hE hF (axiomRule_off hcfg)
  obtain ⟨model, hI⟩ := model_exists V (verifiedCfg cfg) rfl hcfg pins
    (ConLeche.Frontend.preparePrelude preC rc.decls) (by rw [(checkDecls_iff (cfg := verifiedCfg cfg) rfl).mpr h]; rfl)
  exact ⟨rc, hclR, model, hI.anti fun _ => constantsOf_preparePrelude⟩

/-- con-leche: ConLeche/Model/IsModelJson.lean:64 compare_json_isModel — **a compared run's
challenge has a model, at (B)**: the challenge's chunks parse to records that have a model in
every set theory.  `stagesC_accept`, then con-leche's `solution_model_exists`. -/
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
  obtain ⟨-, rcC, rcS, preC, hclC, -, -, -, hS, hC⟩ :=
    stagesC_accept hk hind hA hB hC hCS hDS hE hFS (axiomRule_off hcfg) hDC hsorry hside hinst hFC
      (axiomRule_off hcfg)
  obtain ⟨model, hI⟩ := solution_model_exists V (verifiedCfg cfg) rfl hcfg pins
    (ConLeche.Frontend.preparePrelude preC rcS.decls) (ConLeche.Frontend.preparePrelude preC rcC.decls)
    (by rw [(checkDecls_iff (cfg := verifiedCfg cfg) rfl).mpr hS]; rfl) (by rw [(checkChallenge_iff (cfg := verifiedCfg cfg) rfl).mpr hC]; rfl)
  exact ⟨rcC, hclC, model, hI.anti fun _ => constantsOf_preparePrelude⟩

/-- con-leche: ConLeche/Model/IsModelOlean.lean:31 oleans_isModel — **the closure's views, and its
constants have a model, at (B), on `--olean`**: the values no check reads read (`hO`) and the
check phase accepting, every module of the closure of the roots has its private view by the
specification (`ViewOf`: malformed is not empty, con-leche task #651), and every constant of
those views (`closureConstants`) is in a model.  `stagesO_accept`, then con-leche's model of what the
checker accepts, whose environment stores the closure's records (`inputStored_of_covered`). -/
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
  obtain ⟨-, preC, rdP, -, -, hcov, hviews, -, -, h⟩ :=
    stagesO_accept hk hind hA hB hR hC hD hO hE hF (axiomRule_off hcfg)
  refine ⟨hviews, ?_⟩
  have h := (checkDecls_iff (cfg := verifiedCfg cfg) rfl).mpr h
  obtain ⟨n, fe, run, -, he⟩ := checkDecls_run _ h
  obtain ⟨m⟩ := checkDecls_sound (V := V) (cfg := verifiedCfg cfg) rfl hcfg h
  exact isModel_of_envModelS' m (inputStored_of_covered hcov (pre := preC)
    (used := ConLeche.Driver.usedOf (some (sp, rdP)))
    (g := fillDecl (ConLeche.Driver.fillOf sp F rdP.values))
    (D := (ConLeche.Driver.solChecked preC sp F rdP).toList) (he ▸ declsRun_recordsStored run)
    (fun d hd => Array.mem_toList_iff.mpr (Array.mem_map_of_mem hd)) (declsRun_basisNamesOk run)
    (fillDecl_basisNamesOk _) (fun d c hc => ⟨c, (fillDecl_constants _ d).symm ▸ hc,
      StoredAs.refl c⟩))

/-- con-leche: ConLeche/Model/IsModelCompare.lean:31 compare_isModel — **a compared `--olean`
run's challenge closure has its views and a model, at (B), on every snapshot that agrees with the
run's under the challenge's lookup**: `stagesOC_accept`, then con-leche's model of a run with an
accepted solution, whose environment stores the closure's records, a hole and a side record by its
statement; then `views_of_agree` and `closureConstants_local`. -/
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
  obtain ⟨-, preC, rdPC, rdPS, -, hcov, hviews, -, -, -, -, -, -, hS, hrun, -⟩ :=
    stagesOC_accept hk hind (cr := crp) rfl hsr hA hB hRC hRS hC hD hCS hDS hE hFS (axiomRule_off hcfg)
      hotherS hsorry hholes hhole hside hOC hinst hFC (axiomRule_off hcfg)
  let envS := streamEnv (ConLeche.Driver.solChecked preC sr F rdPS).toList
    (allowAxioms := cfg.allowAxioms)
  have run := DeclsRun.of_checkRun (cfg := verifiedCfg cfg) rfl
    (solutionOfC_ofOption (some envS) (ConLeche.Driver.chalChecked preC envS holes crp F rdPC)) hrun
    ConLeche.Semantics.EnvWF.empty 0
  obtain ⟨m⟩ := ConLeche.Model.Solution.solution_envModel_run (V := V)
    (cfg := verifiedCfg cfg) rfl hcfg
    (dsS := ConLeche.Driver.solChecked preC sr F rdPS)
    (rs := ConLeche.Driver.chalChecked preC envS holes crp F rdPC) ((checkDecls_iff (cfg := verifiedCfg cfg) rfl).mpr hS) run
  have hstored := inputStored_of_covered hcov (pre := preC)
    (used := ConLeche.Driver.usedOf (some (crp, rdPC)))
    (g := fun d => fillDecl (ConLeche.Driver.fillOf crp F rdPC.values)
      (sideRecordC (ConLeche.Driver.holeRecord holes d)))
    (declsRun_recordsStored run)
    (fun d hd => Array.mem_toList_iff.mpr
      (Array.mem_map_of_mem (Array.mem_map_of_mem (Array.mem_map_of_mem hd))))
    (declsRun_basisNamesOk run)
    (fun d => by
      rw [fillDecl_basisNamesOk, basisNamesOk_sideRecord, basisNamesOk_holeRecord])
    (fun d => StoredAs.covers_trans (covers_stmt (holeRecord_constants holes d))
      (by rw [fillDecl_constants, sideRecordC_eq]; exact covers_stmt (constants_sideRecord _)))
  intro fs' hag
  have hsafe : ∀ r ∈ #[c], ConLeche.Frontend.Olean.safeModName r = true := by simpa using hcs
  refine ⟨ConLeche.Driver.Compose.views_of_agree hag hsafe hviews, ?_⟩
  rw [← closureConstants_local hag hsafe]
  exact isModel_of_envModelS' m hstored

end ConRon.Bridge
