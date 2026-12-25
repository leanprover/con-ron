import ConRon.MainTheorem.PureStored
import ConLeche.Model.IsModelJson
import ConLeche.Model.IsModelOlean
import ConLeche.Model.IsModelCompareOlean

/-!
# `ConRon.MainTheorem.AxiomStored` — the stages of a run that allows axioms, in con-leche's words

The counterpart of `MainTheorem/PureStored.lean` for runs with `--allow-axioms`.  Theorem 1 gives that
con-leche's specification accepts the records, the axioms' check included; con-leche's theorems about such
runs take it from there.

| here | con-leche |
|---|---|
| `stages_isModelWithAxioms` | `json_isModelWithAxioms` |
| `stagesC_isModelOfSolved` | `compare_json_isModelOfSolved` |
| `stagesO_isModelWithAxioms` | `oleans_isModelWithAxioms` |
| `stagesOC_isModelOfSolved` | `compare_oleans_isModelOfSolved` |
-/

namespace ConRon.Bridge

set_option autoImplicit false

open ConLeche ConLeche.Cached ConRon.Arena ConRon.Arena.Frontend
open ConRon.Bridge.Frontend

universe w

/-- The records the preparation adds are the prelude's, of constants the checker knows. -/
theorem added_builtin {pre : ConLeche.Frontend.PreludeIx}
    (hpre : ∀ d ∈ pre.decls.toList, ∃ n ∈ d.names, n ∈ ConLeche.builtinNames)
    (ds : Array Declaration) : ∀ d ∈ (ConLeche.Frontend.preparePrelude pre ds).toList,
      ¬ d ∈ ds.toList → ∃ n ∈ d.names, n ∈ ConLeche.builtinNames := fun d hd hnd => by
  obtain ⟨extra, hex, hperm⟩ := ConLeche.Frontend.preparePrelude_perm pre ds
  exact hpre d (hex d ((List.mem_append.mp (hperm.mem_iff.mp hd)).resolve_left hnd))

/-- A record is among those prepared with the prelude. -/
theorem mem_prepared {pre : ConLeche.Frontend.PreludeIx} {ds : Array Declaration} (d : Declaration)
    (hd : d ∈ ds.toList) : d ∈ (ConLeche.Frontend.preparePrelude pre ds).toList :=
  Array.mem_toList_iff.2 (ConLeche.Frontend.mem_preparePrelude (Array.mem_toList_iff.1 hd))

/-- con-leche: ConLeche/Model/IsModelJson.lean:63 json_isModelWithAxioms — **the stream's records have
a model as far as their axioms allow, at (B)**. -/
theorem stages_isModelWithAxioms (V : Type w) [ConLeche.SetTheory V]
    (hk : CoreSpec Arena.checkFuel) (hind : IndSpec)
    {chunks : List ByteArray} {pins : List NatOpPinSet} {cfg : ConLeche.Cached.Config}
    {sA sB sC sD sE sF sZ : AState} {pre : PreludeIx} {r : ParseResultD}
    {ds : Array IDeclaration} {ipins : List INatOpPinSet} {I : IStreamIndex}
    (hA : internReservedPins (AState.init EStore.empty) = .ok ((), sA))
    (hB : builtinPreludeE sA = .ok (.ok pre, sB))
    (hC : parseChunks chunks sB = .ok (.ok r, sC))
    (hD : preparePrelude pre r.decls sC = .ok (ds, sD))
    (hE : internAllPins pins cfg sD = .ok (ipins, sE))
    (hcfg : cfg.allowAxioms = true)
    (hF : Arena.PooledAccepts .verified ipins ds sE I sF)
    (hrule : axiomRule storedValue () cfg.allowAxioms ipins ds sF = .ok ((), sZ)) :
    ∃ rc, ConLeche.Frontend.parseChunks chunks = .ok rc ∧
      ∃ model, IsModelWithAxioms V model (· ∈ rc.decls.toList) := by
  obtain ⟨-, rc, preC, hclR, hknown, -, h⟩ := stages_accept hk hind hA hB hC hD hE hF hrule
  have hrun := ConLeche.Model.RuledRun.of_checkDeclsPure (cfg := (verifiedCfg cfg).toCheckConfig) rfl hcfg h
  obtain ⟨_, _, M, h⟩ := hrun.goodRun V
  exact ⟨rc, hclR, M, h.isModelWithAxioms.anti mem_prepared
    fun d hd hnd => hrun.builtin hd (added_builtin hknown _ d hd hnd)⟩

/-- con-leche: ConLeche/Model/IsModelCompare.lean:72 compare_json_isModelOfSolved — **a compared run,
axioms allowed, at (B)**: the solution has a model as far as its axioms allow, and the challenge one as
far as the axioms behind its holes do. -/
theorem stagesC_isModelOfSolved (V : Type w) [ConLeche.SetTheory V]
    (hk : CoreSpec Arena.checkFuel) (hind : IndSpec)
    {chunksC chunksS : List ByteArray} {pins : List NatOpPinSet} {cfg : ConLeche.Cached.Config}
    {sA sB sC sC' sD sE sF sR sG sG' sH sH' sI sZ : AState} {pre : PreludeIx} {rC rS : ParseResultD}
    {dsS dsC : Array IDeclaration} {recsC : List IDeclaration} {ipins : List INatOpPinSet}
    {IS IC : IStreamIndex}
    (hA : internReservedPins (AState.init EStore.empty) = .ok ((), sA))
    (hB : builtinPreludeE sA = .ok (.ok pre, sB))
    (hC : parseChunks chunksC sB = .ok (.ok rC, sC))
    (hCS : parseChunks chunksS sC = .ok (.ok rS, sC'))
    (hDS : preparePrelude pre rS.decls sC' = .ok (dsS, sD))
    (hE : internAllPins pins cfg sD = .ok (ipins, sE))
    (hcfg : cfg.allowAxioms = true)
    (hFS : Arena.PooledAccepts .verified ipins dsS sE IS sF)
    (hruleS : axiomRule storedValue () cfg.allowAxioms ipins dsS sF = .ok ((), sR))
    (hDC : preparePrelude pre rC.decls sR = .ok (dsC, sG))
    (hsorry : firstUndeclaredSorry IDeclaration.usedConsts dsC sG = .ok (none, sG'))
    (hside : sideRecordsGo [] dsC.toList sG' = .ok (recsC, sH))
    (hinst : challengeInstalls sH = .ok ((), sH'))
    (hFC : ∃ (parts : List (List Nat)),
      buildIndex recsC.toArray sH' = .ok (.ok IC, sI) ∧
      (∀ t < recsC.toArray.size, ∃ w ∈ parts, t ∈ w) ∧
      (∀ w ∈ parts, ∀ t ∈ w, t < recsC.toArray.size) ∧
      (∀ w ∈ parts, w.Pairwise (· < ·)) ∧
      (∀ w ∈ parts, ∃ s'', checkJobList .verified ipins (some (solutionOf IS recsC)) IC
        recsC.toArray w sI.worker = .ok (.ok (), s'')))
    (hruleC : axiomRule storedValue () cfg.allowAxioms ipins recsC.toArray sI = .ok ((), sZ)) :
    ∃ rcC rcS, ConLeche.Frontend.parseChunks chunksC = .ok rcC ∧
      ConLeche.Frontend.parseChunks chunksS = .ok rcS ∧
      ∃ modelS model, IsModelWithAxioms V modelS (· ∈ rcS.decls.toList) ∧
        IsModelOfSolved V modelS model (· ∈ rcS.decls.toList) (· ∈ rcC.decls.toList) := by
  obtain ⟨-, rcC, rcS, preC, hclC, hclS, hknown, -, hS, hC⟩ :=
    stagesC_accept hk hind hA hB hC hCS hDS hE hFS hruleS hDC hsorry hside hinst hFC hruleC
  exact ⟨rcC, rcS, hclC, hclS, isModelOfSolved_accept V (verifiedCfg cfg) rfl hcfg pins _ _
    ((checkDecls_iff rfl).mpr hS) ((checkDeclsWith_iff rfl).mpr hC) mem_prepared
    (added_builtin hknown _) mem_prepared (added_builtin hknown _)⟩

/-- con-leche: ConLeche/Model/IsModelOlean.lean:118 oleans_isModelWithAxioms — **the closure's views, and
its constants have a model as far as their axioms allow, at (B), on `--olean`**. -/
theorem stagesO_isModelWithAxioms (V : Type w) [ConLeche.SetTheory V]
    (hk : CoreSpec Arena.checkFuel) (hind : IndSpec)
    {F : FS} {sp : ConLeche.Frontend.Olean.SearchPath} {names : List ConLeche.Name}
    {pins : List NatOpPinSet} {cfg : ConLeche.Cached.Config} {roots : List NIdx}
    {sA sB sB' sC sD sD' sE sF sZ : AState} {pre : PreludeIx}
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
    (hcfg : cfg.allowAxioms = true)
    (hF : Arena.PooledOleanAccepts (Olean.modelFs F) rd.pins sp rd.values .verified ipins
      prep.decls sE I sF)
    (hrule : axiomRule (oleanValue (Olean.modelFs F) rd.pins sp rd.values) {} cfg.allowAxioms ipins
      prep.decls sF = .ok ((), sZ)) :
    (∀ m, ConLeche.Frontend.Olean.InClosure sp F names.toArray m →
      ∃ d, ConLeche.Frontend.Olean.ViewOf sp F m d) ∧
    ∃ model, EntriesModelWithAxioms V model
      (ConLeche.Frontend.Olean.ClosureEntry sp F names.toArray) := by
  obtain ⟨-, preC, rdP, -, -, -, hviews, hknown, hread, h⟩ :=
    stagesO_accept hk hind hA hB hR hC hD hO hE hF hrule
  have hrun := ConLeche.Model.RuledRun.of_checkDeclsPure (cfg := (verifiedCfg cfg).toCheckConfig) rfl hcfg h
  obtain ⟨_, _, M, hR⟩ := hrun.goodRun V
  exact ⟨hviews, M, (entries_of_resting hread hknown rfl hrun hR).1⟩

/-- con-leche: ConLeche/Model/IsModelCompareOlean.lean compare_oleans_isModelOfSolved — **a compared
`--olean` run, axioms allowed, at (B)**: both closures' views, a model of the solution's constants as far
as their axioms allow, and one of the challenge's as far as the axioms behind their holes do. -/
theorem stagesOC_isModelOfSolved (V : Type w) [ConLeche.SetTheory V]
    (hk : CoreSpec Arena.checkFuel) (hind : IndSpec)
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
    (hcfg : cfg.allowAxioms = true)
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
    (∀ m, ConLeche.Frontend.Olean.InClosure cr F #[c] m →
      ∃ d, ConLeche.Frontend.Olean.ViewOf cr F m d) ∧
    (∀ m, ConLeche.Frontend.Olean.InClosure sr F #[s] m →
      ∃ d, ConLeche.Frontend.Olean.ViewOf sr F m d) ∧
    ∃ modelS model, EntriesModelWithAxioms V modelS (ConLeche.Frontend.Olean.ClosureEntry sr F #[s]) ∧
      EntriesModelOfSolved V modelS model (ConLeche.Frontend.Olean.ClosureEntry sr F #[s])
        (ConLeche.Frontend.Olean.ClosureEntry cr F #[c]) := by
  obtain ⟨-, preC, rdPC, rdPS, -, -, hvC, hvS, hrC, hrS, hh, hknown, -, hS, hrun, hax⟩ :=
    stagesOC_accept hk hind hcr hsr hA hB hRC hRS hC hD hCS hDS hE hFS hruleS hotherS hsorry
      hholes hhole hside hOC hinst hFC hruleC
  exact ⟨hvC, hvS, compare_oleans_of_runs V hrC hrS hknown
    (.of_checkDeclsPure (cfg := (verifiedCfg cfg).toCheckConfig) rfl hcfg hS)
    (.of_checkRun (cfg := (verifiedCfg cfg).toCheckConfig) rfl (hax hcfg) hrun) hh⟩

end ConRon.Bridge
