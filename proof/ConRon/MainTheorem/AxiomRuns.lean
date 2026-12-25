import ConRon.MainTheorem.AxiomStored
import ConRon.MainTheorem.Conclusions
import ConRon.MainTheorem.CompareOleans

/-!
# `ConRon.MainTheorem.AxiomRuns` — the runs with `--allow-axioms`

The walks of the driver are those of the runs without the flag (`Driver.lean`, `CompareJson.lean`,
`Oleans.lean`, `CompareOleans.lean`, at `allow := true`), and Theorem 2 the same.  What is new is the axioms'
check after each check phase (`hrule`, `hruleS`, `hruleC`), from which `MainTheorem/AxiomStored.lean` has
con-leche's conclusions.
-/

open Aeneas Aeneas.Std Result
open ConRon.Generated ConRon.MainTheorem.Stages
open ConRon.Refine2 ConRon.Refine2.Frontend ConRon.Refine2.Frontend.Olean
open ConLeche (IsModelWithAxioms IsModelOfSolved EntriesModelWithAxioms EntriesModelOfSolved)
open ConLeche.Frontend (parseChunks)

namespace ConRon.MainTheorem

set_option autoImplicit false

universe w

/-- **`main_json_withAxioms`'s conclusion from an exit 0**. -/
theorem json_withAxioms_of_canGive (V : Type w) [ConLeche.SetTheory V] {file : String}
    {fs : ConLeche.FS} (h : CanGiveConforming ["--allow-axioms", "--", file] fs 0) :
    ∃ b r, fs.file file = some b ∧ parseChunks [b] = .ok r ∧
      ∃ model, IsModelWithAxioms V model (· ∈ r.decls.toList) := by
  obtain ⟨b, hb, h⟩ := json_stages_of_canGive (allow := true) h
  cases h with
  | intro h1 h2 hreads h3 h4 hpins h5 hcfg h6 h7 h8 hrule hcat =>
  obtain ⟨est, hest, hst0⟩ := startState_init
  obtain ⟨_, hdec⟩ := decode_of_decode_embedded hpins
  obtain ⟨sA, sB, sC, sD, sE, sF, rv, I, hA, hB, hC, hD, hE, hF, hrelF, hinvF⟩ :=
    rust_stages hdec rfl hest hst0 h1 h2 hreads h3 (prepare_prelude_of_prepare_d h4) h5
      (poolAccepts_intro h6 h7 h8)
  obtain ⟨sZ, hZ, -, -⟩ := axiom_rule_refines (val := ConRon.Arena.storedValue) (c := ())
      stored_value_rel trivial hrelF hinvF hrule
  obtain ⟨r, hr, hm⟩ := ConRon.Bridge.stages_isModelWithAxioms V ConRon.Bridge.CoreSpec.of_core
    ConRon.Bridge.Inductives.indSpec_of_bridge hA hB hC hD hE hcfg hF hZ
  exact ⟨b, r, hb, ConLeche.Frontend.parseChunks_single_of_concat hcat hr, hm⟩

/-- **`main_compare_json_solved`'s conclusion from an exit 0**. -/
theorem compare_json_solved_of_canGive (V : Type w) [ConLeche.SetTheory V] {c s : String}
    {fs : ConLeche.FS} (h : CanGiveConforming ["--allow-axioms", "--compare", "--", c, s] fs 0) :
    ∃ bC rC bS rS, fs.file c = some bC ∧ parseChunks [bC] = .ok rC ∧
      fs.file s = some bS ∧ parseChunks [bS] = .ok rS ∧
      ∃ modelS model, IsModelWithAxioms V modelS (· ∈ rS.decls.toList) ∧
        IsModelOfSolved V modelS model (· ∈ rS.decls.toList) (· ∈ rC.decls.toList) := by
  obtain ⟨bC, bS, hbC, hbS, h⟩ := compare_json_stages_of_canGive (allow := true) h
  cases h with
  | intro h1 h2 hreadsC hreadsS hcatC hcatS h3 h3S hdup h4S hpins h5 hcfg h6S h7S h8S hruleS h4 hsorry
      hside hsol hinst h6 h7 h8 hruleC =>
  obtain ⟨est, hest, hst0⟩ := startState_init
  obtain ⟨_, hdec⟩ := decode_of_decode_embedded hpins
  obtain ⟨sA, sB, sC, sC', sD, sE, sF, sR, sG, sG', sH, sH', sI, sZ, rvC, rvS, IS, IC, hA, hB, hC, hCS, hD,
      hE, hF, hR, hG, hSo, hH, hIn, hI, hZ, -⟩ :=
    rust_stages_compare hdec rfl hest hst0 h1 h2 hreadsC hreadsS h3 h3S hdup
      (prepare_prelude_of_prepare_d h4S) h5 (poolAccepts_intro h6S h7S h8S) hruleS
      (prepare_prelude_of_prepare_d h4) hsorry hside hsol hinst (poolAcceptsSol_intro h6 h7 h8) hruleC
  obtain ⟨rC, rS, hrC, hrS, hm⟩ := ConRon.Bridge.stagesC_isModelOfSolved V
    ConRon.Bridge.CoreSpec.of_core ConRon.Bridge.Inductives.indSpec_of_bridge hA hB hC hCS hD hE hcfg hF
    hR hG hSo hH hIn hI hZ
  exact ⟨bC, rC, bS, rS, hbC, ConLeche.Frontend.parseChunks_single_of_concat hcatC hrC, hbS,
    ConLeche.Frontend.parseChunks_single_of_concat hcatS hrS, hm⟩

/-- **`main_oleans_withAxioms`'s conclusion from an exit 0**. -/
theorem oleans_withAxioms_of_canGive (V : Type w) [ConLeche.SetTheory V] {dirs root : String}
    {r : ConLeche.Name} {fs : ConLeche.FS}
    (hr : ConLeche.Frontend.Olean.parseModName root = some r)
    (h : CanGiveConforming ["--allow-axioms", "--olean", "--search-path=" ++ dirs, "--", root] fs 0) :
    (∀ m, ConLeche.Frontend.Olean.InClosure (ConLeche.Driver.searchPathOf dirs) fs #[r] m →
      ∃ d, ConLeche.Frontend.Olean.ViewOf (ConLeche.Driver.searchPathOf dirs) fs m d) ∧
    ∃ model, EntriesModelWithAxioms V model
      (ConLeche.Frontend.Olean.ClosureEntry (ConLeche.Driver.searchPathOf dirs) fs #[r]) := by
  obtain ⟨S, io, s, s', argv, c, hfs, hpool, -, hargv, hrun, hc⟩ := h
  obtain ⟨nm, dv, hp, hsp, hst⟩ := run_args_oleans (allow := true) hfs hpool hargv hrun
    (by simpa using hc)
  have hnm : ConRon.Refine.absName nm = r := Option.some.inj (hp.symm.trans hr)
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hcfg, hA, hB, hR, hC, hD, hO, hE, hF, hZ⟩ :=
    hst.twin
  have := ConRon.Bridge.stagesO_isModelWithAxioms V ConRon.Bridge.CoreSpec.of_core
    ConRon.Bridge.Inductives.indSpec_of_bridge hA hB hR hC hD hO hE hcfg hF hZ
  rw [hsp] at this
  simpa [hnm] using this

/-- **`main_compare_solved`'s conclusion from an exit 0**. -/
theorem compare_solved_of_canGive (V : Type w) [ConLeche.SetTheory V] {T D c s : String}
    {C S : ConLeche.Name} {fs : ConLeche.FS}
    (hc : ConLeche.Frontend.Olean.parseModName c = some C)
    (hs : ConLeche.Frontend.Olean.parseModName s = some S)
    (h : CanGiveConforming ["--allow-axioms", "--olean", "--compare", "--trusted-search-path=" ++ T,
      "--search-path=" ++ D, "--", c, s] fs 0) :
    let r : ConLeche.Driver.CmpReq :=
      ⟨C, S, ConLeche.Driver.searchPathOf T, ConLeche.Driver.searchPathOf D, none, none⟩
    (∀ m, ConLeche.Frontend.Olean.InClosure r.chalRoots fs #[C] m →
      ∃ d, ConLeche.Frontend.Olean.ViewOf r.chalRoots fs m d) ∧
    (∀ m, ConLeche.Frontend.Olean.InClosure r.solRoots fs #[S] m →
      ∃ d, ConLeche.Frontend.Olean.ViewOf r.solRoots fs m d) ∧
    ∃ modelS model,
      EntriesModelWithAxioms V modelS (ConLeche.Frontend.Olean.ClosureEntry r.solRoots fs #[S]) ∧
      EntriesModelOfSolved V modelS model (ConLeche.Frontend.Olean.ClosureEntry r.solRoots fs #[S])
        (ConLeche.Frontend.Olean.ClosureEntry r.chalRoots fs #[C]) := by
  intro r
  obtain ⟨Sio, io, x, x', argv, code, hfs, hpool, -, hargv, hrun, hcode⟩ := h
  obtain ⟨cn, sn, dv, sr, hpc, hps, hdv, hsr, hst⟩ := run_args_cmp (allow := true) hfs hpool hargv hrun
    (by simpa using hcode)
  have hcn : ConRon.Refine.absName cn = C := Option.some.inj (hpc.symm.trans hc)
  have hsn : ConRon.Refine.absName sn = S := Option.some.inj (hps.symm.trans hs)
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, hcfg, hA, hB, hRC, hRS, hC, hD, hCS, hDS, hE, hF, hR, hOS, hSo, hJH, hH, hSd, hOC, hIn, hI,
    hZ⟩ := hst.twin
  have := ConRon.Bridge.stagesOC_isModelOfSolved V ConRon.Bridge.CoreSpec.of_core
    ConRon.Bridge.Inductives.indSpec_of_bridge rfl (hsr ▸ ConLeche.Driver.CmpReq.solRoots_bare _)
    hA hB hRC hRS hC hD hCS hDS hE hcfg hF hR hOS hSo hJH hH hSd hOC hIn hI hZ
  rw [hdv, hsr, hcn, hsn] at this
  rw [show r.chalRoots = _ from ConLeche.Driver.CmpReq.chalRoots_trustedOr r]
  exact this

end ConRon.MainTheorem
