/-
# `ConRon.Bridge.Checker.Pool` — THEOREM 1 at the check phase the driver runs

`Arena.PooledAcceptsJ` is the binary's check phase on the twin side: the stream's index built
from the driver's state, then job lists, one per worker, each increasing, together covering the
records, each accepted from the driver's state's worker, at a solution or none.
`Arena.pooledAccepts_bridge`: the denoted records have an accepting run of con-leche's specification
(`CheckRun`), from the empty environment to the one they denote.

The assembly, one theorem per step:

| step | theorem |
|---|---|
| the index denotes con-leche's | `Bridge/Checker/Index.lean`'s `buildIndex_run` (with `constsSpec`, `tablesSpec`) |
| every job passing is a run | `Bridge/Checker/Pooled.lean`'s `pooled_run` |
| a record's check is the run's step | `recordSpec`: `Arena.checkDecl_bridge`, or `checkJustified_run` |
| the step pushes what the record says | `checkRecord_pushes`, from con-leche's `checkDecl_pushes`, `checkDecl_fresh` |

`Arena.pooledOleans_bridge` is the same on an `--olean` run: the run is one of the FILLED records,
every theorem's reference replaced by the value its job reads (`Bridge/Checker/PooledOleans.lean`).  It
is stated for the records from a position on, which is what a modular worker checks
(`Arena.pooledOleanAcceptsFrom_bridge`); a flat or a compared run starts at the first record
(`Arena.pooledOleanAccepts_bridge`).
-/
module

public import ConRon.Bridge.Checker.Pooled
public import ConRon.Bridge.Checker.PooledOleans
public import ConRon.Bridge.Checker.Index
import ConRon.Bridge.Checker.Fold
public import ConRon.Bridge.Checker.Hyp
import ConLeche.Verify.CheckDecls
import ConLeche.Verify.Cached.PureRun
import ConLeche.Semantics.DeclWF
import all ConLeche.Verify.Driver.Oleans
import all ConLeche.Verify.Cached.StreamIndex
import all ConRon.Bridge.Checker.PooledOleans
import ConRon.Bridge.Checker.Base
import ConRon.Bridge.Checker.Basis
import ConRon.Bridge.Checker.Install
import ConRon.Bridge.Frontend.Rel
import ConRon.Bridge.Specs

public section

namespace ConRon.Bridge

set_option autoImplicit false

open ConLeche ConRon.Arena

variable {cfg : CheckConfig} {pinsP : List NatOpPinSet} {J : Option ISolution}
  {S : Option ConLeche.Solution}

/-! ## A record's check -/

/-- con-leche: ConLeche/Kernel/CheckDecls.lean:23-37 checkRecord — **the justification route, run**:
the statement justified by the solution, its type checked, the reserved names' check passed; the
store invariant, an append and the pins kept. -/
theorem checkJustified_run {lim : Nat} {env : Env} {fe fe' : IFEnv} {J : ISolution}
    {S : ConLeche.Solution} {pd : IDeclaration}
    {d : Declaration} {cv : IConstantVal} {c : ConstantVal} {s s' : AState}
    (hk : CoreSpec Arena.checkFuel) (hok : FoldOK lim env fe s) (hsol : SolAt s (some J) (some S))
    (hd : Frontend.denoteDecl s.store pd = some d) (hc : Frontend.denoteCV s.store cv = some c)
    (hrun : checkJustified .verified J fe pd cv s = .ok (fe', s')) :
    StateOK s' ∧ Ext s.store s'.store ∧ s'.pins = s.pins ∧ S.justifies env c = true ∧
      ConLeche.checkConstantVal (pureOps (.verified lim)) env c = .ok () ∧
      ConLeche.basisNamesOk d = true := by
  simp only [checkJustified] at hrun
  obtain ⟨w, s₁, h1, k1⟩ := AM.bind_ok hrun
  cases w with
  | some why =>
    exact absurd k1 (AM.Never.bind (fun _ => AM.Never.fail _) _ _ _)
  | none =>
  obtain ⟨hs1, hwhy⟩ := justifyWhy_run hok.check hsol.1 hsol.2 hc h1
  simp only at k1
  have hok₁ : FoldOK lim env fe s₁ := hok.step (hs1.checkOK hok.check) hs1.pins
  obtain ⟨u, s₂, h2, k2⟩ := AM.bind_ok k1
  obtain ⟨hcs, hF⟩ := checkConstantVal_bridge_of_fold hk hok₁ (denoteCV_ext hc hs1.ext) h2
  obtain ⟨b, s₃, h3, k3⟩ := AM.bind_ok k2
  have hx12 := hs1.ext.trans hcs.ext
  obtain ⟨hs3, hb⟩ := basisNamesOk_run hcs.ok.state hcs.ok.readOK hcs.ok.pins
    (Frontend.denoteDecl_ext hx12 hd) h3
  rcases AM.ite_ok k3 with ⟨hy, k⟩ | ⟨-, k⟩
  · obtain ⟨-, rfl⟩ := AM.pure_ok k
    exact ⟨hs3.ok, hx12.trans hs3.ext, by rw [hs3.pins, hcs.pins, hs1.pins], hwhy, hF,
      by rw [← hb]; simpa using hy⟩
  · exact absurd k (AM.Never.bind (fun _ => AM.Never.fail _) _ _ _)

/-- con-leche: ConLeche/Kernel/CheckDecls.lean:23-37 checkRecord — **a record's check at its view is
the specification's**, with a solution or none: a record that offers a statement (`justifiable_run`)
takes the justification route where there is a solution (`checkJustified_run`), every other one its
own check (`Arena.checkDecl_bridge`). -/
theorem recordSpec (hv : cfg.mode = .verified) {pins : List INatOpPinSet}
    (hk : CoreSpec Arena.checkFuel) (hind : IndSpec) : RecordSpec cfg pins pinsP J S := by
  intro env I k pd d s s' hok hal hpins hd hsol hrun
  simp only [recordCheck] at hrun
  obtain ⟨fe', s₂, hc, k3⟩ := AM.bind_ok hrun
  obtain ⟨-, rfl⟩ := AM.pure_ok k3
  have own : ∀ {s₀ : AState}, s₀ = s → (S = none ∨ justifiable d = none) →
      Arena.checkDecl .verified pins (I.view k) pd s₀ = .ok (fe', s') →
      StateOK s' ∧ Ext s.store s'.store ∧ s'.pins = s.pins ∧
        ∃ env', ConLeche.checkRecord cfg pinsP S env d = .ok env' := by
    rintro _ rfl hS hc
    obtain ⟨hst₂, hx₂, hp₂, env', hF⟩ := Arena.checkDecl_bridge hk hind hok hpins hd hc
    refine ⟨hst₂, hx₂, hp₂, env', ?_⟩
    rw [hal] at hF
    unfold ConLeche.checkRecord
    rw [CheckConfig.core_verified hv]
    rcases hS with rfl | hS
    · exact hF
    · rw [hS]; cases S <;> exact hF
  cases J with
  | none =>
    cases S with
    | none => exact own rfl (.inl rfl) hc
    | some S => exact hsol.elim
  | some J =>
  cases S with
  | none => exact hsol.elim
  | some S =>
  simp only [Arena.checkRecord] at hc
  obtain ⟨o, s₃, hj, k4⟩ := AM.bind_ok hc
  obtain ⟨rfl, hjn, hjs⟩ := justifiable_run hok.check hd hj
  cases o with
  | none => exact own rfl (.inr (hjn rfl)) k4
  | some cv =>
    obtain ⟨-, c, hcv, -, hjc⟩ := hjs cv rfl
    obtain ⟨hst₂, hx₂, hp₂, hwhy, hF, hb⟩ := checkJustified_run hk hok hsol hd hcv k4
    refine ⟨hst₂, hx₂, hp₂, ⟨.axiomInfo c :: env.consts, env.tables⟩, ?_⟩
    unfold ConLeche.checkRecord
    rw [CheckConfig.core_verified hv]
    simp only [hjc, hwhy, hF, hb, ↓reduceIte, bind, Except.bind, pure, Except.pure]

/-- con-leche: none — a stream's denotation, record by record. -/
theorem denoteDecls_getElem {st : EStore} :
    ∀ {ds : List IDeclaration} {dsP : List Declaration}, denoteDecls st ds = some dsP →
      dsP.length = ds.length ∧ ∀ (i : Nat) (hi : i < ds.length), ∃ hi' : i < dsP.length,
        Frontend.denoteDecl st ds[i] = some dsP[i]
  | [], dsP, h => by
    simp only [denoteDecls, Option.some.injEq] at h
    subst h
    exact ⟨rfl, fun i hi => absurd hi (by simp)⟩
  | d :: ds, dsP, h => by
    simp only [denoteDecls] at h
    cases h1 : Frontend.denoteDecl st d with
    | none => rw [h1] at h; simp at h
    | some x =>
      cases h2 : denoteDecls st ds with
      | none => rw [h1, h2] at h; simp at h
      | some xs =>
        rw [h1, h2] at h
        obtain rfl := Option.some.inj h.symm
        obtain ⟨hl, hi⟩ := denoteDecls_getElem h2
        refine ⟨by simp [hl], fun i hi' => ?_⟩
        cases i with
        | zero => exact ⟨by simp, h1⟩
        | succ j =>
          obtain ⟨hj, hj'⟩ := hi j (by simpa using hi')
          exact ⟨by simpa using hj, hj'⟩

/-! ## The check phase -/

/-- con-leche: ConLeche/Driver/CheckPool.lean:211-239 checkPool
con-leche: ConLeche/Verify/Cached/StreamIndex.lean:527 checkDecls_of_jobs — **THEOREM 1 at the
check phase the driver runs**: from an accepting `Arena.PooledAcceptsJ`, at a solution or none
(`SolRel`), the denoted records have an accepting run of the specification from the empty environment
to the one they denote.  The configuration is the state's: its maximum `Nat` size, and whether the
run installs the axioms its input declares. -/
theorem Arena.pooledAccepts_bridge
    {pins : List INatOpPinSet}
    {ds : Array IDeclaration} {dsP : List Declaration} {s s' : AState} {I : IStreamIndex}
    (hk : CoreSpec Arena.checkFuel) (hind : IndSpec) (hv : cfg.mode = .verified)
    (hlim : s.pins.maxNatSize = cfg.maxNatSize) (hal : s.pins.allowAxioms = cfg.installs S)
    (hst : DriverOK s) (hoff : s.store.scratchOn = false)
    (hpersPins : PersPins s) (hpp : PersPinSets pins) (hpins : PinsDenote s.store pins pinsP)
    (hsol : SolRel s.store J S)
    (hpd : ∀ x ∈ ds.toList, PersDecl x) (hden : denoteDecls s.store ds.toList = some dsP)
    (hrun : Arena.PooledAcceptsJ .verified pins J ds s I s') :
    CheckRun cfg pinsP S dsP Env.empty (streamEnv dsP (allowAxioms := cfg.installs S)) := by
  obtain ⟨parts, hidx, hcov, -, hinc, hacc⟩ := hrun
  obtain ⟨hst', hx, hp', -, hI, hpI⟩ :=
    buildIndex_run constsSpec tablesSpec hst hpersPins hoff hpd hden hidx
  rw [hal] at hI
  have hx' := PExt.of_ext hx
  obtain ⟨hlen, hget⟩ := denoteDecls_getElem hden
  have hlen : dsP.length = ds.size := by simpa using hlen
  refine (pooled_run (Inv := WorkerOK s') (Run := RecordRun pins J I ds) hv (Nat.zero_le _)
    (fun {start k w w'} _ hw hP hr => ?_)
    (fun {t w w'} hr => by obtain ⟨hk, -⟩ := hr; omega) (.zero dsP) parts
    (fun t _ ht => hcov t (by omega)) (fun _ _ _ _ => Nat.zero_le _) hinc (fun w hw => ?_)).1
  · obtain ⟨hk', hj⟩ := hr
    obtain ⟨hk'', hdk⟩ := hget k (by simpa using hk')
    exact job_spec (recordSpec hv hk hind) hpp (hst.pins.pmono hpersPins hx' hp')
      (hpersPins.mono hp') (PinsDenote.mono hx pins pinsP hpins) (hp' ▸ hlim) (hp' ▸ hal)
      (hsol.pmono hx') hpd hI hpI hw hk' hk'' (Frontend.denoteDecl_ext hx (by simpa using hdk)) hP hj
  · obtain ⟨s'', h⟩ := hacc w hw
    exact ⟨s'.worker, WorkerOK.start hst'.state, checkJobList_chain w _ _ h⟩

/-! ## `--olean` -/

open ConRon.Arena.Frontend.Olean (OleanPins ModRef) in
/-- con-leche: ConLeche/Driver/CheckMain.lean:152-170 checkOleansG
con-leche: ConLeche/Verify/Cached/StreamIndex.lean:527 checkDecls_of_jobs_from — **THEOREM 1 at the
check phase of an `--olean` run**, on a snapshot `F`, for the records from `start` on and at a
solution or none: from an accepting `Arena.PooledOleanAcceptsFromJ`, every worker starting from a
region its module's files give (`hseed`), the filled records (`fillStream`: each theorem's reference
replaced by the snapshot's value there) from `start` on have an accepting run of the specification
from the environment of those before to that of all; and every one of their references stands for a
value on the snapshot (`ValueFact`: its job read it).  The reader's module references and pins are
related at an earlier state `s₀` (the read's), which the driver's persistently extends.  What the
records before `start` give is a hypothesis (`h0`). -/
theorem Arena.pooledOleans_bridge
    {pins : List INatOpPinSet}
    {ds : Array IDeclaration} {dsP : List Declaration} {s₀ s s' : AState} {I : IStreamIndex}
    {F : FS} {pk : OleanPins} {sp : ConLeche.Frontend.Olean.Roots}
    {values : Array ModRef} {valuesP : Array ConLeche.Frontend.Olean.ModRef}
    (hk : CoreSpec Arena.checkFuel) (hind : IndSpec) (hv : cfg.mode = .verified)
    (hlim : s.pins.maxNatSize = cfg.maxNatSize) (hal : s.pins.allowAxioms = cfg.installs S)
    (hst : DriverOK s) (hoff : s.store.scratchOn = false)
    (hpersPins : PersPins s) (hpp : PersPinSets pins) (hpins : PinsDenote s.store pins pinsP)
    (hsol : SolRel s.store J S)
    (hpd : ∀ x ∈ ds.toList, PersDecl x) (hden : denoteDecls s.store ds.toList = some dsP)
    (hwf₀ : StoreWF s₀.store) (hoff₀ : s₀.store.scratchOn = false) (hx₀ : PExt s₀.store s.store)
    (hv₀ : Frontend.Olean.ValuesRel sp F s₀.store values valuesP)
    (hnu₀ : Frontend.Olean.NullsRel s₀.store pk) (hsp : sp.bare = sp)
    {start : Nat} (hsl : start ≤ dsP.length)
    (h0 : RunTo cfg pinsP S (fillStream sp F valuesP dsP) start start)
    {seed : ConRon.Arena.Frontend.Olean.ValueCache}
    (hseed : Frontend.Olean.CacheOK sp F valuesP seed)
    (hrun : Arena.PooledOleanAcceptsFromJ (Frontend.Olean.modelFs F) pk sp values .verified pins
      J start seed ds s I s') :
    CheckRun cfg pinsP S ((fillStream sp F valuesP dsP).drop start)
      (streamEnv ((fillStream sp F valuesP dsP).take start) (allowAxioms := cfg.installs S))
      (streamEnv (fillStream sp F valuesP dsP) (allowAxioms := cfg.installs S)) ∧
      ∀ t, start ≤ t → ConLeche.Driver.ValueFact sp F valuesP dsP.toArray t := by
  obtain ⟨parts, hidx, hcov, hrng, hinc, hacc⟩ := hrun
  obtain ⟨hst', hx, hp', -, hI, hpI⟩ :=
    buildIndex_run constsSpec tablesSpec hst hpersPins hoff hpd hden hidx
  rw [hal] at hI
  have hx' := PExt.of_ext hx
  obtain ⟨hlen, hget⟩ := denoteDecls_getElem hden
  have hlen : dsP.length = ds.size := by simpa using hlen
  have hlenF : (fillStream sp F valuesP dsP).length = ds.size := by simp [fillStream, hlen]
  have hden' : ∀ (i : Nat) (hi : i < ds.size), ∃ hi' : i < dsP.length,
      Frontend.denoteDecl s'.store ds[i] = some dsP[i] := fun i hi => by
    obtain ⟨hi', h⟩ := hget i (by simpa using hi)
    exact ⟨hi', Frontend.denoteDecl_ext hx (by simpa using h)⟩
  obtain ⟨hrun, hreach⟩ := pooled_run
    (Inv := fun w => WorkerOK s' w.1 ∧ Frontend.Olean.CacheOK sp F valuesP w.2)
    (Run := OleanRun (Frontend.Olean.modelFs F) pk sp values pins J I ds) hv (by omega)
    (oleanJob_spec (recordSpec hv hk hind) hpp (hst.pins.pmono hpersPins hx' hp')
      (hpersPins.mono hp') (PinsDenote.mono hx pins pinsP hpins) (hp' ▸ hlim) (hp' ▸ hal)
      (hsol.pmono hx') hpd hden' hI hpI hwf₀ hoff₀ (hx₀.trans hx') hv₀ hnu₀ hsp)
    (fun {t w w'} hr => by obtain ⟨hk, -⟩ := hr; omega) h0 parts
    (fun t hs ht => hcov t hs (by omega)) (fun w hw t ht => (hrng w hw t ht).1) hinc
    (fun w hw => by
      obtain ⟨s'', h⟩ := hacc w hw
      exact ⟨(s'.worker, seed), ⟨WorkerOK.start hst'.state, hseed⟩,
        checkOleanJobList_chain w seed _ _ h⟩)
  refine ⟨hrun, fun t hs => ?_⟩
  -- every job read its theorem's value
  rcases Nat.lt_or_ge t ds.size with ht | ht
  · obtain ⟨wk, wk', hwk, hr⟩ := hreach t hs (by omega)
    exact oleanJob_value hpd hden' hwf₀ hoff₀ (hx₀.trans hx') hv₀ hnu₀ hsp hwk hr
  · intro cv code hd
    have : dsP.length ≤ t := by omega
    simp [List.getElem?_toArray, List.getElem?_eq_none this] at hd

open ConRon.Arena.Frontend.Olean (OleanPins ModRef) in
/-- con-leche: ConLeche/Driver/CheckMain.lean:152-170 checkOleansG — `Arena.pooledOleans_bridge`
for all the records, every worker starting from the empty region: a flat run, or a compared one's
challenge. -/
theorem Arena.pooledOleanAccepts_bridge
    {pins : List INatOpPinSet}
    {ds : Array IDeclaration} {dsP : List Declaration} {s₀ s s' : AState} {I : IStreamIndex}
    {F : FS} {pk : OleanPins} {sp : ConLeche.Frontend.Olean.Roots}
    {values : Array ModRef} {valuesP : Array ConLeche.Frontend.Olean.ModRef}
    (hk : CoreSpec Arena.checkFuel) (hind : IndSpec) (hv : cfg.mode = .verified)
    (hlim : s.pins.maxNatSize = cfg.maxNatSize) (hal : s.pins.allowAxioms = cfg.installs S)
    (hst : DriverOK s) (hoff : s.store.scratchOn = false)
    (hpersPins : PersPins s) (hpp : PersPinSets pins) (hpins : PinsDenote s.store pins pinsP)
    (hsol : SolRel s.store J S)
    (hpd : ∀ x ∈ ds.toList, PersDecl x) (hden : denoteDecls s.store ds.toList = some dsP)
    (hwf₀ : StoreWF s₀.store) (hoff₀ : s₀.store.scratchOn = false) (hx₀ : PExt s₀.store s.store)
    (hv₀ : Frontend.Olean.ValuesRel sp F s₀.store values valuesP)
    (hnu₀ : Frontend.Olean.NullsRel s₀.store pk) (hsp : sp.bare = sp)
    (hrun : Arena.PooledOleanAcceptsJ (Frontend.Olean.modelFs F) pk sp values .verified pins J ds s
      I s') :
    CheckRun cfg pinsP S (fillStream sp F valuesP dsP) Env.empty
      (streamEnv (fillStream sp F valuesP dsP) (allowAxioms := cfg.installs S)) ∧
      ∀ t, ConLeche.Driver.ValueFact sp F valuesP dsP.toArray t := by
  obtain ⟨parts, hidx, hcov, hrng, hinc, hacc⟩ := hrun
  obtain ⟨h1, h2⟩ := Arena.pooledOleans_bridge hk hind hv hlim hal hst hoff hpersPins hpp hpins hsol
    hpd hden hwf₀ hoff₀ hx₀ hv₀ hnu₀ hsp (Nat.zero_le _) (.zero _)
    (Frontend.Olean.CacheOK.empty sp F valuesP)
    ⟨parts, hidx, fun t _ ht => hcov t ht, fun w hw t ht => ⟨Nat.zero_le _, hrng w hw t ht⟩, hinc, hacc⟩
  exact ⟨h1, fun t => h2 t (Nat.zero_le _)⟩

/-- con-leche: ConLeche/Verify/Driver/Oleans.lean:36 fillOf — the reference fill at the snapshot's
values is upstream's `fillOf`. -/
theorem fillRef_valueOf (sp : ConLeche.Frontend.Olean.Roots) (F : FS)
    (valuesP : Array ConLeche.Frontend.Olean.ModRef) :
    fillRef (valueOf sp F valuesP) = ConLeche.Driver.fillOf sp F valuesP := by
  funext e
  cases e <;> simp only [fillRef, ConLeche.Driver.fillOf, valueOf]

open ConRon.Arena.Frontend.Olean (OleanPins ModRef) in
/-- con-leche: ConLeche/Driver/CheckMain.lean:152-170 checkOleansG
con-leche: ConLeche/Verify/Driver/Worker.lean:234 WorkerAccepted — **THEOREM 1 at a modular worker's
check phase**: `Arena.pooledOleans_bridge` for the context's records followed by the own records, the
own ones checked, without a solution.  The own records with their theorems' values in place (`fillOf`
at the snapshot's module references) are a run of con-leche's pure fold (`PureRun`) from the context's
environment to that of the context and the own records, as `WorkerAccepted` has it.  What the
context gives is a hypothesis: its environment well formed (`hwfC`) and its names distinct (`hndC`),
upstream's `worker_ctx`/`ImportOk` facts.  And every own theorem's reference stands for a value on
the snapshot (upstream's `ValueFact`, which `worker_tail` takes from `checkOleansG_jobs`). -/
theorem Arena.pooledOleanAcceptsFrom_bridge
    {pins : List INatOpPinSet}
    {ds : Array IDeclaration} {ctxC ownC : List Declaration} {s₀ s s' : AState}
    {I : IStreamIndex}
    {F : FS} {pk : OleanPins} {sp : ConLeche.Frontend.Olean.Roots}
    {values : Array ModRef} {valuesP : Array ConLeche.Frontend.Olean.ModRef}
    (hk : CoreSpec Arena.checkFuel) (hind : IndSpec)
    (hst : DriverOK s) (hoff : s.store.scratchOn = false)
    (hpersPins : PersPins s) (hpp : PersPinSets pins) (hpins : PinsDenote s.store pins pinsP)
    (hpd : ∀ x ∈ ds.toList, PersDecl x) (hden : denoteDecls s.store ds.toList = some (ctxC ++ ownC))
    (hwf₀ : StoreWF s₀.store) (hoff₀ : s₀.store.scratchOn = false) (hx₀ : PExt s₀.store s.store)
    (hv₀ : Frontend.Olean.ValuesRel sp F s₀.store values valuesP)
    (hnu₀ : Frontend.Olean.NullsRel s₀.store pk) (hsp : sp.bare = sp)
    (hwfC : EnvWF (streamEnv ctxC (allowAxioms := s.pins.allowAxioms)))
    (hndC : ((ConLeche.Cached.recsConsts s.pins.allowAxioms ctxC).map (·.name)).Nodup)
    {seed : ConRon.Arena.Frontend.Olean.ValueCache}
    (hseed : Frontend.Olean.CacheOK sp F valuesP seed)
    (hrun : Arena.PooledOleanAcceptsFromJ (Frontend.Olean.modelFs F) pk sp values .verified pins
      none ctxC.length seed ds s I s') :
    PureRun s.pins.maxNatSize s.pins.allowAxioms pinsP
      (ownC.map (ConLeche.Cached.fillDecl (ConLeche.Driver.fillOf sp F valuesP)))
      (streamEnv ctxC (allowAxioms := s.pins.allowAxioms))
      (streamEnv (ownC.map (ConLeche.Cached.fillDecl (ConLeche.Driver.fillOf sp F valuesP)))
        (allowAxioms := s.pins.allowAxioms) (streamEnv ctxC (allowAxioms := s.pins.allowAxioms))) ∧
      ∀ cv code, Declaration.thmDecl cv (.bvar code) ∈ ownC →
        ∃ e, ConLeche.Frontend.Olean.ValueAt sp F valuesP code e := by
  let cfg : CheckConfig := { maxNatSize := s.pins.maxNatSize, allowAxioms := s.pins.allowAxioms }
  let f := ConLeche.Cached.fillDecl (ConLeche.Driver.fillOf sp F valuesP)
  have hfill : fillStream sp F valuesP (ctxC ++ ownC) = ctxC.map f ++ ownC.map f := by
    simp only [fillStream, fillRef_valueOf, List.map_append, f]
  have htake : (ctxC.map f ++ ownC.map f).take ctxC.length = ctxC.map f :=
    List.take_left' (by simp)
  have hrecs : ConLeche.Cached.recsConsts s.pins.allowAxioms (ctxC.map f) =
      ConLeche.Cached.recsConsts s.pins.allowAxioms ctxC := by
    simp only [ConLeche.Cached.recsConsts, List.flatMap_map, f, ConLeche.Cached.declConstants_fillDecl]
  have henv : ∀ E, streamEnv (ctxC.map f) (allowAxioms := s.pins.allowAxioms) E =
      streamEnv ctxC (allowAxioms := s.pins.allowAxioms) E := ConLeche.Cached.streamEnv_fill _ ctxC
  have h0 : RunTo cfg pinsP none (fillStream sp F valuesP (ctxC ++ ownC)) ctxC.length ctxC.length := by
    refine .start ?_ ?_
    · rw [hfill, htake]; exact (henv Env.empty).symm ▸ hwfC
    · rw [hfill, htake]; exact hrecs ▸ hndC
  obtain ⟨h, hvf⟩ := Arena.pooledOleans_bridge (cfg := cfg) (J := none) (S := none) hk hind rfl rfl rfl hst hoff
    hpersPins hpp hpins trivial hpd hden hwf₀ hoff₀ hx₀ hv₀ hnu₀ hsp (by simp) h0 hseed hrun
  refine ⟨?_, fun cv code hm => ?_⟩
  · have happ : ∀ (A B : List Declaration) (E : Env),
        streamEnv (A ++ B) (allowAxioms := s.pins.allowAxioms) E =
          streamEnv B (allowAxioms := s.pins.allowAxioms)
            (streamEnv A (allowAxioms := s.pins.allowAxioms) E) :=
      fun A B E => by simp [streamEnv, List.foldl_append]
    rw [hfill, htake, List.drop_left' (by simp)] at h
    have h := (checkRun_none (cfg := cfg) rfl).mp h
    have he : streamEnv (ctxC.map f ++ ownC.map f) (allowAxioms := s.pins.allowAxioms) =
        streamEnv (ownC.map f) (allowAxioms := s.pins.allowAxioms)
          (streamEnv ctxC (allowAxioms := s.pins.allowAxioms)) := by rw [happ, henv]
    exact he ▸ henv Env.empty ▸ h
  -- an own theorem's value: its job's, past the context
  · obtain ⟨j, hj, hdj⟩ := List.getElem_of_mem hm
    refine hvf (ctxC.length + j) (Nat.le_add_right _ _) cv code ?_
    simp only [List.getElem?_toArray, List.getElem?_append_right (Nat.le_add_right _ _),
      Nat.add_sub_cancel_left]
    exact (List.getElem?_eq_getElem hj).trans (congrArg some hdj)

end ConRon.Bridge
