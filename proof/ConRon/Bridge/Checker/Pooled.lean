/-
# `ConRon.Bridge.Checker.Pooled` — every job passing is a run of con-leche's specification

The twin's check phase (`Arena/Pooled.lean`'s `PooledAcceptsJ`): the stream's index built, then
job lists, one per worker, covering every position, each strictly increasing, each accepted by
`checkJobList` from the driver's state's worker.  A job is a record's check at the index's view
of its position (`recordJob`), from an empty scratch tier and fresh memos, with a solution or none.

`pooled_run`: every job passing is an accepting run (`CheckRun`) of the denoted records, from the
environment of the records before the first one checked (`start`, 0 but for a modular worker, whose
context is not checked again).  This is con-leche's `checkDecls_of_jobs`
(`ConLeche/Verify/Cached/StreamIndex.lean`) with the store threaded:

* **Induction in fold order.**  At position `k` there is a run to `k` (`RunTo`), ending at the
  environment the records denote (`streamEnv`: a step pushes what the record says, at fresh names,
  `checkRecord_pushes`), which is well formed, with distinct names, so the view of `k` is that
  environment (`view_ok`).  Then job `k`'s accept is the specification's step (`RecordSpec`).
* **A worker's state.**  A job runs from the state its worker reached through the jobs it ran
  before.  Their specifications need the run up to THEIR positions, and a worker's jobs increase,
  so those positions are below `k` and the induction already has them (`worker_reachesP`).  Each job
  leaves the store a persistent extension of the driver's, the caches flushed and the pins as they
  were (`WorkerOK`), whatever its environment was: a job's own pushes go with its scratch tier.

`RecordSpec`, the per-record bridge, is a hypothesis here, discharged in `Bridge/Checker/Pool.lean`.
-/
module

public import ConRon.Bridge.Checker.StreamIndex
public import ConRon.Bridge.Checker.Decl
public import ConRon.Bridge.Compare.Cone
public import ConLeche.Kernel.CheckDecls
public import ConRon.Arena.Pooled
import ConLeche.Semantics.DeclWF
import ConLeche.Verify.Cached.PureRun
import ConLeche.Semantics.Bridge.DeclRun
import ConRon.Bridge.Specs
import ConLeche.Verify.Cached.BridgeCS4

public section

namespace ConRon.Bridge

set_option autoImplicit false

open ConLeche ConRon.Arena


variable {allow : Bool} {lim : Nat} {cfg : CheckConfig} {pinsP : List NatOpPinSet}
  {J : Option ISolution} {S : Option ConLeche.Solution}

/-! ## The pin variants across a drop -/

/-- con-leche: none — a persistent type-pin list keeps denoting across a persistent extension. -/
theorem TypePinsDenote.pmono {st st' : EStore} (hx : PExt st st') :
    ∀ ps qs, PersTypePins ps → TypePinsDenote st ps qs → TypePinsDenote st' ps qs
  | [], [], _, _ => trivial
  | p :: ps, _ :: qs, hp, ⟨h1, h2, h3⟩ =>
    ⟨denoteN_pext hx (hp p (by simp)).1 h1, denoteE_pext hx (hp p (by simp)).2 h2,
      TypePinsDenote.pmono hx ps qs (fun c hc => hp c (by simp [hc])) h3⟩
  | [], _ :: _, _, h => h.elim
  | _ :: _, [], _, h => h.elim

/-- con-leche: none — the interned pin variants keep denoting across a persistent extension:
`internAllPins` ran before the parse with the scratch tier closed, so every pin handle is
persistent. -/
theorem PinsDenote.pmono {st st' : EStore} (hx : PExt st st') :
    ∀ ps qs, PersPinSets ps → PinsDenote st ps qs → PinsDenote st' ps qs := by
  intro ps
  induction ps with
  | nil => intro qs _ h; cases qs <;> exact h
  | cons a as ih =>
    intro qs hp h
    cases qs with
    | nil => exact h
    | cons b bs =>
      obtain ⟨h1, h2⟩ := h
      have hpa : PersPinSet a := hp a (by simp)
      have hpp := hpa.pins
      have hpr := hpa.proofs
      simp only [PersEList, List.mem_cons] at hpp
      refine ⟨?_, ih bs (fun c hc => hp c (by simp [hc])) h2⟩
      refine {
        toolchain := h1.toolchain
        divPin := denoteE_pext hx (hpp _ (by simp)) h1.divPin
        modPin := denoteE_pext hx (hpp _ (by simp)) h1.modPin
        gcdPin := denoteE_pext hx (hpp _ (by simp)) h1.gcdPin
        landPin := denoteE_pext hx (hpp _ (by simp)) h1.landPin
        lorPin := denoteE_pext hx (hpp _ (by simp)) h1.lorPin
        xorPin := denoteE_pext hx (hpp _ (by simp)) h1.xorPin
        shiftLeftPin := denoteE_pext hx (hpp _ (by simp)) h1.shiftLeftPin
        shiftRightPin := denoteE_pext hx (hpp _ (by simp)) h1.shiftRightPin
        stringPin := denoteE_pext hx (hpp _ (by simp)) h1.stringPin
        ofListPin := denoteE_pext hx (hpp _ (by simp)) h1.ofListPin
        divProofs := denoteEList_pext hx _ _ (fun c hc => hpr c (by simp [hc])) h1.divProofs
        modProofs := denoteEList_pext hx _ _ (fun c hc => hpr c (by simp [hc])) h1.modProofs
        gcdProofs := denoteEList_pext hx _ _ (fun c hc => hpr c (by simp [hc])) h1.gcdProofs
        landProofs := denoteEList_pext hx _ _ (fun c hc => hpr c (by simp [hc])) h1.landProofs
        lorProofs := denoteEList_pext hx _ _ (fun c hc => hpr c (by simp [hc])) h1.lorProofs
        xorProofs := denoteEList_pext hx _ _ (fun c hc => hpr c (by simp [hc])) h1.xorProofs
        shiftLeftProofs := denoteEList_pext hx _ _
          (fun c hc => hpr c (by simp [hc])) h1.shiftLeftProofs
        shiftRightProofs := denoteEList_pext hx _ _
          (fun c hc => hpr c (by simp [hc])) h1.shiftRightProofs
        stringProofs := denoteEList_pext hx _ _
          (fun c hc => hpr c (by simp [hc])) h1.stringProofs
        ofListProofs := denoteEList_pext hx _ _
          (fun c hc => hpr c (by simp [hc])) h1.ofListProofs
        charOfNatProofs := denoteEList_pext hx _ _
          (fun c hc => hpr c (by simp [hc])) h1.charOfNatProofs
        divTypePins := TypePinsDenote.pmono hx _ _
          (fun c hc => hpa.typePins c (by simp [hc])) h1.divTypePins
        modTypePins := TypePinsDenote.pmono hx _ _
          (fun c hc => hpa.typePins c (by simp [hc])) h1.modTypePins
        gcdTypePins := TypePinsDenote.pmono hx _ _
          (fun c hc => hpa.typePins c (by simp [hc])) h1.gcdTypePins
        landTypePins := TypePinsDenote.pmono hx _ _
          (fun c hc => hpa.typePins c (by simp [hc])) h1.landTypePins
        lorTypePins := TypePinsDenote.pmono hx _ _
          (fun c hc => hpa.typePins c (by simp [hc])) h1.lorTypePins
        xorTypePins := TypePinsDenote.pmono hx _ _
          (fun c hc => hpa.typePins c (by simp [hc])) h1.xorTypePins
        shiftLeftTypePins := TypePinsDenote.pmono hx _ _
          (fun c hc => hpa.typePins c (by simp [hc])) h1.shiftLeftTypePins
        shiftRightTypePins := TypePinsDenote.pmono hx _ _
          (fun c hc => hpa.typePins c (by simp [hc])) h1.shiftRightTypePins
        stringTypePins := TypePinsDenote.pmono hx _ _
          (fun c hc => hpa.typePins c (by simp [hc])) h1.stringTypePins
        ofListTypePins := TypePinsDenote.pmono hx _ _
          (fun c hc => hpa.typePins c (by simp [hc])) h1.ofListTypePins
        charOfNatTypePins := TypePinsDenote.pmono hx _ _
          (fun c hc => hpa.typePins c (by simp [hc])) h1.charOfNatTypePins }

/-! ## One record -/

/-- con-leche: ConLeche/Kernel/CheckDecls.lean:23-37 checkRecord — **a record's check at a view, with a
solution or none, bridged**: from the invariant at the view, in a run that installs the axioms its
configuration says (`CheckConfig.installs`), the record's check accepting leaves the store invariant,
an append and the pins, and is the specification's step at the environment the view stands for.
`Bridge/Checker/Pool.lean` proves it. -/
@[expose] def RecordSpec (cfg : CheckConfig) (pins : List INatOpPinSet) (pinsP : List NatOpPinSet)
    (J : Option ISolution) (S : Option ConLeche.Solution) : Prop :=
  ∀ {env : Env} {I : IStreamIndex} {k : Nat} {pd : IDeclaration} {d : Declaration}
    {s s' : AState},
    FoldOK cfg.maxNatSize env (I.view k) s → s.pins.allowAxioms = cfg.installs S →
    PinsDenote s.store pins pinsP → Frontend.denoteDecl s.store pd = some d → SolAt s J S →
    recordCheck .verified pins J I k pd s = .ok ((), s') →
    StateOK s' ∧ Ext s.store s'.store ∧ s'.pins = s.pins ∧
      ∃ env', checkRecord cfg pinsP S env d = .ok env'

/-- con-leche: ConLeche/Verify/Cached/DeclPushes.lean:710 checkDeclStepC_pushes — **an accepted step
pushes what the record says, at fresh names**, with a solution or none. -/
theorem checkRecord_pushes (hv : cfg.mode = .verified) {env env' : Env} {d : Declaration}
    (h : checkRecord cfg pinsP S env d = .ok env') :
    env' = env.pushDelta (declConstants d (cfg.installs S)) (declTables d) ∧
      ((declConstants d (cfg.installs S)).map (·.name)).Nodup ∧
      ∀ c ∈ declConstants d (cfg.installs S), env.find? c.name = none := by
  rcases checkRecord_run hv h with ⟨h, -⟩ | ⟨_, cv, rfl, hj, -, -, hr, rfl⟩
  · exact ⟨ConLeche.Cached.checkDecl_pushes h, ConLeche.Cached.checkDecl_fresh h⟩
  · obtain ⟨hc, ht⟩ := ConLeche.Cached.justifiable_constants hj
    show _ = env.pushDelta (declConstants d false) _ ∧ ((declConstants d false).map _).Nodup ∧
      ∀ c ∈ declConstants d false, _
    rw [hc, ht]
    refine ⟨rfl, by simp, fun c hc => ?_⟩
    rw [List.mem_singleton] at hc
    subst hc
    exact Option.isNone_iff_eq_none.mp (ConLeche.Semantics.constantValRun_of hr).2.2.1

/-! ## A worker's state -/

/-- con-leche: ConLeche/Driver/CheckPool.lean:211-239 checkPool — **what a worker's state keeps
between two jobs**: the store invariant, the store a persistent extension of the driver's, the
caches flushed, the driver's pins. -/
structure WorkerOK (s₁ w : AState) : Prop where
  state : StateOK w
  pext : PExt s₁.store w.store
  caches : w.caches = Caches.empty
  pins : w.pins = s₁.pins

/-- con-leche: none — the driver's state's worker (`AState.worker`). -/
theorem WorkerOK.start {s₁ : AState} (hst : StateOK s₁) : WorkerOK s₁ s₁.worker where
  state := ⟨EStore.dropScratch_wf hst.wf⟩
  pext := PExt.dropScratch hst.wf
  caches := rfl
  pins := rfl

/-! ## The run to a position -/

/-- con-leche: ConLeche/Verify/Cached/StreamIndex.lean:156 recsConsts_snoc — a prefix one longer. -/
theorem take_succ_eq {α : Type} {l : List α} {k : Nat} (hk : k < l.length) :
    l.take (k + 1) = l.take k ++ [l[k]] := by
  rw [List.take_add_one, List.getElem?_eq_getElem hk]
  rfl

/-- con-leche: ConLeche/Verify/Cached/StreamIndex.lean:461 jobs_run_from — **one record past a
prefix**: a step at the prefix's environment that pushes what the record says, at fresh names,
ends at the environment of the prefix one longer, and the names so far stay distinct. -/
theorem prefix_step {dsP : List Declaration} {k : Nat} (hk : k < dsP.length) {env' : Env}
    (henv' : env' = (ConLeche.streamEnv (dsP.take k) (allowAxioms := allow)).pushDelta (declConstants dsP[k] allow)
      (declTables dsP[k]))
    (hndD : ((declConstants dsP[k] allow).map (·.name)).Nodup)
    (hfr : ∀ c ∈ declConstants dsP[k] allow, (ConLeche.streamEnv (dsP.take k) (allowAxioms := allow)).find? c.name = none)
    (hnd : ((ConLeche.Cached.recsConsts allow (dsP.take k)).map (·.name)).Nodup) :
    ConLeche.streamEnv (dsP.take (k + 1)) (allowAxioms := allow) = env' ∧
      ((ConLeche.Cached.recsConsts allow (dsP.take (k + 1))).map (·.name)).Nodup := by
  have hsplit := take_succ_eq hk
  refine ⟨?_, ?_⟩
  · rw [henv', hsplit]
    show List.foldl _ _ _ = _
    rw [List.foldl_append]
    rfl
  · rw [hsplit, ConLeche.Cached.recsConsts_snoc, List.map_append, List.nodup_append]
    refine ⟨hnd, hndD, ?_⟩
    intro a ha b hb hab
    subst hab
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hb
    have hnone := hfr c hc
    have hcons : (ConLeche.streamEnv (dsP.take k) (allowAxioms := allow)).consts =
        (ConLeche.Cached.recsConsts allow (dsP.take k)).reverse := by
      simpa [Env.empty] using ConLeche.Cached.streamEnv_consts (dsP.take k) Env.empty
    obtain ⟨c', hc', hn⟩ := List.mem_map.mp ha
    unfold Env.find? at hnone
    rw [hcons] at hnone
    have := List.find?_eq_none.mp hnone c' (List.mem_reverse.mpr hc')
    simp [hn] at this

/-- con-leche: ConLeche/Kernel/CheckDecls.lean:53-61 CheckRun
con-leche: ConLeche/Verify/Cached/StreamIndex.lean:461 jobs_run_from — **the run from `start` to
`k`**: the environment of the first `k` records well formed, their names distinct, and the records
from `start` on an accepting run between the two environments. -/
@[expose] def RunTo (cfg : CheckConfig) (pinsP : List NatOpPinSet) (S : Option ConLeche.Solution)
    (dsP : List Declaration) (start k : Nat) : Prop :=
  EnvWF (streamEnv (dsP.take k) (allowAxioms := cfg.installs S)) ∧
    ((ConLeche.Cached.recsConsts (cfg.installs S) (dsP.take k)).map (·.name)).Nodup ∧
    CheckRun cfg pinsP S ((dsP.take k).drop start)
      (streamEnv (dsP.take start) (allowAxioms := cfg.installs S))
      (streamEnv (dsP.take k) (allowAxioms := cfg.installs S))

/-- con-leche: ConLeche/Verify/Cached/StreamIndex.lean:461 jobs_run_from — the empty run at
`start`. -/
theorem RunTo.start {dsP : List Declaration} {start : Nat}
    (hwf : EnvWF (streamEnv (dsP.take start) (allowAxioms := cfg.installs S)))
    (hnd : ((ConLeche.Cached.recsConsts (cfg.installs S) (dsP.take start)).map (·.name)).Nodup) :
    RunTo cfg pinsP S dsP start start := by
  refine ⟨hwf, hnd, ?_⟩
  rw [List.drop_eq_nil_of_le (by rw [List.length_take]; exact Nat.min_le_left _ _)]
  exact .nil _

/-- con-leche: ConLeche/Verify/Cached/StreamIndex.lean:461 jobs_run_from — the empty run at the
first record. -/
theorem RunTo.zero (dsP : List Declaration) : RunTo cfg pinsP S dsP 0 0 := by
  have h0 : (ConLeche.Cached.recsConsts (cfg.installs S) ([] : List Declaration)).length = 0 := by
    have := (ConLeche.Cached.buildIndex_spec (allow := cfg.installs S) (#[] : Array Declaration)).next
    simpa [ConLeche.Cached.buildIndex] using this.symm
  refine .start (by rw [List.take_zero]; exact ConLeche.Semantics.EnvWF.empty) ?_
  rw [List.take_zero, List.eq_nil_of_length_eq_zero h0]
  exact List.nodup_nil

/-- con-leche: none — two accepting runs, one after the other. -/
theorem _root_.ConLeche.CheckRun.append {ds ds' : List Declaration} {E E₁ E₂ : Env}
    (h : CheckRun cfg pinsP S ds E E₁) (h' : CheckRun cfg pinsP S ds' E₁ E₂) :
    CheckRun cfg pinsP S (ds ++ ds') E E₂ := by
  induction h with
  | nil => exact h'
  | cons hd _ ih => exact .cons hd (ih h')

/-- con-leche: ConLeche/Verify/Cached/StreamIndex.lean:461 jobs_run_from — **the step**: record `k`
(at or past `start`) accepted at the environment of those before it extends the run. -/
theorem RunTo.step (hv : cfg.mode = .verified) {dsP : List Declaration} {start k : Nat}
    (hs : start ≤ k) (hk : k < dsP.length) (h : RunTo cfg pinsP S dsP start k) {env' : Env}
    (hd : checkRecord cfg pinsP S (streamEnv (dsP.take k) (allowAxioms := cfg.installs S)) dsP[k] =
      .ok env') : RunTo cfg pinsP S dsP start (k + 1) := by
  obtain ⟨hwf, hnd, hrun⟩ := h
  obtain ⟨henv', hndD, hfr⟩ := checkRecord_pushes hv hd
  obtain ⟨hstream, hnd'⟩ := prefix_step hk henv' hndD hfr hnd
  refine ⟨hstream ▸ checkRecord_envWF hv hwf hd, hnd', ?_⟩
  have hdrop : (dsP.take (k + 1)).drop start = (dsP.take k).drop start ++ [dsP[k]] := by
    rw [take_succ_eq hk, List.drop_append_of_le_length (by simp; omega)]
  rw [hdrop, hstream]
  exact hrun.append (.cons hd (.nil _))

/-! ## One job -/

/-- con-leche: ConLeche/Verify/Cached/StreamIndex.lean:461 jobs_run_from — **the invariant at a
view**: at a position whose prefix's environment is well formed with distinct names, any state whose store
persistently extends the driver's, with caches sound at the prefix's environment and the driver's
pins, holds `FoldOK` at the view of that position. -/
theorem view_foldOK
    {dsP : List Declaration} {I : IStreamIndex} {s₁ s : AState}
    {k : Nat} (hpinsOK : PinsOK s₁) (hpersPins : PersPins s₁)
    (hI : IndexDenotes s₁.store I (ConLeche.Cached.buildIndex allow dsP.toArray))
    (hpI : PersIFBase I.base) (hk : k ≤ dsP.length)
    (hwf : ConLeche.EnvWF (ConLeche.streamEnv (dsP.take k) (allowAxioms := allow)))
    (hnd : ((ConLeche.Cached.recsConsts allow (dsP.take k)).map (·.name)).Nodup)
    (hlim : s₁.pins.maxNatSize = lim) (hst : StateOK s) (hx : PExt s₁.store s.store)
    (hc : CacheOK lim (ConLeche.streamEnv (dsP.take k) (allowAxioms := allow)) s) (hp : s.pins = s₁.pins) :
    FoldOK lim (ConLeche.streamEnv (dsP.take k) (allowAxioms := allow)) (I.view k) s := by
  have hIj := hI.pmono hpI hx
  have hspec : ConLeche.Cached.IndexSpec allow (dsP.take k ++ dsP.drop k)
      (ConLeche.Cached.buildIndex allow dsP.toArray) := by
    rw [List.take_append_drop]
    simpa using ConLeche.Cached.buildIndex_spec dsP.toArray
  have hlen : (dsP.take k).length = k := by simp; omega
  obtain ⟨hienv, hgate⟩ := view_ok hst hIj hspec hnd
  rw [hlen] at hienv hgate
  exact
    { check := ⟨hst, hc, hpinsOK.pmono hpersPins hx hp, hienv, hp ▸ hlim⟩
      envWF := hwf
      tblShape := fun t ht => by simp [IStreamIndex.view] at ht
      persPins := hpersPins.mono hp
      coh := ⟨fun _ => rfl, fun _ => rfl⟩
      gate := hgate }


/-- con-leche: ConLeche/Cached/StreamIndex.lean:95-104 recordJob — **one job, from a worker's
state**: at a position there is a run to, record `k`'s job accepting, with a solution or none, leaves
a worker's state and is the specification's step at the environment of the records before it. -/
theorem job_spec
    {pins : List INatOpPinSet} {ds : Array IDeclaration} {dsP : List Declaration} {I : IStreamIndex}
    {s₁ w w' : AState} {start k : Nat}
    (hrec : RecordSpec cfg pins pinsP J S) (hpp : PersPinSets pins)
    (hpinsOK : PinsOK s₁) (hpersPins : PersPins s₁) (hpins : PinsDenote s₁.store pins pinsP)
    (hlim : s₁.pins.maxNatSize = cfg.maxNatSize) (hal : s₁.pins.allowAxioms = cfg.installs S)
    (hsol : SolRel s₁.store J S) (hpd : ∀ x ∈ ds.toList, PersDecl x)
    (hI : IndexDenotes s₁.store I (ConLeche.Cached.buildIndex (cfg.installs S) dsP.toArray))
    (hpI : PersIFBase I.base)
    (hw : WorkerOK s₁ w) (hk : k < ds.size) (hk' : k < dsP.length)
    (hdk : Frontend.denoteDecl s₁.store ds[k] = some dsP[k])
    (hP : RunTo cfg pinsP S dsP start k)
    (hjob : recordJob .verified pins J I k ds[k] w = .ok ((), w')) :
    WorkerOK s₁ w' ∧ ∃ env' : Env,
      checkRecord cfg pinsP S (streamEnv (dsP.take k) (allowAxioms := cfg.installs S)) dsP[k] =
        .ok env' := by
  -- the bracket
  simp only [recordJob, Bind.bind, StateT.bind, Except.bind] at hjob
  have henter : enterScratch w =
      .ok ((), AState.mk w.store.enableScratch Memos.empty w.caches w.pins) := rfl
  generalize hsj : AState.mk w.store.enableScratch Memos.empty w.caches w.pins = sj at henter
  rw [henter] at hjob
  simp only at hjob
  cases hrc : recordCheck .verified pins J I k ds[k] sj with
  | error e => rw [hrc] at hjob; exact nomatch hjob
  | ok r =>
    obtain ⟨u, s'⟩ := r
    rw [hrc] at hjob
    simp only at hjob
    have hdrop : dropScratch s' =
        .ok ((), AState.mk s'.store.dropScratch s'.memos Caches.empty s'.pins) := rfl
    rw [hdrop] at hjob
    simp only [Except.ok.injEq, Prod.mk.injEq] at hjob
    obtain ⟨-, rfl⟩ := hjob
    -- the invariant at the view
    have hxj : PExt s₁.store sj.store := by
      rw [← hsj]; exact hw.pext.trans (PExt.enterScratch hw.state.wf)
    have hstj : StateOK sj := by rw [← hsj]; exact ⟨EStore.enableScratch_wf hw.state.wf⟩
    have hpj : sj.pins = s₁.pins := by rw [← hsj]; exact hw.pins
    have hcj : sj.caches = Caches.empty := by rw [← hsj]; exact hw.caches
    have hok := view_foldOK hpinsOK hpersPins hI hpI (Nat.le_of_lt hk') hP.1 hP.2.1 hlim hstj hxj
      (CacheOK.of_empty hcj) hpj
    have hpinsj := PinsDenote.pmono hxj pins pinsP hpp hpins
    have hdj := denoteDecl_pext hxj (hpd _ (Array.getElem_mem_toList hk)) hdk
    obtain ⟨hst', hx', hp', env', hF⟩ := hrec hok (hpj ▸ hal) hpinsj hdj (hsol.at hstj hxj)
      (by cases u; exact hrc)
    refine ⟨{ state := ⟨EStore.dropScratch_wf hst'.wf⟩
              pext := (hxj.trans (PExt.of_ext hx')).trans (PExt.dropScratch hst'.wf)
              caches := rfl
              pins := hp'.trans hpj }, env', hF⟩

/-! ## A worker's list

The fold over a worker's claims, abstracted: a worker's state `σ` (the arena state, and on an
`--olean` run the value cache beside it) with its invariant `Inv`, a step `Run k σ σ'` (job `k` accepted from `σ`, ending in
`σ'`), and a list of claims run in order (`JobChain`).  `pooled_run` holds for any such step whose
accept is the specification's step at its position (`JobSpecAt`); the stream's step is `recordJob`
(`job_spec`), an `--olean` run's is `Arena/OleanJobs.lean`'s `oleanJobJ`. -/

/-- con-leche: ConLeche/Frontend/CheckerIO.lean:461-484 parWorker — a worker's claims, run in
order from `σ`, every step accepted. -/
inductive JobChain {σ : Type} (Run : Nat → σ → σ → Prop) : σ → List Nat → Prop
  | nil (w : σ) : JobChain Run w []
  | cons {t : Nat} {w w' : σ} {l : List Nat} : Run t w w' → JobChain Run w' l →
      JobChain Run w (t :: l)

/-- con-leche: ConLeche/Verify/Cached/StreamIndex.lean:461 jobs_run_from — **what a step must give**:
from a worker's state, at a position there is a run to, an accepted job leaves a worker's state and
is the specification's step at the environment of the records before it. -/
@[expose] def JobSpecAt {σ : Type} (Inv : σ → Prop) (Run : Nat → σ → σ → Prop)
    (cfg : CheckConfig) (pinsP : List NatOpPinSet) (S : Option ConLeche.Solution)
    (dsP : List Declaration) : Prop :=
  ∀ {start k : Nat} {w w' : σ} (hk : k < dsP.length), Inv w → RunTo cfg pinsP S dsP start k →
    Run k w w' → Inv w' ∧ ∃ env' : Env,
      checkRecord cfg pinsP S (streamEnv (dsP.take k) (allowAxioms := cfg.installs S))
        (dsP[k]'hk) = .ok env'

/-- con-leche: ConLeche/Frontend/CheckerIO.lean:461-484 parWorker — **a worker reaches each of
its jobs from a worker's state**, at a prefix predicate `P`: provided every position below the
job's satisfies `P`, every job it ran before is one (the claims increase). -/
theorem worker_reachesP {σ : Type} {Inv : σ → Prop} {Run : Nat → σ → σ → Prop}
    {P : Nat → Prop} (hspec : ∀ {k : Nat} {w w' : σ}, Inv w → P k → Run k w w' → Inv w')
    {k : Nat} (hbelow : ∀ t < k, P t) :
    ∀ (l : List Nat) (w : σ), Inv w → l.Pairwise (· < ·) → k ∈ l →
      JobChain Run w l → ∃ wk wk', Inv wk ∧ Run k wk wk' := by
  intro l
  induction l with
  | nil => intro _ _ _ hm; exact absurd hm (by simp)
  | cons t rest ih =>
    intro w hw hpw hm hc
    cases hc with
    | cons hr hrest =>
      rcases List.mem_cons.mp hm with rfl | hm'
      · exact ⟨w, _, hw, hr⟩
      · have hlt : t < k := (List.pairwise_cons.mp hpw).1 k hm'
        exact ih _ (hspec hw (hbelow t hlt) hr) (List.pairwise_cons.mp hpw).2 hm' hrest

/-! ## The pool -/

/-- con-leche: ConLeche/Verify/Cached/StreamIndex.lean:527 checkDecls_of_jobs — **the pool at a
prefix predicate `P`**: job lists covering the positions below `N`, each increasing, each run
from a worker's state by a step whose accept at a position satisfying `P` extends it, give `P`
at every position up to `N`. -/
theorem pooled_foldP {σ : Type} {Inv : σ → Prop} {Run : Nat → σ → σ → Prop} {N : Nat}
    {P : Nat → Prop} (h0 : P 0)
    (hspec : ∀ {k : Nat} {w w' : σ}, k < N → Inv w → P k → Run k w w' → Inv w' ∧ P (k + 1))
    (hrange : ∀ {t : Nat} {w w' : σ}, Run t w w' → t < N) (parts : List (List Nat))
    (hcov : ∀ t < N, ∃ w ∈ parts, t ∈ w) (hinc : ∀ w ∈ parts, w.Pairwise (· < ·))
    (hacc : ∀ w ∈ parts, ∃ w₀, Inv w₀ ∧ JobChain Run w₀ w) : P N := by
  have hinv : ∀ {k : Nat} {w w' : σ}, Inv w → P k → Run k w w' → Inv w' :=
    fun hw hP hr => (hspec (hrange hr) hw hP hr).1
  have main : ∀ k, k ≤ N → ∀ t ≤ k, P t := by
    intro k
    induction k with
    | zero => intro _ t ht; obtain rfl : t = 0 := by omega
              exact h0
    | succ k ih =>
      intro hk t ht
      rcases Nat.lt_or_ge t (k + 1) with htk | htk
      · exact ih (by omega) t (by omega)
      obtain rfl : t = k + 1 := by omega
      have hks : k < N := by omega
      obtain ⟨wl, hwl, hkw⟩ := hcov k hks
      obtain ⟨w₀, hw₀, hch⟩ := hacc wl hwl
      obtain ⟨wk, wk', hwk, hrun⟩ := worker_reachesP (Inv := Inv) (Run := Run) (P := P) hinv
        (fun t ht => ih (by omega) t (by omega)) wl w₀ hw₀ (hinc wl hwl) hkw hch
      exact (hspec hks hwk (ih (by omega) k (Nat.le_refl _)) hrun).2
  exact main N (Nat.le_refl _) N (Nat.le_refl _)

/-- con-leche: ConLeche/Verify/Driver/Oleans.lean:410 checkOleansG_jobs — **the pool at a prefix
predicate, each position's job run**: `pooled_foldP`, and every position below `N` is the job of
a step from a worker's state (`Inv`), which is where a job's own facts (`ValueFact`) come from. -/
theorem pooled_foldP_reach {σ : Type} {Inv : σ → Prop} {Run : Nat → σ → σ → Prop} {N : Nat}
    {P : Nat → Prop} (h0 : P 0)
    (hspec : ∀ {k : Nat} {w w' : σ}, k < N → Inv w → P k → Run k w w' → Inv w' ∧ P (k + 1))
    (hrange : ∀ {t : Nat} {w w' : σ}, Run t w w' → t < N) (parts : List (List Nat))
    (hcov : ∀ t < N, ∃ w ∈ parts, t ∈ w) (hinc : ∀ w ∈ parts, w.Pairwise (· < ·))
    (hacc : ∀ w ∈ parts, ∃ w₀, Inv w₀ ∧ JobChain Run w₀ w) :
    P N ∧ ∀ k < N, ∃ wk wk', Inv wk ∧ Run k wk wk' := by
  have h := pooled_foldP (Inv := Inv) (Run := Run) (N := N)
    (P := fun t => P t ∧ ∀ k < t, ∃ wk wk', Inv wk ∧ Run k wk wk')
    ⟨h0, fun _ hk => absurd hk (Nat.not_lt_zero _)⟩
    (fun {k} {w} {w'} hk hw hP hr => by
      obtain ⟨hw', hP'⟩ := hspec hk hw hP.1 hr
      refine ⟨hw', hP', fun j hj => ?_⟩
      rcases Nat.lt_or_ge j k with hj' | hj'
      · exact hP.2 j hj'
      · obtain rfl : j = k := by omega
        exact ⟨w, w', hw, hr⟩)
    hrange parts hcov hinc hacc
  exact h

/-- con-leche: ConLeche/Frontend/CheckerIO.lean:461-484 parWorker — a worker's chain of jobs at or
past `start`, renumbered from `start`. -/
theorem jobChain_shift {σ : Type} {Run : Nat → σ → σ → Prop} {start : Nat} :
    ∀ (l : List Nat) (w : σ), (∀ t ∈ l, start ≤ t) → JobChain Run w l →
      JobChain (fun j => Run (start + j)) w (l.map (· - start))
  | [], w, _, _ => .nil w
  | t :: l, w, hl, .cons hr hrest => by
    have ht : start + (t - start) = t := by have := hl t (List.mem_cons_self ..); omega
    exact .cons (by rw [ht]; exact hr)
      (jobChain_shift l _ (fun u hu => hl u (List.mem_cons_of_mem _ hu)) hrest)

/-- con-leche: ConLeche/Frontend/CheckerIO.lean:461-484 parWorker — claims at or past `start`,
increasing, stay increasing renumbered. -/
theorem pairwise_shift {start : Nat} :
    ∀ (l : List Nat), (∀ t ∈ l, start ≤ t) → l.Pairwise (· < ·) →
      (l.map (· - start)).Pairwise (· < ·)
  | [], _, _ => .nil
  | t :: l, hl, hp => by
    rw [List.pairwise_cons] at hp
    refine List.pairwise_cons.mpr ⟨fun b hb => ?_, pairwise_shift l
      (fun u hu => hl u (List.mem_cons_of_mem _ hu)) hp.2⟩
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hb
    have h1 := hp.1 u hu
    have h2 := hl u (List.mem_cons_of_mem _ hu)
    have h3 := hl t (List.mem_cons_self ..)
    show t - start < u - start
    omega

/-- con-leche: ConLeche/Verify/Cached/StreamIndex.lean:527 checkDecls_of_jobs — **every job from
`start` on passing is a run of the specification**: job lists covering the positions from `start` on,
each increasing, each run from a worker's state by a step whose accept is the specification's step at
its position.  And each of these positions is the job of a step from a worker's state, which is where
a job's own facts (`ValueFact`) come from. -/
theorem pooled_run {σ : Type} {Inv : σ → Prop} {Run : Nat → σ → σ → Prop}
    (hv : cfg.mode = .verified) {dsP : List Declaration} {start : Nat} (hsl : start ≤ dsP.length)
    (hspec : JobSpecAt Inv Run cfg pinsP S dsP) (hrange : ∀ {t w w'}, Run t w w' → t < dsP.length)
    (h0 : RunTo cfg pinsP S dsP start start) (parts : List (List Nat))
    (hcov : ∀ t, start ≤ t → t < dsP.length → ∃ w ∈ parts, t ∈ w)
    (hrng : ∀ w ∈ parts, ∀ t ∈ w, start ≤ t) (hinc : ∀ w ∈ parts, w.Pairwise (· < ·))
    (hacc : ∀ w ∈ parts, ∃ w₀, Inv w₀ ∧ JobChain Run w₀ w) :
    CheckRun cfg pinsP S (dsP.drop start)
      (streamEnv (dsP.take start) (allowAxioms := cfg.installs S))
      (streamEnv dsP (allowAxioms := cfg.installs S)) ∧
      ∀ t, start ≤ t → t < dsP.length → ∃ wk wk', Inv wk ∧ Run t wk wk' := by
  obtain ⟨⟨-, -, hrun⟩, hreach⟩ := pooled_foldP_reach (Inv := Inv) (Run := fun j => Run (start + j))
    (N := dsP.length - start) (P := fun j => RunTo cfg pinsP S dsP start (start + j))
    (by simpa using h0)
    (fun {j} {w} {w'} hj hw hP hr => by
      have hk : start + j < dsP.length := by omega
      obtain ⟨hw', env', hd⟩ := hspec hk hw hP hr
      exact ⟨hw', by
        rw [show start + (j + 1) = start + j + 1 by omega]
        exact hP.step hv (by omega) hk hd⟩)
    (fun {t} {w} {w'} hr => by have := hrange hr; omega)
    (parts.map (·.map (· - start)))
    (fun j hj => by
      obtain ⟨wl, hwl, hm⟩ := hcov (start + j) (by omega) (by omega)
      exact ⟨_, List.mem_map_of_mem hwl, List.mem_map.mpr ⟨start + j, hm, by omega⟩⟩)
    (fun wl hwl => by
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hwl
      exact pairwise_shift w (hrng w hw) (hinc w hw))
    (fun wl hwl => by
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hwl
      obtain ⟨w₀, hw₀, hc⟩ := hacc w hw
      exact ⟨w₀, hw₀, jobChain_shift w _ (hrng w hw) hc⟩)
  rw [show start + (dsP.length - start) = dsP.length by omega, List.take_length] at hrun
  refine ⟨hrun, fun t hs ht => ?_⟩
  obtain ⟨wk, wk', hwk, hr⟩ := hreach (t - start) (by omega)
  rw [show start + (t - start) = t by omega] at hr
  exact ⟨wk, wk', hwk, hr⟩

/-! ## The stream's jobs -/

/-- con-leche: ConLeche/Cached/StreamIndex.lean:95-104 recordJob — the stream's step: record
`k`'s job, at a position of the records. -/
@[expose] def RecordRun (pins : List INatOpPinSet) (J : Option ISolution) (I : IStreamIndex)
    (ds : Array IDeclaration) (k : Nat) (w w' : AState) : Prop :=
  ∃ hk : k < ds.size, recordJob .verified pins J I k ds[k] w = .ok ((), w')

/-- con-leche: ConLeche/Frontend/CheckerIO.lean:461-484 parWorker — a worker's accepted list
is a chain of record jobs. -/
theorem checkJobList_chain {pins : List INatOpPinSet} {J : Option ISolution} {I : IStreamIndex}
    {ds : Array IDeclaration} :
    ∀ (l : List Nat) (w w'' : AState),
      checkJobList .verified pins J I ds l w = .ok (.ok (), w'') →
      JobChain (RecordRun pins J I ds) w l := by
  intro l
  induction l with
  | nil => intro w _ _; exact .nil w
  | cons t rest ih =>
    intro w w'' hl
    simp only [checkJobList] at hl
    cases hr : runJob .verified pins J I ds t w with
    | error e => rw [hr] at hl; exact nomatch hl
    | ok r =>
      obtain ⟨res, w₁⟩ := r
      rw [hr] at hl
      cases res with
      | error e => simp at hl
      | ok u =>
        simp only at hl
        unfold runJob at hr
        cases hdt : ds[t]? with
        | none => rw [hdt] at hr; simp at hr
        | some dt =>
          rw [hdt] at hr
          simp only at hr
          cases hj : recordJob .verified pins J I t dt w with
          | error e => rw [hj] at hr; simp at hr
          | ok q =>
            obtain ⟨u', w₁'⟩ := q
            rw [hj] at hr
            simp only [Except.ok.injEq, Prod.mk.injEq] at hr
            obtain ⟨-, rfl⟩ := hr
            obtain ⟨ht, rfl⟩ := Array.getElem?_eq_some_iff.mp hdt
            exact .cons ⟨ht, by cases u'; exact hj⟩ (ih _ w'' hl)

end ConRon.Bridge
