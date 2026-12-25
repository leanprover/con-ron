/-
# `ConRon.Bridge.Checker.Pooled` — every job passing is con-leche's fold accepting

The twin's check phase (`Arena/Pooled.lean`'s `PooledAccepts`): the stream's index built, then
job lists, one per worker, covering every position, each strictly increasing, each accepted by
`checkJobList` from the driver's state's worker.  A job is a record's check at the index's view
of its position (`recordJob`), from an empty scratch tier and fresh memos.

`pooled_fold`: if the index denotes con-leche's index of the denoted stream, every job passing
is an accept of con-leche's pure fold `checkDeclsPure`.  This is con-leche's
`checkDecls_of_jobs` (`ConLeche/Verify/Cached/StreamIndex.lean`) with the store threaded:

* **Induction in fold order.**  At position `k` the prefix's fold has accepted with the
  environment the records denote (`streamEnv`, con-leche's `checkDecl` pushes what the record says:
  `KernelPushes`), so the names so far are distinct (`KernelPushes`' freshness) and the view of
  `k` is that environment (`view_ok`).  The accepted prefix's environment is well formed by
  con-leche's model-free `foldlM_checkDecl_envWF` (`ConLeche/Semantics/DeclWF.lean`, the fold
  under `checkDecls_envWF`).  Then job `k`'s accept is the fold's step (`RecordSpec`).
* **A worker's state.**  A job runs from the state its worker reached through the jobs it ran
  before.  Their specifications need the fold up to THEIR positions, and a worker's jobs increase,
  so those positions are below `k` and the induction already has them (`worker_reachesP`).  Each job
  leaves the store a persistent extension of the driver's, the caches flushed and the pins as they
  were (`WorkerOK`), whatever its environment was: a job's own pushes go with its scratch tier.

The per-record facts are hypotheses here, discharged in `Bridge/Checker/Pool.lean`:
`RecordSpec` (the per-declaration bridge `Arena.checkDecl_bridge` and the `And` pin's frame) and
`KernelPushes` (con-leche's `checkDecl_pushes`/`checkDecl_fresh`, `Verify/Cached/PureRun.lean`).  Nothing here unfolds a check.
-/
module

public import ConRon.Bridge.Checker.StreamIndex
public import ConRon.Bridge.Checker.Decl
public import ConRon.Arena.Pooled
import ConLeche.Semantics.DeclWF
import ConLeche.Verify.CheckDeclInv
import ConRon.Bridge.Specs
import ConLeche.Verify.Cached.BridgeCS4

public section

namespace ConRon.Bridge

set_option autoImplicit false

open ConLeche ConRon.Arena


variable {allow : Bool}

variable {lim : Nat}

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

/-! ## The per-record facts this module takes -/

/-- con-leche: ConLeche/Cached/StreamIndex.lean:95-104 recordJob — **a record's check at a view,
bridged**: from the invariant at the view, the record's check (the `And` pin, then `checkDecl`)
accepting leaves the store invariant, an append and the pins, and con-leche's pure `checkDecl`
accepts the denoted record at the environment the view stands for.  `Bridge/Checker/Pool.lean`
proves it from `Arena.checkDecl_bridge`. -/
@[expose] def RecordSpec (allow : Bool) (pins : List INatOpPinSet) (pinsP : List NatOpPinSet) : Prop :=
  ∀ {env : Env} {I : IStreamIndex} {k : Nat} {pd : IDeclaration} {d : Declaration}
    {s s' : AState},
    FoldOK lim env (I.view k) s → s.pins.allowAxioms = allow → PinsDenote s.store pins pinsP →
    Frontend.denoteDecl s.store pd = some d →
    recordCheck .verified pins none I k pd s = .ok ((), s') →
    StateOK s' ∧ Ext s.store s'.store ∧ s'.pins = s.pins ∧
      ∃ env',
        ConLeche.checkDecl (.verified lim) (ConLeche.pureOps (.verified lim)) allow pinsP env d = .ok env'

/-- con-leche: ConLeche/Verify/Cached/DeclPushes.lean:710 checkDeclStepC_pushes
con-leche: ConLeche/Verify/Cached/PushChain.lean:48 PushChain — **an accepted step pushes what
the record says, at fresh names**, for con-leche's pure `checkDecl`.  con-leche's `checkDecl_pushes`/`checkDecl_fresh`
proves it. -/
@[expose] def KernelPushes (allow : Bool) (pinsP : List NatOpPinSet) : Prop :=
  ∀ {env env' : Env} {d : Declaration},
    ConLeche.checkDecl (.verified lim) (ConLeche.pureOps (.verified lim)) allow pinsP env d = .ok env' →
    env' = env.pushDelta (declConstants d allow) (declTables d) ∧
      ((declConstants d allow).map (·.name)).Nodup ∧ ∀ c ∈ declConstants d allow, env.find? c.name = none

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

/-! ## The fold's prefix -/

/-- con-leche: ConLeche/Verify/Cached/StreamIndex.lean:461 jobs_run_from — **the prefix of length `k`
accepted**: con-leche's pure fold accepts it, with the environment its records denote. -/
@[expose] def PrefixOK (allow : Bool) (pinsP : List NatOpPinSet) (dsP : List Declaration) (k : Nat) : Prop :=
    (dsP.take k).foldlM (ConLeche.checkDecl (.verified lim) (ConLeche.pureOps (.verified lim)) allow pinsP)
      Env.empty = .ok (ConLeche.streamEnv (dsP.take k) (allowAxioms := allow))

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

/-- con-leche: ConLeche/Verify/Cached/StreamIndex.lean:461 jobs_run_from — **the step**: the prefix of
length `k` accepted and the record at `k` accepted at its environment give the prefix of length
`k + 1`, and the names so far stay distinct. -/
theorem PrefixOK.step {pinsP : List NatOpPinSet} {dsP : List Declaration} {k : Nat}
    (hpush : KernelPushes allow pinsP) (hk : k < dsP.length) (hP : PrefixOK allow pinsP dsP k)
    {env' : Env}
    (hd : ConLeche.checkDecl (.verified lim) (ConLeche.pureOps (.verified lim)) allow pinsP
      (ConLeche.streamEnv (dsP.take k) (allowAxioms := allow)) dsP[k] = .ok env')
    (hnd : ((ConLeche.Cached.recsConsts allow (dsP.take k)).map (·.name)).Nodup) :
    PrefixOK allow pinsP dsP (k + 1) ∧
      ((ConLeche.Cached.recsConsts allow (dsP.take (k + 1))).map (·.name)).Nodup := by
  obtain ⟨henv', hndD, hfr⟩ := hpush hd
  obtain ⟨hstream, hnd'⟩ := prefix_step hk henv' hndD hfr hnd
  have hsplit := take_succ_eq hk
  refine ⟨?_, hnd'⟩
  unfold PrefixOK at hP ⊢
  rw [hsplit, List.foldlM_append, hP]
  simp only [List.foldlM, Bind.bind, Except.bind]
  rw [hd, ← hstream, hsplit]
  rfl

/-- con-leche: ConLeche/Semantics/DeclWF.lean:306 foldlM_checkDecl_envWF — an accepted prefix's
environment is well formed. -/
theorem PrefixOK.envWF {pinsP : List NatOpPinSet} {dsP : List Declaration} {k : Nat}
    (hP : PrefixOK allow pinsP dsP k) : ConLeche.EnvWF (ConLeche.streamEnv (dsP.take k) (allowAxioms := allow)) := by
  exact ConLeche.Semantics.foldlM_checkDecl_envWF (pins := pinsP) (dsP.take k)
    ConLeche.Semantics.EnvWF.empty hP

/-! ## One job -/

/-- con-leche: ConLeche/Verify/Cached/StreamIndex.lean:461 jobs_run_from — **the invariant at a
view**: at a position whose prefix's environment is well formed with distinct names, any state whose store
persistently extends the driver's, with caches sound at the prefix's environment and the driver's
pins, holds `FoldOK` at the view of that position. -/
theorem view_foldOK
    {dsP : List Declaration} {I : IStreamIndex} {s₁ s : AState}
    {k : Nat} (hpinsOK : PinsOK s₁) (hpersPins : PersPins s₁)
    (hI : IndexDenotes s₁.store I (ConLeche.Cached.buildIndex allow dsP.toArray))
    (hpI : PersIFBase I.base) (hk : k < dsP.length)
    (hwf : ConLeche.EnvWF (ConLeche.streamEnv (dsP.take k) (allowAxioms := allow)))
    (hnd : ((ConLeche.Cached.recsConsts allow (dsP.take k)).map (·.name)).Nodup)
    (hst : StateOK s) (hx : PExt s₁.store s.store)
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
    { check := ⟨hst, hc, hpinsOK.pmono hpersPins hx hp, hienv⟩
      envWF := hwf
      tblShape := fun t ht => by simp [IStreamIndex.view] at ht
      persPins := hpersPins.mono hp
      coh := ⟨fun _ => rfl, fun _ => rfl⟩
      gate := hgate }


/-- con-leche: ConLeche/Cached/StreamIndex.lean:95-104 recordJob — **one job, from a worker's
state**: at a position whose prefix's environment is well formed with distinct names, record
`k`'s job accepting leaves a worker's state and con-leche's `checkDecl` accepting the record at the
prefix's environment. -/
theorem job_spec
    {pins : List INatOpPinSet} {pinsP : List NatOpPinSet}
    {ds : Array IDeclaration} {dsP : List Declaration} {I : IStreamIndex} {s₁ w w' : AState}
    {k : Nat}
    (hrec : RecordSpec allow pins pinsP) (hpp : PersPinSets pins)
    (hpinsOK : PinsOK s₁) (hpersPins : PersPins s₁) (hpins : PinsDenote s₁.store pins pinsP)
    (hpd : ∀ x ∈ ds.toList, PersDecl x)
    (hI : IndexDenotes s₁.store I (ConLeche.Cached.buildIndex allow dsP.toArray))
    (hpI : PersIFBase I.base)
    (hal : s₁.pins.allowAxioms = allow)
    (hw : WorkerOK s₁ w) (hk : k < ds.size) (hk' : k < dsP.length)
    (hdk : Frontend.denoteDecl s₁.store ds[k] = some dsP[k])
    (hwf : ConLeche.EnvWF (ConLeche.streamEnv (dsP.take k) (allowAxioms := allow)))
    (hnd : ((ConLeche.Cached.recsConsts allow (dsP.take k)).map (·.name)).Nodup)
    (hjob : recordJob .verified pins none I k ds[k] w = .ok ((), w')) :
    WorkerOK s₁ w' ∧ ∃ env' : Env,
      ConLeche.checkDecl (.verified lim) (ConLeche.pureOps (.verified lim)) allow pinsP
        (ConLeche.streamEnv (dsP.take k) (allowAxioms := allow)) dsP[k] = .ok env' := by
  -- the bracket
  simp only [recordJob, Bind.bind, StateT.bind, Except.bind] at hjob
  have henter : enterScratch w =
      .ok ((), AState.mk w.store.enableScratch Memos.empty w.caches w.pins) := rfl
  generalize hsj : AState.mk w.store.enableScratch Memos.empty w.caches w.pins = sj at henter
  rw [henter] at hjob
  simp only at hjob
  cases hrc : recordCheck .verified pins none I k ds[k] sj with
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
    have hok := view_foldOK hpinsOK hpersPins hI hpI hk' hwf hnd hstj hxj
      (CacheOK.of_empty hcj) hpj
    have hpinsj := PinsDenote.pmono hxj pins pinsP hpp hpins
    have hdj := denoteDecl_pext hxj (hpd _ (Array.getElem_mem_toList hk)) hdk
    obtain ⟨hst', hx', hp', env', hF⟩ := hrec hok (hpj ▸ hal) hpinsj hdj (by cases u; exact hrc)
    refine ⟨{ state := ⟨EStore.dropScratch_wf hst'.wf⟩
              pext := (hxj.trans (PExt.of_ext hx')).trans (PExt.dropScratch hst'.wf)
              caches := rfl
              pins := hp'.trans hpj }, env', hF⟩

/-! ## A worker's list

The fold over a worker's claims, abstracted: a worker's state `σ` (the arena state, and on an
`--olean` run the value cache beside it) with its invariant `Inv`, a step `Run k σ σ'` (job `k` accepted from `σ`, ending in
`σ'`), and a list of claims run in order (`JobChain`).  `pooled_fold` holds for any such step whose
accept is the fold's step at its position (`JobSpecAt`); the stream's step is `recordJob`
(`job_spec`), an `--olean` run's is `Arena/OleanJobs.lean`'s `oleanJob`. -/

/-- con-leche: ConLeche/Frontend/CheckerIO.lean:461-484 parWorker — a worker's claims, run in
order from `σ`, every step accepted. -/
inductive JobChain {σ : Type} (Run : Nat → σ → σ → Prop) : σ → List Nat → Prop
  | nil (w : σ) : JobChain Run w []
  | cons {t : Nat} {w w' : σ} {l : List Nat} : Run t w w' → JobChain Run w' l →
      JobChain Run w (t :: l)

/-- con-leche: ConLeche/Verify/Cached/StreamIndex.lean:461 jobs_run_from — **what a step must give**:
from a worker's state, at a position whose prefix's environment is well formed with distinct
names, an accepted job leaves a worker's state and con-leche's `checkDecl` accepting the record at the
prefix's environment. -/
@[expose] def JobSpecAt {σ : Type} (Inv : σ → Prop) (Run : Nat → σ → σ → Prop)
    (allow : Bool) (pinsP : List NatOpPinSet) (dsP : List Declaration) : Prop :=
  ∀ {k : Nat} {w w' : σ} (hk : k < dsP.length), Inv w →
    ConLeche.EnvWF (ConLeche.streamEnv (dsP.take k) (allowAxioms := allow)) →
    ((ConLeche.Cached.recsConsts allow (dsP.take k)).map (·.name)).Nodup → Run k w w' →
    Inv w' ∧ ∃ env' : Env,
      ConLeche.checkDecl (.verified lim) (ConLeche.pureOps (.verified lim)) allow pinsP
        (ConLeche.streamEnv (dsP.take k) (allowAxioms := allow)) (dsP[k]'hk) = .ok env'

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

/-- con-leche: ConLeche/Verify/Cached/StreamIndex.lean:527 checkDecls_of_jobs — **every job
passing is an accept of con-leche's fold**, at the stream the records denote: job lists covering
the positions, each increasing, each run from a worker's state by a step whose accept is the
fold's step at its position (`pooled_foldP` at the accepted prefixes). -/
theorem pooled_fold {σ : Type} {Inv : σ → Prop} {Run : Nat → σ → σ → Prop}
    {pinsP : List NatOpPinSet} {dsP : List Declaration}
    (hspec : JobSpecAt Inv Run allow pinsP dsP) (hrange : ∀ {t w w'}, Run t w w' → t < dsP.length)
    (hpush : KernelPushes allow pinsP) (parts : List (List Nat))
    (hcov : ∀ t < dsP.length, ∃ w ∈ parts, t ∈ w)
    (hinc : ∀ w ∈ parts, w.Pairwise (· < ·))
    (hacc : ∀ w ∈ parts, ∃ w₀, Inv w₀ ∧ JobChain Run w₀ w) :
    ConLeche.checkDeclsPure (.verified lim) (ConLeche.pureOps (.verified lim)) allow pinsP dsP
      = .ok (ConLeche.streamEnv dsP (allowAxioms := allow)) := by
  have h0 : (ConLeche.Cached.recsConsts allow ([] : List Declaration)).length = 0 := by
    have := (ConLeche.Cached.buildIndex_spec (allow := allow) (#[] : Array Declaration)).next
    simpa [ConLeche.Cached.buildIndex] using this.symm
  obtain ⟨hF, -⟩ := pooled_foldP (Inv := Inv) (Run := Run) (N := dsP.length)
    (P := fun t => PrefixOK allow pinsP dsP t ∧
      ((ConLeche.Cached.recsConsts allow (dsP.take t)).map (·.name)).Nodup)
    ⟨rfl, by rw [List.take_zero, List.eq_nil_of_length_eq_zero h0]; exact List.nodup_nil⟩
    (fun hk hw hP hr => by
      obtain ⟨hw', env', hF⟩ := hspec hk hw hP.1.envWF hP.2 hr
      exact ⟨hw', PrefixOK.step hpush hk hP.1 hF hP.2⟩)
    hrange parts hcov hinc hacc
  unfold PrefixOK at hF
  rw [List.take_of_length_le (Nat.le_refl _)] at hF
  exact hF

/-! ## The stream's jobs -/

/-- con-leche: ConLeche/Cached/StreamIndex.lean:95-104 recordJob — the stream's step: record
`k`'s job, at a position of the records. -/
@[expose] def RecordRun (pins : List INatOpPinSet) (I : IStreamIndex) (ds : Array IDeclaration)
    (k : Nat) (w w' : AState) : Prop :=
  ∃ hk : k < ds.size, recordJob .verified pins none I k ds[k] w = .ok ((), w')

/-- con-leche: ConLeche/Frontend/CheckerIO.lean:461-484 parWorker — a worker's accepted list is
a chain of record jobs. -/
theorem checkJobList_chain {pins : List INatOpPinSet} {I : IStreamIndex}
    {ds : Array IDeclaration} :
    ∀ (l : List Nat) (w w'' : AState),
      checkJobList .verified pins none I ds l w = .ok (.ok (), w'') →
      JobChain (RecordRun pins I ds) w l := by
  intro l
  induction l with
  | nil => intro w _ _; exact .nil w
  | cons t rest ih =>
    intro w w'' hl
    simp only [checkJobList] at hl
    cases hr : runJob .verified pins none I ds t w with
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
          cases hj : recordJob .verified pins none I t dt w with
          | error e => rw [hj] at hr; simp at hr
          | ok q =>
            obtain ⟨u', w₁'⟩ := q
            rw [hj] at hr
            simp only [Except.ok.injEq, Prod.mk.injEq] at hr
            obtain ⟨-, rfl⟩ := hr
            obtain ⟨ht, rfl⟩ := Array.getElem?_eq_some_iff.mp hdt
            exact .cons ⟨ht, by cases u'; exact hj⟩ (ih _ w'' hl)

/-- con-leche: ConLeche/Verify/Cached/StreamIndex.lean:527 checkDecls_of_jobs — **the stream's
pool**: every record job passing is an accept of con-leche's fold, from an index that denotes
con-leche's index of the denoted stream. -/
theorem pooled_fold_records
    {pins : List INatOpPinSet} {pinsP : List NatOpPinSet}
    {ds : Array IDeclaration} {dsP : List Declaration} {I : IStreamIndex} {s₁ : AState}
    (hrec : RecordSpec allow pins pinsP) (hpush : KernelPushes allow pinsP) (hpp : PersPinSets pins)
    (hst : StateOK s₁) (hpinsOK : PinsOK s₁) (hpersPins : PersPins s₁)
    (hal : s₁.pins.allowAxioms = allow) (hpins : PinsDenote s₁.store pins pinsP)
    (hpd : ∀ x ∈ ds.toList, PersDecl x) (hlen : dsP.length = ds.size)
    (hden : ∀ (i : Nat) (hi : i < ds.size), ∃ hi' : i < dsP.length,
      Frontend.denoteDecl s₁.store ds[i] = some dsP[i])
    (hI : IndexDenotes s₁.store I (ConLeche.Cached.buildIndex allow dsP.toArray))
    (hpI : PersIFBase I.base) (parts : List (List Nat))
    (hcov : ∀ t < ds.size, ∃ w ∈ parts, t ∈ w)
    (hinc : ∀ w ∈ parts, w.Pairwise (· < ·))
    (hacc : ∀ w ∈ parts, ∃ s'', checkJobList .verified pins none I ds w s₁.worker = .ok (.ok (), s'')) :
    ConLeche.checkDeclsPure (.verified lim) (ConLeche.pureOps (.verified lim)) allow pinsP dsP
      = .ok (ConLeche.streamEnv dsP (allowAxioms := allow)) := by
  refine pooled_fold (Inv := WorkerOK s₁) (Run := RecordRun pins I ds) ?_ ?_ hpush parts
    (fun t ht => hcov t (by omega)) hinc
    (fun w hw => ?_)
  · intro k w w' _ hw hP hnd hrun
    obtain ⟨hk, hj⟩ := hrun
    obtain ⟨hk', hdk⟩ := hden k hk
    obtain ⟨hw', env', hF⟩ :=
      job_spec hrec hpp hpinsOK hpersPins hpins hpd hI hpI hal hw hk hk' hdk hP hnd hj
    exact ⟨hw', env', hF⟩
  · intro t w w' hr
    obtain ⟨hk, -⟩ := hr
    omega
  · obtain ⟨s'', h⟩ := hacc w hw
    exact ⟨s₁.worker, WorkerOK.start hst, checkJobList_chain w _ _ h⟩

end ConRon.Bridge
