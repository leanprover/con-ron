/-
# `ConRon.Bridge.Compare.Cone` — the twin's justification is con-leche's

`Arena/Justify.lean`'s `justifyWhy` accepting a statement against the solution gives con-leche's
specification justifying its denotation (`Solution.justifies`).  The specification asks that every
name reachable from what the type reads is shared, in no order; an accepting cone walk (`coneGo`) of
the twin leaves a `seen` whose names form a shared cone (`Solution.Cone`, `coneGo_run`) that covers
what the type reads, which is the same (`Solution.justifies_iff`).

The solution is read through its frozen index's view at its length (`SolView`, every counter
visible: `ISolution.find?`, `ISolution.findTable?`).  `SolRel` relates it to con-leche's at the state
the check phase starts from, `SolAt` at a job's.
-/
module

public import ConRon.Bridge.Compare.Justify
public import ConRon.Bridge.Compare.Needs
public import ConRon.Bridge.Compare.Mates
public import ConLeche.Verify.Justify
public import ConRon.Bridge.Checker.StreamIndex
import ConRon.Bridge.Specs
import ConLeche.Verify.EnvBound

public section

namespace ConRon.Bridge

set_option autoImplicit false

open ConLeche ConRon.Arena

variable {lim : Nat}

/-! ## The solution's view -/

/-- con-leche: ConLeche/Cached/Justify.lean:144-146 solutionOf — **the solution's index, every
counter visible**: its frozen index's view past its last record. -/
@[expose] def SolView (J : ISolution) : IFEnv := J.idx.view J.idx.firsts.size

/-- con-leche: ConLeche/Kernel/FEnv.lean:278-283 FEnv.find? — the solution's lookup is its view's. -/
theorem ISolution.find?_view (J : ISolution) (n : NIdx) : J.find? n = (SolView J).find? n := by
  rw [SolView, IStreamIndex.view_find?]
  simp only [ISolution.find?, Array.getD, Nat.lt_irrefl, dite_false]
  cases J.idx.base.idx[n]? with
  | none => rfl
  | some p => obtain ⟨c, ci⟩ := p; rfl

/-- con-leche: ConLeche/Kernel/FEnv.lean:413-417 FEnv.findTable? — the solution's table lookup is
its view's. -/
theorem ISolution.findTable?_view (J : ISolution) (n : NIdx) :
    J.findTable? n = (SolView J).findTable? n := by
  unfold ISolution.findTable? IFEnv.findTable?
  rw [← ISolution.find?_view, SolView, IStreamIndex.view_rawTable?]
  cases J.idx.base.tbls[n]? with
  | none => rfl
  | some p => obtain ⟨r, t⟩ := p; rfl

/-- con-leche: ConLeche/Verify/SimI.lean:54 ISOK — `IFEnvOK`'s two table halves at one handle. -/
theorem IFEnvOK.optTbl {env : Env} {fe : IFEnv} {s : AState} (hok : StateOK s)
    (h : IFEnvOK env fe s) {n : NIdx} {nm : ConLeche.Name} (hd : denoteN s.store.ns n = some nm) :
    OptTbl s.store (fe.findTable? n) (env.findTable? nm) := by
  cases hf : fe.findTable? n with
  | some t =>
    obtain ⟨nm', pt, h1, h2, h3, -⟩ := h.tblHit n t hf
    rw [hd] at h1
    obtain rfl := Option.some.inj h1
    exact Or.inr ⟨t, pt, rfl, h3, h2⟩
  | none =>
    cases he : env.findTable? nm with
    | none => exact Or.inl ⟨rfl, rfl⟩
    | some pt =>
      obtain ⟨n', t, h1, h2, -⟩ := h.tblCover nm pt he
      rw [denoteN_injS hok.wf h1 hd, hf] at h2
      exact nomatch h2

/-! ## The solution, related -/

/-- con-leche: ConLeche/Kernel/Justify.lean Solution — **the solution a check phase has, or none, at
the state its jobs start from**: con-leche's environment is that of the records `J`'s index, which is
persistent, was built from, with distinct names, and `J`'s mates are the input's. -/
@[expose] def SolRel (st : EStore) : Option ISolution → Option ConLeche.Solution → Prop
  | none, none => True
  | some J, some S => (∃ (allow : Bool) (dsS : List Declaration),
      S.env = ConLeche.streamEnv dsS (allowAxioms := allow) ∧
      IndexDenotes st J.idx (ConLeche.Cached.buildIndex allow dsS.toArray) ∧
      PersIFBase J.idx.base ∧ ((ConLeche.Cached.recsConsts allow dsS).map (·.name)).Nodup) ∧
      MatesRel st J.mates S.mates
  | _, _ => False

/-- con-leche: ConLeche/Kernel/Justify.lean Solution — **the solution at a job's state**: its view
denotes con-leche's environment, and its mates cover the input's. -/
@[expose] def SolAt (s : AState) : Option ISolution → Option ConLeche.Solution → Prop
  | none, none => True
  | some J, some S => IFEnvOK S.env (SolView J) s ∧ MatesDen s.store J.mates S.mates
  | _, _ => False

/-- con-leche: none — `SolRel` across a persistent extension. -/
theorem SolRel.pmono {st st' : EStore} {J : Option ISolution} {S : Option ConLeche.Solution}
    (h : SolRel st J S) (hx : PExt st st') : SolRel st' J S := by
  cases J <;> cases S <;> try exact h
  obtain ⟨⟨a, dsS, h1, h2, h3, h4⟩, h5⟩ := h
  exact ⟨⟨a, dsS, h1, h2.pmono h3 hx, h3, h4⟩, h5.pmono hx⟩

/-- con-leche: none — **the solution at a job's state**, which persistently extends the one the
check phase starts from. -/
theorem SolRel.at {st : EStore} {s : AState} {J : Option ISolution} {S : Option ConLeche.Solution}
    (h : SolRel st J S) (hst : StateOK s) (hx : PExt st s.store) : SolAt s J S := by
  cases J <;> cases S <;> try exact h
  rename_i J S
  obtain ⟨⟨a, dsS, h1, hIS, hpIS, hnd⟩, h5⟩ := h
  refine ⟨?_, (h5.pmono hx).toDen hst.wf⟩
  have hspec : ConLeche.Cached.IndexSpec a (dsS ++ []) (ConLeche.Cached.buildIndex a dsS.toArray) := by
    simpa using ConLeche.Cached.buildIndex_spec dsS.toArray
  obtain ⟨hienv, -⟩ := view_ok hst (hIS.pmono hpIS hx) hspec hnd
  have hsz : J.idx.firsts.size = dsS.length := by
    rw [hIS.firsts]; simpa using (ConLeche.Cached.buildIndex_spec dsS.toArray).size
  rw [h1]
  simpa [SolView, hsz] using hienv

/-! ## One name of the cone -/

/-- con-leche: ConLeche/Kernel/Justify.lean Solution.shares, Solution.follows — **one name compared
and accepted**: the handle names a constant the input and the solution share, and what the twin
follows from it covers what the specification follows. -/
theorem coneEntry_run {env : Env} {fe : IFEnv} {J : ISolution} {S : ConLeche.Solution}
    {n : NIdx} {ns : List NIdx}
    {s s' : AState} (hck : CheckOK lim env fe s) (hsol : IFEnvOK S.env (SolView J) s)
    (hm : MatesDen s.store J.mates S.mates)
    (hrun : coneEntry J fe n s = .ok (some ns, s')) :
    RStep s s' ∧ ∃ nm, denoteN s.store.ns n = some nm ∧ S.shares env nm = true ∧
      NamesCover s'.store ns (S.follows env nm) := by
  have hok := hck.state
  have hr := hck.readOK
  simp only [coneEntry] at hrun
  cases hf : fe.find? n with
  | none => rw [hf] at hrun; exact nomatch (AM.pure_ok hrun).1
  | some ci =>
  rw [hf] at hrun
  obtain ⟨nm, c, hn, hc, he⟩ := hck.ienv.hit n ci hf
  rw [ISolution.find?_view] at hrun
  cases hf' : (SolView J).find? n with
  | none => rw [hf'] at hrun; exact nomatch (AM.pure_ok hrun).1
  | some ci' =>
  rw [hf'] at hrun
  simp only at hrun
  obtain ⟨nm', c', hn', hc', he'⟩ := hsol.hit n ci' hf'
  rw [hn] at hn'
  obtain rfl := Option.some.inj hn'
  obtain ⟨b, s₁, h1, k1⟩ := AM.bind_ok hrun
  obtain ⟨hs1, hb⟩ := refines_run hok hr hck.pins hc hc' h1
  rcases AM.ite_ok k1 with ⟨hy, k⟩ | ⟨-, k⟩
  · rcases AM.ite_ok k with ⟨ht, k⟩ | ⟨-, k⟩
    · obtain ⟨ns', s₂, h2, k2⟩ := AM.bind_ok k
      obtain ⟨hns, rfl⟩ := AM.pure_ok k2
      obtain rfl := Option.some.inj hns
      have hck₁ := hs1.checkOK hck
      obtain ⟨hs2, hcov⟩ := entryNeeds_run hck₁ (denoteCI_ext hc hs1.ext)
        (hm.mono hs1.ok.wf hs1.ext) h2
      refine ⟨hs1.trans hs2, nm, hn, Solution.shares_iff.mpr ⟨c, c', he, he', ?_, ?_⟩, ?_⟩
      · rw [← hb]; simpa using hy
      · rw [ISolution.findTable?_view] at ht
        have hn₁ := denoteN_ext hn hs1.ext
        exact tableBeqP_true (hck₁.ienv.optTbl hs1.ok hn₁)
          ((hsol.mono hs1.ext).optTbl hs1.ok hn₁) (by simpa using ht)
      · unfold Solution.follows
        rw [he]; exact hcov
    · exact nomatch (AM.pure_ok k).1
  · exact nomatch (AM.pure_ok k).1

/-! ## The cone walk -/

/-- con-leche: ConLeche/Verify/Justify.lean Solution.Cone — **a handle the walk accepted**: it names a
name the two environments share, and everything the specification follows from it is named by a
handle of `seen`. -/
@[expose] def ConeSeen (env : Env) (S : ConLeche.Solution) (st : EStore)
    (seen : Std.HashMap NIdx Bool) (x : NIdx) : Prop :=
  ∃ nm, denoteN st.ns x = some nm ∧ S.shares env nm = true ∧
    ∀ m ∈ S.follows env nm, ∃ h, seen.contains h = true ∧ denoteN st.ns h = some m

/-- con-leche: ConLeche/Verify/Cached/Cone.lean coneGo_sound — **the walk's accept, read**:
an accepting walk leaves a `seen` holding the one it started from and every name of `work`, each
of its new handles accepted (`ConeSeen`).  Induction on the fuel, and at each fuel on the work
list: a name accepted spends one fuel and puts what it reads in front of the rest. -/
theorem coneGo_run {env : Env} {fe : IFEnv} {J : ISolution} {S : ConLeche.Solution} :
    ∀ (fuel : Nat) (seen : Std.HashMap NIdx Bool) (work : List NIdx) (s s' : AState)
      (f : Nat) (seen' : Std.HashMap NIdx Bool),
      CheckOK lim env fe s → IFEnvOK S.env (SolView J) s → MatesDen s.store J.mates S.mates →
      coneGo J fe fuel seen work s = .ok ((none, f, seen'), s') →
      RStep s s' ∧ (∀ x, seen.contains x = true → seen'.contains x = true) ∧
        (∀ x ∈ work, seen'.contains x = true) ∧
        ∀ x, seen'.contains x = true →
          seen.contains x = true ∨ ConeSeen env S s'.store seen' x := by
  intro fuel
  induction fuel with
  | zero =>
    intro seen work
    induction work generalizing seen with
    | nil =>
      intro s s' f seen' hck _ _ h
      simp only [coneGo] at h
      obtain ⟨h1, rfl⟩ := AM.pure_ok h
      simp only [Prod.mk.injEq] at h1
      obtain ⟨-, -, rfl⟩ := h1
      exact ⟨RStep.refl hck.state hck.readOK, fun _ h => h,
        fun _ h => absurd h List.not_mem_nil, fun _ h => Or.inl h⟩
    | cons n work ihw =>
      intro s s' f seen' hck hsol hm h
      simp only [coneGo] at h
      rcases AM.ite_ok h with ⟨hs, k⟩ | ⟨-, k⟩
      · obtain ⟨hst, hsub, hwork, hnew⟩ := ihw seen s s' f seen' hck hsol hm k
        refine ⟨hst, hsub, fun x hx => ?_, hnew⟩
        rcases List.mem_cons.mp hx with rfl | hx
        · exact hsub x hs
        · exact hwork x hx
      · exact nomatch (Prod.mk.inj (Prod.mk.inj (Except.ok.inj k)).1).1
  | succ d ihd =>
    intro seen work
    induction work generalizing seen with
    | nil =>
      intro s s' f seen' hck _ _ h
      simp only [coneGo] at h
      obtain ⟨h1, rfl⟩ := AM.pure_ok h
      simp only [Prod.mk.injEq] at h1
      obtain ⟨-, -, rfl⟩ := h1
      exact ⟨RStep.refl hck.state hck.readOK, fun _ h => h,
        fun _ h => absurd h List.not_mem_nil, fun _ h => Or.inl h⟩
    | cons n work ihw =>
      intro s s' f seen' hck hsol hm h
      simp only [coneGo] at h
      rcases AM.ite_ok h with ⟨hs, k⟩ | ⟨-, k⟩
      · obtain ⟨hst, hsub, hwork, hnew⟩ := ihw seen s s' f seen' hck hsol hm k
        refine ⟨hst, hsub, fun x hx => ?_, hnew⟩
        rcases List.mem_cons.mp hx with rfl | hx
        · exact hsub x hs
        · exact hwork x hx
      obtain ⟨o, s₁, h1, k1⟩ := AM.bind_ok k
      cases o with
      | none => exact nomatch (Prod.mk.inj (Prod.mk.inj (Except.ok.inj k1)).1).1
      | some ns =>
        obtain ⟨hs1, nm, hn, hgood, hcov⟩ := coneEntry_run hck hsol hm h1
        simp only at k1
        have hck₁ := hs1.checkOK hck
        obtain ⟨hs2, hsub2, hwork2, hnew2⟩ := ihd (seen.insert n true) (ns ++ work) s₁ s'
          f seen' hck₁ (hsol.mono hs1.ext) (hm.mono hs1.ok.wf hs1.ext) k1
        have hins : ∀ x, seen.contains x = true → (seen.insert n true).contains x = true :=
          fun x hx => by rw [Std.HashMap.contains_insert]; simp [hx]
        have hn_in : (seen.insert n true).contains n = true := by
          rw [Std.HashMap.contains_insert]; simp
        refine ⟨hs1.trans hs2, fun x hx => hsub2 x (hins x hx), fun x hx => ?_, fun x hx => ?_⟩
        · rcases List.mem_cons.mp hx with rfl | hx
          · exact hsub2 x hn_in
          · exact hwork2 x (List.mem_append_right _ hx)
        · rcases hnew2 x hx with hx | hx
          · rw [Std.HashMap.contains_insert] at hx
            rcases Bool.or_eq_true_iff.mp hx with hx | hx
            · -- `x` is `n`, accepted here
              obtain rfl : n = x := eq_of_beq hx
              right
              refine ⟨nm, denoteN_ext hn (hs1.ext.trans hs2.ext), hgood, fun m hm => ?_⟩
              obtain ⟨y, hy, hyn⟩ := hcov m hm
              exact ⟨y, hwork2 y (List.mem_append_left _ hy), denoteN_ext hyn hs2.ext⟩
            · exact .inl hx
          · exact .inr hx

/-! ## The justification -/

/-- con-leche: ConLeche/Kernel/Justify.lean Solution.justifies — **THEOREM 1 for the
justification**: where the twin justifies the statement `cv` against the solution, the specification
justifies its denotation, at the input's environment. -/
theorem justifyWhy_run {env : Env} {fe : IFEnv} {J : ISolution} {S : ConLeche.Solution}
    {cv : IConstantVal} {c : ConstantVal} {s s' : AState} (hck : CheckOK lim env fe s)
    (hsol : IFEnvOK S.env (SolView J) s) (hm : MatesDen s.store J.mates S.mates)
    (hc : Frontend.denoteCV s.store cv = some c)
    (hrun : Arena.justifyWhy J fe cv s = .ok (none, s')) :
    RStep s s' ∧ S.justifies env c = true := by
  have hok := hck.state
  have hr := hck.readOK
  obtain ⟨hnm, -, hty⟩ := denoteCV_inv hc
  simp only [Arena.justifyWhy] at hrun
  cases hf : J.find? cv.name with
  | none =>
    rw [hf] at hrun
    obtain ⟨x, s₁, -, k⟩ := AM.bind_ok hrun
    exact nomatch (AM.pure_ok k).1
  | some cS =>
  rw [hf] at hrun
  simp only at hrun
  rw [ISolution.find?_view] at hf
  obtain ⟨nm, cSU, hn, hcS, heS⟩ := hsol.hit _ cS hf
  rw [hnm] at hn
  obtain rfl := Option.some.inj hn
  obtain ⟨b, s₁, h1, k1⟩ := AM.bind_ok hrun
  obtain ⟨hs1, hb⟩ := sameStatement_run hok hr hc (denoteCI_toConstantVal hcS) h1
  rcases AM.ite_ok k1 with ⟨-, k⟩ | ⟨hy, k⟩
  · obtain ⟨x, s₂, -, k⟩ := AM.bind_ok k
    exact nomatch (AM.pure_ok k).1
  have hb' : ConLeche.sameStatement c cSU.toConstantVal = true := by
    rw [← hb]; simpa using hy
  have hck₁ := hs1.checkOK hck
  obtain ⟨⟨seen, ns⟩, s₂, h2, k2⟩ := AM.bind_ok k
  obtain ⟨hs2, hcovT⟩ := justifyNeeds_run hck₁ (denote_ext hty hs1.ext) h2
  have hck₂ := hs2.checkOK hck₁
  simp only at k2
  obtain ⟨⟨r, f, seen'⟩, s₃, h3, k3⟩ := AM.bind_ok k2
  cases r with
  | some m =>
    simp only at k3
    obtain ⟨x, s₄, -, k⟩ := AM.bind_ok k3
    exact nomatch (AM.pure_ok k).1
  | none =>
  simp only at k3
  obtain ⟨-, rfl⟩ := AM.pure_ok k3
  have hx12 := hs1.ext.trans hs2.ext
  obtain ⟨hs3, -, hwork, hnew⟩ := coneGo_run _ _ _ s₂ s' f seen' hck₂
    ((hsol.mono hs1.ext).mono hs2.ext) ((hm.mono hs1.ok.wf hs1.ext).mono hs2.ok.wf hs2.ext) h3
  refine ⟨(hs1.trans hs2).trans hs3, ?_⟩
  let T : ConLeche.Name → Prop := fun nm => ∃ h, seen'.contains h = true ∧
    denoteN s'.store.ns h = some nm
  refine Solution.justifies_iff.mpr ⟨cSU, heS, hb', T, ?_, ?_⟩
  · intro nm ⟨h, hh, hhn⟩
    rcases hnew h hh with hh' | ⟨nm', hn', hg, hc'⟩
    · simp at hh'
    rw [hhn] at hn'
    obtain rfl := Option.some.inj hn'
    exact ⟨hg, hc'⟩
  · intro m hm
    obtain ⟨y, hy, hyn⟩ := hcovT m hm
    exact ⟨y, hwork y hy, denoteN_ext hyn hs3.ext⟩

end ConRon.Bridge
