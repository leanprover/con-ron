/-
# `ConRon.Bridge.InStep` — the memo tables of the twin and of con-leche's cached core, in step

Theorem 1 of the core runs the twin beside con-leche's CACHED core
(`ConLeche/Cached/CoreC.lean`), so the two memo sets have to agree.

A table of the twin is keyed by handles, con-leche's by terms.  `TblRel` says
the two hold the same entries:

* `fwd`: every entry of the twin's table is con-leche's entry at the denotation;
* `bwd`: every entry of con-leche's table is AT A HANDLE of the store, and the
  twin has an entry there.

The second clause is the one a pointwise reading ("at every handle that denotes
a term, the two lookups agree") lacks, and that reading is not preserved when
the store grows: a con-leche entry whose key has no handle yet satisfies it, and
the day the key is interned the twin misses where con-leche hits.  With `bwd`
there is no such entry, so both clauses are existentials over handles, which
`Ext` transports; the pointwise reading is a consequence (`TblRel.agree`), by
the injectivity of the denotation.  (`IFEnvOK.cover` is the same device for the
environment index.)

`InStep` is the relation of the whole memo sets, and `KnotInv` what the state
invariant (`CacheOK`) says about them: between two calls of the core, that some
con-leche state is in step whose entries con-leche's own invariant justifies
(`CSOK`); inside a run, which con-leche state it is.
-/
module

public import ConRon.Bridge.Den
public import ConLeche.Cached.StateC
public import ConLeche.Verify.Cached.SimC

public section

namespace ConRon.Bridge

set_option autoImplicit false
set_option linter.unusedSectionVars false

open ConLeche ConRon.Arena

/-! ## One table -/

section Table

variable {H E V W : Type} [BEq H] [LawfulBEq H] [Hashable H] [LawfulHashable H]
  [BEq E] [LawfulBEq E] [Hashable E] [LawfulHashable E]

/-- con-leche: none — the twin's table `t` and con-leche's table `c` hold the
same entries, keys related by `dk` and values by `dv` (see the module note). -/
structure TblRel (dk : H → E → Prop) (dv : V → W → Prop)
    (t : Std.HashMap H V) (c : Std.HashMap E W) : Prop where
  fwd : ∀ h r, t[h]? = some r → ∃ e v, dk h e ∧ dv r v ∧ c[e]? = some v
  bwd : ∀ e v, c[e]? = some v → ∃ h r, dk h e ∧ t[h]? = some r

variable {dk dk' : H → E → Prop} {dv dv' : V → W → Prop}
  {t : Std.HashMap H V} {c : Std.HashMap E W}

/-- con-leche: none — the relation holds initially (and after a flush). -/
theorem TblRel.empty : TblRel dk dv (∅ : Std.HashMap H V) (∅ : Std.HashMap E W) :=
  ⟨fun _ _ h => by simp at h, fun _ _ h => by simp at h⟩

/-- con-leche: none — the relation survives the growth of the store. -/
theorem TblRel.mono (h : TblRel dk dv t c) (hk : ∀ a b, dk a b → dk' a b)
    (hv : ∀ a b, dv a b → dv' a b) : TblRel dk' dv' t c where
  fwd a r hr := let ⟨e, v, h1, h2, h3⟩ := h.fwd a r hr; ⟨e, v, hk _ _ h1, hv _ _ h2, h3⟩
  bwd e v he := let ⟨a, r, h1, h2⟩ := h.bwd e v he; ⟨a, r, hk _ _ h1, h2⟩

/-- con-leche: none — **the two lookups agree, hit for hit and miss for miss**,
answers related: at a key handle that denotes `e`. -/
theorem TblRel.agree (h : TblRel dk dv t c)
    (hfun : ∀ a e e', dk a e → dk a e' → e = e')
    (hinj : ∀ a a' e, dk a e → dk a' e → a = a')
    {a : H} {e : E} (ha : dk a e) :
    Option.Rel dv t[a]? c[e]? := by
  cases ht : t[a]? with
  | some r =>
    obtain ⟨e', v, h1, h2, h3⟩ := h.fwd a r ht
    obtain rfl := hfun _ _ _ ha h1
    rw [h3]; exact .some h2
  | none =>
    cases hc : c[e]? with
    | none => exact .none
    | some v =>
      obtain ⟨a', r, h1, h2⟩ := h.bwd e v hc
      obtain rfl := hinj _ _ _ ha h1
      rw [ht] at h2; cases h2

/-- con-leche: none — **the relation survives an insert on both sides.**  The
twin's other rows keep their con-leche entry because no other handle denotes
`e`. -/
theorem TblRel.insert (h : TblRel dk dv t c)
    (hfun : ∀ a e e', dk a e → dk a e' → e = e')
    (hinj : ∀ a a' e, dk a e → dk a' e → a = a')
    {a : H} {e : E} {r : V} {v : W} (ha : dk a e) (hv : dv r v) :
    TblRel dk dv (t.insert a r) (c.insert e v) where
  fwd a' r' hr := by
    rw [Std.HashMap.getElem?_insert] at hr
    split at hr
    · rename_i hb
      obtain rfl := eq_of_beq hb
      cases hr
      exact ⟨e, v, ha, hv, by simp⟩
    · rename_i hb
      obtain ⟨e', v', h1, h2, h3⟩ := h.fwd a' r' hr
      refine ⟨e', v', h1, h2, ?_⟩
      rw [Std.HashMap.getElem?_insert, ite_eq_right, h3]
      intro hb'
      obtain rfl := eq_of_beq hb'
      exact hb (by rw [hinj _ _ _ ha h1]; exact BEq.rfl)
  bwd e' v' he := by
    rw [Std.HashMap.getElem?_insert] at he
    split at he
    · rename_i hb
      obtain rfl := eq_of_beq hb
      exact ⟨a, r, ha, by simp⟩
    · rename_i hb
      obtain ⟨a', r', h1, h2⟩ := h.bwd e' v' he
      refine ⟨a', r', h1, ?_⟩
      rw [Std.HashMap.getElem?_insert, ite_eq_right, h2]
      intro hb'
      obtain rfl := eq_of_beq hb'
      exact hb (by rw [hfun _ _ _ ha h1]; exact BEq.rfl)

/-- con-leche: none — the relation reads con-leche's table by its lookups only. -/
theorem TblRel.congr {c' : Std.HashMap E W} (h : TblRel dk dv t c)
    (hc : ∀ e : E, c'[e]? = c[e]?) : TblRel dk dv t c' where
  fwd a r hr := let ⟨e, v, h1, h2, h3⟩ := h.fwd a r hr; ⟨e, v, h1, h2, (hc e).trans h3⟩
  bwd e v he := h.bwd e v ((hc e).symm.trans he)

end Table

/-! ## The memo sets -/

/-- con-leche: none — a pair of handles denotes a pair of terms (`defeq`'s key). -/
@[expose] def DenEE (st : EStore) (k : EIdx × EIdx) (p : Expr × Expr) : Prop :=
  denoteE st k.1 = some p.1 ∧ denoteE st k.2 = some p.2

theorem DenEE.fun {st : EStore} : ∀ a e e', DenEE st a e → DenEE st a e' → e = e' :=
  fun _ _ _ h h' => Prod.ext (DenE.fun _ _ _ h.1 h'.1) (DenE.fun _ _ _ h.2 h'.2)

theorem DenEE.inj {st : EStore} (hwf : StoreWF st) :
    ∀ a a' e, DenEE st a e → DenEE st a' e → a = a' :=
  fun _ _ _ h h' => Prod.ext (DenE.inj hwf _ _ _ h.1 h'.1) (DenE.inj hwf _ _ _ h.2 h'.2)

/-! ## The loops' tables -/

section Loops

open Core

/-- con-leche: ConLeche/Cached/StateC.lean:133-163 SpecRec — a specialised recursor's record. -/
structure DenSpec (st : EStore) (r : ISpecRec) (r' : Cached.SpecRec) : Prop where
  recN : DenN st r.recN r'.recN
  us : DenLs st r.us r'.us
  k : r.k = r'.k
  pre : ArrRel DenE st r.pre r'.pre
  out : DenE st r.out r'.out
  mI : r.mI = r'.mI
  rP : r.rP = r'.rP
  isK : r.isK = r'.isK
  rules : ListRel DenRule st r.rules r'.rules
  nP : r.nP = r'.nP
  isNat : r.isNat = r'.isNat
  projs : ListRel DenProj st r.projs r'.projs
  root : r.root = r'.root
  mark : OptRel DenE st r.mark r'.mark
  /-- A marker's rule is stored under its `recN`. -/
  anon : r'.mark.isSome → r'.recN = .anonymous

instance : RelMono DenSpec := ⟨fun hx h => ⟨RelMono.mono hx h.recN, RelMono.mono hx h.us, h.k,
  RelMono.mono hx h.pre, RelMono.mono hx h.out, h.mI, h.rP, h.isK, RelMono.mono hx h.rules, h.nP,
  h.isNat, RelMono.mono hx h.projs, h.root, RelMono.mono hx h.mark, h.anon⟩⟩

/-- con-leche: none — the tables that say nothing with their values. -/
abbrev AnyV {V W : Type} : V → W → Prop := fun _ _ => True

/-- con-leche: ConLeche/Cached/StateC.lean:181-226 LoopState — **the loops' tables, in step**: the
same entries, under the same numbers.  A miss changes behaviour here, not only work: which recursors
are specialised, which number each one gets, and which rule has fired and is to be normalised,
decides the terms the core goes on with.  The flag `enabled` is the run's constant in the twin (`CRel.flag`). -/
structure LoopRel (st : EStore) (l : ILoopState) (c : Cached.LoopState) : Prop where
  hyps : TblRel (DenE st) (DenN st) l.hyps c.hyps
  hasHyps : l.hasHyps = !c.hyps.isEmpty
  specs : ArrRel DenSpec st l.specs c.specs
  specIx : TblRel (DenEK st) Eq l.specIx c.specIx
  projIx : TblRel (DenKNK st) Eq l.projIx c.projIx
  markIx : TblRel (DenEK st) Eq l.markIx c.markIx
  markC : TblRel (DenE st) (DenE st) l.markC c.markC
  ruleC : TblRel (DenKNK st) (DenE st) l.ruleC c.ruleC
  fired : TblRel (DenKN st) AnyV l.fired c.fired
  coreC : TblRel (DenE st) (DenE st) l.coreC c.coreC
  whnfC : TblRel (DenE st) (DenE st) l.whnfC c.whnfC
  openCoreC : TblRel (DenE st) (DenE st) l.openCoreC c.openCoreC
  openWhnfC : TblRel (DenE st) (DenE st) l.openWhnfC c.openWhnfC
  natVar : l.natVar = c.natVar
  outC : TblRel (DenE st) (OptRel DenE st) l.outC c.outC
  inC : TblRel (DenE st) (DenE st) l.inC c.inC

theorem LoopRel.empty {st : EStore} {b : Bool} : LoopRel st ILoopState.empty { enabled := b } :=
  ⟨.empty, by simp [ILoopState.empty], .nil, .empty, .empty, .empty, .empty, .empty, .empty, .empty,
    .empty, .empty, .empty, rfl, .empty, .empty⟩

theorem LoopRel.mono {st st' : EStore} {l : ILoopState} {c : Cached.LoopState}
    (h : LoopRel st l c) (hx : Ext st st') : LoopRel st' l c := by
  have k : ∀ a b, DenE st a b → DenE st' a b := fun a b => hx.expr a b
  have kn : ∀ a b, DenKNK st a b → DenKNK st' a b := fun _ _ => RelMono.mono hx
  exact ⟨h.hyps.mono k fun _ _ => RelMono.mono hx, h.hasHyps, RelMono.mono hx h.specs,
    h.specIx.mono (fun _ _ => RelMono.mono hx) fun _ _ h => h, h.projIx.mono kn fun _ _ h => h,
    h.markIx.mono (fun _ _ => RelMono.mono hx) fun _ _ h => h, h.markC.mono k k,
    h.ruleC.mono kn k, h.fired.mono (fun _ _ => RelMono.mono hx) fun _ _ h => h, h.coreC.mono k k, h.whnfC.mono k k,
    h.openCoreC.mono k k, h.openWhnfC.mono k k, h.natVar, h.outC.mono k fun _ _ => RelMono.mono hx,
    h.inC.mono k k⟩

theorem LoopRel.enabled {st : EStore} {l : ILoopState} {c : Cached.LoopState} (h : LoopRel st l c)
    (b : Bool) : LoopRel st l { c with enabled := b } :=
  ⟨h.hyps, h.hasHyps, h.specs, h.specIx, h.projIx, h.markIx, h.markC, h.ruleC, h.fired, h.coreC,
    h.whnfC, h.openCoreC, h.openWhnfC, h.natVar, h.outC, h.inC⟩

end Loops

/-! ## The whole memo sets -/

/-- con-leche: ConLeche/Cached/StateC.lean:122-134 ModeMemos — the six
mode-dependent tables, in step, and the loops'. -/
structure ModeRel (st : EStore) (mm : Arena.ModeMemos) (cm : Cached.ModeMemos) : Prop where
  whnfCore : TblRel (DenE st) (DenE st) mm.whnfCoreC cm.whnfCoreC
  whnfCoreCheap : TblRel (DenE st) (DenE st) mm.whnfCoreCheapC cm.whnfCoreCheapC
  whnf : TblRel (DenE st) (DenE st) mm.whnfC cm.whnfC
  infer : TblRel (DenE st) (DenE st) mm.inferC cm.inferC
  inferIO : TblRel (DenE st) (DenE st) mm.inferIOC cm.inferIOC
  defeq : TblRel (DenEE st) Eq mm.defeqC cm.defeqC
  loops : LoopRel st mm.loops cm.loops

theorem ModeRel.empty {st : EStore} {b : Bool} :
    ModeRel st Arena.ModeMemos.empty { loops := { enabled := b } } :=
  ⟨.empty, .empty, .empty, .empty, .empty, .empty, .empty⟩

theorem ModeRel.mono {st st' : EStore} {mm : Arena.ModeMemos} {cm : Cached.ModeMemos}
    (h : ModeRel st mm cm) (hx : Ext st st') : ModeRel st' mm cm := by
  have k : ∀ a b, DenE st a b → DenE st' a b := fun a b => hx.expr a b
  exact ⟨h.whnfCore.mono k k, h.whnfCoreCheap.mono k k, h.whnf.mono k k, h.infer.mono k k,
    h.inferIO.mono k k, h.defeq.mono (fun a b h => ⟨k _ _ h.1, k _ _ h.2⟩) fun _ _ h => h,
    h.loops.mono hx⟩

/-- con-leche: none — **the twin's memos of the knot and a con-leche state are in step**: the
mode memos `mm` and the eager tower's stored set `em` hold the same entries. -/
structure InStep (st : EStore) (mm em : Arena.ModeMemos) (cs : Cached.CState) : Prop where
  plain : ModeRel st mm cs.modeMemos
  eager : ModeRel st em cs.eagerMemos

theorem InStep.mono {st st' : EStore} {mm em : Arena.ModeMemos} {cs : Cached.CState}
    (h : InStep st mm em cs) (hx : Ext st st') : InStep st' mm em cs :=
  ⟨h.plain.mono hx, h.eager.mono hx⟩

/-- con-leche: none — what the state invariant says about the knot's memos.  A number stands for
`.backed` in the plain tower: the limit on the size of `Nat` numerals. -/
inductive KnotInv where
  /-- between two calls of the core, at this limit on the size of `Nat` numerals (con-leche's
  `CoreConfig.maxNatSize`), in the tower with this flag -/
  | backed (lim : Nat) (eager : Bool)
  /-- inside a run, beside this state of con-leche's -/
  | inStep (cs : Cached.CState)

instance : Coe Nat KnotInv := ⟨(.backed · false)⟩

/-- con-leche: ConLeche/Verify/Cached/SimC.lean CSOK (the field `limit`) — **the state's limit on the
size of `Nat` numerals is the one that the pure checker is at**.  Inside a run it is the con-leche
state's (`CRel.maxNat`). -/
@[expose] def KnotInv.Limit : KnotInv → Nat → Prop
  | .backed lim _, n => n = lim
  | .inStep _, _ => True

/-- con-leche: ConLeche/Verify/Cached/SimC.lean CSOK — **the clause of the knot's memos**.  Between
two calls: some con-leche state is in step with them, and every entry of it is con-leche's pure
checker's answer. -/
@[expose] def KnotInv.Holds (env : Env) (st : EStore) (mm em : Arena.ModeMemos) : KnotInv → Prop
  | .backed lim eager => ∃ cs, InStep st mm em cs ∧ Cached.CSOK (.verified lim) eager env cs
  | .inStep cs => InStep st mm em cs

theorem KnotInv.Holds.mono {env : Env} {st st' : EStore} {mm em : Arena.ModeMemos} {k : KnotInv}
    (h : k.Holds env st mm em) (hx : Ext st st') : k.Holds env st' mm em := by
  cases k with
  | backed lim eager => obtain ⟨cs, h1, h2⟩ := h; exact ⟨cs, h1.mono hx, h2⟩
  | inStep cs => exact InStep.mono h hx

/-- con-leche: ConLeche/Verify/Cached/SimC.lean flushC_csok — empty memos satisfy the clause, in
any environment. -/
theorem KnotInv.Holds.empty {lim : Nat} {env : Env} {st : EStore} :
    (KnotInv.backed lim false).Holds env st ModeMemos.empty ModeMemos.empty :=
  ⟨(Cached.CState.init { maxNatSize := lim }).flushed, ⟨.empty, .empty⟩,
    Cached.flushC_csok (Cached.DeclStateOK.fresh { maxNatSize := lim })⟩

end ConRon.Bridge
