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

public import ConRon.Bridge.Rel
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

end Table

/-! ## The memo sets -/

/-- con-leche: none — a handle denotes a term, as a relation. -/
@[expose] def DenE (st : EStore) (h : EIdx) (e : Expr) : Prop := denoteE st h = some e

/-- con-leche: none — a pair of handles denotes a pair of terms (`defeq`'s key). -/
@[expose] def DenEE (st : EStore) (k : EIdx × EIdx) (p : Expr × Expr) : Prop :=
  denoteE st k.1 = some p.1 ∧ denoteE st k.2 = some p.2

theorem DenE.fun {st : EStore} : ∀ a e e', DenE st a e → DenE st a e' → e = e' :=
  fun _ _ _ h h' => Option.some.inj (h.symm.trans h')

theorem DenE.inj {st : EStore} (hwf : StoreWF st) :
    ∀ a a' e, DenE st a e → DenE st a' e → a = a' :=
  fun _ _ _ h h' => denoteE_inj hwf h h'

theorem DenEE.fun {st : EStore} : ∀ a e e', DenEE st a e → DenEE st a e' → e = e' :=
  fun _ _ _ h h' => Prod.ext (DenE.fun _ _ _ h.1 h'.1) (DenE.fun _ _ _ h.2 h'.2)

theorem DenEE.inj {st : EStore} (hwf : StoreWF st) :
    ∀ a a' e, DenEE st a e → DenEE st a' e → a = a' :=
  fun _ _ _ h h' => Prod.ext (DenE.inj hwf _ _ _ h.1 h'.1) (DenE.inj hwf _ _ _ h.2 h'.2)

/-- con-leche: ConLeche/Cached/StateC.lean:122-134 ModeMemos — the six
mode-dependent tables, in step. -/
structure ModeRel (st : EStore) (mm : Arena.ModeMemos) (cm : Cached.ModeMemos) : Prop where
  whnfCore : TblRel (DenE st) (DenE st) mm.whnfCoreC cm.whnfCoreC
  whnfCoreCheap : TblRel (DenE st) (DenE st) mm.whnfCoreCheapC cm.whnfCoreCheapC
  whnf : TblRel (DenE st) (DenE st) mm.whnfC cm.whnfC
  infer : TblRel (DenE st) (DenE st) mm.inferC cm.inferC
  inferIO : TblRel (DenE st) (DenE st) mm.inferIOC cm.inferIOC
  defeq : TblRel (DenEE st) Eq mm.defeqC cm.defeqC

theorem ModeRel.empty {st : EStore} {l : Cached.LoopState} :
    ModeRel st Arena.ModeMemos.empty { loops := l } :=
  ⟨.empty, .empty, .empty, .empty, .empty, .empty⟩

theorem ModeRel.mono {st st' : EStore} {mm : Arena.ModeMemos} {cm : Cached.ModeMemos}
    (h : ModeRel st mm cm) (hx : Ext st st') : ModeRel st' mm cm := by
  have k : ∀ a b, DenE st a b → DenE st' a b := fun a b => hx.expr a b
  exact ⟨h.whnfCore.mono k k, h.whnfCoreCheap.mono k k, h.whnf.mono k k, h.infer.mono k k,
    h.inferIO.mono k k, h.defeq.mono (fun a b h => ⟨k _ _ h.1, k _ _ h.2⟩) fun _ _ h => h⟩

/-- con-leche: none — **the twin's memos of the knot and a con-leche state are in step**: the
mode memos `mm` and the eager tower's stored set `em` hold the same entries, and con-leche's loops'
state is empty: the twin has no partial evaluation of loops, so con-leche runs with it off
(`loopPartialEval := false`; the flag of the stored set is set on entry). -/
structure InStep (st : EStore) (mm em : Arena.ModeMemos) (cs : Cached.CState) : Prop where
  plain : ModeRel st mm cs.modeMemos
  eager : ModeRel st em cs.eagerMemos
  loops : cs.loops = { enabled := false }
  eagerLoops : ∃ b, cs.eagerMemos.loops = { enabled := b }

theorem InStep.mono {st st' : EStore} {mm em : Arena.ModeMemos} {cs : Cached.CState}
    (h : InStep st mm em cs) (hx : Ext st st') : InStep st' mm em cs :=
  ⟨h.plain.mono hx, h.eager.mono hx, h.loops, h.eagerLoops⟩

/-- con-leche: none — what the state invariant says about the knot's memos.  A `Bool` stands for
`.backed`: the tower's flag. -/
inductive KnotInv where
  /-- between two calls of the core, in the tower with this flag -/
  | backed (eager : Bool)
  /-- inside a run, beside this state of con-leche's -/
  | inStep (cs : Cached.CState)

instance : Coe Bool KnotInv := ⟨.backed⟩

/-- con-leche: ConLeche/Verify/Cached/SimC.lean CSOK — **the clause of the knot's memos**.  Between
two calls: some con-leche state is in step with them, and every entry of it is con-leche's pure
checker's answer. -/
@[expose] def KnotInv.Holds (env : Env) (st : EStore) (mm em : Arena.ModeMemos) : KnotInv → Prop
  | .backed eager => ∃ cs, InStep st mm em cs ∧ Cached.CSOK .verified eager env cs
  | .inStep cs => InStep st mm em cs

theorem KnotInv.Holds.mono {env : Env} {st st' : EStore} {mm em : Arena.ModeMemos} {k : KnotInv}
    (h : k.Holds env st mm em) (hx : Ext st st') : k.Holds env st' mm em := by
  cases k with
  | backed eager => obtain ⟨cs, h1, h2⟩ := h; exact ⟨cs, h1.mono hx, h2⟩
  | inStep cs => exact InStep.mono h hx

/-- con-leche: ConLeche/Verify/Cached/SimC.lean flushC_csok — empty memos satisfy the clause, in
any environment. -/
theorem KnotInv.Holds.empty {env : Env} {st : EStore} :
    (KnotInv.backed false).Holds env st ModeMemos.empty ModeMemos.empty :=
  ⟨(Cached.CState.init { loopPartialEval := false }).flushed,
    ⟨.empty, .empty, rfl, ⟨true, rfl⟩⟩, Cached.flushC_csok (Cached.LevelTablesOK.fresh _)⟩

end ConRon.Bridge
