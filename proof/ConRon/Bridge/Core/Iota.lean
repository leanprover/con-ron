/-
# `ConRon.Bridge.Core.Iota` — the ι step

`iotaRecAt` against con-leche's cached `iotaRecI`, the largest arm whose two
sides differ in shape: the twin gets the redex cut out of the spine, with the
length of the spine beside it, con-leche the whole spine; the comparands are
interned lists against lists; the argument vectors are lists against arrays; the
twin tests nested what con-leche tests in one conjunction, or the other way
round.  con-leche marks the induction hypotheses of the reduct (`markHypsM`);
with the loops off that is no step (`markHypsM_cn`).
-/
module

public import ConRon.Bridge.Core.Certs
public import ConLeche.Verify.Cached.DiscC3
import ConRon.Bridge.ExprOps.Spine
import ConRon.Bridge.ExprOps.Subst

public section

namespace ConRon.Bridge.Core

set_option autoImplicit false

open ConLeche ConRon.Arena ConRon.Bridge

variable {env : Env} {fe : IFEnv} {s : AState} {cs : Cached.CState} {r : CoreFnsA}
  {rc : Cached.CoreFnsC} {mode : CheckMode}

/-! ## The argument vectors -/

section Vectors

variable {st : EStore} {as ms : List EIdx} {A : Array Expr} {m : Expr} {k : Nat}

/-- con-leche: ConLeche/Cached/StateC.lean:453 spineArg -/
@[simrel] theorem spineArg_rel (ha : ListRel DenE st as (A.toList.take k)) {i : Nat}
    (hi : i < as.length) (a : EIdx) : DenE st (as.getD i a) (Cached.spineArg A i) := by
  have h := ha.get hi a (Expr.mkBvar 0)
  have hk : i < k := by have := ha.length; rw [List.length_take] at this; omega
  rw [List.getD_eq_getElem?_getD (l := A.toList.take k), List.getElem?_take, ite_eq_left hk] at h
  simpa [Cached.spineArg, Array.getD_eq_getD_getElem?] using h

/-- con-leche: none — the ι reduct's leading range, clamped to the spine
(`min rP k`), is `List.take`'s own. -/
theorem take_clamp {α : Type} (l : List α) (p : Nat) :
    l.take (if p < l.length then p else l.length) = l.take p := by
  split
  · rfl
  · rw [List.take_length, List.take_of_length_le (by omega)]

/-- con-leche: none — the fields' start, clamped to the major's spine, is
`List.drop`'s own. -/
theorem drop_clamp {α : Type} (l : List α) (q : Nat) :
    l.drop (if q < l.length then q else l.length) = l.drop q := by
  split
  · rfl
  · rw [List.drop_length, List.drop_eq_nil_of_le (by omega)]

/-- con-leche: ConLeche/Cached/CoreC.lean:170-177 iotaVals — **Theorem 1 for
`iotaVals`**: the leading range, then the fields' range. -/
theorem iotaVals_toList (args : Array EIdx) (p : Nat) (margs : Array EIdx) (q : Nat) :
    (iotaVals args p margs q).toList = args.toList.take p ++ margs.toList.drop q := by
  rw [iotaVals, ExprOps.eidxCopyUpto_toList, ExprOps.eidxCopyUpto_toList,
    List.take_of_length_le (l := margs.toList.drop q) (by simp)]
  simp

/-- con-leche: ConLeche/Cached/CoreC.lean:211-214 iotaValsAt — **Theorem 1
for `iotaValsAt`**: the prefix node, the leading range, then the fields'
range. -/
theorem iotaValsAt_toList (pn : EIdx) (args : Array EIdx) (p : Nat) (margs : Array EIdx)
    (q : Nat) :
    (iotaValsAt pn args p margs q).toList = pn :: (args.toList.take p ++ margs.toList.drop q) := by
  rw [iotaValsAt, ExprOps.eidxCopyUpto_toList, ExprOps.eidxCopyUpto_toList,
    List.take_of_length_le (l := margs.toList.drop q) (by simp)]
  simp

/-- con-leche: ConLeche/Cached/CoreC.lean:189-192 iotaValsAt — the twin's leading range
is cut out of the redex, con-leche's out of the spine: the same, since the rule's
prefix ends before the major premise. -/
@[simrel] theorem iotaValsAt_rel {pn : EIdx} {pn' : Expr} (hp : DenE st pn pn')
    (ha : ListRel DenE st as (A.toList.take k)) {rP q : Nat} (hr : rP ≤ k)
    (hm : ListRel DenE st ms m.getAppArgs) :
    ArrRel DenE st
      (Arena.iotaValsAt pn as.toArray (if rP < as.length then rP else as.length) ms.toArray
        (if q < ms.length then q else ms.length))
      (Cached.iotaValsAt pn' A rP (Cached.getAppArgsArr m) q) := by
  unfold ArrRel
  rw [iotaValsAt_toList, Cached.iotaValsAt, Cached.pushRange_toList, Cached.pushRange_toList,
    ← Array.length_toList (xs := Cached.getAppArgsArr m), List.take_length,
    Cached.getAppArgsArr_toList, take_clamp, drop_clamp]
  have h := ha.take rP
  rw [List.take_take, Nat.min_eq_left hr] at h
  simpa using ListRel.cons hp (h.append (hm.drop q))

@[simrel] theorem iotaVals_rel (ha : ListRel DenE st as (A.toList.take k)) {rP q : Nat}
    (hm : ListRel DenE st ms m.getAppArgs) :
    ArrRel DenE st
      (Arena.iotaVals as.toArray (if rP < as.length then rP else as.length) ms.toArray
        (if q < ms.length then q else ms.length))
      (Cached.iotaVals A (min rP k) (Cached.getAppArgsArr m) q) := by
  unfold ArrRel
  rw [iotaVals_toList, Cached.iotaVals, Cached.pushRange_toList, Cached.pushRange_toList,
    ← Array.length_toList (xs := Cached.getAppArgsArr m), List.take_length,
    Cached.getAppArgsArr_toList, take_clamp, drop_clamp]
  have h := ha.take rP
  rw [List.take_take] at h
  simpa using h.append (hm.drop q)

end Vectors

attribute [sim_simp] Cached.getAppArgsArr_toList Cached.getAppArgsArr_size Option.isSome_none
  Option.isSome_some

@[sim_simp] theorem recFireLevels_eq (rl : IRecRule) (lps : List NIdx) (us : LsIdx)
    (cvjLps : List NIdx) : Arena.recFireLevels rl lps us cvjLps = (do
      match rl.fire with
      | .nested lvls _ | .levels lvls => do
        internLsNode (← substLevelsAt (← readNamesM lps) (← readLevelsM us) lvls)
      | .plain => do
        internLsNode (← substParamLevels (← readNamesM lps) (← readLevelsM us) cvjLps)) := by
  cases rl with | mk _ _ f _ => cases f <;> rfl

@[sim_simp] theorem recFireArgs_eq (rl : IRecRule) (cnP : Nat) (lps : List NIdx) (us : LsIdx)
    (as : List EIdx) (rP : Nat) : Arena.recFireArgs rl cnP lps us as rP = (do
      match rl.fire with
      | .nested _ pins => instSpinePins lps us as rP pins
      | .plain | .levels _ => pure (as.take cnP)) := by
  cases rl with | mk _ _ f _ => cases f <;> rfl

attribute [sim] internBVar_sim

/-! ## The step -/

/-- con-leche: ConLeche/Cached/CoreC.lean:1028-1041 prepareMajorI — the hypothesis of the
ι step, proved in `Core/Major.lean`. -/
abbrev PrepRel (mode : CheckMode) (env : Env) (fe : IFEnv) (r : CoreFnsA)
    (rc : Cached.CoreFnsC) : Prop :=
  ∀ {s cs c c' rs rs' i e} (d : Nat) (isK : Bool), CRel env fe s cs → DenN s.store c c' →
    ListRel DenRule s.store rs rs' → DenE s.store i e →
    Sim env fe (DenMaj env) s cs (Arena.prepareMajor mode r fe d c isK rs i)
      (Cached.prepareMajorI mode (mkFEnv env) rc d c' isK rs' e)

/-- con-leche: ConLeche/Cached/CoreC.lean:1052-1134 iotaRecI — **the ι step** at the
stored recursor `c'`, the twin's redex a prefix of con-leche's spine.  `hrP` is
the one fact about the environment (`EnvWF.rules`). -/
theorem iotaRecAt_sim (K : KnotRel env fe r rc) (hprep : PrepRel mode env fe r rc)
    (hs : CRel env fe s cs) (d : Nat) {c : NIdx} {c' : ConLeche.Name} {us : LsIdx}
    {us' : List Level} {cv : IConstantVal} {cv' : ConstantVal} {mI rP : Nat} {isK : Bool}
    {rs : List IRecRule} {rs' : List RecRule} {e : EIdx} {e' : Expr} {sargs : Array EIdx}
    {args : Array Expr}
    (hc : DenN s.store c c') (hus : DenLs s.store us us') (hcv : DenCV s.store cv cv')
    (hrs : ListRel DenRule s.store rs rs') (he : DenE s.store e e')
    (hf : env.find? c' = some (.recInfo cv' mI rP isK rs')) (hrP : ∀ rl ∈ rs', rP ≤ mI)
    (ha : ListRel DenE s.store sargs.toList (args.toList.take (mI + 1)))
    (hn : sargs.toList.length = mI + 1) :
    Sim env fe (OptRel DenE) s cs
      (Arena.iotaRecAt mode r fe d c us cv mI rP isK rs e args.size sargs)
      (Cached.iotaRecI mode (mkFEnv env) rc d c' us' cv' mI rP isK rs' e' args) := by
  by_cases hrP : rP ≤ mI
  · unfold Arena.iotaRecAt Cached.iotaRecI; sim
  · -- no rules: no constructor's rule is found
    obtain rfl := List.eq_nil_iff_forall_not_mem.mpr fun rl h => hrP (‹∀ rl ∈ rs', rP ≤ mI› rl h)
    cases hrs
    have none : ∀ c, Arena.findRule [] c = none := fun _ => rfl
    unfold Arena.iotaRecAt Cached.iotaRecI; simp only [none, List.find?_nil]; sim

end ConRon.Bridge.Core
