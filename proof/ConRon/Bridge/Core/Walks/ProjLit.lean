/-
# `ConRon.Bridge.Core.Walks.ProjLit` — the literals' tables, projections and old rule

lean4#16917: only a literal's projection reduces (`litProj?`), field 0 of `String` at a
string literal and field 0 of `ByteArray` at a byte array literal, each where the
literal's constants are stored and its structure's projection table is the expected one
(`strTableOk`, `byteTableOk`).  The old string-literal rule (con-leche task #662) expands
a string literal against a `String.ofList` application (`strOfListExpand`) under its
guard (`ofListOn`).

The proofs are `sym only [bridge_grind] => vcgen […] <;> finish`; each con-leche
function is restated once as an equation over tags and projections (`litProj?_eq`,
`strOfListExpand_eq`) or over a table lookup (`tableOkAt`).
-/
module

import ConRon.Bridge.Core.Walks.StrLit
import ConRon.Bridge.Core.Walks.StrCtor
public import ConRon.Bridge.Core.Walks.PropRead
import ConRon.Bridge.Core.Walks.Proj
import ConRon.Bridge.Specs
import ConRon.Bridge.GrindAttr

public section

namespace ConRon.Bridge.Core

set_option autoImplicit false
set_option experimental.vcgen true
set_option maxHeartbeats 1000000

open ConLeche ConRon.Arena ConRon.Bridge Std.WP
open scoped Lean.Order

variable {mode : CheckMode} {eager : Bool} {env : Env} {fe : IFEnv}

/-! ## The projection table, as `grind` reads it

The projection table's entries as `grind` reads them: a lookup's answer as
ONE named predicate (`ProjAns`), a denoting entry's fields as equations
(`EntryFields`), a found entry as `some` of its projection (`projOf_eta`),
and the lookup in that shape (`projAnsAt`). -/

/-- con-leche: none — the index's projection-table answer against the
environment's: a found entry denotes the environment's (which is found), a
miss is a miss. -/
@[expose] def ProjAns (st : EStore) : Option IProjEntry → Option ProjEntry → Prop
  | some en, o => denoteProjEntry st en = o ∧ o.isSome = true
  | none, o => o = none

/-- con-leche: none — `ProjAns` at a found entry. -/
@[bridge_grind =] theorem ProjAns.some_eq (st : EStore) (en : IProjEntry) (o : Option ProjEntry) :
    ProjAns st (some en) o = (denoteProjEntry st en = o ∧ o.isSome = true) := rfl

/-- con-leche: none — a found entry is `some` of its projection. -/
theorem projOf_eta {o : Option ProjEntry} (h : o.isSome = true) : o = some (projOf o) := by
  cases o with
  | none => cases h
  | some p => rfl
grind_pattern [bridge_grind] projOf_eta => o.isSome

/-- con-leche: none — a denoting entry's comparable fields: the constructor
and level-parameter handles denote the entry's, the counts are shared. -/
def EntryFields (st : EStore) (en : IProjEntry) : Option ProjEntry → Prop
  | some p => denoteN st.ns en.ctor = some p.ctor ∧
      Frontend.denoteNList st.ns en.levelParams = some p.levelParams ∧
      p.numParams = en.numParams ∧ p.numFields = en.numFields
  | none => True

/-- con-leche: none — `denoteProjEntry_inv`'s comparable fields, keyed by the
entry's denotation. -/
theorem entryFields (st : EStore) (en : IProjEntry) :
    EntryFields st en (denoteProjEntry st en) := by
  cases h : denoteProjEntry st en with
  | none => trivial
  | some p =>
    obtain ⟨_, hl, hc, _, _, hnp, hnf⟩ := denoteProjEntry_inv h
    exact ⟨hc, hl, hnp, hnf⟩
grind_pattern [bridge_grind] entryFields => denoteProjEntry st en

/-- con-leche: none — `EntryFields` at a denoting entry. -/
theorem EntryFields.some {st : EStore} {en : IProjEntry} {p : ProjEntry}
    (H : EntryFields st en (some p)) :
    denoteN st.ns en.ctor = some p.ctor ∧
      Frontend.denoteNList st.ns en.levelParams = some p.levelParams ∧
      p.numParams = en.numParams ∧ p.numFields = en.numFields := H
grind_pattern [bridge_grind] EntryFields.some => EntryFields st en (some p)

/-- con-leche: ConLeche/Kernel/FEnv.lean:256-260 FEnv.findProj? — `findProjAt`
with its answer as `ProjAns`, at the lookup, the environment's lookup and a
handle denoting its name (`findProjAt`'s keys). -/
theorem projAnsAt {s : AState} {T : NIdx} {i : Nat} {Tn : ConLeche.Name}
    (hok : CheckOK eager env fe s) (hT : denoteN s.store.ns T = some Tn) :
    ProjAns s.store (fe.findProj? T i) (env.findProj? Tn i) := by
  have h6 := findProjAt (i := i) hok hT
  cases r : fe.findProj? T i with
  | none => rw [r] at h6; exact (Option.some.inj h6).symm
  | some en =>
    rw [r] at h6
    simp only [denoteProjEntryO, Option.map_eq_some_iff] at h6
    obtain ⟨p, hp, hq⟩ := h6
    exact ⟨hp.trans hq, by rw [← hq]; rfl⟩
grind_pattern [bridge_grind] projAnsAt =>
  CheckOK eager env fe s, fe.findProj? T i, env.findProj? Tn i where
  guard denoteN s.store.ns T = some Tn

/-! ## The literals' structures: `strTableOk`, `byteTableOk`

A literal's structure is the one its constructor form names when its projection
table says so (con-leche's `strTableOk`/`byteTableOk`): one table lookup, read as
`tableOkAt` on both sides. -/

/-- con-leche: ConLeche/Kernel/CoreDefs.lean:399-406 strTableOk
con-leche: ConLeche/Kernel/CoreDefs.lean:513-520 byteTableOk — the table entry names `C`
as the level-free constructor of `np` parameters and `nf` fields. -/
@[expose] def tableOkAt : Option ProjEntry → ConLeche.Name → Nat → Nat → Bool
  | some e, C, np, nf =>
    e.ctor == C && e.numParams == np && e.numFields == nf && e.levelParams.isEmpty
  | none, _, _, _ => false

/-- con-leche: ConLeche/Kernel/CoreDefs.lean:399-406 strTableOk — as `tableOkAt`. -/
theorem strTableOk_eq (env : Env) :
    ConLeche.strTableOk env =
      tableOkAt (env.findProj? ConLeche.stringName 1) ConLeche.stringOfByteArrayName 0 2 := by
  cases h : env.findProj? ConLeche.stringName 1 <;> simp [ConLeche.strTableOk, h, tableOkAt]

/-- con-leche: ConLeche/Kernel/CoreDefs.lean:513-520 byteTableOk — as `tableOkAt`. -/
theorem byteTableOk_eq (env : Env) :
    ConLeche.byteTableOk env =
      tableOkAt (env.findProj? ConLeche.byteArrayName 0) ConLeche.byteArrayMkName 0 1 := by
  cases h : env.findProj? ConLeche.byteArrayName 0 <;> simp [ConLeche.byteTableOk, h, tableOkAt]

/-- con-leche: ConLeche/Kernel/CoreDefs.lean:399-406 strTableOk
con-leche: ConLeche/Kernel/CoreDefs.lean:513-520 byteTableOk — **the twin's table test is
`tableOkAt`** at whatever the two name handles denote. -/
theorem projTableOk_rel {s : AState} (hok : CheckOK eager env fe s) {t ctor : NIdx}
    {i np nf : Nat} (ht : (denoteN s.store.ns t).isSome = true)
    (hc : (denoteN s.store.ns ctor).isSome = true) :
    ConRon.Arena.projTableOk fe t i ctor np nf =
      tableOkAt (env.findProj? ((denoteN s.store.ns t).getD default) i)
        ((denoteN s.store.ns ctor).getD default) np nf := by
  obtain ⟨T, hT⟩ := Option.isSome_iff_exists.mp ht
  obtain ⟨C, hC⟩ := Option.isSome_iff_exists.mp hc
  rw [hT, hC, Option.getD_some, Option.getD_some]
  have hA := projAnsAt (i := i) hok hT
  simp only [ConRon.Arena.projTableOk]
  cases r : fe.findProj? t i with
  | none =>
    rw [r] at hA
    simp only [ProjAns] at hA
    rw [hA]; rfl
  | some en =>
    rw [r] at hA
    obtain ⟨hden, hsome⟩ := hA
    obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp hsome
    rw [hp] at hden
    have hF := entryFields s.store en
    rw [hden] at hF
    obtain ⟨hctor, hlps, hnp, hnf⟩ := hF
    rw [hp]
    simp only [tableOkAt]
    rw [beq_handle_eq hok.state.wf hctor hC, isEmpty_of_denoteNList hlps, hnp, hnf]
grind_pattern [bridge_grind] projTableOk_rel =>
  ConRon.Arena.projTableOk fe t i ctor np nf, CheckOK eager env fe s

/-- con-leche: ConLeche/Kernel/CoreDefs.lean:399-406 strTableOk — **THEOREM 1 for
`strTableOk`**. -/
theorem strTableOk_spec (s₀ : AState) (hok : CheckOK eager env fe s₀) :
    ⦃fun s => s = s₀⦄ ConRon.Arena.strTableOk fe
    ⦃fun b s' => s' = s₀ ∧ b = ConLeche.strTableOk env; ⊤⦄ := by
  sym only [bridge_grind, strTableOk_eq, Option.getD_some] =>
    vcgen [ConRon.Arena.strTableOk, ConRon.Arena.pinString,
      ConRon.Arena.pinStringOfByteArray, pinAt_specE] <;> finish

/-- con-leche: ConLeche/Kernel/CoreDefs.lean:513-520 byteTableOk — **THEOREM 1 for
`byteTableOk`**. -/
theorem byteTableOk_spec (s₀ : AState) (hok : CheckOK eager env fe s₀) :
    ⦃fun s => s = s₀⦄ ConRon.Arena.byteTableOk fe
    ⦃fun b s' => s' = s₀ ∧ b = ConLeche.byteTableOk env; ⊤⦄ := by
  sym only [bridge_grind, byteTableOk_eq, Option.getD_some] =>
    vcgen [ConRon.Arena.byteTableOk, ConRon.Arena.pinByteArray,
      ConRon.Arena.pinByteArrayMk, pinAt_specE] <;> finish

/-! ## The old string-literal rule's guard and expansion (con-leche task #662) -/

/-- con-leche: ConLeche/Kernel/CoreDefs.lean:466-471 ofListOn — **THEOREM 1 for
`ofListOn`**: the table, then the three stored declarations, short-circuiting as the
cited `&&` chain. -/
theorem ofListOn_spec (s₀ : AState) (hok : CheckOK eager env fe s₀) :
    ⦃fun s => s = s₀⦄ ConRon.Arena.ofListOn fe
    ⦃fun b s' => CheckOK eager env fe s' ∧ Ext s₀.store s'.store ∧
        s'.pins = s₀.pins ∧ b = ConLeche.ofListOn env; ⊤⦄ := by
  sym only [bridge_grind, ConLeche.ofListOn] =>
    vcgen [ConRon.Arena.ofListOn, ConRon.Arena.pinStringOfList, ConRon.Arena.pinCharOfNat,
      ConRon.Arena.pinChar, pinAt_specE, strTableOk_spec (eager := eager) (env := env) (fe := fe),
      stringOfListOk_spec (eager := eager) (env := env) (fe := fe)
        (oc' := env.find? ConLeche.stringOfListName),
      charOfNatOk_spec (eager := eager) (env := env) (fe := fe)
        (oc' := env.find? ConLeche.charOfNatName),
      charTyOk_spec (eager := eager) (env := env) (fe := fe)
        (oc' := env.find? ConLeche.charName)] <;> finish

/-- con-leche: ConLeche/Kernel/CoreDefs.lean:473-480 strOfListExpand — the function as ONE
equation over the tags and the projections. -/
theorem strOfListExpand_eq (x y : Expr) :
    ConLeche.strOfListExpand env x y =
      if exprTag x = ETag.lit ∧ (litStr? (exprLit x)).isSome ∧ exprTag y = ETag.app ∧
          exprTag (exprFn y) = ETag.const ∧ exprConstLevels (exprFn y) = [] ∧
          exprConstName (exprFn y) = ConLeche.stringOfListName ∧ ConLeche.ofListOn env = true
      then some (ConLeche.strLitOfList ((litStr? (exprLit x)).getD ""))
      else none := by
  cases x with
  | lit l =>
    cases l with
    | strVal s =>
      cases y with
      | app f a =>
        cases f with
        | const c us =>
          cases us with
          | nil =>
            simp only [ConLeche.strOfListExpand, exprTag, exprLit, exprFn, exprConstLevels,
              exprConstName, litStr?, Option.isSome_some, Option.getD_some, true_and]
            by_cases hc : c = ConLeche.stringOfListName <;> simp [hc]
          | cons u us => simp [ConLeche.strOfListExpand, exprTag, exprFn, exprConstLevels]
        | _ => simp [ConLeche.strOfListExpand, exprTag, exprFn, ETag.const, ETag.bvar,
            ETag.fvar, ETag.sort, ETag.app, ETag.lam, ETag.forallE, ETag.letE, ETag.lit, ETag.proj]
      | _ => simp [ConLeche.strOfListExpand, exprTag, ETag.app, ETag.bvar, ETag.fvar,
          ETag.sort, ETag.const, ETag.lam, ETag.forallE, ETag.letE, ETag.lit, ETag.proj]
    | _ => simp [ConLeche.strOfListExpand, exprLit, litStr?]
  | _ => simp [ConLeche.strOfListExpand, exprTag, ETag.lit, ETag.bvar, ETag.fvar, ETag.sort,
      ETag.const, ETag.app, ETag.lam, ETag.forallE, ETag.letE, ETag.proj]

/-- con-leche: ConLeche/Kernel/CoreDefs.lean:473-480 strOfListExpand — the twin with its
literal arm one constructor deep (`litStr?` reads the literal). -/
theorem strOfListExpand_split (a b : EIdx) :
    ConRon.Arena.strOfListExpand fe a b =
      (if a.tag == ETag.lit && b.tag == ETag.app then do
        match ← viewLit a with
        | none => failDanglingE
        | some l =>
          match litStr? l with
          | some s =>
            match ← viewApp b with
            | none => failDanglingE
            | some (f, _) =>
              if f.tag == ETag.const then
                match ← viewConst f with
                | none => failDanglingE
                | some (c, us) => do
                  let el ← emptyLevels
                  let sl ← pinStringOfList
                  if us == el && c == sl then
                    if (← ConRon.Arena.ofListOn fe) then
                      let x ← ConRon.Arena.strLitOfList s
                      pure (some x)
                    else pure none
                  else pure none
              else pure none
          | none => pure none
      else pure none) := by
  unfold ConRon.Arena.strOfListExpand
  split
  · congr 1; funext o
    cases o with
    | none => rfl
    | some l => cases l <;> rfl
  · rfl

section StrOfList

/-! The head is compared against a pin and its levels against the empty list: the
handles as their names' and lists' (`Bridge/Grind.lean` §6), for this walk only. -/

local grind_pattern [bridge_grind] nameIdx => denoteN st.ns n
local grind_pattern [bridge_grind] NameIdx.some => NameIdx st n (some nm)
local grind_pattern [bridge_grind] lsIdxAt => denoteLs st.lss n
local grind_pattern [bridge_grind] LsIdxAt.some => LsIdxAt st n (some ls)

/-- con-leche: ConLeche/Kernel/CoreDefs.lean:473-480 strOfListExpand — **THEOREM 1 for
`strOfListExpand`**: the old rule's expansion of a string literal against a
`String.ofList` application. -/
theorem strOfListExpand_spec (s₀ : AState) (a b : EIdx) (x y : Expr)
    (hok : CheckOK eager env fe s₀) (hx : denoteE s₀.store a = some x)
    (hy : denoteE s₀.store b = some y) :
    ⦃fun s => s = s₀⦄ ConRon.Arena.strOfListExpand fe a b
    ⦃fun r s' => CheckOK eager env fe s' ∧ Ext s₀.store s'.store ∧
        s'.pins = s₀.pins ∧ denoteEO s'.store r = some (ConLeche.strOfListExpand env x y); ⊤⦄ := by
  sym only [bridge_grind, strOfListExpand_eq, Option.getD_some] =>
    vcgen [strOfListExpand_split, ConRon.Arena.viewLit, ConRon.Arena.emptyLevels,
      ConRon.Arena.pinStringOfList, pinAt_specE,
      ofListOn_spec (eager := eager) (env := env) (fe := fe),
      strLitOfList_spec (eager := eager) (env := env) (fe := fe)] <;> finish

end StrOfList

/-! ## The projection of a literal -/

/-- con-leche: ConLeche/Kernel/CoreDefs.lean:522-537 litProj? — at a literal. -/
@[expose] def litProjL (env : Env) (sn : ConLeche.Name) (i : Nat) : Literal → Option Expr
  | .strVal s =>
    if sn == ConLeche.stringName && i == 0 && ConLeche.strLitStored env &&
        ConLeche.strTableOk env then some (.lit (.byteArrayVal s.toUTF8)) else none
  | .byteArrayVal b =>
    if sn == ConLeche.byteArrayName && i == 0 && ConLeche.byteLitStored env &&
        ConLeche.byteTableOk env then some (ConLeche.byteLitData b) else none
  | .natVal _ => none
attribute [bridge_grind =] litProjL

/-- con-leche: ConLeche/Kernel/CoreDefs.lean:522-537 litProj? — the function as ONE
equation over the tag and the literal. -/
theorem litProj?_eq (sn : ConLeche.Name) (i : Nat) (x : Expr) :
    ConLeche.litProj? env sn i x =
      if exprTag x = ETag.lit then litProjL env sn i (exprLit x) else none := by
  cases x with
  | lit l => cases l <;> rfl
  | _ => rfl

/-- con-leche: ConLeche/Kernel/CoreDefs.lean:522-537 litProj? — a literal's projection
mentions no free variable. -/
theorem litProj?_WScoped {sn : ConLeche.Name} {i d : Nat} {x y : Expr}
    (h : ConLeche.litProj? env sn i x = some y) : Expr.WScoped d y := by
  unfold ConLeche.litProj? at h
  split at h
  · split at h
    · cases h; simp [Expr.WScoped]
    · cases h
  · split at h
    · cases h; exact byteLitData_WScoped _ d
    · cases h
  · cases h

section LitProj

/-! The structure name is compared against a pin: the name handles as `idxOfName`
(`Bridge/Grind.lean` §6), for this walk only. -/

local grind_pattern [bridge_grind] nameIdx => denoteN st.ns n
local grind_pattern [bridge_grind] NameIdx.some => NameIdx st n (some nm)

/-- con-leche: ConLeche/Kernel/CoreDefs.lean:522-537 litProj? — **THEOREM 1 for
`litProj?`**: field 0 of `String` at a string literal, field 0 of `ByteArray` at a byte
array literal, each under its guard; `none` elsewhere. -/
theorem litProj?_spec (s₀ : AState) (sn : NIdx) (i : Nat) (c : EIdx) (nm : ConLeche.Name)
    (x : Expr) (hok : CheckOK eager env fe s₀) (hsn : denoteN s₀.store.ns sn = some nm)
    (hx : denoteE s₀.store c = some x) :
    ⦃fun s => s = s₀⦄ ConRon.Arena.litProj? fe sn i c
    ⦃fun r s' => CheckOK eager env fe s' ∧ Ext s₀.store s'.store ∧
        s'.pins = s₀.pins ∧ denoteEO s'.store r = some (ConLeche.litProj? env nm i x); ⊤⦄ := by
  sym only [bridge_grind, litProj?_eq, hok.strLitEq, hok.byteLitEq] =>
    vcgen [ConRon.Arena.litProj?, ConRon.Arena.viewLit, ConRon.Arena.pinString,
      ConRon.Arena.pinByteArray, pinAt_specE,
      strTableOk_spec (eager := eager) (env := env) (fe := fe),
      byteTableOk_spec (eager := eager) (env := env) (fe := fe),
      byteLitData_spec (eager := eager) (env := env) (fe := fe),
      internE_specC (eager := eager) (env := env) (fe := fe)] <;> finish

end LitProj

section Census

#print axioms projTableOk_rel
#print axioms strTableOk_spec
#print axioms byteTableOk_spec
#print axioms ofListOn_spec
#print axioms strOfListExpand_spec
#print axioms litProj?_WScoped
#print axioms litProj?_spec

end Census

end ConRon.Bridge.Core
