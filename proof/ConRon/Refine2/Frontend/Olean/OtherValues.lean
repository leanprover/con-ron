/-
# `ConRon.Refine2.Frontend.Olean.OtherValues` — the values no check reads

**Task #206, Theorem 2** (upstream task #651).  A check reads the value of the theorem it checks
and nothing else; the run reads the others once each (`records::read_other_values`), so that a
malformed value fails the run.  Against the twin's `readOtherValues`:

* `value_code` is `valueCode`: a theorem's value as a reference, if its handle is a `bvar`;
* `loaded_value_codes` is `loadedValueCodes`, `all_value_codes` is `allValueCodes` (the closure's
  references, `OleanRead.value_codes`);
* `checked_codes` is `checkedCodes`, membership for membership (`CodeSetRel`: the Rust's table is
  `bool`-valued, the twin's a `Std.HashSet`);
* `read_other_values_go`'s loop is `readOtherValuesGo` over the references from `k` on, each read
  `read_value_refines`, and `read_other_values_refines` the whole: the accept only, as every read
  that reaches a file (`FsRel` relates `Ok` answers).
-/
import ConRon.Refine2.Frontend.Olean.ReadValue

open Aeneas Aeneas.Std Result
open ConRon.Generated
open frontend.olean.lazy (value_code loaded_value_codes loaded_value_codes_loop)
open frontend.olean.records (all_value_codes all_value_codes_loop checked_codes checked_codes_loop
  read_other_values read_other_values_go read_other_values_go_loop)

attribute [-grind] U32.bv_eq_imp_eq UScalar.val_eq_imp

namespace ConRon.Refine2.Frontend.Olean

open ConRon.Arena
open ConRon.Arena.Frontend.Olean (valueCode loadedValueCodes allValueCodes checkedCodes
  readOtherValuesGo readOtherValues readValue)
open ConRon.Refine.HashMap2 (Inv toFun)
open ConRon.Refine.HashMap (uscalar_add_eq)

/-! ## A theorem's value as a reference -/

/-- **`value_code` is `valueCode`.** -/
theorem value_code_eq {pers : arena.store.PersTier} {rs : arena.store.EStore} {ls : EStore}
    (hs : StoreRel pers rs ls) {v : arena.handle.EIdx} {o : Option Std.U64}
    (h : value_code pers rs v = ok o) : o.map (·.val) = valueCode ls (absEIdx v) := by
  rw [value_code] at h
  obtain ⟨t, ht, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
  have htag := eidx_tag_abs ht
  rw [valueCode]
  by_cases htb : t = arena.handle.ETAG_BVAR
  · rw [ite_eq_left htb] at h
    have e := estore_view_bvar_abs hs h
    have hb : ((absEIdx v).tag == ETag.bvar) = true := by
      rw [htag, htb]; simp [arena.handle.ETAG_BVAR, ETag.bvar, ConRon.Refine2.absU32]
    rw [ite_eq_left hb, e]
  · rw [ite_eq_right htb] at h
    obtain rfl := (Result.ok_injective h).symm
    have hb : ¬ ((absEIdx v).tag == ETag.bvar) = true := by
      intro hb
      apply htb
      rw [htag] at hb
      have h0 : ConRon.Refine2.absU32 t = 0 := by simpa [ETag.bvar] using hb
      have h1 := congrArg UInt32.toNat h0
      rw [ConRon.Refine2.absU32_toNat] at h1
      simp only [arena.handle.ETAG_BVAR]
      exact Std.UScalar.eq_of_val_eq (by simpa using h1)
    rw [ite_eq_right hb]
    rfl

/-! ## The references of a load -/

/-- The twin's step of `loadedValueCodes`: a constant's reference pushed, if it has one. -/
def codeStep (st : EStore) (out : Array Nat) (c : Arena.Frontend.Olean.CEntry) : Array Nat :=
  match (match c.c.kind with
    | .thm v _ => valueCode st v
    | _ => none) with
  | some code => out.push code
  | none => out

theorem loadedValueCodes_eq (st : EStore) (l : Arena.Frontend.Olean.Loaded) (out : Array Nat) :
    loadedValueCodes st l out = l.constants.toList.foldl (codeStep st) out := by
  rw [loadedValueCodes, Array.foldl_toList]
  rfl

/-- A constant's reference, the Rust's against the twin's. -/
theorem entry_code_rel {pers : arena.store.PersTier} {rs : arena.store.EStore} {ls : EStore}
    (hs : StoreRel pers rs ls) {c : frontend.olean.lazy.CEntry}
    {c' : Arena.Frontend.Olean.CEntry} (hc : CEntryRel c c') {code : Option Std.U64}
    (h : (match c.c.kind with
      | frontend.olean.spec.CKindF.Ax _ => ok none
      | frontend.olean.spec.CKindF.Defn _ _ _ => ok none
      | frontend.olean.spec.CKindF.Thm v _ => value_code pers rs v
      | frontend.olean.spec.CKindF.Opaq _ _ => ok none
      | frontend.olean.spec.CKindF.Quot _ => ok none
      | frontend.olean.spec.CKindF.Induct _ _ _ _ _ _ _ _ => ok none
      | frontend.olean.spec.CKindF.Ctor _ _ _ _ _ => ok none
      | frontend.olean.spec.CKindF.Recur _ _ _ _ _ _ _ _ => ok none : Result (Option Std.U64)) =
        ok code) :
    code.map (·.val) = (match c'.c.kind with
      | .thm v _ => valueCode ls v
      | _ => none) := by
  have hk := hc.1.kind
  revert h hk
  cases c.c.kind <;> cases c'.c.kind <;> intro h hk <;> simp only [KindRel] at hk <;>
    first
    | (cases Result.ok_injective h; rfl)
    | (rw [← hk.1]; exact value_code_eq hs h)

/-- **`loaded_value_codes`' loop is the twin's fold** over the constants from `i` on. -/
theorem loaded_value_codes_loop_rel {pers : arena.store.PersTier} {rs : arena.store.EStore}
    {ls : EStore} (hs : StoreRel pers rs ls) {l : frontend.olean.lazy.Loaded}
    {l' : Arena.Frontend.Olean.Loaded} (hl : LoadedRel l l') :
    ∀ (n : Nat) (out : alloc.vec.Vec Std.U64) (i : Std.Usize) {o},
      l.constants.val.length - i.val = n →
      loaded_value_codes_loop pers rs l out i = ok o →
      (o.val.map (·.val)).toArray =
        (l'.constants.toList.drop i.val).foldl (codeStep ls) (out.val.map (·.val)).toArray := by
  have hlen := hl.constants.length_eq
  intro n
  induction n with
  | zero =>
    intro out i o hn h
    rw [loaded_value_codes_loop, ite_eq_right (by scalar_tac)] at h
    cases Result.ok_injective h
    rw [List.drop_eq_nil_of_le (by omega)]
    rfl
  | succ n ih =>
    intro out i o hn h
    have hlt : i.val < l.constants.val.length := by omega
    rw [loaded_value_codes_loop, ite_eq_left (by scalar_tac)] at h
    peel h as c, hc
    have hc0 := ConRon.Refine.ExprOps.vec_index_getElem? hc
    obtain ⟨c', hc', hcr⟩ := forall₂_getElem? hl.constants hc0
    peel h as code, hcode
    have ecode := entry_code_rel hs hcr hcode
    peel h as out1, hout1
    peel h as i2, hi2
    have hi2v := uscalar_add_eq hi2
    have e := ih out1 i2 (by rw [hi2v]; simp; omega) h
    rw [e]
    conv_rhs => rw [List.drop_eq_getElem_cons (by rw [← hlen]; exact hlt)]
    rw [List.getElem?_eq_some_iff] at hc'
    obtain ⟨_, hc'⟩ := hc'
    rw [List.foldl_cons, hc', hi2v]
    simp only [show (1#usize : Std.Usize).val = 1 from rfl]
    congr 1
    unfold codeStep
    rw [← ecode]
    cases code with
    | none =>
      cases Result.ok_injective hout1
      rfl
    | some x =>
      simp only at hout1
      rw [ConRon.Refine.vec_push_val hout1]
      simp

/-- **`loaded_value_codes` is `loadedValueCodes`**: the references of a load's theorems' values,
pushed onto `out`. -/
theorem loaded_value_codes_rel {pers : arena.store.PersTier} {rs : arena.store.EStore}
    {ls : EStore} (hs : StoreRel pers rs ls) {l : frontend.olean.lazy.Loaded}
    {l' : Arena.Frontend.Olean.Loaded} (hl : LoadedRel l l') {out o : alloc.vec.Vec Std.U64}
    (h : loaded_value_codes pers rs l out = ok o) :
    (o.val.map (·.val)).toArray = loadedValueCodes ls l' (out.val.map (·.val)).toArray := by
  rw [loaded_value_codes] at h
  rw [loadedValueCodes_eq]
  simpa using loaded_value_codes_loop_rel hs hl _ out 0#usize rfl h

/-- `loaded_value_codes` onto a new vector (the worker's home, `driver::worker::module_read`) is
`loadedValueCodes … #[]`. -/
theorem loaded_value_codes_new_rel {pers : arena.store.PersTier} {rs : arena.store.EStore}
    {ls : EStore} (hs : StoreRel pers rs ls) {l : frontend.olean.lazy.Loaded}
    {l' : Arena.Frontend.Olean.Loaded} (hl : LoadedRel l l') {o : alloc.vec.Vec Std.U64}
    (h : loaded_value_codes pers rs l (alloc.vec.Vec.new Std.U64) = ok o) :
    o.val.map (·.val) = (loadedValueCodes ls l' #[]).toList := by
  exact congrArg Array.toList (loaded_value_codes_rel hs hl h)

/-- **`all_value_codes`' loop is the twin's fold** over the loads from `i` on. -/
theorem all_value_codes_loop_rel {pers : arena.store.PersTier} {rs : arena.store.EStore}
    {ls : EStore} (hs : StoreRel pers rs ls) {v : alloc.vec.Vec frontend.olean.lazy.Loaded}
    {v' : List Arena.Frontend.Olean.Loaded} (hv : List.Forall₂ LoadedRel v.val v') :
    ∀ (n : Nat) (out : alloc.vec.Vec Std.U64) (i : Std.Usize) {o},
      v.val.length - i.val = n →
      all_value_codes_loop pers rs v out i = ok o →
      (o.val.map (·.val)).toArray =
        (v'.drop i.val).foldl (fun out l => loadedValueCodes ls l out)
          (out.val.map (·.val)).toArray := by
  have hlen := hv.length_eq
  intro n
  induction n with
  | zero =>
    intro out i o hn h
    rw [all_value_codes_loop, ite_eq_right (by scalar_tac)] at h
    cases Result.ok_injective h
    rw [List.drop_eq_nil_of_le (by omega)]
    rfl
  | succ n ih =>
    intro out i o hn h
    have hlt : i.val < v.val.length := by omega
    rw [all_value_codes_loop, ite_eq_left (by scalar_tac)] at h
    peel h as l, hl
    have hl0 := ConRon.Refine.ExprOps.vec_index_getElem? hl
    obtain ⟨l', hl', hlr⟩ := forall₂_getElem? hv hl0
    peel h as out1, hout1
    have e1 := loaded_value_codes_rel hs hlr hout1
    peel h as i2, hi2
    have hi2v := uscalar_add_eq hi2
    have e := ih out1 i2 (by rw [hi2v]; simp; omega) h
    rw [e]
    conv_rhs => rw [List.drop_eq_getElem_cons (by rw [← hlen]; exact hlt)]
    rw [List.getElem?_eq_some_iff] at hl'
    obtain ⟨_, hl'⟩ := hl'
    rw [List.foldl_cons, hl', hi2v, e1]
    rfl

/-- **`all_value_codes` is `allValueCodes`**: the references of every theorem's value of the
loads, in order. -/
theorem all_value_codes_rel {pers : arena.store.PersTier} {rs : arena.store.EStore}
    {ls : EStore} (hs : StoreRel pers rs ls) {v : alloc.vec.Vec frontend.olean.lazy.Loaded}
    {v' : Array Arena.Frontend.Olean.Loaded} (hv : List.Forall₂ LoadedRel v.val v'.toList)
    {o : alloc.vec.Vec Std.U64} (h : all_value_codes pers rs v = ok o) :
    o.val.map (·.val) = (allValueCodes ls v').toList := by
  rw [all_value_codes] at h
  have e := all_value_codes_loop_rel hs hv _ _ 0#usize rfl h
  have e0 : (List.map (fun x : Std.U64 => x.val) (alloc.vec.Vec.new Std.U64).val).toArray = #[] :=
    rfl
  rw [e0, show (0#usize : Std.Usize).val = 0 from rfl, List.drop_zero] at e
  rw [allValueCodes, ← Array.foldl_toList, ← e]

/-! ## The checked references -/

/-- **A set of references**, membership for membership: the Rust's table is `bool`-valued and
the twin's a `Std.HashSet`. -/
def CodeSetRel (rm : ron.hashmap2.HashMap2 Std.U64 Bool) (S : Std.HashSet Nat) : Prop :=
  (∀ k, (toFun rm k).isSome = S.contains k.val) ∧ Inv hU64 rm

/-- The twin's step of `checkedCodes`. -/
def checkStep (st : EStore) (s : Std.HashSet Nat) (d : IDeclaration) : Std.HashSet Nat :=
  match (match d with
    | .thmDecl _ v => valueCode st v
    | _ => none) with
  | some code => s.insert code
  | none => s

theorem checkedCodes_eq (st : EStore) (ds : Array IDeclaration) :
    checkedCodes st ds = ds.toList.foldl (checkStep st) {} := by
  rw [checkedCodes, Array.foldl_toList]
  rfl

/-- The set's insert (the Rust records `true`). -/
theorem code_insert_rel {rm : ron.hashmap2.HashMap2 Std.U64 Bool} {S : Std.HashSet Nat}
    (hs : CodeSetRel rm S) {c : Std.U64} {old m'}
    (h : ron.hashmap2.HashMap2.insert hU64 eU64 rm c true = ok (old, m')) :
    CodeSetRel m' (S.insert c.val) := by
  obtain ⟨hinv', -, htf, -⟩ := ConRon.Refine.HashMap2.insert_refines_gen (P := fun _ => True)
    u64Eq2Fwd hs.2 ConRon.Refine.HashMap2.KeysOk_true trivial h
  refine ⟨fun k => ?_, hinv'⟩
  rw [htf, Std.HashSet.contains_insert]
  by_cases hk : k = c
  · subst hk; simp
  · have hne : (c.val == k.val) = false := by
      simp only [beq_eq_false_iff_ne, ne_eq]
      exact fun h' => hk (UScalar.eq_of_val_eq h').symm
    rw [Function.update_of_ne hk, hs.1 k, hne, Bool.false_or]

/-- **`checked_codes`' loop is the twin's fold** over the records from `i` on. -/
theorem checked_codes_loop_rel {pers : arena.store.PersTier} {rs : arena.store.EStore}
    {ls : EStore} (hs : StoreRel pers rs ls) {ds : alloc.vec.Vec arena.env.IDeclaration} :
    ∀ (n : Nat) (s : ron.hashmap2.HashMap2 Std.U64 Bool) (S : Std.HashSet Nat) (i : Std.Usize) {o},
      ds.val.length - i.val = n → CodeSetRel s S →
      checked_codes_loop pers rs ds s i = ok o →
      CodeSetRel o ((ds.val.drop i.val).map absIDeclaration |>.foldl (checkStep ls) S) := by
  intro n
  induction n with
  | zero =>
    intro s S i o hn hS h
    rw [checked_codes_loop, ite_eq_right (by scalar_tac)] at h
    cases Result.ok_injective h
    rw [List.drop_eq_nil_of_le (by omega)]
    exact hS
  | succ n ih =>
    intro s S i o hn hS h
    have hlt : i.val < ds.val.length := by omega
    rw [checked_codes_loop, ite_eq_left (by scalar_tac)] at h
    peel h as d, hd
    have hd0 := ConRon.Refine.ExprOps.vec_index_getElem? hd
    peel h as code, hcode
    have ecode : code.map (·.val) = (match absIDeclaration d with
        | .thmDecl _ v => valueCode ls v
        | _ => none) := by
      cases d <;> simp only [absIDeclaration] at hcode ⊢ <;>
        first
        | (cases Result.ok_injective hcode; rfl)
        | exact value_code_eq hs hcode
    peel h as s1, hs1
    have hS1 : CodeSetRel s1 (checkStep ls S (absIDeclaration d)) := by
      unfold checkStep
      rw [← ecode]
      cases code with
      | none =>
        cases Result.ok_injective hs1
        exact hS
      | some x =>
        simp only at hs1
        peel hs1 as q, hq
        obtain ⟨old, m'⟩ := q
        cases Result.ok_injective hs1
        exact code_insert_rel hS hq
    peel h as i2, hi2
    have hi2v := uscalar_add_eq hi2
    have e := ih s1 _ i2 (by rw [hi2v]; simp; omega) hS1 h
    rw [List.drop_eq_getElem_cons hlt]
    rw [List.getElem?_eq_some_iff] at hd0
    obtain ⟨_, hd0⟩ := hd0
    rw [List.map_cons, List.foldl_cons, hd0]
    rw [hi2v] at e
    simpa using e

/-- **`checked_codes` is `checkedCodes`**, membership for membership. -/
theorem checked_codes_rel {pers : arena.store.PersTier} {rs : arena.store.EStore} {ls : EStore}
    (hs : StoreRel pers rs ls) {ds : alloc.vec.Vec arena.env.IDeclaration}
    {ds' : Array IDeclaration} (hds : ds.val.map absIDeclaration = ds'.toList)
    {o : ron.hashmap2.HashMap2 Std.U64 Bool} (h : checked_codes pers rs ds = ok o) :
    CodeSetRel o (checkedCodes ls ds') := by
  rw [checked_codes] at h
  peel h as s, hs0
  obtain ⟨hinv0, -, hnone⟩ := ConRon.Refine.HashMap2.new_refines (HashableInst := hU64) hs0
  have hS0 : CodeSetRel s {} := ⟨fun k => by simp [hnone k], hinv0⟩
  have e := checked_codes_loop_rel hs _ s {} 0#usize rfl hS0 h
  rw [checkedCodes_eq, ← hds]
  simpa using e

/-! ## The values no check reads -/

section reads

variable {F : Type} {inst : frontend.checker_io.CheckerFs F} {fsv : F}
  {fs : Arena.Frontend.Olean.OleanFs}

/-- **`read_other_values_go`'s loop is `readOtherValuesGo`** over the references from `k` on:
the accept only, each value read by `read_value_refines`. -/
theorem read_other_values_go_loop_refines {pk : frontend.olean.spec.OleanPins}
    {pers : arena.store.PersTier} {sp : frontend.olean.files.Roots}
    {values : alloc.vec.Vec frontend.olean.records.ModRef}
    {values' : Array Arena.Frontend.Olean.ModRef}
    {seen : ron.hashmap2.HashMap2 Std.U64 Bool} {seen' : Std.HashSet Nat}
    {codes : alloc.vec.Vec Std.U64}
    (hfs : FsRel inst fsv fs) (hv : List.Forall₂ ModRefRel values.val values'.toList)
    (hseen : CodeSetRel seen seen') :
    ∀ (n : Nat) (k : Std.Usize) (c : frontend.olean.records.ValueCache)
      (c' : Arena.Frontend.Olean.ValueCache) (st : arena.monad.AState) (lst : AState) {s' c1},
      codes.val.length - k.val = n → VCRel c c' → AStateRel₀ pers st lst → AStateInv pers st →
      read_other_values_go_loop inst fsv pk pers st.store sp values seen c codes k =
        ok (.Ok (), s', c1) →
      ∃ lst', (readOtherValuesGo fs (absPins pk) (absRoots sp) values' seen' c'
          ((codes.val.drop k.val).map (·.val))).run lst = .ok (.ok (), lst') ∧
        AStateRel₀ pers (withStore st s') lst' ∧ AStateInv pers (withStore st s') := by
  intro n
  induction n with
  | zero =>
    intro k c c' st lst s' c1 hn hc hrel hinv h
    rw [read_other_values_go_loop, ite_eq_right (by scalar_tac)] at h
    obtain ⟨-, h2⟩ := Prod.mk.inj (Result.ok_injective h)
    obtain ⟨rfl, -⟩ := Prod.mk.inj h2
    rw [List.drop_eq_nil_of_le (by omega)]
    exact ⟨lst, rfl, hrel, hinv⟩
  | succ n ih =>
    intro k c c' st lst s' c1 hn hc hrel hinv h
    have hlt : k.val < codes.val.length := by omega
    rw [read_other_values_go_loop, ite_eq_left (by scalar_tac)] at h
    peel h as x, hx
    have hx0 := ConRon.Refine.ExprOps.vec_index_getElem? hx
    rw [List.getElem?_eq_some_iff] at hx0
    obtain ⟨_, hx0⟩ := hx0
    rw [List.drop_eq_getElem_cons hlt, hx0, List.map_cons]
    peel h as b, hb
    have eb := ConRon.Refine.HashMap2.contains_key_refines_gen (P := fun _ => True) u64Eq2Fwd
      hseen.2 ConRon.Refine.HashMap2.KeysOk_true trivial hb
    rw [hseen.1 x] at eb
    rw [readOtherValuesGo, ← eb]
    cases b with
    | true =>
      simp only [↓reduceIte] at h
      simp only [↓reduceIte]
      peel h as k1, hk1
      have hk1v := uscalar_add_eq hk1
      have e := ih k1 c c' st lst (by rw [hk1v]; simp; omega) hc hrel hinv h
      rw [hk1v] at e
      simpa using e
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at h ⊢
      obtain ⟨⟨r, ar1, c2⟩, hq, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
      cases r with
      | Err e =>
        obtain ⟨h1, -⟩ := Prod.mk.inj (Result.ok_injective h)
        cases h1
      | Ok e =>
        obtain ⟨c2', lst1, hx1, hc2, hrel1, hinv1⟩ := read_value_refines hfs hv hc hrel hinv hq
        peel h as k1, hk1
        have hk1v := uscalar_add_eq hk1
        have e2 := ih k1 c2 c2' (withStore st ar1) lst1 (by rw [hk1v]; simp; omega) hc2 hrel1
          hinv1 h
        rw [hk1v] at e2
        obtain ⟨lst', hx', hrel', hinv'⟩ := e2
        refine ⟨lst', ?_, hrel', hinv'⟩
        rw [StateT.run_bind, hx1]
        exact hx'

/-- **`read_other_values`' accept is `readOtherValues`'s**: the references of `codes` no theorem's
record of `checked` holds (`checked_codes`), each value read and dropped.  `values` are the read's
`ModRef`s (`OleanReadRel`), `checked` the records as the twin's (`map absIDeclaration`), `codes`
the references (`OleanReadRel.valueCodes`, or `loaded_value_codes_rel`'s), `c` a cache
(`value_cache_empty_rel`). -/
theorem read_other_values_refines {pk : frontend.olean.spec.OleanPins}
    {pers : arena.store.PersTier} {st : arena.monad.AState} {lst : AState}
    {sp : frontend.olean.files.Roots} {values : alloc.vec.Vec frontend.olean.records.ModRef}
    {values' : Array Arena.Frontend.Olean.ModRef} {c c1 : frontend.olean.records.ValueCache}
    {c' : Arena.Frontend.Olean.ValueCache} {checked : alloc.vec.Vec arena.env.IDeclaration}
    {checked' : Array IDeclaration} {codes : alloc.vec.Vec Std.U64} {codes' : Array Nat}
    {s' : arena.store.EStore}
    (hfs : FsRel inst fsv fs) (hv : List.Forall₂ ModRefRel values.val values'.toList)
    (hc : VCRel c c') (hck : checked.val.map absIDeclaration = checked'.toList)
    (hcodes : codes.val.map (·.val) = codes'.toList)
    (hrel : AStateRel₀ pers st lst) (hinv : AStateInv pers st)
    (h : read_other_values inst fsv pk pers st.store sp values c checked codes =
      ok (.Ok (), s', c1)) :
    ∃ lst', (readOtherValues fs (absPins pk) (absRoots sp) values' c' checked' codes').run lst
        = .ok (.ok (), lst') ∧
      AStateRel₀ pers (withStore st s') lst' ∧ AStateInv pers (withStore st s') := by
  rw [read_other_values] at h
  peel h as seen, hseen
  have hS := checked_codes_rel hrel.store hck hseen
  rw [read_other_values_go] at h
  have e := read_other_values_go_loop_refines hfs hv hS _ 0#usize c c' st lst rfl hc hrel hinv h
  rw [readOtherValues, ← hcodes]
  simpa using e

end reads

end ConRon.Refine2.Frontend.Olean
