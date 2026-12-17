/-
`ConRon.Refine.LevelCmpBase` -- the shared vocabulary of the level comparison's
refinement (task #220, con-leche #678).

The port's normal form differs from con-leche's in representation, by the
maintainer's porting ruling for #678: an association list of `level::Piece`s
(not a `Std.HashMap`), guards as SETS of names (not lists sorted by `nameLt`),
its own memo (a `ron::HashMap`).  So the refinement is SEMANTIC: every stage of
`level::leq`/`level::is_equiv` is proved sound, the normal-form stage also
complete, against con-leche's `Level.eval`, and con-leche's `leq_iff` /
`isEquiv_iff` turn "both are `↔ ∀ φ, …`" into the equation with con-leche's
`Level.leq`/`Level.isEquiv` (`ConRon/Refine/LevelCmp.lean`).

The abstract side reuses con-leche's own semantics of a list of pieces
(`ConLeche.Level.pieceEval`, `evalList`, `pieceLe`, `listLe`, and the
separation theorem `exists_pieceLe`), all of which read a guard by membership
only, so they apply verbatim to the port's set-guards.  What this file fixes:

* `absPiece`/`absNF`: a piece as con-leche's `Key × Nat`, a normal form as the
  list of its pieces, in the `Vec`'s order;
* `KeyEq`: the port's key equality (the same parameter, the same SET of guard
  names), and `NFOK`, the invariant every normal form the port builds has (no
  constant piece `0`; a parameter piece's parameter not in its guard; keys
  pairwise distinct up to `KeyEq`);
* `MemoInv`: the memo's invariant (every entry is a well-formed level and an
  exact, `NFOK` normal form of it).
-/
import ConRon.Refine.ExprOpsMeta
import ConRon.Refine.HashMapWF
import ConLeche.Verify.Level

open Aeneas Aeneas.Std Result
open ConRon.Generated ConRon.Generated.kernel

namespace ConRon.Refine.Level

open ConLeche.Level (Key pieceEval evalList Holds pieceLe listLe)

/-! ## The abstraction -/

/-- A piece's optional parameter, abstracted. -/
def absOptName : Option name.Name → Option ConLeche.Name
  | none => none
  | some x => some (absName x)

/-- A piece's key, as con-leche's `Key` (its guard in the `Vec`'s order). -/
def absKey (p : level.Piece) : Key := (absNames p.guard, absOptName p.var)

/-- A piece, as con-leche's `Key × Nat`. -/
def absPiece (p : level.Piece) : Key × Nat := (absKey p, p.k.val)

/-- A normal form, as the list of its pieces. -/
def absNF (v : alloc.vec.Vec level.Piece) : List (Key × Nat) := v.val.map absPiece

/-- A piece's names are well formed. -/
def PieceWF (p : level.Piece) : Prop := NamesWF p.guard ∧ ∀ x, p.var = some x → NameWF x

/-- Every piece of a normal form is well formed. -/
def NFWF (v : alloc.vec.Vec level.Piece) : Prop := ∀ p ∈ v.val, PieceWF p

/-! ## The port's keys and the invariant of a normal form -/

/-- The port's key equality: the same parameter and the same set of guard
names. -/
def KeyEq (a b : Key) : Prop := a.2 = b.2 ∧ ∀ z, z ∈ a.1 ↔ z ∈ b.1

/-- The invariant of every normal form the port builds. -/
structure NFOK (L : List (Key × Nat)) : Prop where
  /-- No constant piece has the offset `0`. -/
  nozero : ∀ q ∈ L, q.1.2 = none → q.2 ≠ 0
  /-- A parameter piece's parameter is not in its guard. -/
  keyok : ∀ q ∈ L, ∀ x, q.1.2 = some x → x ∉ q.1.1
  /-- No two pieces have the same key. -/
  distinct : L.Pairwise fun p q => ¬ KeyEq p.1 q.1

noncomputable instance (a b : Key) : Decidable (KeyEq a b) := Classical.dec _

theorem KeyEq.refl (a : Key) : KeyEq a a := ⟨rfl, fun _ => Iff.rfl⟩

theorem KeyEq.symm {a b : Key} (h : KeyEq a b) : KeyEq b a :=
  ⟨h.1.symm, fun z => (h.2 z).symm⟩

theorem KeyEq.trans {a b c : Key} (h1 : KeyEq a b) (h2 : KeyEq b c) : KeyEq a c :=
  ⟨h1.1.trans h2.1, fun z => (h1.2 z).trans (h2.2 z)⟩

theorem holds_congr {φ : ConLeche.Name → Nat} {g h : List ConLeche.Name}
    (hgh : ∀ z, z ∈ g ↔ z ∈ h) : Holds φ g ↔ Holds φ h := by
  simp only [ConLeche.Level.Holds]
  exact ⟨fun H z hz => H z ((hgh z).mpr hz), fun H z hz => H z ((hgh z).mp hz)⟩

/-- The value of a piece depends on its key only up to `KeyEq`. -/
theorem pieceEval_congr {φ : ConLeche.Name → Nat} {a b : Key} (h : KeyEq a b) (k : Nat) :
    pieceEval φ a k = pieceEval φ b k := by
  obtain ⟨g, x⟩ := a
  obtain ⟨h', y⟩ := b
  obtain ⟨hxy, hgh⟩ := h
  simp only at hxy hgh
  subst hxy
  have := holds_congr (φ := φ) hgh
  cases x <;> simp only [ConLeche.Level.pieceEval, this]


/-! ## Copies and the key test -/

theorem vec_ext_val {α : Type} {v w : alloc.vec.Vec α} (h : v.val = w.val) : v = w := by
  apply alloc.vec.Vec.ext; exact h

/-- `guard_dup` returns its argument. -/
theorem guard_dup_eq {g w : alloc.vec.Vec name.Name} (h : level.guard_dup g = ok w) : w = g :=
  vec_ext_val (guard_dup_val h)

/-- `piece_dup` returns its argument. -/
theorem piece_dup_eq {p q : level.Piece} (h : level.piece_dup p = ok q) : q = p := by
  rw [level.piece_dup] at h
  obtain ⟨v, hv, h⟩ := bind_eq_ok_iff.mp h
  obtain ⟨o, ho, h⟩ := bind_eq_ok_iff.mp h
  cases Result.ok_injective h
  have hv := guard_dup_eq hv
  have ho : o = p.var := by
    rw [level.opt_name_dup.eq_def] at ho
    cases hp : p.var with
    | none => rw [hp] at ho; exact (Result.ok_injective ho).symm
    | some x => rw [hp] at ho; simp only [name_dup_eq, bind_ok] at ho; exact (Result.ok_injective ho).symm
  subst hv ho; rfl

theorem nf_dup_loop_eq {m : alloc.vec.Vec level.Piece} :
    ∀ k (i : Std.Usize) (out w : alloc.vec.Vec level.Piece), m.length - i.val ≤ k →
      level.nf_dup_loop m out i = ok w → w.val = out.val ++ m.val.drop i.val := by
  intro k
  induction k with
  | zero =>
    intro i out w hk h
    rw [level.nf_dup_loop.eq_def] at h; dsimp only at h
    split at h
    · scalar_tac
    · cases Result.ok_injective h
      rw [List.drop_eq_nil_of_le (by scalar_tac)]; simp
  | succ k ih =>
    intro i out w hk h
    rw [level.nf_dup_loop.eq_def] at h; dsimp only at h
    split at h
    · have hb : i.val < m.val.length := by scalar_tac
      have hmax : i.val + 1 ≤ Std.Usize.max := by have := m.slice.property; scalar_tac
      obtain ⟨i2, hi2, hi2v⟩ := usize_add_ok hmax
      obtain ⟨y, hy, hyv⟩ := WP.spec_imp_exists (alloc.vec.Vec.index_usize_spec m i hb)
      simp only [alloc.vec.Vec.index_slice_index, bind_eq_ok_iff, hy, hi2, bind_ok] at h
      obtain ⟨q, hq, o1, ho1, h⟩ := h
      have hq := piece_dup_eq hq
      subst hq
      have h2 := ih i2 o1 w (by scalar_tac) h
      rw [h2, vec_push_val ho1, hyv, hi2v, List.drop_eq_getElem_cons hb]
      simp
    · cases Result.ok_injective h
      rw [List.drop_eq_nil_of_le (by scalar_tac)]; simp

/-- `nf_dup` returns its argument. -/
theorem nf_dup_eq {m w : alloc.vec.Vec level.Piece} (h : level.nf_dup m = ok w) : w = m := by
  apply vec_ext_val
  have := nf_dup_loop_eq m.length 0#usize _ w (by scalar_tac) h
  simpa using this

theorem opt_name_beq_refines {a b : Option name.Name}
    (ha : ∀ x, a = some x → NameWF x) (hb : ∀ x, b = some x → NameWF x) {c : Bool}
    (h : level.opt_name_beq a b = ok c) : c = decide (absOptName a = absOptName b) := by
  rw [level.opt_name_beq.eq_def] at h
  cases a with
  | none =>
    cases b with
    | none => cases Result.ok_injective h; simp [absOptName]
    | some y => cases Result.ok_injective h; simp [absOptName]
  | some x =>
    cases b with
    | none => cases Result.ok_injective h; simp [absOptName]
    | some y =>
      have := ConRon.Refine.Name.beq_refines (ha x rfl) (hb y rfl) h
      rw [this]; simp [absOptName]

theorem subset_names_iff {a b : alloc.vec.Vec name.Name} (ha : NamesWF a) (hb : NamesWF b)
    {c : Bool} (h : level.subset_names a b = ok c) :
    c = decide (∀ z, z ∈ absNames a → z ∈ absNames b) := by
  rw [subset_names_refines ha hb h]
  by_cases H : ∀ z, z ∈ absNames a → z ∈ absNames b
  · rw [decide_eq_true H]; exact ConLeche.Level.subsetNames_iff.mpr H
  · rw [decide_eq_false H]
    cases hs : ConLeche.Level.subsetNames (absNames a) (absNames b)
    · rfl
    · exact absurd (ConLeche.Level.subsetNames_iff.mp hs) H

/-- `key_eq` decides the port's key equality. -/
theorem key_eq_refines {p : level.Piece} {g : alloc.vec.Vec name.Name} {v : Option name.Name}
    (hp : PieceWF p) (hg : NamesWF g) (hv : ∀ x, v = some x → NameWF x) {b : Bool}
    (h : level.key_eq p g v = ok b) :
    b = true ↔ KeyEq (absKey p) (absNames g, absOptName v) := by
  rw [level.key_eq] at h
  obtain ⟨b0, hb0, h⟩ := bind_eq_ok_iff.mp h
  have e0 := opt_name_beq_refines hp.2 hv hb0
  simp only [KeyEq, absKey]
  cases b0
  · simp only [Bool.false_eq_true, ite_false, Result.ok.injEq] at h
    subst h
    have : absOptName p.var ≠ absOptName v := by simpa using e0
    simp [this]
  · simp only [ite_true] at h
    have he : absOptName p.var = absOptName v := by simpa using e0.symm
    obtain ⟨b1, hb1, h⟩ := bind_eq_ok_iff.mp h
    have e1 := subset_names_iff hp.1 hg hb1
    simp only [he, true_and]
    cases b1
    · simp only [Bool.false_eq_true, ite_false, Result.ok.injEq] at h
      subst h
      simp only [Bool.false_eq_true, false_iff]
      intro H
      have : (∀ z, z ∈ absNames p.guard → z ∈ absNames g) := fun z hz => (H z).mp hz
      rw [decide_eq_true this] at e1; cases e1
    · simp only [ite_true] at h
      have e2 := subset_names_iff hg hp.1 h
      have H1 : ∀ z, z ∈ absNames p.guard → z ∈ absNames g := by simpa using e1.symm
      rw [e2, decide_eq_true_iff]
      exact ⟨fun H2 z => ⟨H1 z, H2 z⟩, fun H z => (H z).mpr⟩

/-! ## The memo -/

/-- The memo of `norm_go`. -/
abbrev Memo := ron.hashmap.HashMap level.Level (alloc.vec.Vec level.Piece)

/-- The hash dictionary the memo is used with. -/
abbrev levelHashable := level.Level.Insts.Con_ron_coreRonHashmapHashable

/-- `Level`'s `eq2` (`level::beq`) never lies about well-formed levels. -/
theorem level_eq2_fwd :
    HashMap.Eq2Fwd level.Level.Insts.Con_ron_coreRonHashmapEq2 LevelWF := by
  intro a b c ha hb hc
  simp only [level.Level.Insts.Con_ron_coreRonHashmapEq2.eq2] at hc
  rw [level_beq_exact' ha hb hc]
  by_cases hab : a = b
  · subst hab; simp
  · have : absLevel a ≠ absLevel b := fun h => hab (absLevel_injective ha hb h)
    simp [this, hab]

/-- The memo's invariant: a table (`Inv`) of well-formed keys, each holding a
well-formed, `NFOK` normal form exact for it. -/
structure MemoInv (memo : Memo) : Prop where
  inv : HashMap.Inv levelHashable memo
  keys : HashMap.KeysOk LevelWF memo
  vals : ∀ (l : level.Level) (r : alloc.vec.Vec level.Piece), HashMap.toFun memo l = some r →
    NFWF r ∧ NFOK (absNF r) ∧
      ∀ φ, evalList φ (absNF r) = ConLeche.Level.eval φ (absLevel l)

end ConRon.Refine.Level
