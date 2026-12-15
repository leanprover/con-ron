import ConRon.Generated
import ConRon.Refine.Fixpoint

open Aeneas Aeneas.Std Result
open ConRon.Generated

namespace ConRon.Refine.Nat

def limbsToNat : List Std.U64 → Nat
  | [] => 0
  | x :: r => x.val + 2 ^ 64 * limbsToNat r

def toNat (a : ron.nat.Nat) : Nat := limbsToNat a.limbs.val

def LimbsWF (l : List Std.U64) : Prop := ∀ x, l.getLast? = some x → x.val ≠ 0

def NatWF (a : ron.nat.Nat) : Prop := LimbsWF a.limbs.val

@[local simp] theorem limbsToNat_nil : limbsToNat [] = 0 := rfl
@[local simp] theorem limbsToNat_cons (x : Std.U64) (r) :
    limbsToNat (x :: r) = x.val + 2 ^ 64 * limbsToNat r := rfl

theorem limbsToNat_append (l₁ l₂ : List Std.U64) :
    limbsToNat (l₁ ++ l₂) = limbsToNat l₁ + 2 ^ (64 * l₁.length) * limbsToNat l₂ := by
  induction l₁ with
  | nil => simp
  | cons x r ih =>
    simp [ih, List.length_cons, Nat.mul_add, Nat.pow_add]
    ring

example (x : Std.U64) : x.val < 2^64 := by scalar_tac

@[local simp] theorem bind_eq_ok_iff {α β : Type} {e : Result α} {f : α → Result β} {v : β} :
    ((do let x ← e; f x) = ok v) ↔ ∃ y, e = ok y ∧ f y = ok v := by
  constructor
  · cases e with
    | ret r => intro h; exact ⟨r, rfl, by simpa using h⟩
    | vis i k => intro h; simp at h
    | div => intro h; simp at h
  · rintro ⟨y, rfl, h⟩; simpa using h

@[local simp] theorem index_usize_eq_ok_iff {α : Type} (v : alloc.vec.Vec α) (i : Std.Usize)
    (x : α) : alloc.vec.Vec.index_usize v i = ok x ↔ v.val[i.val]? = some x := by
  simp only [alloc.vec.Vec.index_usize]
  cases h : v.val[i.val]? <;> simp

/-- `Vec::push` succeeds exactly when the vector may grow, and then appends.
The capacity conjunct is noise for the refinement (which only ever reads the
lemma left-to-right), but keeping the `iff` lets `simp` unfold a whole function
body in one step. -/
@[local simp] theorem push_eq_ok_iff {α : Type} (v : alloc.vec.Vec α) (x : α)
    (w : alloc.vec.Vec α) : alloc.vec.Vec.push v x = ok w ↔
      (v.val.length + 1 ≤ Std.U32.max ∨ v.val.length + 1 ≤ Std.Usize.max) ∧
        w.val = v.val ++ [x] := by
  unfold alloc.vec.Vec.push
  simp only []
  split <;> rename_i hc <;> simp only [Bool.or_eq_true, decide_eq_true_eq] at hc
  · simp only [Result.ok.injEq, hc, true_and]
    constructor
    · rintro rfl; simp
    · intro h; apply alloc.vec.Vec.ext; simpa using h.symm
  · constructor
    · intro h; simp at h
    · rintro ⟨h, -⟩; omega

/-- `v[i] = x`: Charon's `index_mut` hands back the old element and the
`Vec.set` continuation. -/
theorem index_mut_eq_ok_iff {α : Type} (v : alloc.vec.Vec α) (i : Std.Usize)
    (p : α × (α → alloc.vec.Vec α)) :
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice α) v i = ok p ↔
      v.val[i.val]? = some p.1 ∧ p.2 = alloc.vec.Vec.set v i := by
  rw [alloc.vec.Vec.index_mut_slice_index, alloc.vec.Vec.index_mut_usize,
    alloc.vec.Vec.index_usize]
  obtain ⟨x, f⟩ := p
  cases hv : v.val[i.val]? with
  | none => simp
  | some y =>
    simp only [bind_tc_ok, Result.ok.injEq, Prod.mk.injEq, Option.some.injEq]
    constructor
    · rintro ⟨rfl, rfl⟩; exact ⟨rfl, rfl⟩
    · rintro ⟨rfl, rfl⟩; exact ⟨rfl, rfl⟩

/-! ## Forward readings of the machine-word operations

Every one of these says "the Rust call returned `ok z`, so `z` is *this*";
nothing is claimed about failure, which is exactly the direction §3.5 asks
for (an overflow makes the hypothesis false and the goal vacuous). -/

theorem uadd_val {ty} {x y z : Std.UScalar ty} (h : x + y = ok z) :
    z.val = x.val + y.val := by
  have he := Std.UScalar.add_equiv x y
  rw [h] at he; simp only [Result.match.ok] at he; exact he.2.1

theorem usub_val {ty} {x y z : Std.UScalar ty} (h : x - y = ok z) :
    y.val ≤ x.val ∧ z.val = x.val - y.val := by
  have he := Std.UScalar.sub_equiv x y
  rw [h] at he; simp only [Result.match.ok] at he; omega

theorem umul_val {ty} {x y z : Std.UScalar ty} (h : x * y = ok z) :
    x.val * y.val < 2 ^ ty.numBits ∧ z.val = x.val * y.val := by
  have he := Std.UScalar.mul_equiv x y
  rw [show x * y = Std.UScalar.mul x y from rfl] at h
  rw [h] at he; simp only [Result.match.ok] at he
  have hp : 0 < 2 ^ ty.numBits := Nat.two_pow_pos _
  have hb : Std.UScalar.max ty + 1 = 2 ^ ty.numBits := by
    simp only [Std.UScalar.max]; omega
  exact ⟨by omega, he.2.1⟩

theorem udiv_val {ty} {x y z : Std.UScalar ty} (h : x / y = ok z) :
    z.val = x.val / y.val := by
  simp only [HDiv.hDiv, Std.UScalar.div] at h
  split at h
  · simp only [Result.ok.injEq] at h; subst h
    show (x.bv / y.bv).toNat = _
    simp only [Std.UScalar.val, BitVec.toNat_udiv]
  · simp at h

theorem urem_val {ty} {x y z : Std.UScalar ty} (h : x % y = ok z) :
    z.val = x.val % y.val := by
  simp only [HMod.hMod, Std.UScalar.rem] at h
  split at h
  · simp only [Result.ok.injEq] at h; subst h
    show (x.bv % y.bv).toNat = _
    simp only [Std.UScalar.val, BitVec.toNat_umod]
  · simp at h

theorem ushiftLeft_val {ty tys} {x z : Std.UScalar ty} {s : Std.UScalar tys}
    (h : x <<< s = ok z) : s.val < ty.numBits ∧ z.val = x.val * 2 ^ s.val % 2 ^ ty.numBits := by
  simp only [HShiftLeft.hShiftLeft, Std.UScalar.shiftLeft_UScalar, Std.UScalar.shiftLeft] at h
  split at h <;> rename_i hs
  · refine ⟨hs, ?_⟩
    simp only [Result.ok.injEq] at h; subst h
    simp only [Std.UScalar.val, BitVec.shiftLeft_eq, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
  · simp at h

theorem ushiftLeftI_val {ty tys} {x z : Std.UScalar ty} {s : Std.IScalar tys}
    (h : x <<< s = ok z) :
    s.toNat < ty.numBits ∧ z.val = x.val * 2 ^ s.toNat % 2 ^ ty.numBits := by
  simp only [HShiftLeft.hShiftLeft, Std.UScalar.shiftLeft_IScalar] at h
  split at h
  · simp only [Std.UScalar.shiftLeft] at h
    split at h <;> rename_i hs
    · refine ⟨hs, ?_⟩
      simp only [Result.ok.injEq] at h; subst h
      simp only [Std.UScalar.val, BitVec.shiftLeft_eq, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
    · simp at h
  · simp at h

theorem ushiftRight_val {ty tys} {x z : Std.UScalar ty} {s : Std.UScalar tys}
    (h : x >>> s = ok z) : s.val < ty.numBits ∧ z.val = x.val / 2 ^ s.val := by
  simp only [HShiftRight.hShiftRight, Std.UScalar.shiftRight_UScalar, Std.UScalar.shiftRight] at h
  split at h <;> rename_i hs
  · refine ⟨hs, ?_⟩
    simp only [Result.ok.injEq] at h; subst h
    simp only [Std.UScalar.val, BitVec.ushiftRight_eq, BitVec.toNat_ushiftRight,
      Nat.shiftRight_eq_div_pow]
  · simp at h

theorem ushiftRightI_val {ty tys} {x z : Std.UScalar ty} {s : Std.IScalar tys}
    (h : x >>> s = ok z) : s.toNat < ty.numBits ∧ z.val = x.val / 2 ^ s.toNat := by
  simp only [HShiftRight.hShiftRight, Std.UScalar.shiftRight_IScalar] at h
  split at h
  · simp only [Std.UScalar.shiftRight] at h
    split at h <;> rename_i hs
    · refine ⟨hs, ?_⟩
      simp only [Result.ok.injEq] at h; subst h
      simp only [Std.UScalar.val, BitVec.ushiftRight_eq, BitVec.toNat_ushiftRight,
        Nat.shiftRight_eq_div_pow]
    · simp at h
  · simp at h

/-! ## `limb` and the partial sums `seg` -/

/-- Limb `i` of a limb list, `0` past the end (`ron::nat::limb`). -/
def limbAt (v : List Std.U64) (i : Nat) : Std.U64 := v.getD i 0#u64

/-- `∑_{k = i}^{n-1} v[k] · 2^(64 (k - i))` — the value of the limb window
`[i, n)`, which is what every `*_from` loop of `nat.rs` consumes. -/
def seg (v : List Std.U64) (i n : Nat) : Nat := limbsToNat ((v.drop i).take (n - i))

theorem seg_of_le {v : List Std.U64} {i n : Nat} (h : n ≤ i) : seg v i n = 0 := by
  simp [seg, Nat.sub_eq_zero_of_le h]

theorem seg_succ (v : List Std.U64) {i n : Nat} (h : i < n) :
    seg v i n = (limbAt v i).val + 2 ^ 64 * seg v (i + 1) n := by
  unfold seg limbAt
  rw [show n - i = (n - (i + 1)) + 1 by omega]
  rcases Nat.lt_or_ge i v.length with hi | hi
  · rw [List.drop_eq_getElem_cons hi, List.take_succ_cons, List.getD_eq_getElem _ _ hi,
      limbsToNat_cons]
  · rw [List.drop_eq_nil_of_le hi, List.drop_eq_nil_of_le (by omega : v.length ≤ i + 1),
      List.getD_eq_default _ _ hi]
    simp

theorem seg_full (v : List Std.U64) {n : Nat} (h : v.length ≤ n) :
    seg v 0 n = limbsToNat v := by
  simp [seg, List.take_of_length_le (by simpa using h)]

theorem limb_refines {v : alloc.vec.Vec Std.U64} {i : Std.Usize} {x : Std.U64}
    (h : ron.nat.limb v i = ok x) : x = limbAt v.val i.val := by
  rw [ron.nat.limb] at h
  simp only [limbAt] at *
  split at h <;> rename_i hi
  · have hlt : i.val < v.val.length := by scalar_tac
    simp only [alloc.vec.Vec.index_slice_index, index_usize_eq_ok_iff,
      List.getElem?_eq_getElem hlt, Option.some.injEq] at h
    rw [List.getD_eq_getElem _ _ hlt, h]
  · have hge : v.val.length ≤ i.val := by scalar_tac
    simp only [Result.ok.injEq] at h
    rw [List.getD_eq_default _ _ hge, h]

/-! ## `copy_from`: the plain limb copy -/

theorem copy_from_val (v : alloc.vec.Vec Std.U64) (e : Std.Usize) (he : e.val ≤ v.val.length) :
    ∀ (d : Nat) (i : Std.Usize) (out w : alloc.vec.Vec Std.U64), e.val - i.val ≤ d →
      ron.nat.copy_from v i e out = ok w →
      w.val = out.val ++ (v.val.drop i.val).take (e.val - i.val) := by
  intro d
  induction d with
  | zero =>
    intro i out w hd h
    rw [ron.nat.copy_from] at h
    have hie : e.val ≤ i.val := by omega
    rw [ite_eq_left (by scalar_tac)] at h
    simp only [Result.ok.injEq] at h
    subst h; simp [Nat.sub_eq_zero_of_le hie]
  | succ d ih =>
    intro i out w hd h
    rw [ron.nat.copy_from] at h
    split at h <;> rename_i hie
    · simp only [Result.ok.injEq] at h
      have : e.val ≤ i.val := by scalar_tac
      subst h; simp [Nat.sub_eq_zero_of_le this]
    · have hlt : i.val < e.val := by scalar_tac
      simp only [] at h
      split at h <;> rename_i hiv
      · have : v.val.length ≤ i.val := by scalar_tac
        omega
      · have hiv' : i.val < v.val.length := by scalar_tac
        simp only [alloc.vec.Vec.index_slice_index, bind_eq_ok_iff, index_usize_eq_ok_iff,
          push_eq_ok_iff] at h
        obtain ⟨x, hx, out1, ⟨-, hout1⟩, i3, hi3, h⟩ := h
        have hx' : x = v.val[i.val] := by
          rw [List.getElem?_eq_getElem hiv'] at hx; exact (Option.some.injEq _ _ ▸ hx).symm
        have hi3' : i3.val = i.val + 1 := by
          have := uadd_val hi3; simpa using this
        rw [ih i3 out1 w (by omega) h, hout1, hi3', hx']
        rw [List.drop_eq_getElem_cons hiv', show e.val - i.val = (e.val - (i.val+1)) + 1 by omega,
          List.take_succ_cons]
        simp

theorem copy_from_refines {v : alloc.vec.Vec Std.U64} {i e : Std.Usize}
    {out w : alloc.vec.Vec Std.U64} (he : e.val ≤ v.val.length)
    (h : ron.nat.copy_from v i e out = ok w) :
    w.val = out.val ++ (v.val.drop i.val).take (e.val - i.val) :=
  copy_from_val v e he (e.val - i.val) i out w le_rfl h

/-! ## `sig_len` and `norm`: re-establishing the no-trailing-zero invariant -/

theorem limbsWF_nil : LimbsWF [] := by intro x hx; simp at hx

theorem limbsWF_take_succ {v : List Std.U64} {k : Nat} (hk : k < v.length)
    (h : (v[k]'hk).val ≠ 0) : LimbsWF (v.take (k + 1)) := by
  intro x hx
  rw [List.take_add_one, List.getElem?_eq_getElem hk] at hx
  simp only [Option.toList_some, List.getLast?_concat, Option.some.injEq] at hx
  exact hx ▸ h

theorem limbsToNat_take_succ_of_zero {v : List Std.U64} {k : Nat} (hk : k < v.length)
    (h : (v[k]'hk).val = 0) : limbsToNat (v.take (k + 1)) = limbsToNat (v.take k) := by
  rw [List.take_add_one, List.getElem?_eq_getElem hk, limbsToNat_append]
  simp [h]

theorem sig_len_val (v : alloc.vec.Vec Std.U64) :
    ∀ (d : Nat) (k s : Std.Usize), k.val ≤ d → k.val ≤ v.val.length →
      ron.nat.sig_len v k = ok s →
      s.val ≤ k.val ∧ LimbsWF (v.val.take s.val) ∧
        limbsToNat (v.val.take s.val) = limbsToNat (v.val.take k.val) := by
  intro d
  induction d with
  | zero =>
    intro k s hd hk h
    rw [ron.nat.sig_len] at h
    rw [ite_eq_left (by scalar_tac : k = 0#usize)] at h
    simp only [Result.ok.injEq] at h
    subst h
    have h0 : (0#usize : Std.Usize).val = 0 := by scalar_tac
    have hk0 : k.val = 0 := by omega
    rw [h0, hk0]
    exact ⟨le_rfl, limbsWF_nil, rfl⟩
  | succ d ih =>
    intro k s hd hk h
    rw [ron.nat.sig_len] at h
    split at h <;> rename_i hk0
    · simp only [Result.ok.injEq] at h
      subst h
      have : k.val = 0 := by scalar_tac
      simp [this, limbsWF_nil]
    · have hk0' : 0 < k.val := by scalar_tac
      simp only [alloc.vec.Vec.index_slice_index, bind_eq_ok_iff, index_usize_eq_ok_iff] at h
      obtain ⟨i, hi, x, hx, h⟩ := h
      have hi' : i.val = k.val - 1 := (usub_val hi).2.trans (by simp)
      have hiv : i.val < v.val.length := by omega
      have hx' : x = v.val[i.val] := by
        rw [List.getElem?_eq_getElem hiv] at hx; exact (Option.some.injEq _ _ ▸ hx).symm
      split at h <;> rename_i hxz
      · simp only [Result.ok.injEq] at h
        subst h
        refine ⟨le_rfl, ?_, rfl⟩
        rw [show k.val = i.val + 1 by omega]
        exact limbsWF_take_succ hiv (by rw [← hx']; scalar_tac)
      · have hxz' : (v.val[i.val]'hiv).val = 0 := by rw [← hx']; scalar_tac
        obtain ⟨h1, h2, h3⟩ := ih i s (by omega) (by omega) h
        refine ⟨by omega, h2, ?_⟩
        rw [h3, show k.val = i.val + 1 by omega, limbsToNat_take_succ_of_zero hiv hxz']

theorem norm_refines {limbs : alloc.vec.Vec Std.U64} {n : ron.nat.Nat}
    (h : ron.nat.norm limbs = ok n) : toNat n = limbsToNat limbs.val ∧ NatWF n := by
  rw [ron.nat.norm] at h
  simp only [bind_eq_ok_iff] at h
  obtain ⟨s, hs, h⟩ := h
  obtain ⟨h1, h2, h3⟩ :=
    sig_len_val limbs limbs.val.length (alloc.vec.Vec.len limbs) s le_rfl (by scalar_tac) hs
  have hlen : (alloc.vec.Vec.len limbs).val = limbs.val.length := by scalar_tac
  rw [hlen] at h1 h3
  rw [List.take_length] at h3
  split at h <;> rename_i hsn
  · simp only [Result.ok.injEq] at h
    subst h
    have hse : s.val = limbs.val.length := by rw [← hlen, hsn]
    rw [hse, List.take_length] at h2
    exact ⟨rfl, h2⟩
  · simp only [bind_eq_ok_iff, Result.ok.injEq] at h
    obtain ⟨w, hw, h⟩ := h
    subst h
    have hwv : w.val = limbs.val.take s.val := by
      have hslt : s.val < limbs.val.length := by
        have : s.val ≠ limbs.val.length := fun hc => hsn (by scalar_tac)
        omega
      unfold alloc.vec.Vec.resize at hw
      rw [ite_eq_left (by simpa using hslt)] at hw
      simp only [Result.ok.injEq] at hw
      rw [← hw]
      simp [List.resize, Nat.sub_eq_zero_of_le (le_of_lt hslt)]
    exact ⟨by simp only [toNat, hwv]; exact h3, by simp only [NatWF, hwv]; exact h2⟩

/-! ## Bounds, and injectivity of `toNat` under the invariant -/

theorem limbsToNat_lt (l : List Std.U64) : limbsToNat l < 2 ^ (64 * l.length) := by
  induction l with
  | nil => simp
  | cons x r ih =>
    have hx : x.val < 2 ^ 64 := by scalar_tac
    have : 64 * (x :: r).length = 64 * r.length + 64 := by simp [Nat.mul_add]
    rw [limbsToNat_cons, this, Nat.pow_add]
    have : limbsToNat r + 1 ≤ 2 ^ (64 * r.length) := ih
    calc x.val + 2 ^ 64 * limbsToNat r < 2 ^ 64 * (limbsToNat r + 1) := by omega
      _ ≤ 2 ^ 64 * 2 ^ (64 * r.length) := by exact Nat.mul_le_mul_left _ this
      _ = 2 ^ (64 * r.length) * 2 ^ 64 := by ring

theorem limbsWF_tail {x : Std.U64} {r : List Std.U64} (h : LimbsWF (x :: r)) : LimbsWF r := by
  intro y hy
  refine h y ?_
  cases r with
  | nil => simp at hy
  | cons z t => rw [List.getLast?_cons_cons]; exact hy

theorem limbsToNat_eq_zero {l : List Std.U64} (hw : LimbsWF l) (h : limbsToNat l = 0) :
    l = [] := by
  induction l with
  | nil => rfl
  | cons x r ih =>
    rw [limbsToNat_cons] at h
    have hr : r = [] := ih (limbsWF_tail hw) (by grind)
    subst hr
    exact absurd (hw x (by simp)) (by grind)

theorem limbs_inj {l₁ l₂ : List Std.U64} (h₁ : LimbsWF l₁) (h₂ : LimbsWF l₂)
    (h : limbsToNat l₁ = limbsToNat l₂) : l₁ = l₂ := by
  induction l₁ generalizing l₂ with
  | nil => exact (limbsToNat_eq_zero h₂ (by simpa using h.symm)).symm
  | cons x r ih =>
    cases l₂ with
    | nil => exact absurd (limbsToNat_eq_zero h₁ (by simpa using h)) (by simp)
    | cons y t =>
      have hx : x.val < 2 ^ 64 := by scalar_tac
      have hy : y.val < 2 ^ 64 := by scalar_tac
      rw [limbsToNat_cons, limbsToNat_cons] at h
      have h64 : (2 : Nat) ^ 64 = 18446744073709551616 := by norm_num
      rw [h64] at h hx hy
      have hxy : x.val = y.val := by grind
      have hrt : limbsToNat r = limbsToNat t := by grind
      rw [ih (limbsWF_tail h₁) (limbsWF_tail h₂) hrt]
      congr 1
      exact Std.UScalar.eq_of_val_eq hxy

theorem toNat_inj {a b : ron.nat.Nat} (ha : NatWF a) (hb : NatWF b) (h : toNat a = toNat b) :
    a = b := by
  cases a; cases b
  simp only [ron.nat.Nat.mk.injEq]
  exact alloc.vec.Vec.ext _ _ (limbs_inj ha hb h)

/-- `LimbsWF` pins the top limb, so a nonempty normalised list is at least
`2^(64 (len - 1))` — the fact that makes `cmp`'s length test a numeric test. -/
theorem limbsToNat_ge {l : List Std.U64} (hw : LimbsWF l) (hne : l ≠ []) :
    2 ^ (64 * (l.length - 1)) ≤ limbsToNat l := by
  conv_rhs => rw [← List.dropLast_append_getLast hne]
  rw [limbsToNat_append, List.length_dropLast]
  have hlast : (l.getLast hne).val ≠ 0 := hw _ (List.getLast?_eq_some_getLast hne)
  have : 1 ≤ (l.getLast hne).val := by omega
  calc 2 ^ (64 * (l.length - 1)) = 2 ^ (64 * (l.length - 1)) * 1 := by ring
    _ ≤ 2 ^ (64 * (l.length - 1)) * (l.getLast hne).val := Nat.mul_le_mul_left _ this
    _ ≤ _ := by simp

/-! ## Constructors and destructors -/

theorem zero_refines {n : ron.nat.Nat} (h : ron.nat.zero = ok n) : toNat n = 0 ∧ NatWF n := by
  rw [ron.nat.zero] at h
  simp only [Result.ok.injEq] at h
  subst h
  exact ⟨rfl, by simpa [NatWF] using limbsWF_nil⟩

theorem from_u64_refines {x : Std.U64} {n : ron.nat.Nat} (h : ron.nat.from_u64 x = ok n) :
    toNat n = x.val ∧ NatWF n := by
  rw [ron.nat.from_u64] at h
  split at h <;> rename_i hx
  · simp only [Result.ok.injEq] at h
    subst h
    have : x.val = 0 := by scalar_tac
    exact ⟨by simp [toNat, this], by simpa [NatWF] using limbsWF_nil⟩
  · simp only [bind_eq_ok_iff, push_eq_ok_iff, Result.ok.injEq] at h
    obtain ⟨v, ⟨-, hv⟩, h⟩ := h
    subst h
    have hxz : x.val ≠ 0 := by scalar_tac
    refine ⟨by simp [toNat, hv], ?_⟩
    intro y hy
    rw [hv] at hy
    have hxy : x = y := by simpa using hy
    exact hxy ▸ hxz

theorem one_refines {n : ron.nat.Nat} (h : ron.nat.one = ok n) : toNat n = 1 ∧ NatWF n := by
  rw [ron.nat.one] at h
  have := from_u64_refines h
  exact ⟨by rw [this.1]; scalar_tac, this.2⟩

theorem is_zero_refines {a : ron.nat.Nat} {b : Bool} (ha : NatWF a) (h : ron.nat.is_zero a = ok b) :
    b = decide (toNat a = 0) := by
  rw [ron.nat.is_zero] at h
  simp only [Result.ok.injEq] at h
  subst h
  by_cases hz : a.limbs.val = []
  · have : toNat a = 0 := by simp [toNat, hz]
    simp only [this, decide_true, decide_eq_true_eq]
    scalar_tac
  · have h1 : ¬ (alloc.vec.Vec.len a.limbs = 0#usize) := by
      intro hc
      exact hz (List.eq_nil_of_length_eq_zero (by scalar_tac))
    have h2 : toNat a ≠ 0 := fun hc => hz (limbsToNat_eq_zero ha hc)
    simp [h1, h2]

/-- `Vec::clone` on `u64` limbs is the vector itself. -/
theorem vec_clone_u64 {a v : alloc.vec.Vec Std.U64}
    (hv : alloc.vec.CloneVec.clone core.clone.CloneU64 a = ok v) : v = a := by
  have hc : Slice.clone (liftFun1 core.clone.impls.CloneU64.clone) a.slice
      = ok a.slice := by
    obtain ⟨y, hy, hsy⟩ := WP.spec_imp_exists
      (Slice.clone_spec (clone := liftFun1 core.clone.impls.CloneU64.clone)
        (s := a.slice) (fun _ _ => rfl))
    rw [hy, ← hsy]
  simp only [alloc.vec.CloneVec.clone, hc, bind_tc_ok, Result.ok.injEq] at hv
  rw [← hv]

theorem clone_refines {a n : ron.nat.Nat} (h : ron.nat.clone a = ok n) :
    n.limbs.val = a.limbs.val ∧ toNat n = toNat a := by
  rw [ron.nat.clone] at h
  simp only [bind_eq_ok_iff, Result.ok.injEq] at h
  obtain ⟨v, hv, h⟩ := h
  subst h
  have hva := vec_clone_u64 hv
  subst hva
  exact ⟨rfl, rfl⟩

theorem to_u64_refines {a : ron.nat.Nat} {o : Option Std.U64} (ha : NatWF a)
    (h : ron.nat.to_u64 a = ok o) :
    (∃ x : Std.U64, o = some x ∧ x.val = toNat a) ∨ (o = none ∧ 2 ^ 64 ≤ toNat a) := by
  rw [ron.nat.to_u64] at h
  dsimp only at h
  split at h <;> rename_i h0
  · simp only [Result.ok.injEq] at h
    have : a.limbs.val = [] := List.eq_nil_of_length_eq_zero (by scalar_tac)
    refine Or.inl ⟨0#u64, h.symm, ?_⟩
    simp only [toNat, this, limbsToNat_nil]
    scalar_tac
  · split at h <;> rename_i h1
    · have hlen : a.limbs.val.length = 1 := by scalar_tac
      obtain ⟨y, hy⟩ : ∃ y, a.limbs.val = [y] := by
        match hv : a.limbs.val with
        | [y] => exact ⟨y, rfl⟩
        | [] => simp [hv] at hlen
        | _ :: _ :: _ => simp [hv] at hlen
      simp only [alloc.vec.Vec.index_slice_index, bind_eq_ok_iff, index_usize_eq_ok_iff,
        Result.ok.injEq] at h
      obtain ⟨x, hx, h⟩ := h
      refine Or.inl ⟨x, h.symm, ?_⟩
      have h0' : (0#usize : Std.Usize).val = 0 := by scalar_tac
      rw [h0', hy] at hx
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hx
      simp [toNat, hy, ← hx]
    · simp only [Result.ok.injEq] at h
      refine Or.inr ⟨h.symm, ?_⟩
      have hlen : 2 ≤ a.limbs.val.length := by scalar_tac
      have := limbsToNat_ge ha (by intro hc; rw [hc] at hlen; simp at hlen)
      calc (2 : Nat) ^ 64 = 2 ^ (64 * 1) := by norm_num
        _ ≤ 2 ^ (64 * (a.limbs.val.length - 1)) := Nat.pow_le_pow_right (by omega) (by omega)
        _ ≤ toNat a := this

/-! ## Comparison: `cmp`, `beq`, `ble`, `blt` -/

theorem seg_zero_succ (v : List Std.U64) (i : Nat) :
    seg v 0 (i + 1) = seg v 0 i + 2 ^ (64 * i) * (limbAt v i).val := by
  simp only [seg, Nat.sub_zero, List.drop_zero, limbAt]
  rcases Nat.lt_or_ge i v.length with hi | hi
  · rw [List.take_add_one, List.getElem?_eq_getElem hi, limbsToNat_append,
      List.getD_eq_getElem _ _ hi]
    simp [List.length_take, Nat.min_eq_left (le_of_lt hi)]
  · rw [List.take_of_length_le hi, List.take_of_length_le (by omega),
      List.getD_eq_default _ _ hi]
    simp

theorem seg_zero_lt (v : List Std.U64) (n : Nat) : seg v 0 n < 2 ^ (64 * n) := by
  simp only [seg, Nat.sub_zero, List.drop_zero]
  refine lt_of_lt_of_le (limbsToNat_lt _) (Nat.pow_le_pow_right (by omega) ?_)
  have : (v.take n).length ≤ n := by simp
  grind

theorem cmp_from_val (a b : alloc.vec.Vec Std.U64) :
    ∀ (d : Nat) (k : Std.Usize) (c : ron.nat.Cmp), k.val ≤ d → ron.nat.cmp_from a b k = ok c →
      (c = .Lt ∧ seg a.val 0 k.val < seg b.val 0 k.val) ∨
      (c = .Eq ∧ seg a.val 0 k.val = seg b.val 0 k.val) ∨
      (c = .Gt ∧ seg b.val 0 k.val < seg a.val 0 k.val) := by
  intro d
  induction d with
  | zero =>
    intro k c hd h
    rw [ron.nat.cmp_from] at h
    rw [ite_eq_left (by scalar_tac : k = 0#usize)] at h
    simp only [Result.ok.injEq] at h
    have hk : k.val = 0 := by omega
    exact Or.inr (Or.inl ⟨h.symm, by rw [hk]; rfl⟩)
  | succ d ih =>
    intro k c hd h
    rw [ron.nat.cmp_from] at h
    split at h <;> rename_i hk0
    · simp only [Result.ok.injEq] at h
      have hk : k.val = 0 := by scalar_tac
      exact Or.inr (Or.inl ⟨h.symm, by rw [hk]; rfl⟩)
    · simp only [bind_eq_ok_iff] at h
      obtain ⟨i, hi, x, hx, y, hy, h⟩ := h
      have hk0' : 0 < k.val := by scalar_tac
      have hi' : i.val = k.val - 1 := (usub_val hi).2.trans (by simp)
      have hks : k.val = i.val + 1 := by omega
      have hxa : x = limbAt a.val i.val := limb_refines hx
      have hyb : y = limbAt b.val i.val := limb_refines hy
      have hA := seg_zero_lt a.val i.val
      have hB := seg_zero_lt b.val i.val
      rw [hks, seg_zero_succ, seg_zero_succ, ← hxa, ← hyb]
      split at h <;> rename_i hxy
      · simp only [Result.ok.injEq] at h
        refine Or.inl ⟨h.symm, ?_⟩
        have hlt : x.val < y.val := (Std.UScalar.lt_equiv x y).mp hxy
        nlinarith [Nat.mul_le_mul_left (2 ^ (64 * i.val)) hlt]
      · split at h <;> rename_i hxy2
        · simp only [Result.ok.injEq] at h
          refine Or.inr (Or.inr ⟨h.symm, ?_⟩)
          have hlt : y.val < x.val := (Std.UScalar.lt_equiv y x).mp hxy2
          nlinarith [Nat.mul_le_mul_left (2 ^ (64 * i.val)) hlt]
        · have hxye : x.val = y.val := by
            have h1 : ¬ (x.val < y.val) := fun hc => hxy ((Std.UScalar.lt_equiv x y).mpr hc)
            have h2 : ¬ (y.val < x.val) := fun hc => hxy2 ((Std.UScalar.lt_equiv y x).mpr hc)
            omega
          rcases ih i c (by omega) h with ⟨hc, hs⟩ | ⟨hc, hs⟩ | ⟨hc, hs⟩
          · exact Or.inl ⟨hc, by rw [hxye]; omega⟩
          · exact Or.inr (Or.inl ⟨hc, by rw [hxye, hs]⟩)
          · exact Or.inr (Or.inr ⟨hc, by rw [hxye]; omega⟩)

theorem cmp_refines {a b : ron.nat.Nat} {c : ron.nat.Cmp} (ha : NatWF a) (hb : NatWF b)
    (h : ron.nat.cmp a b = ok c) :
    (c = .Lt ∧ toNat a < toNat b) ∨ (c = .Eq ∧ toNat a = toNat b) ∨
    (c = .Gt ∧ toNat b < toNat a) := by
  -- a shorter normalised operand is numerically smaller
  have key : ∀ u v : ron.nat.Nat, NatWF v → u.limbs.val.length < v.limbs.val.length →
      toNat u < toNat v := by
    intro u v hv hlt
    have h1 : toNat u < 2 ^ (64 * u.limbs.val.length) := limbsToNat_lt _
    have h2 : 2 ^ (64 * (v.limbs.val.length - 1)) ≤ toNat v :=
      limbsToNat_ge hv (by intro hc; rw [hc] at hlt; simp at hlt)
    have h3 : (2 : Nat) ^ (64 * u.limbs.val.length) ≤ 2 ^ (64 * (v.limbs.val.length - 1)) :=
      Nat.pow_le_pow_right (by omega) (by omega)
    omega
  rw [ron.nat.cmp] at h
  dsimp only at h
  split at h <;> rename_i h1
  · simp only [Result.ok.injEq] at h
    exact Or.inl ⟨h.symm, key a b hb (by scalar_tac)⟩
  · split at h <;> rename_i h2
    · simp only [Result.ok.injEq] at h
      exact Or.inr (Or.inr ⟨h.symm, key b a ha (by scalar_tac)⟩)
    · have hlen : a.limbs.val.length = b.limbs.val.length := by scalar_tac
      have hla : (alloc.vec.Vec.len a.limbs).val = a.limbs.val.length := by scalar_tac
      have hsa : seg a.limbs.val 0 (alloc.vec.Vec.len a.limbs).val = toNat a := by
        rw [hla]; exact seg_full _ le_rfl
      have hsb : seg b.limbs.val 0 (alloc.vec.Vec.len a.limbs).val = toNat b := by
        rw [hla, hlen]; exact seg_full _ le_rfl
      rcases cmp_from_val a.limbs b.limbs (alloc.vec.Vec.len a.limbs).val
          (alloc.vec.Vec.len a.limbs) c le_rfl h with
        ⟨hc, hs⟩ | ⟨hc, hs⟩ | ⟨hc, hs⟩
      · exact Or.inl ⟨hc, by rwa [hsa, hsb] at hs⟩
      · exact Or.inr (Or.inl ⟨hc, by rwa [hsa, hsb] at hs⟩)
      · exact Or.inr (Or.inr ⟨hc, by rwa [hsa, hsb] at hs⟩)

theorem beq_refines {a b : ron.nat.Nat} {r : Bool} (ha : NatWF a) (hb : NatWF b)
    (h : ron.nat.beq a b = ok r) : r = decide (toNat a = toNat b) := by
  rw [ron.nat.beq] at h
  simp only [bind_eq_ok_iff] at h
  obtain ⟨c, hc, h⟩ := h
  rcases cmp_refines ha hb hc with ⟨rfl, hv⟩ | ⟨rfl, hv⟩ | ⟨rfl, hv⟩ <;>
    simp only [Result.ok.injEq] at h <;> rw [← h] <;> simp <;> omega

/-! ## Reflexivity (task #20)

`kernel::expr`'s `beq` keeps a pointer fast path at every level, and DESIGN.md
§3.2's transparency obligation for it is that the model's walk is *reflexive*.
`nat::beq` is one of its leaves (a `natVal` literal), hence this. -/

theorem ble_refines {a b : ron.nat.Nat} {r : Bool} (ha : NatWF a) (hb : NatWF b)
    (h : ron.nat.ble a b = ok r) : r = decide (toNat a ≤ toNat b) := by
  rw [ron.nat.ble] at h
  simp only [bind_eq_ok_iff] at h
  obtain ⟨c, hc, h⟩ := h
  rcases cmp_refines ha hb hc with ⟨rfl, hv⟩ | ⟨rfl, hv⟩ | ⟨rfl, hv⟩ <;>
    simp only [Result.ok.injEq] at h <;> rw [← h] <;> simp <;> omega

theorem blt_refines {a b : ron.nat.Nat} {r : Bool} (ha : NatWF a) (hb : NatWF b)
    (h : ron.nat.blt a b = ok r) : r = decide (toNat a < toNat b) := by
  rw [ron.nat.blt] at h
  simp only [bind_eq_ok_iff] at h
  obtain ⟨c, hc, h⟩ := h
  rcases cmp_refines ha hb hc with ⟨rfl, hv⟩ | ⟨rfl, hv⟩ | ⟨rfl, hv⟩ <;>
    simp only [Result.ok.injEq] at h <;> rw [← h] <;> simp <;> omega

/-! ## Addition, subtraction, predecessor

`overflowing_add`/`overflowing_sub` return a *pair*, and Charon binds it with
`let (s, c) ← …`.  `simp only` cannot get inside the resulting `match`, so the
recipe for those loop bodies is: unfold the two `UScalar` definitions (which
makes the pair a literal constructor), then run a *full* `simp`, which
iota-reduces the match and pushes everything to the bit-vector level.  The two
word lemmas below then absorb all the bit-vector reasoning. -/

@[local simp] theorem lift_eq_ok_iff {α : Type} (x y : α) :
    (Std.lift x : Result α) = ok y ↔ x = y := by
  simp [Std.lift]

theorem pow_two_64 : (2 : Nat) ^ 64 = 18446744073709551616 := by norm_num

/-- The carry-out of one ripple-carry limb, in the shape the full `simp` of
`add_from`'s body leaves behind. -/
theorem add_carry_word {x y carry cc : Std.U64} (hc : carry.val ≤ 1)
    (hcc : (if x.bv.uaddOverflow y.bv = true then ok (1#u64)
            else if (x.bv + y.bv).uaddOverflow carry.bv = true then ok (1#u64)
            else ok (0#u64)) = (ok cc : Result Std.U64)) :
    cc.val ≤ 1 ∧
      (⟨x.bv + y.bv + carry.bv⟩ : Std.U64).val + 2 ^ 64 * cc.val
        = x.val + y.val + carry.val := by
  have hX : x.bv.toNat < 2 ^ 64 := x.bv.isLt
  have hY : y.bv.toNat < 2 ^ 64 := y.bv.isLt
  have hxv : x.val = x.bv.toNat := rfl
  have hyv : y.val = y.bv.toNat := rfl
  have hcv : carry.val = carry.bv.toNat := rfl
  have hs : (⟨x.bv + y.bv + carry.bv⟩ : Std.U64).val
      = (x.bv.toNat + y.bv.toNat + carry.bv.toNat) % 2 ^ 64 := by
    show (x.bv + y.bv + carry.bv).toNat = _
    rw [BitVec.toNat_add, BitVec.toNat_add, Nat.mod_add_mod]
  simp only [BitVec.uaddOverflow, ge_iff_le, decide_eq_true_eq, BitVec.toNat_add] at hcc
  rw [hcv] at hc
  rw [hxv, hyv, hcv, hs, pow_two_64]
  rw [pow_two_64] at hcc hX hY
  split at hcc <;> [skip; split at hcc] <;> rename_i hov <;>
    simp only [Result.ok.injEq] at hcc <;> subst hcc <;>
    refine ⟨by scalar_tac, ?_⟩ <;>
    simp only [show (1#u64 : Std.U64).val = 1 from rfl,
      show (0#u64 : Std.U64).val = 0 from rfl] <;> omega

/-- The borrow-out of one ripple-borrow limb, likewise. -/
theorem sub_borrow_word {x y borrow bo : Std.U64} (hb : borrow.val ≤ 1)
    (hbo : (if x.bv.usubOverflow y.bv = true then ok (1#u64)
            else if (x.bv - y.bv).usubOverflow borrow.bv = true then ok (1#u64)
            else ok (0#u64)) = (ok bo : Result Std.U64)) :
    bo.val ≤ 1 ∧
      (⟨x.bv - y.bv - borrow.bv⟩ : Std.U64).val + y.val + borrow.val
        = x.val + 2 ^ 64 * bo.val := by
  have hX : x.bv.toNat < 2 ^ 64 := x.bv.isLt
  have hY : y.bv.toNat < 2 ^ 64 := y.bv.isLt
  have hxv : x.val = x.bv.toNat := rfl
  have hyv : y.val = y.bv.toNat := rfl
  have hbv : borrow.val = borrow.bv.toNat := rfl
  have hs : (⟨x.bv - y.bv - borrow.bv⟩ : Std.U64).val
      = (x.bv.toNat + (2 ^ 64 - y.bv.toNat) + (2 ^ 64 - borrow.bv.toNat)) % 2 ^ 64 := by
    show (x.bv - y.bv - borrow.bv).toNat = _
    rw [BitVec.toNat_sub, BitVec.toNat_sub, Nat.add_mod_mod]
    congr 1
    rw [pow_two_64]
    omega
  simp only [BitVec.usubOverflow, decide_eq_true_eq, BitVec.toNat_sub] at hbo
  rw [hbv] at hb
  rw [hxv, hyv, hbv, hs, pow_two_64]
  rw [pow_two_64] at hbo hX hY
  split at hbo <;> [skip; split at hbo] <;> rename_i hov <;>
    simp only [Result.ok.injEq] at hbo <;> subst hbo <;>
    refine ⟨by scalar_tac, ?_⟩ <;>
    simp only [show (1#u64 : Std.U64).val = 1 from rfl,
      show (0#u64 : Std.U64).val = 0 from rfl] <;> omega

/-- The ripple-carry step, as pure arithmetic. -/
theorem add_step_arith (W O P Q Sa Sb s2 x y c carry : Nat)
    (hIH : W = O + P * s2 + P * Q * (Sa + Sb + c))
    (hw : s2 + Q * c = x + y + carry) :
    W = O + P * (x + Q * Sa + (y + Q * Sb) + carry) :=
  calc W = O + P * s2 + P * Q * (Sa + Sb + c) := hIH
    _ = O + P * (s2 + Q * c) + P * Q * Sa + P * Q * Sb := by ring
    _ = O + P * (x + y + carry) + P * Q * Sa + P * Q * Sb := by rw [hw]
    _ = O + P * (x + Q * Sa + (y + Q * Sb) + carry) := by ring

/-- The ripple-borrow step, as pure arithmetic (`bl` is the borrow this limb
produces, `bo` the borrow that leaves the whole window). -/
theorem sub_step_arith (W O P Q Sa Sb R d2 x y bl borrow bo : Nat)
    (hIH : W + P * Q * (Sb + bl) = O + P * d2 + P * Q * (Sa + R * bo))
    (hw : d2 + y + borrow = x + Q * bl) :
    W + P * (y + Q * Sb + borrow) = O + P * (x + Q * Sa + Q * R * bo) := by
  refine Nat.add_right_cancel (m := P * Q * Sb + P * Q * bl) ?_
  calc W + P * (y + Q * Sb + borrow) + (P * Q * Sb + P * Q * bl)
      = W + P * Q * (Sb + bl) + P * (y + borrow) + P * Q * Sb := by ring
    _ = O + P * d2 + P * Q * (Sa + R * bo) + P * (y + borrow) + P * Q * Sb := by rw [hIH]
    _ = O + P * (d2 + y + borrow) + P * Q * Sa + P * Q * R * bo + P * Q * Sb := by ring
    _ = O + P * (x + Q * bl) + P * Q * Sa + P * Q * R * bo + P * Q * Sb := by rw [hw]
    _ = O + P * (x + Q * Sa + Q * R * bo) + (P * Q * Sb + P * Q * bl) := by ring

theorem add_from_val (a b : alloc.vec.Vec Std.U64) (n : Std.Usize) :
    ∀ (d : Nat) (i : Std.Usize) (carry : Std.U64) (out w : alloc.vec.Vec Std.U64),
      n.val - i.val ≤ d → carry.val ≤ 1 → ron.nat.add_from a b i n carry out = ok w →
      limbsToNat w.val = limbsToNat out.val + 2 ^ (64 * out.val.length) *
        (seg a.val i.val n.val + seg b.val i.val n.val + carry.val) := by
  have base : ∀ (i : Std.Usize) (carry : Std.U64) (out w : alloc.vec.Vec Std.U64),
      n.val ≤ i.val → ron.nat.add_from a b i n carry out = ok w →
      limbsToNat w.val = limbsToNat out.val + 2 ^ (64 * out.val.length) *
        (seg a.val i.val n.val + seg b.val i.val n.val + carry.val) := by
    intro i carry out w hni h
    rw [ron.nat.add_from, ite_eq_left (by scalar_tac)] at h
    rw [seg_of_le hni, seg_of_le hni]
    split at h <;> rename_i hcz
    · simp only [Result.ok.injEq] at h
      subst h
      have hz : carry.val = 0 := by scalar_tac
      simp [hz]
    · simp only [push_eq_ok_iff] at h
      rw [h.2, limbsToNat_append]
      simp
  intro d
  induction d with
  | zero =>
    intro i carry out w hd _ h
    exact base i carry out w (by omega) h
  | succ d ih =>
    intro i carry out w hd hc h
    rcases Nat.lt_or_ge i.val n.val with hin | hin
    · rw [ron.nat.add_from, ite_eq_right (by scalar_tac)] at h
      simp only [Std.core.num.U64.overflowing_add, Std.UScalar.overflowing_add] at h
      simp at h
      obtain ⟨x, hx, y, hy, cc, hcc, -, out1, hout1, i1, hi1, h⟩ := h
      obtain ⟨hccb, hstep⟩ := add_carry_word hc hcc
      have hi1' : i1.val = i.val + 1 := by have := uadd_val hi1; simpa using this
      have hIH := ih i1 cc out1 w (by omega) hccb h
      rw [hout1] at hIH
      simp only [List.length_append, List.length_cons, List.length_nil, limbsToNat_append] at hIH
      rw [seg_succ a.val hin, seg_succ b.val hin, ← limb_refines hx, ← limb_refines hy, ← hi1']
      refine add_step_arith _ _ _ _ _ _ _ _ _ cc.val _ ?_ hstep
      rw [hIH]
      simp only [limbsToNat_cons, limbsToNat_nil, Nat.mul_zero, Nat.add_zero,
        Nat.mul_add, Nat.pow_add]
      ring
    · exact base i carry out w hin h

theorem add_refines {a b c : ron.nat.Nat} (h : ron.nat.add a b = ok c) :
    toNat c = toNat a + toNat b ∧ NatWF c := by
  rw [ron.nat.add] at h
  simp only [bind_eq_ok_iff] at h
  obtain ⟨n, hn, i1, hi1, v, hv, h⟩ := h
  have hna : a.limbs.val.length ≤ n.val ∧ b.limbs.val.length ≤ n.val := by
    split at hn <;> simp only [Result.ok.injEq] at hn <;> subst hn <;>
      constructor <;> scalar_tac
  have hseg := add_from_val a.limbs b.limbs n n.val 0#usize 0#u64
    (alloc.vec.Vec.new Std.U64) v (by omega) (by scalar_tac) hv
  have h0 : (0#usize : Std.Usize).val = 0 := by scalar_tac
  have h0' : (0#u64 : Std.U64).val = 0 := by scalar_tac
  rw [h0, h0', seg_full _ hna.1, seg_full _ hna.2] at hseg
  simp only [alloc.vec.Vec.new, alloc.vec.Vec.from_val, limbsToNat_nil, List.length_nil,
    Nat.mul_zero, pow_zero, Nat.one_mul, Nat.zero_add, Nat.add_zero] at hseg
  obtain ⟨hnv, hwf⟩ := norm_refines h
  exact ⟨by rw [hnv, hseg]; rfl, hwf⟩

/-- A shorter normalised operand is numerically smaller — the fact behind
`cmp`'s length test, needed again to bound `sub`'s window. -/
theorem toNat_lt_of_length_lt {u v : ron.nat.Nat} (hv : NatWF v)
    (hlt : u.limbs.val.length < v.limbs.val.length) : toNat u < toNat v := by
  have h1 : toNat u < 2 ^ (64 * u.limbs.val.length) := limbsToNat_lt _
  have h2 : 2 ^ (64 * (v.limbs.val.length - 1)) ≤ toNat v :=
    limbsToNat_ge hv (by intro hc; rw [hc] at hlt; simp at hlt)
  have h3 : (2 : Nat) ^ (64 * u.limbs.val.length) ≤ 2 ^ (64 * (v.limbs.val.length - 1)) :=
    Nat.pow_le_pow_right (by omega) (by omega)
  omega

theorem sub_from_val (a b : alloc.vec.Vec Std.U64) (n : Std.Usize) :
    ∀ (d : Nat) (i : Std.Usize) (borrow : Std.U64) (out w : alloc.vec.Vec Std.U64),
      n.val - i.val ≤ d → borrow.val ≤ 1 → ron.nat.sub_from a b i n borrow out = ok w →
      w.val.length = out.val.length + (n.val - i.val) ∧
      ∃ bo : Nat, bo ≤ 1 ∧
        limbsToNat w.val + 2 ^ (64 * out.val.length) * (seg b.val i.val n.val + borrow.val)
          = limbsToNat out.val + 2 ^ (64 * out.val.length) *
              (seg a.val i.val n.val + 2 ^ (64 * (n.val - i.val)) * bo) := by
  have base : ∀ (i : Std.Usize) (borrow : Std.U64) (out w : alloc.vec.Vec Std.U64),
      n.val ≤ i.val → borrow.val ≤ 1 → ron.nat.sub_from a b i n borrow out = ok w →
      w.val.length = out.val.length + (n.val - i.val) ∧
      ∃ bo : Nat, bo ≤ 1 ∧
        limbsToNat w.val + 2 ^ (64 * out.val.length) * (seg b.val i.val n.val + borrow.val)
          = limbsToNat out.val + 2 ^ (64 * out.val.length) *
              (seg a.val i.val n.val + 2 ^ (64 * (n.val - i.val)) * bo) := by
    intro i borrow out w hni hb h
    rw [ron.nat.sub_from, ite_eq_left (by scalar_tac)] at h
    simp only [Result.ok.injEq] at h
    subst h
    rw [seg_of_le hni, seg_of_le hni, Nat.sub_eq_zero_of_le hni]
    exact ⟨by omega, borrow.val, hb, by simp⟩
  intro d
  induction d with
  | zero =>
    intro i borrow out w hd hb h
    exact base i borrow out w (by omega) hb h
  | succ d ih =>
    intro i borrow out w hd hb h
    rcases Nat.lt_or_ge i.val n.val with hin | hin
    · rw [ron.nat.sub_from, ite_eq_right (by scalar_tac)] at h
      simp only [Std.core.num.U64.overflowing_sub, Std.UScalar.overflowing_sub] at h
      simp at h
      obtain ⟨x, hx, y, hy, bl, hbl, -, out1, hout1, i1, hi1, h⟩ := h
      obtain ⟨hblb, hstep⟩ := sub_borrow_word hb hbl
      have hi1' : i1.val = i.val + 1 := by have := uadd_val hi1; simpa using this
      obtain ⟨hlen, bo, hbo1, hIH⟩ := ih i1 bl out1 w (by omega) hblb h
      rw [hout1] at hlen hIH
      simp only [List.length_append, List.length_cons, List.length_nil] at hlen hIH
      rw [limbsToNat_append] at hIH
      refine ⟨by rw [hlen, hi1']; omega, bo, hbo1, ?_⟩
      rw [seg_succ a.val hin, seg_succ b.val hin, ← limb_refines hx, ← limb_refines hy]
      rw [hi1'] at hIH
      have hR : (2 : Nat) ^ (64 * (n.val - i.val))
          = 2 ^ 64 * 2 ^ (64 * (n.val - (i.val + 1))) := by
        rw [← Nat.pow_add]
        congr 1
        omega
      rw [hR]
      rw [show 64 * (out.val.length + (0 + 1)) = 64 * out.val.length + 64 by omega,
        Nat.pow_add] at hIH
      simp only [limbsToNat_cons, limbsToNat_nil, Nat.mul_zero, Nat.add_zero] at hIH
      refine sub_step_arith _ _ _ _ _ _ _ _ _ _ bl.val _ bo ?_ hstep
      linarith [hIH]
    · exact base i borrow out w hin hb h

theorem sub_refines {a b c : ron.nat.Nat} (ha : NatWF a) (hb : NatWF b)
    (h : ron.nat.sub a b = ok c) : toNat c = toNat a - toNat b ∧ NatWF c := by
  rw [ron.nat.sub] at h
  simp only [bind_eq_ok_iff] at h
  obtain ⟨cc, hcc, h⟩ := h
  rcases cmp_refines ha hb hcc with ⟨rfl, hv⟩ | ⟨rfl, hv⟩ | ⟨rfl, hv⟩
  · obtain ⟨hz, hwf⟩ := zero_refines h
    exact ⟨by rw [hz]; omega, hwf⟩
  · obtain ⟨hz, hwf⟩ := zero_refines h
    exact ⟨by rw [hz]; omega, hwf⟩
  · simp only [bind_eq_ok_iff] at h
    obtain ⟨v, hsf, h⟩ := h
    have hta : toNat a = limbsToNat a.limbs.val := rfl
    have htb : toNat b = limbsToNat b.limbs.val := rfl
    have hlb : b.limbs.val.length ≤ a.limbs.val.length := by
      by_contra hcn
      exact absurd (toNat_lt_of_length_lt (u := a) (v := b) hb (by omega)) (by omega)
    have hla : (alloc.vec.Vec.len a.limbs).val = a.limbs.val.length := by scalar_tac
    obtain ⟨hlen, bo, hbo1, hseg⟩ := sub_from_val a.limbs b.limbs
      (alloc.vec.Vec.len a.limbs) (alloc.vec.Vec.len a.limbs).val 0#usize 0#u64
      (alloc.vec.Vec.new Std.U64) v le_rfl (by scalar_tac) hsf
    have h0 : (0#usize : Std.Usize).val = 0 := by scalar_tac
    have h0' : (0#u64 : Std.U64).val = 0 := by scalar_tac
    rw [h0, h0', hla, seg_full _ le_rfl, seg_full _ hlb] at hseg
    rw [h0, hla] at hlen
    simp only [alloc.vec.Vec.new, alloc.vec.Vec.from_val, limbsToNat_nil, List.length_nil,
      Nat.mul_zero, pow_zero, Nat.one_mul, Nat.zero_add, Nat.add_zero, Nat.sub_zero] at hseg hlen
    have hwlt : limbsToNat v.val < 2 ^ (64 * a.limbs.val.length) := by
      have hl := limbsToNat_lt v.val
      rw [hlen] at hl
      exact hl
    have halt : limbsToNat a.limbs.val < 2 ^ (64 * a.limbs.val.length) := limbsToNat_lt _
    have hbo0 : bo = 0 := by
      rcases Nat.eq_zero_or_pos bo with h1 | h1
      · exact h1
      · have h2 : bo = 1 := by omega
        rw [h2] at hseg
        omega
    rw [hbo0] at hseg
    obtain ⟨hnv, hwf⟩ := norm_refines h
    refine ⟨?_, hwf⟩
    rw [hnv]
    simp only [Nat.mul_zero, Nat.add_zero] at hseg
    omega

/-! ## Bitwise operations

One limb of a bitwise operation is one `2^64`-block of the corresponding
`Nat.bitwise`, which is `Nat.testBit` extensionality plus
`Nat.testBit_two_pow_mul_add`. -/

theorem bitwise_block {f : Bool → Bool → Bool} (hf : f false false = false)
    {m x y : Nat} (hx : x < 2 ^ m) (hy : y < 2 ^ m) (A B : Nat) :
    Nat.bitwise f (x + 2 ^ m * A) (y + 2 ^ m * B)
      = Nat.bitwise f x y + 2 ^ m * Nat.bitwise f A B := by
  refine Nat.eq_of_testBit_eq (fun j => ?_)
  rw [Nat.add_comm x, Nat.add_comm y, Nat.add_comm (Nat.bitwise f x y)]
  rw [Nat.testBit_bitwise hf, Nat.testBit_two_pow_mul_add _ hx,
    Nat.testBit_two_pow_mul_add _ hy,
    Nat.testBit_two_pow_mul_add _ (Nat.bitwise_lt_two_pow (f := f) hx hy)]
  by_cases hj : j < m <;> simp only [hj, ite_true, ite_false, Nat.testBit_bitwise hf]

theorem land_limb {x y : Nat} (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) (A B : Nat) :
    Nat.land (x + 2 ^ 64 * A) (y + 2 ^ 64 * B) = Nat.land x y + 2 ^ 64 * Nat.land A B :=
  bitwise_block (f := (· && ·)) rfl hx hy A B

theorem lor_limb {x y : Nat} (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) (A B : Nat) :
    Nat.lor (x + 2 ^ 64 * A) (y + 2 ^ 64 * B) = Nat.lor x y + 2 ^ 64 * Nat.lor A B :=
  bitwise_block (f := (· || ·)) rfl hx hy A B

theorem xor_limb {x y : Nat} (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) (A B : Nat) :
    Nat.xor (x + 2 ^ 64 * A) (y + 2 ^ 64 * B) = Nat.xor x y + 2 ^ 64 * Nat.xor A B :=
  bitwise_block (f := (· ^^ ·)) rfl hx hy A B

/-- The window `[0, n)` of a limb list is the value cut down to `n` limbs. -/
theorem seg_zero_mod (v : List Std.U64) (n : Nat) :
    seg v 0 n = limbsToNat v % 2 ^ (64 * n) := by
  rcases Nat.lt_or_ge n v.length with hn | hn
  · have hsplit : limbsToNat v
        = limbsToNat (v.take n) + 2 ^ (64 * n) * limbsToNat (v.drop n) := by
      conv_lhs => rw [← List.take_append_drop n v]
      rw [limbsToNat_append, List.length_take, Nat.min_eq_left (le_of_lt hn)]
    have hlt : limbsToNat (v.take n) < 2 ^ (64 * n) := by
      have hl := limbsToNat_lt (v.take n)
      rw [List.length_take, Nat.min_eq_left (le_of_lt hn)] at hl
      exact hl
    rw [hsplit, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]
    rfl
  · rw [seg_full v hn, Nat.mod_eq_of_lt]
    exact lt_of_lt_of_le (limbsToNat_lt v) (Nat.pow_le_pow_right (by omega) (by grind))

theorem nat_land_eq (x y : Nat) : Nat.land x y = x &&& y := rfl
theorem nat_lor_eq (x y : Nat) : Nat.lor x y = x ||| y := rfl
theorem nat_xor_eq (x y : Nat) : Nat.xor x y = x ^^^ y := rfl
/-- `land` only ever needs the shorter operand's window: the bits above it are
`0` on one side. -/
theorem land_mod_two_pow (A B k : Nat) (h : A < 2 ^ k ∨ B < 2 ^ k) :
    Nat.land (A % 2 ^ k) (B % 2 ^ k) = Nat.land A B := by
  refine Nat.eq_of_testBit_eq (fun j => ?_)
  simp only [nat_land_eq, Nat.testBit_and, Nat.testBit_mod_two_pow]
  by_cases hj : j < k
  · simp [hj]
  · have hAB : A.testBit j = false ∨ B.testBit j = false := by
      rcases h with h | h
      · exact Or.inl (Nat.testBit_lt_two_pow
          (lt_of_lt_of_le h (Nat.pow_le_pow_right (by omega) (by omega))))
      · exact Or.inr (Nat.testBit_lt_two_pow
          (lt_of_lt_of_le h (Nat.pow_le_pow_right (by omega) (by omega))))
    rcases hAB with hAB | hAB <;> simp [hj, hAB]

theorem and_from_val (a b : alloc.vec.Vec Std.U64) (n : Std.Usize) :
    ∀ (d : Nat) (i : Std.Usize) (out w : alloc.vec.Vec Std.U64),
      n.val - i.val ≤ d → ron.nat.and_from a b i n out = ok w →
      limbsToNat w.val = limbsToNat out.val + 2 ^ (64 * out.val.length) *
        Nat.land (seg a.val i.val n.val) (seg b.val i.val n.val) := by
  have base : ∀ (i : Std.Usize) (out w : alloc.vec.Vec Std.U64),
      n.val ≤ i.val → ron.nat.and_from a b i n out = ok w →
      limbsToNat w.val = limbsToNat out.val + 2 ^ (64 * out.val.length) *
        Nat.land (seg a.val i.val n.val) (seg b.val i.val n.val) := by
    intro i out w hni h
    rw [ron.nat.and_from, ite_eq_left (by scalar_tac)] at h
    simp only [Result.ok.injEq] at h
    subst h
    rw [seg_of_le hni, seg_of_le hni]
    simp
  intro d
  induction d with
  | zero => intro i out w hd h; exact base i out w (by omega) h
  | succ d ih =>
    intro i out w hd h
    rcases Nat.lt_or_ge i.val n.val with hin | hin
    · rw [ron.nat.and_from, ite_eq_right (by scalar_tac)] at h
      simp only [bind_eq_ok_iff, lift_eq_ok_iff, push_eq_ok_iff, exists_eq_left'] at h
      obtain ⟨x, hx, y, hy, out1, ⟨-, hout1⟩, i1, hi1, h⟩ := h
      have hi1' : i1.val = i.val + 1 := by have := uadd_val hi1; simpa using this
      have hIH := ih i1 out1 w (by omega) h
      rw [hout1, hi1'] at hIH
      simp only [List.length_append, List.length_cons, List.length_nil, limbsToNat_append,
        limbsToNat_cons, limbsToNat_nil, Nat.mul_zero, Nat.add_zero] at hIH
      rw [seg_succ a.val hin, seg_succ b.val hin, ← limb_refines hx, ← limb_refines hy,
        land_limb (by scalar_tac) (by scalar_tac)]
      rw [show 64 * (out.val.length + (0 + 1)) = 64 * out.val.length + 64 by omega,
        Nat.pow_add] at hIH
      rw [hIH]
      simp only [Std.UScalar.val_and, nat_land_eq]
      ring
    · exact base i out w hin h

theorem land_refines {a b c : ron.nat.Nat} (h : ron.nat.land a b = ok c) :
    toNat c = Nat.land (toNat a) (toNat b) ∧ NatWF c := by
  rw [ron.nat.land] at h
  simp only [bind_eq_ok_iff] at h
  obtain ⟨n, hn, v, hv, h⟩ := h
  have hna : n.val ≤ a.limbs.val.length ∧ n.val ≤ b.limbs.val.length ∧
      (a.limbs.val.length ≤ n.val ∨ b.limbs.val.length ≤ n.val) := by
    split at hn <;> simp only [Result.ok.injEq] at hn <;> subst hn <;>
      refine ⟨by scalar_tac, by scalar_tac, ?_⟩
    · exact Or.inl (by scalar_tac)
    · exact Or.inr (by scalar_tac)
  have hseg := and_from_val a.limbs b.limbs n n.val 0#usize (alloc.vec.Vec.new Std.U64) v
    (by omega) hv
  have h0 : (0#usize : Std.Usize).val = 0 := by scalar_tac
  rw [h0, seg_zero_mod, seg_zero_mod] at hseg
  simp only [alloc.vec.Vec.new, alloc.vec.Vec.from_val, limbsToNat_nil, List.length_nil,
    Nat.mul_zero, pow_zero, Nat.one_mul, Nat.zero_add] at hseg
  rw [land_mod_two_pow _ _ _ ?_] at hseg
  · obtain ⟨hnv, hwf⟩ := norm_refines h
    exact ⟨by rw [hnv, hseg]; rfl, hwf⟩
  · rcases hna.2.2 with hc | hc
    · exact Or.inl (lt_of_lt_of_le (limbsToNat_lt _)
        (Nat.pow_le_pow_right (by omega) (by omega)))
    · exact Or.inr (lt_of_lt_of_le (limbsToNat_lt _)
        (Nat.pow_le_pow_right (by omega) (by omega)))

theorem or_from_val (a b : alloc.vec.Vec Std.U64) (n : Std.Usize) :
    ∀ (d : Nat) (i : Std.Usize) (out w : alloc.vec.Vec Std.U64),
      n.val - i.val ≤ d → ron.nat.or_from a b i n out = ok w →
      limbsToNat w.val = limbsToNat out.val + 2 ^ (64 * out.val.length) *
        Nat.lor (seg a.val i.val n.val) (seg b.val i.val n.val) := by
  have base : ∀ (i : Std.Usize) (out w : alloc.vec.Vec Std.U64),
      n.val ≤ i.val → ron.nat.or_from a b i n out = ok w →
      limbsToNat w.val = limbsToNat out.val + 2 ^ (64 * out.val.length) *
        Nat.lor (seg a.val i.val n.val) (seg b.val i.val n.val) := by
    intro i out w hni h
    rw [ron.nat.or_from, ite_eq_left (by scalar_tac)] at h
    simp only [Result.ok.injEq] at h
    subst h
    rw [seg_of_le hni, seg_of_le hni]
    simp
  intro d
  induction d with
  | zero => intro i out w hd h; exact base i out w (by omega) h
  | succ d ih =>
    intro i out w hd h
    rcases Nat.lt_or_ge i.val n.val with hin | hin
    · rw [ron.nat.or_from, ite_eq_right (by scalar_tac)] at h
      simp only [bind_eq_ok_iff, lift_eq_ok_iff, push_eq_ok_iff, exists_eq_left'] at h
      obtain ⟨x, hx, y, hy, out1, ⟨-, hout1⟩, i1, hi1, h⟩ := h
      have hi1' : i1.val = i.val + 1 := by have := uadd_val hi1; simpa using this
      have hIH := ih i1 out1 w (by omega) h
      rw [hout1, hi1'] at hIH
      simp only [List.length_append, List.length_cons, List.length_nil, limbsToNat_append,
        limbsToNat_cons, limbsToNat_nil, Nat.mul_zero, Nat.add_zero] at hIH
      rw [seg_succ a.val hin, seg_succ b.val hin, ← limb_refines hx, ← limb_refines hy,
        lor_limb (by scalar_tac) (by scalar_tac)]
      rw [show 64 * (out.val.length + (0 + 1)) = 64 * out.val.length + 64 by omega,
        Nat.pow_add] at hIH
      rw [hIH]
      simp only [Std.UScalar.val_or, nat_lor_eq]
      ring
    · exact base i out w hin h

theorem lor_refines {a b c : ron.nat.Nat} (h : ron.nat.lor a b = ok c) :
    toNat c = Nat.lor (toNat a) (toNat b) ∧ NatWF c := by
  rw [ron.nat.lor] at h
  simp only [bind_eq_ok_iff] at h
  obtain ⟨n, hn, v, hv, h⟩ := h
  have hna : a.limbs.val.length ≤ n.val ∧ b.limbs.val.length ≤ n.val := by
    split at hn <;> simp only [Result.ok.injEq] at hn <;> subst hn <;>
      constructor <;> scalar_tac
  have hseg := or_from_val a.limbs b.limbs n n.val 0#usize (alloc.vec.Vec.new Std.U64) v
    (by omega) hv
  have h0 : (0#usize : Std.Usize).val = 0 := by scalar_tac
  rw [h0, seg_full _ hna.1, seg_full _ hna.2] at hseg
  simp only [alloc.vec.Vec.new, alloc.vec.Vec.from_val, limbsToNat_nil, List.length_nil,
    Nat.mul_zero, pow_zero, Nat.one_mul, Nat.zero_add] at hseg
  obtain ⟨hnv, hwf⟩ := norm_refines h
  exact ⟨by rw [hnv, hseg]; rfl, hwf⟩

theorem xor_from_val (a b : alloc.vec.Vec Std.U64) (n : Std.Usize) :
    ∀ (d : Nat) (i : Std.Usize) (out w : alloc.vec.Vec Std.U64),
      n.val - i.val ≤ d → ron.nat.xor_from a b i n out = ok w →
      limbsToNat w.val = limbsToNat out.val + 2 ^ (64 * out.val.length) *
        Nat.xor (seg a.val i.val n.val) (seg b.val i.val n.val) := by
  have base : ∀ (i : Std.Usize) (out w : alloc.vec.Vec Std.U64),
      n.val ≤ i.val → ron.nat.xor_from a b i n out = ok w →
      limbsToNat w.val = limbsToNat out.val + 2 ^ (64 * out.val.length) *
        Nat.xor (seg a.val i.val n.val) (seg b.val i.val n.val) := by
    intro i out w hni h
    rw [ron.nat.xor_from, ite_eq_left (by scalar_tac)] at h
    simp only [Result.ok.injEq] at h
    subst h
    rw [seg_of_le hni, seg_of_le hni]
    simp
  intro d
  induction d with
  | zero => intro i out w hd h; exact base i out w (by omega) h
  | succ d ih =>
    intro i out w hd h
    rcases Nat.lt_or_ge i.val n.val with hin | hin
    · rw [ron.nat.xor_from, ite_eq_right (by scalar_tac)] at h
      simp only [bind_eq_ok_iff, lift_eq_ok_iff, push_eq_ok_iff, exists_eq_left'] at h
      obtain ⟨x, hx, y, hy, out1, ⟨-, hout1⟩, i1, hi1, h⟩ := h
      have hi1' : i1.val = i.val + 1 := by have := uadd_val hi1; simpa using this
      have hIH := ih i1 out1 w (by omega) h
      rw [hout1, hi1'] at hIH
      simp only [List.length_append, List.length_cons, List.length_nil, limbsToNat_append,
        limbsToNat_cons, limbsToNat_nil, Nat.mul_zero, Nat.add_zero] at hIH
      rw [seg_succ a.val hin, seg_succ b.val hin, ← limb_refines hx, ← limb_refines hy,
        xor_limb (by scalar_tac) (by scalar_tac)]
      rw [show 64 * (out.val.length + (0 + 1)) = 64 * out.val.length + 64 by omega,
        Nat.pow_add] at hIH
      rw [hIH]
      simp only [Std.UScalar.val_xor, nat_xor_eq]
      ring
    · exact base i out w hin h

theorem xor_refines {a b c : ron.nat.Nat} (h : ron.nat.xor a b = ok c) :
    toNat c = Nat.xor (toNat a) (toNat b) ∧ NatWF c := by
  rw [ron.nat.xor] at h
  simp only [bind_eq_ok_iff] at h
  obtain ⟨n, hn, v, hv, h⟩ := h
  have hna : a.limbs.val.length ≤ n.val ∧ b.limbs.val.length ≤ n.val := by
    split at hn <;> simp only [Result.ok.injEq] at hn <;> subst hn <;>
      constructor <;> scalar_tac
  have hseg := xor_from_val a.limbs b.limbs n n.val 0#usize (alloc.vec.Vec.new Std.U64) v
    (by omega) hv
  have h0 : (0#usize : Std.Usize).val = 0 := by scalar_tac
  rw [h0, seg_full _ hna.1, seg_full _ hna.2] at hseg
  simp only [alloc.vec.Vec.new, alloc.vec.Vec.from_val, limbsToNat_nil, List.length_nil,
    Nat.mul_zero, pow_zero, Nat.one_mul, Nat.zero_add] at hseg
  obtain ⟨hnv, hwf⟩ := norm_refines h
  exact ⟨by rw [hnv, hseg]; rfl, hwf⟩

/-! ## Shifts -/

theorem nat_shiftLeft_eq (x k : Nat) : Nat.shiftLeft x k = x * 2 ^ k := by
  simp [Nat.shiftLeft_eq]

theorem nat_shiftRight_eq (x k : Nat) : Nat.shiftRight x k = x / 2 ^ k := by
  simp [Nat.shiftRight_eq_div_pow]

/-- Dropping `s` limbs divides by `2^(64 s)`. -/
theorem limbsToNat_drop (v : List Std.U64) (s : Nat) :
    limbsToNat (v.drop s) = limbsToNat v / 2 ^ (64 * s) := by
  rcases Nat.lt_or_ge v.length s with hs | hs
  · rw [List.drop_eq_nil_of_le (le_of_lt hs), Nat.div_eq_of_lt]
    · rfl
    · exact lt_of_lt_of_le (limbsToNat_lt v) (Nat.pow_le_pow_right (by omega) (by grind))
  · have hsplit : limbsToNat v
        = limbsToNat (v.take s) + 2 ^ (64 * s) * limbsToNat (v.drop s) := by
      conv_lhs => rw [← List.take_append_drop s v]
      rw [limbsToNat_append, List.length_take, Nat.min_eq_left hs]
    have hlt : limbsToNat (v.take s) < 2 ^ (64 * s) := by
      have hl := limbsToNat_lt (v.take s)
      rw [List.length_take, Nat.min_eq_left hs] at hl
      exact hl
    rw [hsplit, Nat.add_mul_div_left _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt hlt]
    omega

/-- `a ||| b = a + b` when `b` fills only the low `m` bits and `a` only the
high ones — the shape both bit-shift loops assemble their limbs in. -/
theorem lor_disjoint (m q b : Nat) (hb : b < 2 ^ m) :
    Nat.lor b (2 ^ m * q) = b + 2 ^ m * q := by
  have hz : (0 : Nat) < 2 ^ m := Nat.two_pow_pos m
  have hw : Nat.lor (b + 2 ^ m * 0) (0 + 2 ^ m * q) = Nat.lor b 0 + 2 ^ m * Nat.lor 0 q :=
    bitwise_block (f := (· || ·)) rfl hb hz 0 q
  simp only [nat_lor_eq] at hw ⊢
  simpa using hw

theorem lor_disjoint' (m q b : Nat) (hb : b < 2 ^ m) :
    Nat.lor (2 ^ m * q) b = b + 2 ^ m * q := by
  have hz : (0 : Nat) < 2 ^ m := Nat.two_pow_pos m
  have hw : Nat.lor (0 + 2 ^ m * q) (b + 2 ^ m * 0) = Nat.lor 0 b + 2 ^ m * Nat.lor q 0 :=
    bitwise_block (f := (· || ·)) rfl hz hb q 0
  simp only [nat_lor_eq] at hw ⊢
  simpa using hw

theorem two_pow_split {bits : Nat} (h : bits ≤ 64) :
    (2 : Nat) ^ 64 = 2 ^ bits * 2 ^ (64 - bits) := by
  rw [← Nat.pow_add]; congr 1; omega

/-- One limb of a sub-word left shift: the `|` assembles two disjoint halves. -/
theorem shl_word {x carry bits : Nat} (hb2 : bits < 64) (hx : x < 2 ^ 64)
    (hc : carry < 2 ^ bits) :
    Nat.lor (x * 2 ^ bits % 2 ^ 64) carry + 2 ^ 64 * (x / 2 ^ (64 - bits))
        = 2 ^ bits * x + carry ∧
      x / 2 ^ (64 - bits) < 2 ^ bits := by
  have hsp := two_pow_split (bits := bits) (by omega)
  have hmod : x * 2 ^ bits % 2 ^ 64 = 2 ^ bits * (x % 2 ^ (64 - bits)) := by
    rw [Nat.mul_comm x, hsp, Nat.mul_mod_mul_left]
  have hdiv : x / 2 ^ (64 - bits) < 2 ^ bits :=
    Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm, ← hsp]; exact hx)
  refine ⟨?_, hdiv⟩
  rw [hmod, lor_disjoint' bits (x % 2 ^ (64 - bits)) carry hc, hsp]
  have hmd := Nat.mod_add_div x (2 ^ (64 - bits))
  calc carry + 2 ^ bits * (x % 2 ^ (64 - bits))
        + 2 ^ bits * 2 ^ (64 - bits) * (x / 2 ^ (64 - bits))
      = carry + 2 ^ bits * (x % 2 ^ (64 - bits) + 2 ^ (64 - bits) * (x / 2 ^ (64 - bits))) := by
        ring
    _ = carry + 2 ^ bits * x := by rw [hmd]
    _ = 2 ^ bits * x + carry := by ring

/-- The left-shift loop step, as pure arithmetic. -/
theorem shl_step_arith (W O P Q S D H L X C : Nat)
    (hIH : W = O + P * L + P * Q * (S * D + H))
    (hw : L + Q * H = S * X + C) :
    W = O + P * (S * (X + Q * D) + C) :=
  calc W = O + P * L + P * Q * (S * D + H) := hIH
    _ = O + P * (L + Q * H) + P * Q * S * D := by ring
    _ = O + P * (S * X + C) + P * Q * S * D := by rw [hw]
    _ = O + P * (S * (X + Q * D) + C) := by ring

theorem push_zeros_val :
    ∀ (d : Nat) (out w : alloc.vec.Vec Std.U64) (count : Std.U64), count.val ≤ d →
      ron.nat.push_zeros out count = ok w →
      limbsToNat w.val = limbsToNat out.val ∧ w.val.length = out.val.length + count.val := by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
  intro out w count hd h
  rw [ron.nat.push_zeros] at h
  split at h <;> rename_i hz
  · simp only [Result.ok.injEq] at h
    subst h
    have : count.val = 0 := by scalar_tac
    simp [this]
  · have hcz : 0 < count.val := by scalar_tac
    simp only [bind_eq_ok_iff] at h
    obtain ⟨half, hhalf, v, hv, o, ho, i, hi, h⟩ := h
    have hh : half.val = count.val / 2 := by have := udiv_val hhalf; simpa using this
    have hi' : i.val = count.val % 2 := by have := urem_val hi; simpa using this
    obtain ⟨hv0, hl0⟩ := ih half.val (by omega) out v half le_rfl hv
    obtain ⟨hv1, hl1⟩ := ih half.val (by omega) v o half le_rfl ho
    split at h <;> rename_i hpar
    · simp only [Result.ok.injEq] at h
      subst h
      have hp : count.val % 2 = 0 := by rw [← hi']; scalar_tac
      exact ⟨hv1.trans hv0, by rw [hl1, hl0]; omega⟩
    · rw [push_eq_ok_iff] at h
      obtain ⟨-, hw⟩ := h
      have hp : count.val % 2 = 1 := by
        have hne : i.val ≠ 0 := fun hc => hpar (by scalar_tac)
        omega
      rw [hw]
      simp only [limbsToNat_append, limbsToNat_cons, limbsToNat_nil, Nat.mul_zero,
        Nat.add_zero, List.length_append, List.length_cons, List.length_nil]
      refine ⟨?_, by rw [hl1, hl0]; omega⟩
      rw [hv1, hv0]
      simp

theorem shl_bits_from_val (v : alloc.vec.Vec Std.U64) (bits : Std.U64) (hb2 : bits.val < 64) :
    ∀ (d : Nat) (i : Std.Usize) (carry : Std.U64) (out w : alloc.vec.Vec Std.U64),
      v.val.length - i.val ≤ d → carry.val < 2 ^ bits.val →
      ron.nat.shl_bits_from v i bits carry out = ok w →
      limbsToNat w.val = limbsToNat out.val + 2 ^ (64 * out.val.length) *
        (2 ^ bits.val * limbsToNat (v.val.drop i.val) + carry.val) := by
  have base : ∀ (i : Std.Usize) (carry : Std.U64) (out w : alloc.vec.Vec Std.U64),
      v.val.length ≤ i.val → ron.nat.shl_bits_from v i bits carry out = ok w →
      limbsToNat w.val = limbsToNat out.val + 2 ^ (64 * out.val.length) *
        (2 ^ bits.val * limbsToNat (v.val.drop i.val) + carry.val) := by
    intro i carry out w hni h
    rw [ron.nat.shl_bits_from, ite_eq_left (by scalar_tac)] at h
    rw [List.drop_eq_nil_of_le hni]
    split at h <;> rename_i hcz
    · simp only [Result.ok.injEq] at h
      subst h
      have : carry.val = 0 := by scalar_tac
      simp [this]
    · simp only [push_eq_ok_iff] at h
      rw [h.2, limbsToNat_append]
      simp
  intro d
  induction d with
  | zero => intro i carry out w hd hc h; exact base i carry out w (by omega) h
  | succ d ih =>
    intro i carry out w hd hc h
    rcases Nat.lt_or_ge i.val v.val.length with hin | hin
    · rw [ron.nat.shl_bits_from, ite_eq_right (by scalar_tac)] at h
      simp only [bind_eq_ok_iff, lift_eq_ok_iff, push_eq_ok_iff, exists_eq_left',
        alloc.vec.Vec.index_slice_index, index_usize_eq_ok_iff] at h
      obtain ⟨x, hx, i2, hi2, i3, hi3, hi, hhi, out1, ⟨-, hout1⟩, i4, hi4, h⟩ := h
      have hx' : x = v.val[i.val] := by
        rw [List.getElem?_eq_getElem hin] at hx; exact (Option.some.injEq _ _ ▸ hx).symm
      have hi2' : i2.val = x.val * 2 ^ bits.val % 2 ^ 64 := by
        have := (ushiftLeft_val hi2).2; simpa using this
      have hi3' : i3.val = 64 - bits.val := (usub_val hi3).2.trans (by simp)
      have hhi' : hi.val = x.val / 2 ^ (64 - bits.val) := by
        have := (ushiftRight_val hhi).2; rw [hi3'] at this; simpa using this
      have hi4' : i4.val = i.val + 1 := by have := uadd_val hi4; simpa using this
      obtain ⟨hword, hhib⟩ := shl_word (x := x.val) (carry := carry.val) hb2 (by scalar_tac) hc
      have hIH := ih i4 hi out1 w (by omega) (by rw [hhi']; exact hhib) h
      rw [hout1, hi4'] at hIH
      simp only [List.length_append, List.length_cons, List.length_nil, limbsToNat_append,
        limbsToNat_cons, limbsToNat_nil, Nat.mul_zero, Nat.add_zero] at hIH
      rw [show 64 * (out.val.length + (0 + 1)) = 64 * out.val.length + 64 by omega,
        Nat.pow_add] at hIH
      rw [List.drop_eq_getElem_cons hin, limbsToNat_cons, ← hx']
      have hlov : (i2 ||| carry).val = Nat.lor i2.val carry.val := by
        simp only [Std.UScalar.val_or, nat_lor_eq]
      have hw2 : (i2 ||| carry).val + 2 ^ 64 * hi.val = 2 ^ bits.val * x.val + carry.val := by
        rw [hlov, hi2', hhi']; exact hword
      exact shl_step_arith _ _ _ _ _ _ _ _ _ _ hIH hw2
    · exact base i carry out w hin h

/-- The tail both left shifts share: `a`'s limbs shifted left by `bits` and
appended to `out`, whose value is `0` (a run of zero limbs). -/
theorem shl_onto_refines {a c : ron.nat.Nat} {bits : Std.U64} {out : alloc.vec.Vec Std.U64}
    (hb : bits.val < 64) (hout : limbsToNat out.val = 0)
    (h : ron.nat.shl_onto a bits out = ok c) :
    toNat c = toNat a * 2 ^ (64 * out.val.length + bits.val) ∧ NatWF c := by
  rw [ron.nat.shl_onto] at h
  have h0 : (0#usize : Std.Usize).val = 0 := by scalar_tac
  split at h <;> rename_i hbz2
  · simp only [bind_eq_ok_iff] at h
    obtain ⟨v, hv, h⟩ := h
    have hcf := copy_from_refines (v := a.limbs) (i := 0#usize)
      (e := alloc.vec.Vec.len a.limbs) (out := out) (w := v) (by scalar_tac) hv
    have hle : (alloc.vec.Vec.len a.limbs).val = a.limbs.val.length := by scalar_tac
    rw [h0, hle] at hcf
    simp only [Nat.sub_zero, List.drop_zero, List.take_length] at hcf
    have hvv : limbsToNat v.val = 2 ^ (64 * out.val.length) * toNat a := by
      rw [hcf, limbsToNat_append, hout]
      simp [toNat]
    obtain ⟨hnv, hwf⟩ := norm_refines h
    refine ⟨?_, hwf⟩
    have hbz3 : bits.val = 0 := by rw [hbz2]; scalar_tac
    rw [hnv, hvv, hbz3, Nat.add_zero]
    ring
  · obtain ⟨v, hv, h⟩ := bind_eq_ok_iff.mp h
    have hsl := shl_bits_from_val a.limbs bits hb a.limbs.val.length 0#usize 0#u64
      out v (by omega) (by simp) hv
    rw [h0] at hsl
    simp only [List.drop_zero, hout, Nat.zero_add] at hsl
    have h0' : (0#u64 : Std.U64).val = 0 := by scalar_tac
    rw [h0', Nat.add_zero] at hsl
    obtain ⟨hnv, hwf⟩ := norm_refines h
    refine ⟨?_, hwf⟩
    rw [hnv, hsl, Nat.pow_add]
    simp only [toNat]
    ring

theorem shift_left_refines {a c : ron.nat.Nat} {k : Std.U64}
    (h : ron.nat.shift_left a k = ok c) :
    toNat c = Nat.shiftLeft (toNat a) k.val ∧ NatWF c := by
  rw [ron.nat.shift_left] at h
  simp only [bind_eq_ok_iff] at h
  obtain ⟨b, hb, h⟩ := h
  rw [ron.nat.is_zero] at hb
  simp only [Result.ok.injEq] at hb
  split at h <;> rename_i hbz
  · rw [hbz] at hb
    have hz : a.limbs.val = [] := by
      refine List.eq_nil_of_length_eq_zero ?_
      have h0 : alloc.vec.Vec.len a.limbs = 0#usize := by simpa using hb
      scalar_tac
    obtain ⟨hc0, hwf⟩ := zero_refines h
    refine ⟨hc0.trans ?_, hwf⟩
    rw [nat_shiftLeft_eq]
    simp [toNat, hz]
  · simp only [bind_eq_ok_iff] at h
    obtain ⟨words, hwords, out, hout, bits, hbits, h⟩ := h
    have hwv : words.val = k.val / 64 := by have := udiv_val hwords; simpa using this
    have hbvv : bits.val = k.val % 64 := by have := urem_val hbits; simpa using this
    obtain ⟨hov, hol⟩ :=
      push_zeros_val words.val (alloc.vec.Vec.new Std.U64) out words le_rfl hout
    simp only [alloc.vec.Vec.new, alloc.vec.Vec.from_val, limbsToNat_nil,
      List.length_nil, Nat.zero_add] at hov hol
    obtain ⟨hcv, hwf⟩ := shl_onto_refines (by omega) hov h
    refine ⟨?_, hwf⟩
    rw [hcv, nat_shiftLeft_eq, hol, hwv, hbvv]
    congr 2
    omega

/-- `push_zeros_nat` appends `count` zero limbs, for a bignum `count` (task
#98-SHIFT).  Partial correctness: an amount beyond `u64` pushes `u64::MAX`
zeros and recurses, and the lemma speaks only of a run that returned. -/
theorem push_zeros_nat_val :
    ∀ (d : Nat) (out w : alloc.vec.Vec Std.U64) (count : ron.nat.Nat), NatWF count →
      toNat count ≤ d → ron.nat.push_zeros_nat out count = ok w →
      limbsToNat w.val = limbsToNat out.val ∧ w.val.length = out.val.length + toNat count := by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
  intro out w count hwf hd h
  rw [ron.nat.push_zeros_nat] at h
  obtain ⟨o, ho, h⟩ := bind_eq_ok_iff.mp h
  rcases to_u64_refines hwf ho with ⟨x, hx, hxv⟩ | ⟨hn, hge⟩
  · subst hx
    obtain ⟨hv, hl⟩ := push_zeros_val x.val out w x le_rfl h
    exact ⟨hv, by rw [hl, hxv]⟩
  · subst hn
    simp only [bind_eq_ok_iff] at h
    obtain ⟨o1, ho1, m, hm, rest, hrest, h⟩ := h
    obtain ⟨hv1, hl1⟩ := push_zeros_val _ out o1 _ le_rfl ho1
    obtain ⟨hmv, hmwf⟩ := from_u64_refines hm
    obtain ⟨hrv, hrwf⟩ := sub_refines hwf hmwf hrest
    have hmv' : toNat m = 2 ^ 64 - 1 := by rw [hmv]; scalar_tac
    have hl1' : o1.val.length = out.val.length + (2 ^ 64 - 1) := by rw [hl1]; scalar_tac
    obtain ⟨hv2, hl2⟩ := ih (toNat rest) (by rw [hrv, hmv']; omega) o1 w rest hrwf le_rfl h
    refine ⟨hv2.trans hv1, ?_⟩
    rw [hl2, hl1', hrv, hmv']
    omega

/-- The low limb is the value modulo `2^64`. -/
theorem low_limb_val {a : ron.nat.Nat} {x : Std.U64} (h : ron.nat.low_limb a = ok x) :
    x.val = toNat a % 2 ^ 64 := by
  rw [ron.nat.low_limb] at h
  dsimp only at h
  split at h <;> rename_i h0
  · simp only [Result.ok.injEq] at h
    subst h
    have : a.limbs.val = [] := List.eq_nil_of_length_eq_zero (by scalar_tac)
    simp [toNat, this]
  · simp only [alloc.vec.Vec.index_slice_index, index_usize_eq_ok_iff] at h
    have hne : 0 < a.limbs.val.length := by scalar_tac
    obtain ⟨y, r, hyr⟩ := List.exists_cons_of_length_pos hne
    have hx : x = y := by
      rw [hyr] at h; simpa using h.symm
    subst hx
    simp only [toNat, hyr, limbsToNat_cons]
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by scalar_tac)]

/-! ### Right shift -/

theorem skip_index_val (v : alloc.vec.Vec Std.U64) :
    ∀ (d : Nat) (i : Std.Usize) (remaining : Std.U64) (s : Std.Usize),
      remaining.val ≤ d → i.val ≤ v.val.length →
      ron.nat.skip_index v i remaining = ok s →
      s.val = min (i.val + remaining.val) v.val.length := by
  intro d
  induction d with
  | zero =>
    intro i remaining s hd hi h
    rw [ron.nat.skip_index, ite_eq_left (by scalar_tac)] at h
    simp only [Result.ok.injEq] at h
    subst h
    omega
  | succ d ih =>
    intro i remaining s hd hi h
    rw [ron.nat.skip_index] at h
    split at h <;> rename_i hr
    · simp only [Result.ok.injEq] at h
      subst h
      have : remaining.val = 0 := by scalar_tac
      omega
    · have hr' : 0 < remaining.val := by scalar_tac
      simp only [] at h
      split at h <;> rename_i hiv
      · simp only [Result.ok.injEq] at h
        subst h
        have : v.val.length ≤ i.val := by scalar_tac
        have hl : (alloc.vec.Vec.len v).val = v.val.length := by scalar_tac
        omega
      · have hiv' : i.val < v.val.length := by scalar_tac
        simp only [bind_eq_ok_iff] at h
        obtain ⟨i2, hi2, r2, hr2, h⟩ := h
        have hi2' : i2.val = i.val + 1 := by have := uadd_val hi2; simpa using this
        have hr2' : r2.val = remaining.val - 1 := (usub_val hr2).2.trans (by simp)
        have := ih i2 r2 s (by omega) (by omega) h
        omega

/-- One limb of a sub-word right shift. -/
theorem shr_word {X D bits : Nat} (hb2 : bits < 64) (hX : X < 2 ^ 64) :
    Nat.lor (X / 2 ^ bits) (2 ^ (64 - bits) * (D % 2 ^ bits)) + 2 ^ 64 * (D / 2 ^ bits)
      = (X + 2 ^ 64 * D) / 2 ^ bits := by
  have hsp := two_pow_split (bits := bits) (le_of_lt hb2)
  have hlt : X / 2 ^ bits < 2 ^ (64 - bits) :=
    Nat.div_lt_of_lt_mul (by rw [← hsp]; exact hX)
  rw [lor_disjoint (64 - bits) (D % 2 ^ bits) (X / 2 ^ bits) hlt]
  have hdiv : (X + 2 ^ 64 * D) / 2 ^ bits = X / 2 ^ bits + 2 ^ (64 - bits) * D := by
    rw [hsp, show 2 ^ bits * 2 ^ (64 - bits) * D = 2 ^ (64 - bits) * D * 2 ^ bits by ring,
      Nat.add_mul_div_right _ _ (Nat.two_pow_pos bits)]
  rw [hdiv]
  have hD := Nat.mod_add_div D (2 ^ bits)
  calc X / 2 ^ bits + 2 ^ (64 - bits) * (D % 2 ^ bits) + 2 ^ 64 * (D / 2 ^ bits)
      = X / 2 ^ bits
          + 2 ^ (64 - bits) * (D % 2 ^ bits + 2 ^ bits * (D / 2 ^ bits)) := by
        rw [hsp]; ring
    _ = X / 2 ^ bits + 2 ^ (64 - bits) * D := by rw [hD]

theorem shr_bits_from_val (v : alloc.vec.Vec Std.U64) (bits : Std.U64) (hb2 : bits.val < 64) :
    ∀ (d : Nat) (i : Std.Usize) (out w : alloc.vec.Vec Std.U64),
      v.val.length - i.val ≤ d → ron.nat.shr_bits_from v i bits out = ok w →
      limbsToNat w.val = limbsToNat out.val + 2 ^ (64 * out.val.length) *
        (limbsToNat (v.val.drop i.val) / 2 ^ bits.val) := by
  have base : ∀ (i : Std.Usize) (out w : alloc.vec.Vec Std.U64),
      v.val.length ≤ i.val → ron.nat.shr_bits_from v i bits out = ok w →
      limbsToNat w.val = limbsToNat out.val + 2 ^ (64 * out.val.length) *
        (limbsToNat (v.val.drop i.val) / 2 ^ bits.val) := by
    intro i out w hni h
    rw [ron.nat.shr_bits_from, ite_eq_left (by scalar_tac)] at h
    simp only [Result.ok.injEq] at h
    subst h
    rw [List.drop_eq_nil_of_le hni]
    simp
  intro d
  induction d with
  | zero => intro i out w hd h; exact base i out w (by omega) h
  | succ d ih =>
    intro i out w hd h
    rcases Nat.lt_or_ge i.val v.val.length with hin | hin
    · rw [ron.nat.shr_bits_from, ite_eq_right (by scalar_tac)] at h
      simp only [bind_eq_ok_iff, lift_eq_ok_iff, push_eq_ok_iff, exists_eq_left',
        alloc.vec.Vec.index_slice_index, index_usize_eq_ok_iff] at h
      obtain ⟨x, hx, lo, hlo, i3, hi3, hi, hhi, out1, ⟨-, hout1⟩, h⟩ := h
      have hx' : x = v.val[i.val] := by
        rw [List.getElem?_eq_getElem hin] at hx; exact (Option.some.injEq _ _ ▸ hx).symm
      have hlo' : lo.val = x.val / 2 ^ bits.val := by
        have := (ushiftRight_val hlo).2; simpa using this
      have hi3' : i3.val = i.val + 1 := by have := uadd_val hi3; simpa using this
      -- the high half is `2^(64-bits)` times the low `bits` bits of the rest
      have hsp := two_pow_split (bits := bits.val) (le_of_lt hb2)
      have hhi' : hi.val
          = 2 ^ (64 - bits.val) * (limbsToNat (v.val.drop i3.val) % 2 ^ bits.val) := by
        split at hhi <;> rename_i hlt2
        · have hlt3 : i3.val < v.val.length := by scalar_tac
          simp only [bind_eq_ok_iff, index_usize_eq_ok_iff] at hhi
          obtain ⟨y, hy, i6, hi6, hhi⟩ := hhi
          have hy' : y = v.val[i3.val] := by
            rw [List.getElem?_eq_getElem hlt3] at hy
            exact (Option.some.injEq _ _ ▸ hy).symm
          have hi6' : i6.val = 64 - bits.val := (usub_val hi6).2.trans (by simp)
          have hhv : hi.val = y.val * 2 ^ (64 - bits.val) % 2 ^ 64 := by
            have := (ushiftLeft_val hhi).2; rw [hi6'] at this; simpa using this
          rw [hhv, Nat.mul_comm y.val, hsp, Nat.mul_comm (2 ^ bits.val),
            Nat.mul_mod_mul_left]
          rw [List.drop_eq_getElem_cons hlt3, limbsToNat_cons, ← hy']
          rw [show 2 ^ 64 * limbsToNat (v.val.drop (i3.val + 1))
              = 2 ^ bits.val * (2 ^ (64 - bits.val)
                  * limbsToNat (v.val.drop (i3.val + 1))) by rw [hsp]; ring,
            Nat.add_mul_mod_self_left]
        · have hge : v.val.length ≤ i3.val := by scalar_tac
          simp only [Result.ok.injEq] at hhi
          rw [← hhi, List.drop_eq_nil_of_le hge]
          simp
      have hIH := ih i3 out1 w (by omega) h
      rw [hout1] at hIH
      simp only [List.length_append, List.length_cons, List.length_nil, limbsToNat_append,
        limbsToNat_cons, limbsToNat_nil, Nat.mul_zero, Nat.add_zero] at hIH
      rw [show 64 * (out.val.length + (0 + 1)) = 64 * out.val.length + 64 by omega,
        Nat.pow_add] at hIH
      rw [List.drop_eq_getElem_cons hin, limbsToNat_cons, ← hx']
      have hlov : (lo ||| hi).val = Nat.lor lo.val hi.val := by
        simp only [Std.UScalar.val_or, nat_lor_eq]
      have hkey : (lo ||| hi).val
            + 2 ^ 64 * (limbsToNat (v.val.drop i3.val) / 2 ^ bits.val)
          = (x.val + 2 ^ 64 * limbsToNat (v.val.drop i3.val)) / 2 ^ bits.val := by
        rw [hlov, hlo', hhi']
        exact shr_word hb2 (by scalar_tac)
      rw [hi3'] at hIH hkey
      calc limbsToNat w.val
          = limbsToNat out.val + 2 ^ (64 * out.val.length) * (lo ||| hi).val
              + 2 ^ (64 * out.val.length) * 2 ^ 64
                * (limbsToNat (v.val.drop (i.val + 1)) / 2 ^ bits.val) := hIH
        _ = limbsToNat out.val + 2 ^ (64 * out.val.length)
              * ((lo ||| hi).val
                  + 2 ^ 64 * (limbsToNat (v.val.drop (i.val + 1)) / 2 ^ bits.val)) := by ring
        _ = _ := by rw [hkey]
    · exact base i out w hin h

/-- The tail both right shifts share: `a`'s limbs from `s` on, shifted right
by `bits`. -/
theorem shr_from_refines {a c : ron.nat.Nat} {s : Std.Usize} {bits : Std.U64}
    (hb : bits.val < 64) (hs : s.val ≤ a.limbs.val.length)
    (h : ron.nat.shr_from a s bits = ok c) :
    toNat c = toNat a / 2 ^ (64 * s.val) / 2 ^ bits.val ∧ NatWF c := by
  rw [ron.nat.shr_from] at h
  have hdrop : limbsToNat (a.limbs.val.drop s.val) = toNat a / 2 ^ (64 * s.val) :=
    limbsToNat_drop _ _
  split at h <;> rename_i hbz2
  · simp only [bind_eq_ok_iff] at h
    obtain ⟨i1, hi1, v, hv, h⟩ := h
    have hcf := copy_from_refines (v := a.limbs) (i := s)
      (e := alloc.vec.Vec.len a.limbs) (out := alloc.vec.Vec.new Std.U64) (w := v)
      (by scalar_tac) hv
    have hle : (alloc.vec.Vec.len a.limbs).val = a.limbs.val.length := by scalar_tac
    rw [hle] at hcf
    rw [List.take_of_length_le (by simp)] at hcf
    simp only [alloc.vec.Vec.new, alloc.vec.Vec.from_val, List.nil_append] at hcf
    obtain ⟨hnv, hwf⟩ := norm_refines h
    refine ⟨?_, hwf⟩
    have hbz3 : bits.val = 0 := by rw [hbz2]; scalar_tac
    rw [hnv, hcf, hdrop, hbz3, pow_zero, Nat.div_one]
  · simp only [bind_eq_ok_iff] at h
    obtain ⟨i1, hi1, v, hv, h⟩ := h
    have hsr := shr_bits_from_val a.limbs bits hb a.limbs.val.length s
      (alloc.vec.Vec.new Std.U64) v (by omega) hv
    simp only [alloc.vec.Vec.new, alloc.vec.Vec.from_val, limbsToNat_nil, List.length_nil,
      Nat.mul_zero, pow_zero, Nat.one_mul, Nat.zero_add] at hsr
    obtain ⟨hnv, hwf⟩ := norm_refines h
    refine ⟨?_, hwf⟩
    rw [hnv, hsr, hdrop]

/-- Skipping `min words len` limbs and then `bits` bits is shifting by
`64 * words + bits`: past the length, both sides are `0`. -/
theorem skip_shr_key (a : ron.nat.Nat) (words bits s : Nat)
    (hs : s = min words a.limbs.val.length) :
    toNat a / 2 ^ (64 * s) / 2 ^ bits = toNat a / 2 ^ (64 * words + bits) := by
  rcases Nat.lt_or_ge a.limbs.val.length words with hgt | hle
  · have hsl : s = a.limbs.val.length := by omega
    have h1 : toNat a / 2 ^ (64 * s) = 0 := by
      refine Nat.div_eq_of_lt ?_
      rw [hsl]
      exact limbsToNat_lt _
    have h2 : toNat a / 2 ^ (64 * words + bits) = 0 := by
      refine Nat.div_eq_of_lt (lt_of_lt_of_le (limbsToNat_lt _) ?_)
      refine Nat.pow_le_pow_right (by omega) ?_
      grind
    rw [h1, h2]
    simp
  · have hsw : s = words := by omega
    rw [hsw, Nat.div_div_eq_div_mul, ← Nat.pow_add]

theorem shift_right_refines {a c : ron.nat.Nat} {k : Std.U64}
    (h : ron.nat.shift_right a k = ok c) :
    toNat c = Nat.shiftRight (toNat a) k.val ∧ NatWF c := by
  rw [ron.nat.shift_right] at h
  simp only [bind_eq_ok_iff] at h
  obtain ⟨words, hwords, s, hs, bits, hbits, h⟩ := h
  have hwv : words.val = k.val / 64 := by have := udiv_val hwords; simpa using this
  have hbvv : bits.val = k.val % 64 := by have := urem_val hbits; simpa using this
  have h0 : (0#usize : Std.Usize).val = 0 := by scalar_tac
  have hsv := skip_index_val a.limbs words.val 0#usize words s le_rfl (by omega) hs
  rw [h0, Nat.zero_add] at hsv
  obtain ⟨hcv, hwf⟩ := shr_from_refines (by omega) (by omega) h
  refine ⟨?_, hwf⟩
  rw [hcv, skip_shr_key a words.val bits.val s.val hsv, nat_shiftRight_eq]
  congr 2
  omega

/-- **`Nat.shiftRight a k` for a bignum amount** (task #98-SHIFT): total and
exact.  A whole-word part beyond `u64` exceeds every limb count, so the
answer there is `0`. -/
theorem shift_right_nat_refines {a k c : ron.nat.Nat} (_hk : NatWF k)
    (h : ron.nat.shift_right_nat a k = ok c) :
    toNat c = Nat.shiftRight (toNat a) (toNat k) ∧ NatWF c := by
  rw [ron.nat.shift_right_nat] at h
  obtain ⟨words, hwords, h⟩ := bind_eq_ok_iff.mp h
  obtain ⟨hwv, hwwf⟩ := shift_right_refines hwords
  have h6 : (6#u64 : Std.U64).val = 6 := by scalar_tac
  rw [h6, nat_shiftRight_eq] at hwv
  obtain ⟨o, ho, h⟩ := bind_eq_ok_iff.mp h
  rcases to_u64_refines hwwf ho with ⟨w, hw, hwv'⟩ | ⟨hn, hge⟩
  · subst hw
    simp only [bind_eq_ok_iff] at h
    obtain ⟨s, hs, lo, hlo, bits, hbits, h⟩ := h
    have h0 : (0#usize : Std.Usize).val = 0 := by scalar_tac
    have hsv := skip_index_val a.limbs w.val 0#usize w s le_rfl (by omega) hs
    rw [h0, Nat.zero_add] at hsv
    have hlov := low_limb_val hlo
    have hbvv : bits.val = toNat k % 64 := by
      have h1 : bits.val = lo.val % 64 := by have := urem_val hbits; simpa using this
      rw [h1, hlov, Nat.mod_mod_of_dvd _ (by norm_num)]
    obtain ⟨hcv, hwf⟩ := shr_from_refines (by omega) (by omega) h
    refine ⟨?_, hwf⟩
    rw [hcv, skip_shr_key a w.val bits.val s.val hsv, nat_shiftRight_eq]
    congr 2
    omega
  · subst hn
    obtain ⟨hc0, hwf⟩ := zero_refines h
    refine ⟨?_, hwf⟩
    rw [hc0, nat_shiftRight_eq]
    have hlen : a.limbs.val.length < 2 ^ 64 := by
      have h1 : a.limbs.val.length ≤ Std.Usize.max := a.limbs.property
      have h2 : Std.Usize.max < 2 ^ 64 := by
        simp only [Std.Usize.max, Std.Usize.numBits]
        rcases System.Platform.numBits_eq with h | h <;> simp [h]
      omega
    symm
    refine Nat.div_eq_of_lt (lt_of_lt_of_le (limbsToNat_lt _) ?_)
    refine Nat.pow_le_pow_right (by omega) ?_
    omega

/-- **`Nat.shiftLeft a k` for a bignum amount** (task #98-SHIFT): unbounded;
a run that returns computed the exact shift. -/
theorem shift_left_nat_refines {a k c : ron.nat.Nat} (_hk : NatWF k)
    (h : ron.nat.shift_left_nat a k = ok c) :
    toNat c = Nat.shiftLeft (toNat a) (toNat k) ∧ NatWF c := by
  rw [ron.nat.shift_left_nat] at h
  simp only [bind_eq_ok_iff] at h
  obtain ⟨b, hb, h⟩ := h
  rw [ron.nat.is_zero] at hb
  simp only [Result.ok.injEq] at hb
  split at h <;> rename_i hbz
  · rw [hbz] at hb
    have hz : a.limbs.val = [] := by
      refine List.eq_nil_of_length_eq_zero ?_
      have h0 : alloc.vec.Vec.len a.limbs = 0#usize := by simpa using hb
      scalar_tac
    obtain ⟨hc0, hwf⟩ := zero_refines h
    refine ⟨hc0.trans ?_, hwf⟩
    rw [nat_shiftLeft_eq]
    simp [toNat, hz]
  · simp only [bind_eq_ok_iff] at h
    obtain ⟨words, hwords, out, hout, lo, hlo, bits, hbits, h⟩ := h
    obtain ⟨hwv, hwwf⟩ := shift_right_refines hwords
    have h6 : (6#u64 : Std.U64).val = 6 := by scalar_tac
    rw [h6, nat_shiftRight_eq] at hwv
    obtain ⟨hov, hol⟩ :=
      push_zeros_nat_val _ (alloc.vec.Vec.new Std.U64) out words hwwf le_rfl hout
    simp only [alloc.vec.Vec.new, alloc.vec.Vec.from_val, limbsToNat_nil,
      List.length_nil, Nat.zero_add] at hov hol
    have hlov := low_limb_val hlo
    have hbvv : bits.val = toNat k % 64 := by
      have h1 : bits.val = lo.val % 64 := by have := urem_val hbits; simpa using this
      rw [h1, hlov, Nat.mod_mod_of_dvd _ (by norm_num)]
    obtain ⟨hcv, hwf⟩ := shl_onto_refines (by omega) hov h
    refine ⟨?_, hwf⟩
    rw [hcv, nat_shiftLeft_eq, hol, hwv, hbvv]
    congr 2
    omega

/-! ## Multiplication and power

`mul` is an in-place window product (`mul_win`): every pass is a `while` loop
that Aeneas turns into a `partial_fixpoint` `*_loop` function, and every proof
below is by that function's `fixpoint_induct` (`partial_induct`, task
#99-PFIX): partial correctness, so no measure, no fuel and no index bound —
an index out of range is a `fail`, about which an `= ok` lemma says nothing.
The value of a vector written in place moves by `limbsToNat_set`; each loop
step is then one `grind` over the word equation and that. -/

/-- Writing limb `j` moves the value by the difference, scaled by `2^(64 j)`. -/
theorem limbsToNat_set (l : List Std.U64) (j : Nat) (x : Std.U64) (hj : j < l.length) :
    limbsToNat (l.set j x) + (l[j]'hj).val * 2 ^ (64 * j)
      = limbsToNat l + x.val * 2 ^ (64 * j) := by
  induction l generalizing j with
  | nil => simp at hj
  | cons y r ih =>
    cases j with
    | zero => simp; ring
    | succ j =>
      have := ih j (by simpa using hj)
      simp only [List.set_cons_succ, limbsToNat_cons, List.getElem_cons_succ]
      rw [show 64 * (j + 1) = 64 + 64 * j by ring, Nat.pow_add]
      grind

theorem cast128_val (x : Std.U64) : (UScalar.cast .U128 x).val = x.val := by
  rw [Std.UScalar.cast_val_eq]
  exact Nat.mod_eq_of_lt (by scalar_tac)

theorem cast64_val (t : Std.U128) : (UScalar.cast .U64 t).val = t.val % 2 ^ 64 :=
  Std.UScalar.cast_val_eq _ _

/-- A `u128` is its two halves: `t as u64` and `(t >> 64) as u64`. -/
theorem split128 {t i : Std.U128} (hi : t >>> 64#i32 = ok i) :
    (UScalar.cast .U64 t).val + 2 ^ 64 * (UScalar.cast .U64 i).val = t.val := by
  have hiv : i.val = t.val / 2 ^ 64 := by
    have := (ushiftRightI_val hi).2; simpa using this
  have ht : t.val < 2 ^ 64 * 2 ^ 64 := by
    have : t.val < 2 ^ 128 := by scalar_tac
    simpa [← Nat.pow_add] using this
  rw [cast64_val, cast64_val, hiv, Nat.mod_eq_of_lt (Nat.div_lt_of_lt_mul ht)]
  exact Nat.mod_add_div _ _

/-- `(x as u128) << 64` is exact. -/
theorem shl64_val {x : Std.U64} {z : Std.U128} (h : UScalar.cast .U128 x <<< 64#i32 = ok z) :
    z.val = x.val * 2 ^ 64 := by
  have h1 := (ushiftLeftI_val h).2
  have h2 : (64#i32 : Std.I32).toNat = 64 := by scalar_tac
  have h3 : UScalarTy.U128.numBits = 128 := rfl
  rw [h1, h2, h3, cast128_val]
  apply Nat.mod_eq_of_lt
  have : x.val < 2 ^ 64 := by scalar_tac
  calc x.val * 2 ^ 64 < 2 ^ 64 * 2 ^ 64 := Nat.mul_lt_mul_of_pos_right this (Nat.two_pow_pos _)
    _ = 2 ^ 128 := by norm_num

theorem zeros_val (n : Std.Usize) (w : alloc.vec.Vec Std.U64) (h : ron.nat.zeros n = ok w) :
    limbsToNat w.val = 0 ∧ w.val.length = n.val := by
  have hl : ∀ (v : alloc.vec.Vec Std.U64) (i : Std.Usize) (w : alloc.vec.Vec Std.U64),
      ron.nat.zeros_loop n v i = ok w → v.val.length = i.val →
      limbsToNat w.val = limbsToNat v.val ∧ w.val.length = max n.val i.val := by
    partial_induct ron.nat.zeros_loop
    intro g ih v i w h hvi
    beta_reduce at h
    split at h <;> rename_i hin
    · simp only [bind_eq_ok_iff, push_eq_ok_iff] at h
      obtain ⟨v1, ⟨-, hv1⟩, i1, hi1, h⟩ := h
      have hi1' : i1.val = i.val + 1 := by have := uadd_val hi1; simpa using this
      obtain ⟨h1, h2⟩ := ih v1 i1 w h (by rw [hv1]; simp [hvi, hi1'])
      refine ⟨by rw [h1, hv1, limbsToNat_append]; simp, by rw [h2]; scalar_tac⟩
    · simp only [Result.ok.injEq] at h
      subst h
      exact ⟨rfl, by scalar_tac⟩
  rw [ron.nat.zeros] at h
  obtain ⟨h1, h2⟩ := hl _ _ _ h (by simp [alloc.vec.Vec.with_capacity])
  refine ⟨by simpa [alloc.vec.Vec.with_capacity] using h1, by rw [h2]; simp⟩

theorem add_carry_at_val :
    ∀ (o : alloc.vec.Vec Std.U64) (c : Std.U64) (j : Std.Usize) (w : alloc.vec.Vec Std.U64),
      ron.nat.add_carry_at_loop o c j = ok w →
      limbsToNat w.val = limbsToNat o.val + 2 ^ (64 * j.val) * c.val ∧
        w.val.length = o.val.length := by
  partial_induct ron.nat.add_carry_at_loop
  intro g ih o c j w h
  beta_reduce at h
  split at h <;> rename_i hc
  · simp only [bind_eq_ok_iff, lift_eq_ok_iff, alloc.vec.Vec.index_slice_index,
      index_usize_eq_ok_iff, exists_eq_left'] at h
    obtain ⟨x, hx, t, ht, p, hp, h⟩ := h
    obtain ⟨y, back⟩ := p
    rw [index_mut_eq_ok_iff] at hp
    obtain ⟨-, rfl⟩ := hp
    obtain ⟨i3, hi3, h⟩ := bind_eq_ok_iff.mp h
    rw [lift_eq_ok_iff] at hi3
    subst hi3
    simp only [bind_eq_ok_iff, lift_eq_ok_iff, exists_eq_left'] at h
    obtain ⟨i4, hi4, j1, hj1, h⟩ := h
    have hjl : j.val < o.val.length := by
      by_contra hc'; rw [List.getElem?_eq_none (by omega)] at hx; simp at hx
    have hx' : o.val[j.val] = x := by
      rw [List.getElem?_eq_getElem hjl] at hx; simpa using hx
    have htv : t.val = x.val + c.val := by
      have := uadd_val ht; rwa [cast128_val, cast128_val] at this
    have hj1' : j1.val = j.val + 1 := by have := uadd_val hj1; simpa using this
    obtain ⟨hw, hwl⟩ := ih _ _ _ _ h
    have hset := limbsToNat_set o.val j.val (UScalar.cast .U64 t) hjl
    have hsp := split128 hi4
    simp only [alloc.vec.Vec.set_val_eq, hx', hj1'] at hw hset
    refine ⟨?_, by simp [hwl]⟩
    rw [show 64 * (j.val + 1) = 64 * j.val + 64 by ring, Nat.pow_add] at hw
    grind
  · simp only [Result.ok.injEq] at h
    subst h
    have : c.val = 0 := by scalar_tac
    simp [this]

theorem mul_row_loop_val (a : alloc.vec.Vec Std.U64) (hi : Std.Usize) (y : Std.U64) :
    ∀ (o : alloc.vec.Vec Std.U64) (carry : Std.U64) (i j : Std.Usize)
      (r : alloc.vec.Vec Std.U64 × Std.U64 × Std.Usize),
      ron.nat.mul_row_loop a hi y o carry i j = ok r →
      limbsToNat r.1.val + 2 ^ (64 * r.2.2.val) * r.2.1.val
          = limbsToNat o.val + 2 ^ (64 * j.val) * (y.val * seg a.val i.val hi.val + carry.val) ∧
        r.1.val.length = o.val.length := by
  partial_induct ron.nat.mul_row_loop
  intro g ih o carry i j r h
  beta_reduce at h
  split at h <;> rename_i hin
  · simp only [bind_eq_ok_iff, lift_eq_ok_iff, alloc.vec.Vec.index_slice_index,
      index_usize_eq_ok_iff, exists_eq_left'] at h
    obtain ⟨x, hx, i4, hi4, oj, hoj, i7, hi7, t, ht, p, hp, h⟩ := h
    obtain ⟨z, back⟩ := p
    rw [index_mut_eq_ok_iff] at hp
    obtain ⟨-, rfl⟩ := hp
    obtain ⟨i3, hi3, h⟩ := bind_eq_ok_iff.mp h
    rw [lift_eq_ok_iff] at hi3
    subst hi3
    simp only [bind_eq_ok_iff, lift_eq_ok_iff, exists_eq_left'] at h
    obtain ⟨i10, hi10, i11, hi11, j1, hj1, h⟩ := h
    have hil : i.val < a.val.length := by
      by_contra hc'; rw [List.getElem?_eq_none (by omega)] at hx; simp at hx
    have hjl : j.val < o.val.length := by
      by_contra hc'; rw [List.getElem?_eq_none (by omega)] at hoj; simp at hoj
    have hx' : a.val[i.val] = x := by
      rw [List.getElem?_eq_getElem hil] at hx; simpa using hx
    have hoj' : o.val[j.val] = oj := by
      rw [List.getElem?_eq_getElem hjl] at hoj; simpa using hoj
    have hi4v : i4.val = x.val * y.val := by
      have := (umul_val hi4).2; rwa [cast128_val, cast128_val] at this
    have hi7v : i7.val = i4.val + oj.val := by
      have := uadd_val hi7; rwa [cast128_val] at this
    have htv : t.val = i7.val + carry.val := by
      have := uadd_val ht; rwa [cast128_val] at this
    have hi11' : i11.val = i.val + 1 := by have := uadd_val hi11; simpa using this
    have hj1' : j1.val = j.val + 1 := by have := uadd_val hj1; simpa using this
    obtain ⟨hw, hwl⟩ := ih _ _ _ _ _ h
    have hset := limbsToNat_set o.val j.val (UScalar.cast .U64 t) hjl
    have hsp := split128 hi10
    have hseg := seg_succ a.val (show i.val < hi.val by scalar_tac)
    have hlimb : limbAt a.val i.val = x := by rw [limbAt, List.getD_eq_getElem _ _ hil, hx']
    simp only [alloc.vec.Vec.set_val_eq, hoj', hi11', hj1'] at hw hset
    refine ⟨?_, by simp [hwl]⟩
    rw [show 64 * (j.val + 1) = 64 * j.val + 64 by ring, Nat.pow_add] at hw
    rw [hseg, hlimb]
    grind
  · simp only [Result.ok.injEq] at h
    subst h
    rw [seg_of_le (v := a.val) (show hi.val ≤ i.val by scalar_tac)]
    simp

theorem mul_row_val {out w a : alloc.vec.Vec Std.U64} {off lo hi : Std.Usize} {y : Std.U64}
    (h : ron.nat.mul_row out off a lo hi y = ok w) :
    limbsToNat w.val = limbsToNat out.val + 2 ^ (64 * off.val) * (y.val * seg a.val lo.val hi.val) ∧
      w.val.length = out.val.length := by
  rw [ron.nat.mul_row] at h
  obtain ⟨r, hr, h⟩ := bind_eq_ok_iff.mp h
  obtain ⟨o, carry, j⟩ := r
  obtain ⟨h1, h2⟩ := mul_row_loop_val a hi y _ _ _ _ _ hr
  obtain ⟨h3, h4⟩ := add_carry_at_val _ _ _ _ h
  simp only at h1 h2
  refine ⟨?_, by rw [h4, h2]⟩
  rw [h3, h1]
  simp

theorem sub_borrow_at_val :
    ∀ (o : alloc.vec.Vec Std.U64) (bo : Std.U64) (j : Std.Usize) (w : alloc.vec.Vec Std.U64),
      bo.val ≤ 1 → ron.nat.sub_borrow_at_loop o bo j = ok w →
      limbsToNat w.val + 2 ^ (64 * j.val) * bo.val = limbsToNat o.val ∧
        w.val.length = o.val.length := by
  partial_induct ron.nat.sub_borrow_at_loop
  intro g ih o bo j w hbo h
  beta_reduce at h
  split at h <;> rename_i hc
  · simp only [bind_eq_ok_iff, lift_eq_ok_iff, alloc.vec.Vec.index_slice_index,
      index_usize_eq_ok_iff, exists_eq_left'] at h
    obtain ⟨x, hx, t, ht, p, hp, h⟩ := h
    obtain ⟨z, back⟩ := p
    rw [index_mut_eq_ok_iff] at hp
    obtain ⟨-, rfl⟩ := hp
    obtain ⟨i3, hi3, h⟩ := bind_eq_ok_iff.mp h
    rw [lift_eq_ok_iff] at hi3
    subst hi3
    simp only [bind_eq_ok_iff, lift_eq_ok_iff, exists_eq_left'] at h
    obtain ⟨i3, hi3, bo1, hbo1, j1, hj1, h⟩ := h
    have hjl : j.val < o.val.length := by
      by_contra hc'; rw [List.getElem?_eq_none (by omega)] at hx; simp at hx
    have hx' : o.val[j.val] = x := by
      rw [List.getElem?_eq_getElem hjl] at hx; simpa using hx
    have htv : t.val = x.val + (2 ^ 64 - 1) := by
      have := uadd_val ht; rw [cast128_val] at this; rw [this]; rfl
    have hbo1v := usub_val hbo1
    have hj1' : j1.val = j.val + 1 := by have := uadd_val hj1; simpa using this
    have hbo' : bo.val = 1 := by scalar_tac
    obtain ⟨hw, hwl⟩ := ih _ _ _ _ (by scalar_tac) h
    have hset := limbsToNat_set o.val j.val (UScalar.cast .U64 t) hjl
    have hsp := split128 hi3
    simp only [alloc.vec.Vec.set_val_eq, hx', hj1'] at hw hset
    refine ⟨?_, by simp [hwl]⟩
    rw [show 64 * (j.val + 1) = 64 * j.val + 64 by ring, Nat.pow_add] at hw
    rw [hbo']
    have h1 : (1#u64 : Std.U64).val = 1 := by scalar_tac
    rw [h1] at hbo1v
    have hword : (UScalar.cast .U64 t).val + 1 = x.val + 2 ^ 64 * bo1.val := by omega
    have hP := congrArg (· * 2 ^ (64 * j.val)) hword
    nlinarith [hP, hset, hw]
  · simp only [Result.ok.injEq] at h
    subst h
    have : bo.val = 0 := by scalar_tac
    simp [this]

/-- `pred` is a copy of the limbs with the borrow rippled in from limb 0
(`sub_borrow_at`), hence here, after that loop's lemma. -/
theorem pred_refines {a c : ron.nat.Nat} (ha : NatWF a) (h : ron.nat.pred a = ok c) :
    toNat c = toNat a - 1 ∧ NatWF c := by
  rw [ron.nat.pred] at h
  obtain ⟨b, hb, h⟩ := bind_eq_ok_iff.mp h
  have hz := is_zero_refines ha hb
  split at h <;> rename_i hbt
  · obtain ⟨hc, hwf⟩ := zero_refines h
    have h0 : toNat a = 0 := by simpa [hbt] using hz
    exact ⟨by rw [hc, h0], hwf⟩
  · simp only [bind_eq_ok_iff] at h
    obtain ⟨v, hv, w, hw, h⟩ := h
    -- the clone is the limbs themselves; the ripple subtracts `1 · B^0`
    have hva := vec_clone_u64 hv
    subst hva
    rw [ron.nat.sub_borrow_at] at hw
    obtain ⟨hwv, -⟩ := sub_borrow_at_val _ _ _ _ (by scalar_tac) hw
    obtain ⟨hcv, hwf⟩ := norm_refines h
    refine ⟨?_, hwf⟩
    rw [hcv]
    have : toNat a = limbsToNat a.limbs.val := rfl
    simp at hwv
    omega

/-- The subtraction loop step, as pure arithmetic (task #15's `*_step_arith`
trick: the word equation is scaled by the place value `P` inside a `calc`). -/
theorem sub_row_step_arith (O S' R Pf rb P lo oj x bo bo1 Sn B : Nat)
    (hset : S' + oj * P = O + lo * P) (hw : S' + Pf * rb = R + P * B * (Sn + bo1))
    (hword : lo + x + bo = oj + B * bo1) :
    O + Pf * rb = R + P * (x + B * Sn + bo) := by
  have : (O + Pf * rb) + lo * P = (R + P * (x + B * Sn + bo)) + lo * P := by
    calc (O + Pf * rb) + lo * P = (O + lo * P) + Pf * rb := by ring
      _ = S' + oj * P + Pf * rb := by rw [hset]
      _ = (S' + Pf * rb) + oj * P := by ring
      _ = R + P * B * (Sn + bo1) + oj * P := by rw [hw]
      _ = R + P * (B * Sn + (oj + B * bo1)) := by ring
      _ = R + P * (B * Sn + (lo + x + bo)) := by rw [hword]
      _ = (R + P * (x + B * Sn + bo)) + lo * P := by ring
  exact Nat.add_right_cancel this

theorem sub_row_loop_val (a : alloc.vec.Vec Std.U64) (hi : Std.Usize) :
    ∀ (o : alloc.vec.Vec Std.U64) (bo : Std.U64) (i j : Std.Usize)
      (r : alloc.vec.Vec Std.U64 × Std.U64 × Std.Usize),
      bo.val ≤ 1 → ron.nat.sub_row_loop a hi o bo i j = ok r →
      limbsToNat o.val + 2 ^ (64 * r.2.2.val) * r.2.1.val
          = limbsToNat r.1.val + 2 ^ (64 * j.val) * (seg a.val i.val hi.val + bo.val) ∧
        r.2.1.val ≤ 1 ∧ r.1.val.length = o.val.length := by
  partial_induct ron.nat.sub_row_loop
  intro g ih o bo i j r hbo h
  beta_reduce at h
  split at h <;> rename_i hin
  · simp only [bind_eq_ok_iff, lift_eq_ok_iff, alloc.vec.Vec.index_slice_index,
      index_usize_eq_ok_iff, exists_eq_left'] at h
    obtain ⟨oj, hoj, i3, hi3, x, hx, i6, hi6, t, ht, p, hp, h⟩ := h
    obtain ⟨z, back⟩ := p
    rw [index_mut_eq_ok_iff] at hp
    obtain ⟨-, rfl⟩ := hp
    obtain ⟨i3, hi3, h⟩ := bind_eq_ok_iff.mp h
    rw [lift_eq_ok_iff] at hi3
    subst hi3
    simp only [bind_eq_ok_iff, lift_eq_ok_iff, exists_eq_left'] at h
    obtain ⟨i9, hi9, bo1, hbo1, i11, hi11, j1, hj1, h⟩ := h
    have hil : i.val < a.val.length := by
      by_contra hc'; rw [List.getElem?_eq_none (by omega)] at hx; simp at hx
    have hjl : j.val < o.val.length := by
      by_contra hc'; rw [List.getElem?_eq_none (by omega)] at hoj; simp at hoj
    have hx' : a.val[i.val] = x := by
      rw [List.getElem?_eq_getElem hil] at hx; simpa using hx
    have hoj' : o.val[j.val] = oj := by
      rw [List.getElem?_eq_getElem hjl] at hoj; simpa using hoj
    have hi3v : i3.val = oj.val + 2 ^ 64 := by
      have := uadd_val hi3; rw [cast128_val] at this; rw [this]; rfl
    have hi6v := usub_val hi6
    have htv := usub_val ht
    rw [cast128_val] at hi6v htv
    have hbo1v := usub_val hbo1
    have h1 : (1#u64 : Std.U64).val = 1 := by scalar_tac
    rw [h1] at hbo1v
    have hi11' : i11.val = i.val + 1 := by have := uadd_val hi11; simpa using this
    have hj1' : j1.val = j.val + 1 := by have := uadd_val hj1; simpa using this
    obtain ⟨hw, hwb, hwl⟩ := ih _ _ _ _ _ (by omega) h
    have hset := limbsToNat_set o.val j.val (UScalar.cast .U64 t) hjl
    have hsp := split128 hi9
    have hseg := seg_succ a.val (show i.val < hi.val by scalar_tac)
    have hlimb : limbAt a.val i.val = x := by rw [limbAt, List.getD_eq_getElem _ _ hil, hx']
    simp only [alloc.vec.Vec.set_val_eq, hoj', hi11', hj1'] at hw hset hwl
    refine ⟨?_, hwb, by simp [hwl]⟩
    rw [show 64 * (j.val + 1) = 64 * j.val + 64 by ring, Nat.pow_add] at hw
    rw [hseg, hlimb]
    have hword : (UScalar.cast .U64 t).val + x.val + bo.val = oj.val + 2 ^ 64 * bo1.val := by
      omega
    exact sub_row_step_arith _ _ _ _ _ _ _ _ _ _ _ _ _ hset hw hword
  · simp only [Result.ok.injEq] at h
    subst h
    rw [seg_of_le (v := a.val) (show hi.val ≤ i.val by scalar_tac)]
    simp [hbo]

theorem sub_row_val {out w a : alloc.vec.Vec Std.U64} {off lo hi : Std.Usize}
    (h : ron.nat.sub_row out off a lo hi = ok w) :
    limbsToNat w.val + 2 ^ (64 * off.val) * seg a.val lo.val hi.val = limbsToNat out.val ∧
      w.val.length = out.val.length := by
  rw [ron.nat.sub_row] at h
  obtain ⟨r, hr, h⟩ := bind_eq_ok_iff.mp h
  obtain ⟨o, bo, j⟩ := r
  obtain ⟨h1, h1b, h2⟩ := sub_row_loop_val a hi _ _ _ _ _ (by simp) hr
  simp only at h1 h1b h2
  obtain ⟨h3, h4⟩ := sub_borrow_at_val _ _ _ _ h1b h
  refine ⟨?_, by rw [h4, h2]⟩
  simp at h1
  omega

theorem mul_rows_val (off : Std.Usize) (a : alloc.vec.Vec Std.U64) (alo ahi : Std.Usize)
    (b : alloc.vec.Vec Std.U64) (blo bhi : Std.Usize) :
    ∀ (o : alloc.vec.Vec Std.U64) (j : Std.Usize) (w : alloc.vec.Vec Std.U64),
      blo.val ≤ j.val → ron.nat.mul_rows_loop off a alo ahi b blo bhi o j = ok w →
      limbsToNat w.val = limbsToNat o.val + 2 ^ (64 * (off.val + (j.val - blo.val))) *
          (seg a.val alo.val ahi.val * seg b.val j.val bhi.val) ∧
        w.val.length = o.val.length := by
  partial_induct ron.nat.mul_rows_loop
  intro g ih o j w hj h
  beta_reduce at h
  split at h <;> rename_i hin
  · simp only [bind_eq_ok_iff, alloc.vec.Vec.index_slice_index, index_usize_eq_ok_iff] at h
    obtain ⟨i, hi, i1, hi1, y, hy, o1, ho1, j1, hj1, h⟩ := h
    have hjl : j.val < b.val.length := by
      by_contra hc'; rw [List.getElem?_eq_none (by omega)] at hy; simp at hy
    have hy' : b.val[j.val] = y := by
      rw [List.getElem?_eq_getElem hjl] at hy; simpa using hy
    have hiv : i.val = j.val - blo.val := (usub_val hi).2
    have hi1v : i1.val = off.val + i.val := uadd_val hi1
    have hj1' : j1.val = j.val + 1 := by have := uadd_val hj1; simpa using this
    obtain ⟨hw, hwl⟩ := ih _ _ _ (by omega) h
    obtain ⟨ho, hol⟩ := mul_row_val ho1
    have hseg := seg_succ b.val (show j.val < bhi.val by scalar_tac)
    have hlimb : limbAt b.val j.val = y := by rw [limbAt, List.getD_eq_getElem _ _ hjl, hy']
    refine ⟨?_, by rw [hwl, hol]⟩
    rw [hw, ho, hseg, hlimb, hi1v, hiv, hj1',
      show 64 * (off.val + (j.val + 1 - blo.val)) = 64 * (off.val + (j.val - blo.val)) + 64 by
        omega, Nat.pow_add]
    ring
  · simp only [Result.ok.injEq] at h
    subst h
    rw [seg_of_le (v := b.val) (show bhi.val ≤ j.val by scalar_tac)]
    simp

theorem seg_split (v : List Std.U64) : ∀ (d i j n : Nat), j - i = d → i ≤ j → j ≤ n →
    seg v i n = seg v i j + 2 ^ (64 * (j - i)) * seg v j n := by
  intro d
  induction d with
  | zero =>
    intro i j n hd hij hjn
    obtain rfl : i = j := by omega
    simp [seg_of_le (v := v) (le_refl i)]
  | succ d ih =>
    intro i j n hd hij hjn
    rw [seg_succ v (show i < n by omega), seg_succ v (show i < j by omega),
      ih (i + 1) j n (by omega) (by omega) hjn,
      show 64 * (j - i) = 64 + 64 * (j - (i + 1)) by omega, Nat.pow_add]
    ring

/-- A significant-length window is the whole value. -/
theorem sig_len_full {v : alloc.vec.Vec Std.U64} {s : Std.Usize}
    (h : ron.nat.sig_len v (alloc.vec.Vec.len v) = ok s) :
    seg v.val 0 s.val = limbsToNat v.val := by
  obtain ⟨-, -, h3⟩ := sig_len_val v v.val.length _ s (by scalar_tac) (by scalar_tac) h
  have hl : (alloc.vec.Vec.len v).val = v.val.length := by scalar_tac
  rw [hl, List.take_length] at h3
  simp only [seg, List.drop_zero, Nat.sub_zero]
  exact h3

theorem mul_win_val :
    ∀ (a : alloc.vec.Vec Std.U64) (alo ahi : Std.Usize) (b : alloc.vec.Vec Std.U64)
      (blo bhi : Std.Usize) (out : alloc.vec.Vec Std.U64) (off : Std.Usize)
      (w : alloc.vec.Vec Std.U64),
      ron.nat.mul_win a alo ahi b blo bhi out off = ok w →
      limbsToNat w.val = limbsToNat out.val +
          2 ^ (64 * off.val) * (seg a.val alo.val ahi.val * seg b.val blo.val bhi.val) ∧
        w.val.length = out.val.length := by
  partial_induct ron.nat.mul_win
  intro g ih a alo ahi b blo bhi out off w h
  beta_reduce at h
  simp only [bind_eq_ok_iff] at h
  obtain ⟨la, hla, lb, hlb, h⟩ := h
  obtain ⟨hloa, hlav⟩ := usub_val hla
  obtain ⟨hlob, hlbv⟩ := usub_val hlb
  split at h <;> rename_i hlt
  · obtain ⟨h1, h2⟩ := ih _ _ _ _ _ _ _ _ _ h
    exact ⟨by rw [h1]; ring, h2⟩
  have hlt' : lb.val ≤ la.val := by scalar_tac
  split at h <;> rename_i hT
  · obtain ⟨h1, h2⟩ := mul_rows_val off a alo ahi b blo bhi out blo w le_rfl h
    simpa using And.intro h1 h2
  simp only [bind_eq_ok_iff] at h
  obtain ⟨i, hi, h⟩ := h
  have hiv : i.val = la.val / 2 := by have := udiv_val hi; simpa using this
  have hle2 : la.val / 2 ≤ la.val := Nat.div_le_self _ _
  split at h <;> rename_i hle
  · -- the longer window halved
    have hle' : lb.val ≤ i.val := by scalar_tac
    simp only [bind_eq_ok_iff] at h
    obtain ⟨mid, hmid, o, ho, i1, hi1, h⟩ := h
    have hmidv : mid.val = alo.val + i.val := uadd_val hmid
    have hi1v : i1.val = off.val + i.val := uadd_val hi1
    obtain ⟨h1, h2⟩ := ih _ _ _ _ _ _ _ _ _ ho
    obtain ⟨h3, h4⟩ := ih _ _ _ _ _ _ _ _ _ h
    refine ⟨?_, by rw [h4, h2]⟩
    rw [h3, h1, seg_split a.val i.val alo.val mid.val ahi.val (by omega) (by omega) (by omega),
      hi1v, show mid.val - alo.val = i.val by omega, Nat.mul_add, Nat.pow_add]
    ring
  · -- Karatsuba
    have hle' : i.val < lb.val := by scalar_tac
    simp only [bind_eq_ok_iff] at h
    obtain ⟨k, hk, am, ham, bm, hbm, i1, hi1, v, hv, z0, hz0, i2, hi2, i3, hi3, v1, hv1, z2, hz2,
      i4, hi4, v2, hv2, v3, hv3, sa, hsa, v4, hv4, v5, hv5, sb, hsb, i5, hi5, v6, hv6, s, hs,
      n0, hn0, n2, hn2, v7, hv7, z1, hz1, n1, hn1, o1, ho1, i9, hi9, o2, ho2, i10, hi10, h⟩ := h
    have hkv : k.val = la.val - i.val := (usub_val hk).2
    have hamv : am.val = alo.val + k.val := uadd_val ham
    have hbmv : bm.val = blo.val + k.val := uadd_val hbm
    have hi1v : i1.val = k.val + k.val := uadd_val hi1
    have hi4v : i4.val = k.val + 1 := by have := uadd_val hi4; simpa using this
    have hi9v : i9.val = off.val + k.val := uadd_val hi9
    have hi10v : i10.val = off.val + i1.val := uadd_val hi10
    have h1 : (1#u64 : Std.U64).val = 1 := by scalar_tac
    have h0 : (0#usize : Std.Usize).val = 0 := by scalar_tac
    -- the four half windows
    have hA := seg_split a.val k.val alo.val am.val ahi.val (by omega) (by omega) (by omega)
    have hB := seg_split b.val k.val blo.val bm.val bhi.val (by omega) (by omega) (by omega)
    rw [show am.val - alo.val = k.val by omega] at hA
    rw [show bm.val - blo.val = k.val by omega] at hB
    -- the three products
    obtain ⟨hv0, -⟩ := zeros_val _ _ hv
    obtain ⟨hv10, -⟩ := zeros_val _ _ hv1
    obtain ⟨hv20, hv2l⟩ := zeros_val _ _ hv2
    obtain ⟨hv40, hv4l⟩ := zeros_val _ _ hv4
    obtain ⟨hv60, -⟩ := zeros_val _ _ hv6
    obtain ⟨hz0v, -⟩ := ih _ _ _ _ _ _ _ _ _ hz0
    obtain ⟨hz2v, -⟩ := ih _ _ _ _ _ _ _ _ _ hz2
    obtain ⟨hv3v, hv3l⟩ := mul_row_val hv3
    obtain ⟨hsav, hsal⟩ := mul_row_val hsa
    obtain ⟨hv5v, hv5l⟩ := mul_row_val hv5
    obtain ⟨hsbv, hsbl⟩ := mul_row_val hsb
    obtain ⟨hsv, -⟩ := ih _ _ _ _ _ _ _ _ _ hs
    obtain ⟨hv7v, -⟩ := sub_row_val hv7
    obtain ⟨hz1v, -⟩ := sub_row_val hz1
    obtain ⟨ho1v, ho1l⟩ := mul_row_val ho1
    obtain ⟨ho2v, ho2l⟩ := mul_row_val ho2
    obtain ⟨hwv, hwl⟩ := mul_row_val h
    rw [h0] at hz0v hz2v hv3v hsav hv5v hsbv hsv hv7v hz1v ho1v ho2v hwv
    rw [seg_full sa.val (by rw [hsal, hv3l, hv2l]), seg_full sb.val (by rw [hsbl, hv5l, hv4l])]
      at hsv
    rw [sig_len_full hn0] at hv7v ho1v
    rw [sig_len_full hn2] at hz1v hwv
    rw [sig_len_full hn1] at ho2v
    refine ⟨?_, by rw [hwl, ho2l, ho1l]⟩
    simp only [h1, Nat.mul_zero, pow_zero, Nat.one_mul] at hz0v hz2v hv3v hsav
    simp only [h1, Nat.mul_zero, pow_zero, Nat.one_mul] at hv5v hsbv hsv hv7v
    simp only [h1, Nat.mul_zero, pow_zero, Nat.one_mul] at hz1v ho1v ho2v hwv
    have hZ1 : limbsToNat z1.val
        = seg a.val alo.val am.val * seg b.val bm.val bhi.val
          + seg a.val am.val ahi.val * seg b.val blo.val bm.val := by
      have hS : limbsToNat s.val
          = (seg a.val alo.val am.val + seg a.val am.val ahi.val)
            * (seg b.val blo.val bm.val + seg b.val bm.val bhi.val) := by
        rw [hsv, hv60, hsav, hv3v, hv20, hsbv, hv5v, hv40]
        ring
      have e : limbsToNat z1.val
            + (seg a.val am.val ahi.val * seg b.val bm.val bhi.val
              + seg a.val alo.val am.val * seg b.val blo.val bm.val)
          = (seg a.val alo.val am.val * seg b.val bm.val bhi.val
              + seg a.val am.val ahi.val * seg b.val blo.val bm.val)
            + (seg a.val am.val ahi.val * seg b.val bm.val bhi.val
              + seg a.val alo.val am.val * seg b.val blo.val bm.val) := by
        calc _ = (limbsToNat z1.val + limbsToNat z2.val) + limbsToNat z0.val := by
              rw [hz0v, hz2v, hv0, hv10]; ring
          _ = limbsToNat s.val := by rw [hz1v, hv7v]
          _ = _ := by rw [hS]; ring
      exact Nat.add_right_cancel e
    rw [hwv, ho2v, ho1v, hZ1, hz0v, hv0, hz2v, hv10, hA, hB, hi10v, hi9v, hi1v,
      show 64 * (off.val + k.val) = 64 * off.val + 64 * k.val by ring,
      show 64 * (off.val + (k.val + k.val)) = 64 * off.val + 64 * k.val + 64 * k.val by ring]
    simp only [Nat.pow_add]
    ring

theorem mul_refines {a b c : ron.nat.Nat} (h : ron.nat.mul a b = ok c) :
    toNat c = toNat a * toNat b ∧ NatWF c := by
  rw [ron.nat.mul] at h
  simp only [bind_eq_ok_iff] at h
  obtain ⟨i, hi, v, hv, v1, hv1, h⟩ := h
  obtain ⟨hv0, -⟩ := zeros_val _ _ hv
  obtain ⟨h1, -⟩ := mul_win_val _ _ _ _ _ _ _ _ _ hv1
  obtain ⟨hn, hwf⟩ := norm_refines h
  refine ⟨?_, hwf⟩
  have hla : (alloc.vec.Vec.len a.limbs).val = a.limbs.val.length := by scalar_tac
  have hlb : (alloc.vec.Vec.len b.limbs).val = b.limbs.val.length := by scalar_tac
  have h0 : (0#usize : Std.Usize).val = 0 := by scalar_tac
  rw [hn, h1, hv0, h0, hla, hlb, seg_full _ le_rfl, seg_full _ le_rfl]
  simp [toNat]

/-! ### The single-limb product (`div_mod`'s trial product) -/


theorem mul_u64_from_val (v : alloc.vec.Vec Std.U64) (m : Std.U64) :
    ∀ (d : Nat) (i : Std.Usize) (carry : Std.U64) (out w : alloc.vec.Vec Std.U64),
      v.val.length - i.val ≤ d → ron.nat.mul_u64_from v i m carry out = ok w →
      limbsToNat w.val = limbsToNat out.val + 2 ^ (64 * out.val.length) *
        (m.val * limbsToNat (v.val.drop i.val) + carry.val) := by
  have base : ∀ (i : Std.Usize) (carry : Std.U64) (out w : alloc.vec.Vec Std.U64),
      v.val.length ≤ i.val → ron.nat.mul_u64_from v i m carry out = ok w →
      limbsToNat w.val = limbsToNat out.val + 2 ^ (64 * out.val.length) *
        (m.val * limbsToNat (v.val.drop i.val) + carry.val) := by
    intro i carry out w hni h
    rw [ron.nat.mul_u64_from, ite_eq_left (by scalar_tac)] at h
    rw [List.drop_eq_nil_of_le hni]
    split at h <;> rename_i hcz
    · simp only [Result.ok.injEq] at h
      subst h
      have hz : carry.val = 0 := by scalar_tac
      simp [hz]
    · simp only [push_eq_ok_iff] at h
      rw [h.2, limbsToNat_append]
      simp
  intro d
  induction d with
  | zero => intro i carry out w hd h; exact base i carry out w (by omega) h
  | succ d ih =>
    intro i carry out w hd h
    rcases Nat.lt_or_ge i.val v.val.length with hin | hin
    · rw [ron.nat.mul_u64_from, ite_eq_right (by scalar_tac)] at h
      simp only [bind_eq_ok_iff, lift_eq_ok_iff, push_eq_ok_iff, exists_eq_left',
        alloc.vec.Vec.index_slice_index, index_usize_eq_ok_iff] at h
      obtain ⟨x, hx, i5, hi5, t, ht, i7, hi7, out1, ⟨-, hout1⟩, i8, hi8, h⟩ := h
      have hx' : x = v.val[i.val] := by
        rw [List.getElem?_eq_getElem hin] at hx; exact (Option.some.injEq _ _ ▸ hx).symm
      have hxv : (Std.UScalar.cast .U128 x).val = x.val := by
        rw [Std.UScalar.cast_val_eq]
        exact Nat.mod_eq_of_lt (by scalar_tac)
      have hmv : (Std.UScalar.cast .U128 m).val = m.val := by
        rw [Std.UScalar.cast_val_eq]
        exact Nat.mod_eq_of_lt (by scalar_tac)
      have hcv : (Std.UScalar.cast .U128 carry).val = carry.val := by
        rw [Std.UScalar.cast_val_eq]
        exact Nat.mod_eq_of_lt (by scalar_tac)
      have hi5' : i5.val = x.val * m.val := by
        have := (umul_val hi5).2; rw [hxv, hmv] at this; exact this
      have htv : t.val = x.val * m.val + carry.val := by
        have := uadd_val ht; rw [hi5', hcv] at this; exact this
      have hi7' : i7.val = t.val / 2 ^ 64 := by
        have := (ushiftRightI_val hi7).2; simpa using this
      have hlov : (Std.UScalar.cast .U64 t).val = t.val % 2 ^ 64 :=
        Std.UScalar.cast_val_eq _ _
      have hhiv : (Std.UScalar.cast .U64 i7).val = i7.val := by
        rw [Std.UScalar.cast_val_eq]
        refine Nat.mod_eq_of_lt ?_
        rw [hi7', htv]
        have hx64 : x.val < 2 ^ 64 := by scalar_tac
        have hm64 : m.val < 2 ^ 64 := by scalar_tac
        have hc64 : carry.val < 2 ^ 64 := by scalar_tac
        refine Nat.div_lt_of_lt_mul ?_
        calc x.val * m.val + carry.val
            < (2 ^ 64 - 1) * (2 ^ 64 - 1) + 2 ^ 64 := by
              refine Nat.add_lt_add_of_le_of_lt (Nat.mul_le_mul (by omega) (by omega)) hc64
          _ ≤ 2 ^ 64 * 2 ^ 64 := by
              have : (2 : Nat) ^ 64 = 18446744073709551616 := pow_two_64
              rw [this]; omega
      have hi8' : i8.val = i.val + 1 := by have := uadd_val hi8; simpa using this
      have hword : (Std.UScalar.cast .U64 t : Std.U64).val
          + 2 ^ 64 * (Std.UScalar.cast .U64 i7 : Std.U64).val = m.val * x.val + carry.val := by
        rw [hlov, hhiv, hi7', htv]
        have := Nat.mod_add_div (x.val * m.val + carry.val) (2 ^ 64)
        rw [Nat.mul_comm m.val]
        omega
      have hIH := ih i8 (Std.UScalar.cast .U64 i7) out1 w (by omega) h
      rw [hout1, hi8'] at hIH
      simp only [List.length_append, List.length_cons, List.length_nil, limbsToNat_append,
        limbsToNat_cons, limbsToNat_nil, Nat.mul_zero, Nat.add_zero] at hIH
      rw [show 64 * (out.val.length + (0 + 1)) = 64 * out.val.length + 64 by omega,
        Nat.pow_add] at hIH
      rw [List.drop_eq_getElem_cons hin, limbsToNat_cons, ← hx']
      exact shl_step_arith _ _ _ _ _ _ _ _ _ _ hIH hword
    · exact base i carry out w hin h

theorem mul_u64_refines {a c : ron.nat.Nat} {m : Std.U64} (h : ron.nat.mul_u64 a m = ok c) :
    toNat c = m.val * toNat a ∧ NatWF c := by
  rw [ron.nat.mul_u64] at h
  simp only [bind_eq_ok_iff] at h
  obtain ⟨i1, hi1, v, hv, h⟩ := h
  have hmf := mul_u64_from_val a.limbs m a.limbs.val.length 0#usize 0#u64
    (alloc.vec.Vec.new Std.U64) v (by omega) hv
  have h0 : (0#usize : Std.Usize).val = 0 := by scalar_tac
  have h0' : (0#u64 : Std.U64).val = 0 := by scalar_tac
  rw [h0, h0'] at hmf
  simp only [alloc.vec.Vec.new, alloc.vec.Vec.from_val, limbsToNat_nil, List.length_nil,
    Nat.mul_zero, pow_zero, Nat.one_mul, Nat.zero_add, Nat.add_zero, List.drop_zero] at hmf
  obtain ⟨hnv, hwf⟩ := norm_refines h
  exact ⟨by rw [hnv, hmf]; rfl, hwf⟩

/-- `word_log2_exact x k` answers `some j` only when `x * 2^k = 2^j`. -/
theorem word_log2_exact_val : ∀ (X : Nat) (x k : Std.U64) (r : Option Std.U64), x.val = X →
    ron.nat.word_log2_exact x k = ok r → ∀ j, r = some j → x.val * 2 ^ k.val = 2 ^ j.val := by
  intro X
  induction X using Nat.strong_induction_on with
  | _ X ih =>
  intro x k r hX h j hj
  rw [ron.nat.word_log2_exact] at h
  split at h <;> rename_i h1
  · simp only [Result.ok.injEq] at h
    subst h
    cases hj
    have : x.val = 1 := by scalar_tac
    simp [this]
  · split at h <;> rename_i h0
    · simp only [Result.ok.injEq] at h
      subst h; simp at hj
    · simp only [bind_eq_ok_iff] at h
      obtain ⟨i, hi, h⟩ := h
      have hi' : i.val = x.val % 2 := by have := urem_val hi; simpa using this
      split at h <;> rename_i hpar
      · simp only [bind_eq_ok_iff] at h
        obtain ⟨i1, hi1, i2, hi2, h⟩ := h
        have hi1' : i1.val = x.val / 2 := by have := udiv_val hi1; simpa using this
        have hi2' : i2.val = k.val + 1 := by have := uadd_val hi2; simpa using this
        have hx0 : x.val ≠ 0 := fun hc => h0 (by scalar_tac)
        have hp : x.val % 2 = 0 := by rw [← hi']; scalar_tac
        have := ih i1.val (by omega) i1 i2 r rfl h j hj
        rw [hi2', hi1', Nat.pow_succ] at this
        rw [← this]
        have hx : x.val = 2 * (x.val / 2) := by omega
        conv_lhs => rw [hx]
        ring
      · simp only [Result.ok.injEq] at h
        subst h; simp at hj

/-- `pow2_log a` answers `some k` only when `a = 2^k`. -/
theorem pow2_log_val {a : ron.nat.Nat} {r : Option Std.U64} (h : ron.nat.pow2_log a = ok r) :
    ∀ k, r = some k → toNat a = 2 ^ k.val := by
  intro k hk
  rw [ron.nat.pow2_log] at h
  dsimp only at h
  split at h <;> rename_i h1
  · simp only [bind_eq_ok_iff, alloc.vec.Vec.index_slice_index, index_usize_eq_ok_iff] at h
    obtain ⟨x, hx, h⟩ := h
    have hlen : a.limbs.val.length = 1 := by scalar_tac
    have hw := word_log2_exact_val x.val x 0#u64 r rfl h k hk
    obtain ⟨y, hy⟩ : ∃ y, a.limbs.val = [y] := List.length_eq_one_iff.mp hlen
    rw [hy] at hx
    have hxy : x = y := by simpa using hx.symm
    subst hxy
    simp only [toNat, hy, limbsToNat_cons, limbsToNat_nil, Nat.mul_zero, Nat.add_zero]
    simpa using hw
  · simp only [Result.ok.injEq] at h
    subst h; simp at hk

/-- Square-and-multiply over the exponent's bits: `a ^ e` for a normalised
bignum `e`, by strong induction on its value. -/
theorem pow_go_refines : ∀ (E : Nat) (a e c : ron.nat.Nat), toNat e = E → NatWF e →
    ron.nat.pow_go a e = ok c → toNat c = toNat a ^ toNat e ∧ NatWF c := by
  intro E
  induction E using Nat.strong_induction_on with
  | _ E ihE =>
    intro a e c hE hwf h
    rw [ron.nat.pow_go] at h
    simp only [bind_eq_ok_iff] at h
    obtain ⟨b, hb, h⟩ := h
    have hbv := is_zero_refines hwf hb
    split at h <;> rename_i hez
    · obtain ⟨h1, hw⟩ := one_refines h
      have he0 : toNat e = 0 := by simpa [hez] using hbv.symm
      rw [he0]
      exact ⟨by rw [h1]; simp, hw⟩
    · have hez' : toNat e ≠ 0 := by
        intro hc; apply hez; rw [hbv]; simp [hc]
      simp only [bind_eq_ok_iff] at h
      obtain ⟨n, hn, hh, hhh, hh2, hmul, i, hi, i1, hi1, h⟩ := h
      obtain ⟨hnv, hnwf⟩ := shift_right_refines hn
      have h1 : (1#u64 : Std.U64).val = 1 := by scalar_tac
      rw [h1, nat_shiftRight_eq, Nat.pow_one] at hnv
      obtain ⟨hhv, -⟩ := ihE (toNat n) (by omega) a n hh rfl hnwf hhh
      obtain ⟨hh2v, hh2wf⟩ := mul_refines hmul
      have hiv := low_limb_val hi
      have hi1v : i1.val = toNat e % 2 := by
        have := urem_val hi1
        rw [show i1.val = i.val % 2 by simpa using this, hiv,
          Nat.mod_mod_of_dvd _ (by norm_num)]
      split at h <;> rename_i hpar
      · simp only [Result.ok.injEq] at h
        subst h
        refine ⟨?_, hh2wf⟩
        have hp : toNat e % 2 = 0 := by rw [← hi1v, hpar]; scalar_tac
        rw [hh2v, hhv, hnv, ← Nat.pow_add]
        congr 1
        omega
      · obtain ⟨hcv, hcwf⟩ := mul_refines h
        refine ⟨?_, hcwf⟩
        have hp : toNat e % 2 = 1 := by
          have hne : i1.val ≠ 0 := fun hc => hpar (by scalar_tac)
          omega
        rw [hcv, hh2v, hhv, hnv, ← Nat.pow_add, ← Nat.pow_succ]
        congr 1
        omega

/-- The official kernel's size in bytes, off the limb count: a normalised
`a` with `n > 0` limbs has `a.log2 / 64 = n - 1`. -/
theorem size_bytes_refines {a c : ron.nat.Nat} (ha : NatWF a)
    (h : ron.nat.size_bytes a = ok c) :
    toNat c = 8 * ((toNat a).log2 / 64 + 1) ∧ NatWF c := by
  rw [ron.nat.size_bytes] at h
  simp only [bind_eq_ok_iff, lift_eq_ok_iff] at h
  obtain ⟨n, hn, l, hl, n1, hn1, h⟩ := h
  have hnv : n.val = a.limbs.val.length := by
    rw [← hn]
    have hc : (Std.UScalar.cast .U64 (alloc.vec.Vec.len a.limbs)).val
        = (alloc.vec.Vec.len a.limbs).val := by
      refine Std.UScalar.cast_val_mod_pow_greater_numBits_eq _ _ ?_
      rw [UScalarTy.Usize_numBits_eq, UScalarTy.U64_numBits_eq]
      rcases System.Platform.numBits_eq with h | h <;> omega
    rw [hc]; exact alloc.vec.Vec.len_val _
  obtain ⟨hn1v, -⟩ := from_u64_refines hn1
  obtain ⟨hcv, hcwf⟩ := shift_left_refines h
  refine ⟨?_, hcwf⟩
  have h3 : (3#u64 : Std.U64).val = 3 := by scalar_tac
  rw [hcv, h3, nat_shiftLeft_eq, hn1v]
  have hlv : l.val = if a.limbs.val.length = 0 then 1 else a.limbs.val.length := by
    split at hl <;> rename_i hz <;> simp only [Result.ok.injEq] at hl <;> subst hl
    · have : a.limbs.val.length = 0 := by rw [← hnv]; scalar_tac
      simp [this]
    · have : a.limbs.val.length ≠ 0 := by
        rw [← hnv]; intro hc; exact hz (by scalar_tac)
      simp [this, hnv]
  rw [hlv]
  unfold toNat
  rcases Nat.eq_zero_or_pos a.limbs.val.length with h0 | hpos
  · have : a.limbs.val = [] := List.eq_nil_of_length_eq_zero h0
    simp [this]
  · have hne : a.limbs.val ≠ [] := List.ne_nil_of_length_pos hpos
    have hlt := limbsToNat_lt a.limbs.val
    have hge := limbsToNat_ge ha hne
    have h1 : 1 ≤ 2 ^ (64 * (a.limbs.val.length - 1)) := Nat.one_le_two_pow
    have hx0 : limbsToNat a.limbs.val ≠ 0 := by omega
    have hlog1 : 64 * (a.limbs.val.length - 1) ≤ (limbsToNat a.limbs.val).log2 :=
      (Nat.le_log2 hx0).mpr hge
    have hlog2 : (limbsToNat a.limbs.val).log2 < 64 * a.limbs.val.length :=
      (Nat.log2_lt hx0).mpr hlt
    have hq : (limbsToNat a.limbs.val).log2 / 64 = a.limbs.val.length - 1 := by omega
    have hne0 : a.limbs.val.length ≠ 0 := by omega
    simp only [hne0, ↓reduceIte, hq]
    omega

/-- `natSizeBytes a > m`, the comparison every refusal of a numeral makes. -/
theorem size_bytes_gt_refines {a m : ron.nat.Nat} {r : Bool} (ha : NatWF a) (hm : NatWF m)
    (h : ron.nat.size_bytes_gt a m = ok r) :
    r = decide (8 * ((toNat a).log2 / 64 + 1) > toNat m) := by
  rw [ron.nat.size_bytes_gt] at h
  obtain ⟨n, hn, h⟩ := bind_eq_ok_iff.mp h
  obtain ⟨hnv, hnwf⟩ := size_bytes_refines ha hn
  rw [blt_refines hm hnwf h, hnv]

/-- `Nat.pow a e` at a normalised bignum exponent: the shift for a one-limb
power of two, square-and-multiply otherwise. -/
theorem pow_nat_refines {a e c : ron.nat.Nat} (hwf : NatWF e)
    (h : ron.nat.pow_nat a e = ok c) : toNat c = toNat a ^ toNat e ∧ NatWF c := by
  rw [ron.nat.pow_nat] at h
  obtain ⟨o, ho, h⟩ := bind_eq_ok_iff.mp h
  have hov := pow2_log_val ho
  cases o with
  | none => exact pow_go_refines _ a e c rfl hwf h
  | some k =>
    simp only [bind_eq_ok_iff] at h
    obtain ⟨n, hn, s, hs, n1, hn1, h⟩ := h
    obtain ⟨hnv, -⟩ := from_u64_refines hn
    obtain ⟨hsv, hswf⟩ := mul_refines hs
    obtain ⟨h1v, -⟩ := one_refines hn1
    obtain ⟨hcv, hcwf⟩ := shift_left_nat_refines hswf h
    refine ⟨?_, hcwf⟩
    rw [hcv, nat_shiftLeft_eq, h1v, hsv, hnv, hov k rfl, Nat.one_mul, Nat.pow_mul]

/-! ## Division

`div_mod` is long division one quotient limb at a time (`dm_limbs`, unchanged
in shape since task #15: its invariant is the remainder of the limbs above),
with the limb step `dm_step`: a `u128` division for a one-limb divisor, and
Knuth's algorithm D step otherwise.  The proof of the latter needs only that
the estimate `q̂` is never below the true quotient (`knuth_estimate`) and that
the correction loop keeps `q ≤ q̂` (it steps down only while `q̂ * b > t`);
Knuth's "at most two corrections" is a fact about speed, not about the
answer, and is not proved. -/

theorem limbsToNat_drop_succ (l : List Std.U64) (k : Nat) :
    limbsToNat (l.drop k) = (limbAt l k).val + 2 ^ 64 * limbsToNat (l.drop (k + 1)) := by
  rcases Nat.lt_or_ge k l.length with hk | hk
  · rw [List.drop_eq_getElem_cons hk, limbsToNat_cons, limbAt, List.getD_eq_getElem _ _ hk]
  · rw [List.drop_eq_nil_of_le hk, List.drop_eq_nil_of_le (by omega), limbAt,
      List.getD_eq_default _ _ hk]
    simp

/-- A limb, at its place value, is at most the whole number. -/
theorem limb_le (l : List Std.U64) (k : Nat) :
    (limbAt l k).val * 2 ^ (64 * k) ≤ limbsToNat l := by
  have h1 := limbsToNat_drop_succ l k
  rw [limbsToNat_drop] at h1
  have h2 : (limbAt l k).val ≤ limbsToNat l / 2 ^ (64 * k) := by omega
  calc (limbAt l k).val * 2 ^ (64 * k) ≤ limbsToNat l / 2 ^ (64 * k) * 2 ^ (64 * k) :=
        Nat.mul_le_mul_right _ h2
    _ ≤ limbsToNat l := Nat.div_mul_le_self _ _

/-- **Knuth's estimate is never too small.**  With `b ≥ top * 2^(64 (m-1))`
and `t2 = t / 2^(64 (m-1))` (the top two limbs of `t`), `t / b ≤ t2 / top`:
`(t / b) * top * 2^(64 (m-1)) ≤ (t / b) * b ≤ t`. -/
theorem knuth_estimate {T Bv top t2 m : Nat} (htop : 0 < top)
    (hB : top * 2 ^ (64 * (m - 1)) ≤ Bv) (hT2 : T / 2 ^ (64 * (m - 1)) = t2) :
    T / Bv ≤ t2 / top := by
  rw [Nat.le_div_iff_mul_le htop, ← hT2, Nat.le_div_iff_mul_le (Nat.two_pow_pos _)]
  calc T / Bv * top * 2 ^ (64 * (m - 1)) = T / Bv * (top * 2 ^ (64 * (m - 1))) := by ring
    _ ≤ T / Bv * Bv := Nat.mul_le_mul_left _ hB
    _ ≤ T := Nat.div_mul_le_self _ _

theorem prepend_limb_val {x : Std.U64} {r t : ron.nat.Nat}
    (h : ron.nat.prepend_limb x r = ok t) : toNat t = x.val + 2 ^ 64 * toNat r ∧ NatWF t := by
  rw [ron.nat.prepend_limb] at h
  simp only [bind_eq_ok_iff, alloc.vec.Vec.with_capacity, push_eq_ok_iff] at h
  obtain ⟨i1, -, v1, ⟨-, hv1⟩, v2, hv2, h⟩ := h
  have hcf := copy_from_refines (v := r.limbs) (i := 0#usize) (e := alloc.vec.Vec.len r.limbs)
    (by scalar_tac) hv2
  have h0 : (0#usize : Std.Usize).val = 0 := by scalar_tac
  have hl : (alloc.vec.Vec.len r.limbs).val = r.limbs.val.length := by scalar_tac
  rw [h0, hl] at hcf
  simp only [Nat.sub_zero, List.drop_zero, List.take_length, hv1] at hcf
  obtain ⟨hn, hwf⟩ := norm_refines h
  refine ⟨?_, hwf⟩
  rw [hn, hcf]
  simp [alloc.vec.Vec.new, toNat]

theorem dm_correct_loop_val (b t : ron.nat.Nat) (hb : NatWF b) (ht : NatWF t)
    (hb0 : 0 < toNat b) :
    ∀ (qq : Std.U64) (pp : ron.nat.Nat) (r : Std.U64 × ron.nat.Nat),
      NatWF pp → toNat pp = qq.val * toNat b → toNat t / toNat b ≤ qq.val →
      ron.nat.dm_correct_loop b t qq pp = ok r →
      r.1.val = toNat t / toNat b ∧ toNat r.2 = r.1.val * toNat b ∧ NatWF r.2 := by
  partial_induct ron.nat.dm_correct_loop
  intro g ih qq pp r hpw hpv hle h
  beta_reduce at h
  obtain ⟨c, hc, h⟩ := bind_eq_ok_iff.mp h
  have hcv := blt_refines ht hpw hc
  have hdm := Nat.div_mul_le_self (toNat t) (toNat b)
  split at h <;> rename_i hcz
  · simp only [bind_eq_ok_iff] at h
    obtain ⟨qq1, hqq1, pp1, hpp1, h⟩ := h
    rw [hcz] at hcv
    have hlt : toNat t < toNat pp := by simpa using hcv.symm
    obtain ⟨-, hq1v⟩ := usub_val hqq1
    have h1 : (1#u64 : Std.U64).val = 1 := by scalar_tac
    rw [h1] at hq1v
    obtain ⟨hp1v, hp1w⟩ := sub_refines hpw hb hpp1
    have hq : toNat t / toNat b < qq.val := by
      by_contra hcon
      have : qq.val * toNat b ≤ toNat t / toNat b * toNat b :=
        Nat.mul_le_mul_right _ (by omega)
      omega
    refine ih _ _ _ hp1w ?_ (by omega) h
    rw [hp1v, hpv, hq1v, Nat.sub_mul, Nat.one_mul]
  · simp only [Result.ok.injEq] at h
    subst h
    have hge : ¬ toNat t < toNat pp := by
      intro hc'; apply hcz; rw [hcv]; simpa using hc'
    have : qq.val ≤ toNat t / toNat b :=
      (Nat.le_div_iff_mul_le hb0).2 (by rw [← hpv]; omega)
    exact ⟨show qq.val = toNat t / toNat b by omega, hpv, hpw⟩

theorem dm_correct_val {b t p r : ron.nat.Nat} {q q' : Std.U64} (hb : NatWF b) (ht : NatWF t)
    (hp : NatWF p) (hb0 : 0 < toNat b) (hpv : toNat p = q.val * toNat b)
    (hle : toNat t / toNat b ≤ q.val) (h : ron.nat.dm_correct b t q p = ok (q', r)) :
    q'.val = toNat t / toNat b ∧ toNat r = toNat t % toNat b ∧ NatWF r := by
  rw [ron.nat.dm_correct] at h
  obtain ⟨pq, hpq, h⟩ := bind_eq_ok_iff.mp h
  obtain ⟨qq, pp⟩ := pq
  obtain ⟨h1, h2, h3⟩ := dm_correct_loop_val b t hb ht hb0 q p (qq, pp) hp hpv hle hpq
  simp only at h1 h2 h3
  replace h : (do let n ← ron.nat.sub t pp; ok (qq, n)) = ok (q', r) := h
  obtain ⟨n, hn, h⟩ := bind_eq_ok_iff.mp h
  simp only [Result.ok.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  obtain ⟨hnv, hnw⟩ := sub_refines ht h3 hn
  refine ⟨h1, ?_, hnw⟩
  rw [hnv, h2, h1, Nat.mod_eq_sub_div_mul]

theorem dm_step_val {b rem r : ron.nat.Nat} {x q : Std.U64} (hb : NatWF b)
    (hb0 : 0 < toNat b) (hrb : toNat rem < toNat b)
    (h : ron.nat.dm_step b rem x = ok (q, r)) :
    q.val = (toNat rem * 2 ^ 64 + x.val) / toNat b ∧
      toNat r = (toNat rem * 2 ^ 64 + x.val) % toNat b ∧ NatWF r := by
  have hTlt : toNat rem * 2 ^ 64 + x.val < toNat b * 2 ^ 64 := by
    have : x.val < 2 ^ 64 := by scalar_tac
    have : (toNat rem + 1) * 2 ^ 64 ≤ toNat b * 2 ^ 64 := Nat.mul_le_mul_right _ hrb
    rw [Nat.add_mul] at this
    omega
  have hqlt : (toNat rem * 2 ^ 64 + x.val) / toNat b < 2 ^ 64 := Nat.div_lt_of_lt_mul hTlt
  rw [ron.nat.dm_step] at h
  dsimp only at h
  split at h <;> rename_i hm1
  · -- a one-limb divisor: one `u128` division
    have hlen : b.limbs.val.length = 1 := by scalar_tac
    obtain ⟨d, hd⟩ := List.length_eq_one_iff.mp hlen
    have hbv : toNat b = d.val := by simp [toNat, hd]
    simp only [bind_eq_ok_iff, lift_eq_ok_iff, alloc.vec.Vec.index_slice_index,
      index_usize_eq_ok_iff, exists_eq_left'] at h
    obtain ⟨i, hi, i1, hi1, i3, hi3, t, ht, i5, hi5, i6, hi6, n, hn, h⟩ := h
    simp only [Result.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    have hid : i = d := by
      rw [hd] at hi; simpa using hi.symm
    subst hid
    have hi1v : i1.val = toNat rem := by
      rw [low_limb_val hi1, Nat.mod_eq_of_lt (by rw [hbv] at hrb; scalar_tac)]
    have hi3v : i3.val = toNat rem * 2 ^ 64 := by rw [shl64_val hi3, hi1v]
    have htv : t.val = toNat rem * 2 ^ 64 + x.val := by
      have := uadd_val ht; rw [cast128_val, hi3v] at this; exact this
    have hi5v : i5.val = t.val / i.val := by
      have := udiv_val hi5; rwa [cast128_val] at this
    have hi6v : i6.val = t.val % i.val := by
      have := urem_val hi6; rwa [cast128_val] at this
    obtain ⟨hnv, hnw⟩ := from_u64_refines hn
    rw [← hbv] at hi5v hi6v
    refine ⟨?_, ?_, hnw⟩
    · rw [cast64_val, hi5v, htv, Nat.mod_eq_of_lt hqlt]
    · rw [hnv, cast64_val, hi6v, htv, Nat.mod_eq_of_lt]
      exact lt_of_lt_of_le (Nat.mod_lt _ hb0) (by rw [hbv]; scalar_tac)
  · -- Knuth's step
    have hne : b.limbs.val ≠ [] := by
      intro hc; simp [toNat, hc] at hb0
    have hm2 : 2 ≤ b.limbs.val.length := by
      have : b.limbs.val.length ≠ 0 := by simpa using hne
      have : b.limbs.val.length ≠ 1 := by intro hc; apply hm1; scalar_tac
      omega
    simp only [bind_eq_ok_iff, lift_eq_ok_iff, alloc.vec.Vec.index_slice_index,
      index_usize_eq_ok_iff, exists_eq_left'] at h
    obtain ⟨t, ht, i, hi, top, htop, i2, hi2, i4, hi4, i5, hi5, t2, ht2, qe, hqe, qhat, hqhat,
      p, hp, h⟩ := h
    obtain ⟨htv, htw⟩ := prepend_limb_val ht
    have hiv : i.val = b.limbs.val.length - 1 := by
      have := (usub_val hi).2; simpa using this
    have hml : (alloc.vec.Vec.len b.limbs).val = b.limbs.val.length := by scalar_tac
    have hil : i.val < b.limbs.val.length := by omega
    have htop' : b.limbs.val[i.val] = top := by
      rw [List.getElem?_eq_getElem hil] at htop; simpa using htop
    -- the top limb of `b` is nonzero, and `b ≥ top * 2^(64 (m-1))`
    have htop0 : 0 < top.val := by
      have hlast := hb top (by
        rw [List.getLast?_eq_getElem?, show b.limbs.val.length - 1 = i.val by omega]; exact htop)
      omega
    have hbtop : top.val * 2 ^ (64 * (b.limbs.val.length - 1)) ≤ toNat b := by
      have := limb_le b.limbs.val i.val
      rw [limbAt, List.getD_eq_getElem _ _ hil, htop', hiv] at this
      exact this
    -- `t2` is `t / 2^(64 (m-1))`: the limbs above `m` are zero because `t < b * 2^64`
    have hi2v := limb_refines hi2
    have hi5v := limb_refines hi5
    rw [hml] at hi2v
    have hi4v : i4.val = (limbAt t.limbs.val b.limbs.val.length).val * 2 ^ 64 := by
      rw [shl64_val hi4, hi2v]
    have ht2v : t2.val = (limbAt t.limbs.val b.limbs.val.length).val * 2 ^ 64
        + (limbAt t.limbs.val (b.limbs.val.length - 1)).val := by
      have := uadd_val ht2; rw [cast128_val, hi4v, hi5v, hiv] at this; exact this
    have hT2 : toNat t / 2 ^ (64 * (b.limbs.val.length - 1)) = t2.val := by
      have hbl := limbsToNat_lt b.limbs.val
      have hTl : toNat t < 2 ^ (64 * (b.limbs.val.length + 1)) := by
        rw [htv, Nat.mul_add, Nat.pow_add]
        have := hTlt
        rw [Nat.add_comm, Nat.mul_comm (toNat rem)] at this
        calc x.val + 2 ^ 64 * toNat rem < toNat b * 2 ^ 64 := by omega
          _ ≤ 2 ^ (64 * b.limbs.val.length) * 2 ^ (64 * 1) :=
            Nat.mul_le_mul_right _ (le_of_lt hbl)
      have hz : limbsToNat (t.limbs.val.drop (b.limbs.val.length + 1)) = 0 := by
        rw [limbsToNat_drop]; exact Nat.div_eq_of_lt hTl
      rw [toNat, ← limbsToNat_drop, limbsToNat_drop_succ,
        show b.limbs.val.length - 1 + 1 = b.limbs.val.length by omega,
        limbsToNat_drop_succ, hz, ht2v]
      ring
    have hqe' : qe.val = t2.val / top.val := by
      have := udiv_val hqe; rwa [cast128_val] at this
    have hest : toNat t / toNat b ≤ qhat.val := by
      have hk := knuth_estimate htop0 hbtop hT2
      have hq64 : toNat t / toNat b < 2 ^ 64 := by rw [htv]; rw [Nat.add_comm, Nat.mul_comm]; exact hqlt
      split at hqhat <;> rename_i hbig
      · simp only [Result.ok.injEq] at hqhat; subst hqhat
        have : (18446744073709551615#u64 : Std.U64).val = 2 ^ 64 - 1 := by scalar_tac
        omega
      · simp only [Result.ok.injEq] at hqhat; subst hqhat
        have hqs : qe.val ≤ 18446744073709551615 := by scalar_tac
        rw [cast64_val, Nat.mod_eq_of_lt (by omega), hqe']
        exact hk
    obtain ⟨hpv, hpw⟩ := mul_u64_refines hp
    obtain ⟨h1, h2, h3⟩ := dm_correct_val hb htw hpw hb0 (by rw [hpv, Nat.mul_comm]) hest h
    rw [htv, Nat.add_comm, Nat.mul_comm] at h1 h2
    exact ⟨h1, h2, h3⟩

theorem rev_copy_from_val (v : alloc.vec.Vec Std.U64) :
    ∀ (d : Nat) (k : Std.Usize) (out w : alloc.vec.Vec Std.U64),
      k.val ≤ d → k.val ≤ v.val.length → ron.nat.rev_copy_from v k out = ok w →
      w.val = out.val ++ (v.val.take k.val).reverse := by
  intro d
  induction d with
  | zero =>
    intro k out w hd hk h
    rw [ron.nat.rev_copy_from, ite_eq_left (by scalar_tac)] at h
    simp only [Result.ok.injEq] at h
    subst h
    have hz : k.val = 0 := by omega
    simp [hz]
  | succ d ih =>
    intro k out w hd hk h
    rw [ron.nat.rev_copy_from] at h
    split at h <;> rename_i hk0
    · simp only [Result.ok.injEq] at h
      subst h
      have hz : k.val = 0 := by scalar_tac
      simp [hz]
    · have hk0' : 0 < k.val := by scalar_tac
      simp only [] at h
      split at h <;> rename_i hkv
      · have : v.val.length < k.val := by scalar_tac
        omega
      · simp only [bind_eq_ok_iff, push_eq_ok_iff, alloc.vec.Vec.index_slice_index,
          index_usize_eq_ok_iff] at h
        obtain ⟨i1, hi1, y, hy, out1, ⟨-, hout1⟩, h⟩ := h
        have hi1' : i1.val = k.val - 1 := (usub_val hi1).2.trans (by simp)
        have hlt : i1.val < v.val.length := by omega
        obtain ⟨n, hkn⟩ : ∃ n, k.val = n + 1 := ⟨k.val - 1, by omega⟩
        have hi1n : i1.val = n := by omega
        have hn : n < v.val.length := by omega
        have hy' : y = v.val[n] := by
          rw [hi1n, List.getElem?_eq_getElem hn] at hy
          exact (Option.some.injEq _ _ ▸ hy).symm
        rw [ih i1 out1 w (by omega) (by omega) h, hout1, hi1n, hy', hkn]
        rw [List.take_add_one, List.getElem?_eq_getElem hn, Option.toList_some,
          List.reverse_append, List.reverse_singleton, List.singleton_append]
        simp

theorem dm_limbs_val (a b : ron.nat.Nat) (hbw : NatWF b) (hb : 0 < toNat b) :
    ∀ (d : Nat) (i : Std.Usize) (qrev qrev' : alloc.vec.Vec Std.U64)
      (rem rem' : ron.nat.Nat),
      i.val ≤ d → i.val ≤ a.limbs.val.length → NatWF rem → toNat rem < toNat b →
      toNat rem = toNat a / 2 ^ (64 * i.val) % toNat b →
      ron.nat.dm_limbs a b i qrev rem = ok (qrev', rem') →
      (∃ l : List Std.U64, qrev'.val = qrev.val ++ l ∧ l.length = i.val ∧
        limbsToNat l.reverse = toNat a / toNat b % 2 ^ (64 * i.val)) ∧
      toNat rem' = toNat a % toNat b ∧ NatWF rem' := by
  have base : ∀ (i : Std.Usize) (qrev qrev' : alloc.vec.Vec Std.U64)
      (rem rem' : ron.nat.Nat), i.val = 0 → NatWF rem →
      toNat rem = toNat a / 2 ^ (64 * i.val) % toNat b →
      ron.nat.dm_limbs a b i qrev rem = ok (qrev', rem') →
      (∃ l : List Std.U64, qrev'.val = qrev.val ++ l ∧ l.length = i.val ∧
        limbsToNat l.reverse = toNat a / toNat b % 2 ^ (64 * i.val)) ∧
      toNat rem' = toNat a % toNat b ∧ NatWF rem' := by
    intro i qrev qrev' rem rem' hi0 hrw hrv h
    rw [ron.nat.dm_limbs, ite_eq_left (by scalar_tac)] at h
    simp only [Result.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    subst h1; subst h2
    rw [hi0] at hrv ⊢
    refine ⟨⟨[], by simp, by simp,
      by simp only [List.reverse_nil, limbsToNat_nil, Nat.mul_zero, pow_zero, Nat.mod_one]⟩,
      ?_, hrw⟩
    rw [hrv]
    simp
  intro d
  induction d with
  | zero =>
    intro i qrev qrev' rem rem' hd hil hrw hrb hrv h
    exact base i qrev qrev' rem rem' (by omega) hrw hrv h
  | succ d ih =>
    intro i qrev qrev' rem rem' hd hil hrw hrb hrv h
    rcases Nat.eq_zero_or_pos i.val with hi0 | hi0
    · exact base i qrev qrev' rem rem' hi0 hrw hrv h
    rw [ron.nat.dm_limbs, ite_eq_right (by scalar_tac)] at h
    simp only [bind_eq_ok_iff, alloc.vec.Vec.index_slice_index, index_usize_eq_ok_iff] at h
    obtain ⟨i1, hi1, x, hx, p, hp, h⟩ := h
    have hi1' : i1.val = i.val - 1 := (usub_val hi1).2.trans (by simp)
    have hlt : i1.val < a.limbs.val.length := by omega
    obtain ⟨ql, rem2⟩ := p
    replace h : (do let qrev1 ← alloc.vec.Vec.push qrev ql
                    ron.nat.dm_limbs a b i1 qrev1 rem2) = ok (qrev', rem') := h
    have hxe : a.limbs.val[i1.val] = x := by
      rw [List.getElem?_eq_getElem hlt] at hx; exact Option.some.injEq _ _ ▸ hx
    have hAi1 : toNat a / 2 ^ (64 * i1.val)
        = x.val + 2 ^ 64 * (toNat a / 2 ^ (64 * i.val)) := by
      simp only [toNat]
      rw [← limbsToNat_drop, ← limbsToNat_drop, List.drop_eq_getElem_cons hlt,
        limbsToNat_cons, hxe, show i1.val + 1 = i.val by omega]
    obtain ⟨hql, hrem2, hrem2w⟩ := dm_step_val hbw hb hrb hp
    have hqlt : (2 ^ 64 * toNat rem + x.val) / toNat b < 2 ^ 64 := by
      refine Nat.div_lt_of_lt_mul ?_
      have : x.val < 2 ^ 64 := by scalar_tac
      have : 2 ^ 64 * (toNat rem + 1) ≤ 2 ^ 64 * toNat b := Nat.mul_le_mul_left _ hrb
      rw [Nat.mul_add] at this
      rw [Nat.mul_comm (toNat b)]
      omega
    have hAdecomp : toNat a / 2 ^ (64 * i1.val)
        = (2 ^ 64 * toNat rem + x.val)
            + toNat b * (2 ^ 64 * (toNat a / 2 ^ (64 * i.val) / toNat b)) := by
      rw [hAi1, hrv]
      have hdm := Nat.div_add_mod (toNat a / 2 ^ (64 * i.val)) (toNat b)
      calc x.val + 2 ^ 64 * (toNat a / 2 ^ (64 * i.val))
          = x.val + 2 ^ 64 * (toNat b * (toNat a / 2 ^ (64 * i.val) / toNat b)
              + toNat a / 2 ^ (64 * i.val) % toNat b) := by rw [hdm]
        _ = _ := by ring
    have hrem2' : toNat rem2 = toNat a / 2 ^ (64 * i1.val) % toNat b := by
      rw [hrem2, hAdecomp, Nat.add_mul_mod_self_left]
      congr 1
      ring
    rw [show toNat rem * 2 ^ 64 = 2 ^ 64 * toNat rem from Nat.mul_comm _ _] at hql
    have hqlv : ql.val = toNat a / toNat b / 2 ^ (64 * i1.val) % 2 ^ 64 := by
      have hB : toNat a / toNat b / 2 ^ (64 * i1.val)
          = (2 ^ 64 * toNat rem + x.val) / toNat b
              + 2 ^ 64 * (toNat a / 2 ^ (64 * i.val) / toNat b) := by
        rw [Nat.div_div_eq_div_mul, Nat.mul_comm (toNat b), ← Nat.div_div_eq_div_mul,
          hAdecomp, Nat.add_mul_div_left _ _ hb]
      rw [hql, hB, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hqlt]
    simp only [bind_eq_ok_iff, push_eq_ok_iff] at h
    obtain ⟨qrev1, ⟨-, hqrev1⟩, h⟩ := h
    obtain ⟨⟨l, hl1, hl2, hl3⟩, hrem', hrem'w⟩ :=
      ih i1 qrev1 qrev' rem2 rem' (by omega) (by omega) hrem2w
        (by rw [hrem2']; exact Nat.mod_lt _ hb) hrem2' h
    refine ⟨⟨ql :: l, ?_, ?_, ?_⟩, hrem', hrem'w⟩
    · rw [hl1, hqrev1]; simp
    · simp only [List.length_cons, hl2]; omega
    · rw [List.reverse_cons, limbsToNat_append, hl3, List.length_reverse, hl2,
        limbsToNat_cons, limbsToNat_nil]
      rw [show 64 * i.val = 64 * i1.val + 64 by omega, Nat.pow_add, Nat.mod_mul, hqlv]
      ring

/-- The long division proper: the quotient limbs of `dm_limbs`, reversed into
place. -/
theorem dm_run_val {a b q r : ron.nat.Nat} (hb : NatWF b) (hb0 : 0 < toNat b)
    (h : ron.nat.dm_run a b = ok (q, r)) :
    toNat q = toNat a / toNat b ∧ toNat r = toNat a % toNat b ∧ NatWF q ∧ NatWF r := by
  rw [ron.nat.dm_run] at h
  simp only [bind_eq_ok_iff, alloc.vec.Vec.with_capacity] at h
  obtain ⟨z, hz, h⟩ := h
  obtain ⟨hz0, hzwf⟩ := zero_refines hz
  obtain ⟨p, hp, h⟩ := h
  obtain ⟨qrev, rr⟩ := p
  replace h : (do let v ← ron.nat.rev_copy_from qrev (alloc.vec.Vec.len qrev)
                    (alloc.vec.Vec.with_capacity Std.U64 (alloc.vec.Vec.len qrev))
                  let n ← ron.nat.norm v
                  ok (n, rr)) = ok (q, r) := h
  have hazero : toNat a / 2 ^ (64 * a.limbs.val.length) = 0 :=
    Nat.div_eq_of_lt (limbsToNat_lt _)
  have hlen : (alloc.vec.Vec.len a.limbs).val = a.limbs.val.length := by scalar_tac
  obtain ⟨⟨l, hl1, hl2, hl3⟩, hrr, hrrw⟩ :=
    dm_limbs_val a b hb hb0 a.limbs.val.length (alloc.vec.Vec.len a.limbs)
      (alloc.vec.Vec.new Std.U64) qrev z rr (by omega) (by omega) hzwf
      (by rw [hz0]; exact hb0) (by rw [hz0, hlen, hazero]; simp) hp
  rw [hlen] at hl2 hl3
  simp only [alloc.vec.Vec.new, alloc.vec.Vec.from_val, List.nil_append] at hl1
  have hQ : toNat a / toNat b % 2 ^ (64 * a.limbs.val.length) = toNat a / toNat b :=
    Nat.mod_eq_of_lt (lt_of_le_of_lt (Nat.div_le_self _ _) (limbsToNat_lt _))
  rw [hQ] at hl3
  simp only [bind_eq_ok_iff, alloc.vec.Vec.with_capacity, Result.ok.injEq, Prod.mk.injEq] at h
  obtain ⟨v, hv, n, hn, h1, h2⟩ := h
  subst h1; subst h2
  have hkl : (alloc.vec.Vec.len qrev).val = qrev.val.length := by scalar_tac
  have hrc := rev_copy_from_val qrev qrev.val.length (alloc.vec.Vec.len qrev)
    (alloc.vec.Vec.new Std.U64) v (by omega) (by omega) hv
  rw [hkl, List.take_of_length_le le_rfl] at hrc
  simp only [alloc.vec.Vec.new, alloc.vec.Vec.from_val, List.nil_append] at hrc
  obtain ⟨hnv, hnwf⟩ := norm_refines hn
  refine ⟨?_, hrr, hnwf, hrrw⟩
  rw [hnv, hrc, hl1, hl3]

theorem div_mod_refines {a b q r : ron.nat.Nat} (ha : NatWF a) (hb : NatWF b)
    (h : ron.nat.div_mod a b = ok (q, r)) :
    toNat q = toNat a / toNat b ∧ toNat r = toNat a % toNat b ∧ NatWF q ∧ NatWF r := by
  rw [ron.nat.div_mod] at h
  simp only [bind_eq_ok_iff] at h
  obtain ⟨b1, hb1, h⟩ := h
  rw [ron.nat.is_zero] at hb1
  simp only [Result.ok.injEq] at hb1
  split at h <;> rename_i hbz
  · rw [hbz] at hb1
    have hbn : b.limbs.val = [] := by
      refine List.eq_nil_of_length_eq_zero ?_
      have h0 : alloc.vec.Vec.len b.limbs = 0#usize := by simpa using hb1
      scalar_tac
    have hb0 : toNat b = 0 := by simp [toNat, hbn]
    simp only [bind_eq_ok_iff, Result.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨z, hz, ac, hac, h1, h2⟩ := h
    subst h1; subst h2
    obtain ⟨hz0, hzwf⟩ := zero_refines hz
    obtain ⟨hacl, hacv⟩ := clone_refines hac
    exact ⟨by rw [hz0, hb0]; simp, by rw [hacv, hb0]; simp, hzwf,
      by simp only [NatWF, hacl]; exact ha⟩
  · have hbne : b.limbs.val ≠ [] := by
      intro hc
      apply hbz
      rw [← hb1]
      have hz : alloc.vec.Vec.len b.limbs = 0#usize := by
        have hl0 : b.limbs.val.length = 0 := by rw [hc]; rfl
        scalar_tac
      simp [hz]
    have hb0 : 0 < toNat b := by
      have hge := limbsToNat_ge hb hbne
      have hp : 0 < 2 ^ (64 * (b.limbs.val.length - 1)) := Nat.two_pow_pos _
      simp only [toNat]
      omega
    split at h <;> rename_i hm1
    · exact dm_run_val hb hb0 h
    · -- normalise: both operands shifted left by `s`; the quotient is
      -- unchanged and the remainder comes back scaled by `2^s`
      simp only [bind_eq_ok_iff] at h
      obtain ⟨i2, -, top, -, s, -, an, han, bn, hbn, p, hp, h⟩ := h
      obtain ⟨q', rn⟩ := p
      replace h : (do let n ← ron.nat.shift_right rn s; ok (q', n)) = ok (q, r) := h
      obtain ⟨n, hn, h⟩ := bind_eq_ok_iff.mp h
      simp only [Result.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      obtain ⟨hanv, hanw⟩ := shift_left_refines han
      obtain ⟨hbnv, hbnw⟩ := shift_left_refines hbn
      rw [nat_shiftLeft_eq] at hanv hbnv
      have hpos : 0 < 2 ^ s.val := Nat.two_pow_pos _
      obtain ⟨hqv, hrv, hqw, hrw⟩ :=
        dm_run_val hbnw (by rw [hbnv]; exact Nat.mul_pos hb0 hpos) hp
      obtain ⟨hnv, hnw⟩ := shift_right_refines hn
      refine ⟨?_, ?_, hqw, hnw⟩
      · rw [hqv, hanv, hbnv, Nat.mul_div_mul_right _ _ hpos]
      · rw [hnv, nat_shiftRight_eq, hrv, hanv, hbnv, Nat.mul_mod_mul_right,
          Nat.mul_div_cancel _ hpos]

theorem div_refines {a b c : ron.nat.Nat} (ha : NatWF a) (hb : NatWF b)
    (h : ron.nat.div a b = ok c) : toNat c = toNat a / toNat b ∧ NatWF c := by
  rw [ron.nat.div] at h
  obtain ⟨p, hp, h⟩ := bind_eq_ok_iff.mp h
  obtain ⟨q, r⟩ := p
  replace h : (ok q : Result ron.nat.Nat) = ok c := h
  simp only [Result.ok.injEq] at h
  subst h
  obtain ⟨h1, -, h3, -⟩ := div_mod_refines ha hb hp
  exact ⟨h1, h3⟩

theorem modulo_refines {a b c : ron.nat.Nat} (ha : NatWF a) (hb : NatWF b)
    (h : ron.nat.modulo a b = ok c) : toNat c = toNat a % toNat b ∧ NatWF c := by
  rw [ron.nat.modulo] at h
  obtain ⟨p, hp, h⟩ := bind_eq_ok_iff.mp h
  obtain ⟨q, r⟩ := p
  replace h : (ok r : Result ron.nat.Nat) = ok c := h
  simp only [Result.ok.injEq] at h
  subst h
  obtain ⟨-, h2, -, h4⟩ := div_mod_refines ha hb hp
  exact ⟨h2, h4⟩

theorem gcd_refines : ∀ (N : Nat) (a b c : ron.nat.Nat), toNat a = N → NatWF a → NatWF b →
    ron.nat.gcd a b = ok c → toNat c = Nat.gcd (toNat a) (toNat b) ∧ NatWF c := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ihN =>
    intro a b c hN ha hb h
    rw [ron.nat.gcd] at h
    simp only [bind_eq_ok_iff] at h
    obtain ⟨b1, hb1, h⟩ := h
    rw [ron.nat.is_zero] at hb1
    simp only [Result.ok.injEq] at hb1
    split at h <;> rename_i hbz
    · rw [hbz] at hb1
      have han : a.limbs.val = [] := by
        refine List.eq_nil_of_length_eq_zero ?_
        have h0 : alloc.vec.Vec.len a.limbs = 0#usize := by simpa using hb1
        scalar_tac
      have ha0 : toNat a = 0 := by simp [toNat, han]
      obtain ⟨hcl, hcv⟩ := clone_refines h
      refine ⟨?_, by simp only [NatWF, hcl]; exact hb⟩
      rw [hcv, ha0, Nat.gcd_zero_left]
    · have hane : a.limbs.val ≠ [] := by
        intro hc
        apply hbz
        rw [← hb1]
        have hz : alloc.vec.Vec.len a.limbs = 0#usize := by
          have hl0 : a.limbs.val.length = 0 := by rw [hc]; rfl
          scalar_tac
        simp [hz]
      have ha0 : 0 < toNat a := by
        have hge := limbsToNat_ge ha hane
        have hp : 0 < 2 ^ (64 * (a.limbs.val.length - 1)) := Nat.two_pow_pos _
        simp only [toNat]
        omega
      simp only [bind_eq_ok_iff] at h
      obtain ⟨m, hm, h⟩ := h
      obtain ⟨hmv, hmw⟩ := modulo_refines hb ha hm
      obtain ⟨hcv, hcw⟩ := ihN (toNat m) (by rw [hmv, ← hN]; exact Nat.mod_lt _ ha0)
        m a c rfl hmw ha h
      refine ⟨?_, hcw⟩
      rw [hcv, hmv, ← Nat.gcd_rec]

/-! ## Axiom census

Committed gate (task #5's convention): the representative operations
depend on nothing beyond Lean's three classical axioms — no `sorry`, nothing
from Aeneas's library, nothing from the hand-written `Arc` model. -/

/-- info: 'ConRon.Refine.Nat.add_refines' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms add_refines

/-- info: 'ConRon.Refine.Nat.div_refines' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms div_refines

/-- info: 'ConRon.Refine.Nat.land_refines' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms land_refines

/-- info: 'ConRon.Refine.Nat.mul_refines' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms mul_refines

/-- info: 'ConRon.Refine.Nat.div_mod_refines' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms div_mod_refines

end ConRon.Refine.Nat
