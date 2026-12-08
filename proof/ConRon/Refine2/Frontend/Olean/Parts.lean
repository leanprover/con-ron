/-
# `ConRon.Refine2.Frontend.Olean.Parts` — the files of a module, in `olean/region.rs`

**Task #142, Theorem 2.**  `part_of_bytes` against the twin's `partOfBytes`, the header
validated; `region_single`, `region_of_parts2`/`3` against upstream's `Region.single` and
`Region.ofParts`.  `PartFits` is what `part_of_bytes` leaves true of a part, and from it
`RegionFits`, which the reads' saturating comparisons ask.
-/
import ConRon.Refine2.Frontend.Olean.Version
import ConLeche.Verify.Frontend.Olean.Reads

open Aeneas Aeneas.Std Result
open ConRon.Generated
open frontend.olean.region

attribute [-grind] U32.bv_eq_imp_eq UScalar.val_eq_imp

namespace ConRon.Refine2.Frontend.Olean

open ConLeche.Frontend.Olean (rdU8 rdU64)
open ConRon.Refine.HashMap (uscalar_add_eq uscalar_sub_eq)
open ConRon.Refine2.Lockstep (LSP)
open ConRon.Refine2 (AErrKind absAErrKind)

/-- A file, as upstream's `Part`. -/
def absPart (p : frontend.olean.region.Part) : ConLeche.Frontend.Olean.Part :=
  ⟨absWord p.base, absBytes (alloc.vec.Vec.deref p.bytes), p.flags⟩

/-- What `part_of_bytes` leaves true of a part. -/
structure PartFits (p : frontend.olean.region.Part) : Prop where
  size : p.bytes.val.length < 2 ^ 60
  base : p.base.val + p.bytes.val.length ≤ 2 ^ 64 - 1

theorem deref_val {α : Type} (v : alloc.vec.Vec α) : (alloc.vec.Vec.deref v).val = v.val :=
  Slice.from_val _ _

theorem len_u64 (v : alloc.vec.Vec Std.U8) :
    (UScalar.cast UScalarTy.U64 (alloc.vec.Vec.len v)).val = v.val.length := by
  rw [cast_u64_usize]; simp

theorem header_size_val : (HEADER_SIZE : Std.U64).val = 88 := by unfold HEADER_SIZE; decide

/-- **`root_slot` is `rootSlot`.** -/
theorem root_slot_eq {b : Slice Std.U8} {x : Std.U64} (h : root_slot b = ok x) :
    x.val = ConLeche.Frontend.Olean.rootSlot (absBytes b) := by
  rw [root_slot] at h
  peel h as i, hi
  have e := rd_u8_eq hi
  rw [show (5#u64 : Std.U64).val = 5 by decide] at e
  unfold ConLeche.Frontend.Olean.rootSlot ConLeche.Frontend.Olean.headerSize
  split at h
  · rename_i h4
    have h4' : (rdU8 (absBytes b) 5 == 4) = true := by
      rw [← e, beq_iff_eq, absByte_eq_lit]
      have : i.val = (4#u8 : Std.U8).val := by rw [h4]
      simpa using this
    have := uscalar_add_eq h
    rw [header_size_val] at this
    simp only [h4', ite_true]
    rw [this]; rfl
  · rename_i h4
    have h4' : (rdU8 (absBytes b) 5 == 4) = false := by
      rw [← e, beq_eq_false_iff_ne]
      intro he
      apply h4
      apply UScalar.eq_of_val_eq
      have := absByte_eq_lit.mp he
      simpa using this
    cases Result.ok_injective h
    simp only [h4', Bool.false_eq_true, ite_false]
    exact header_size_val

/-- **`data_start` is `dataStart`.** -/
theorem data_start_eq {b : Slice Std.U8} {x : Std.U64} (h : data_start b = ok x) :
    x.val = ConLeche.Frontend.Olean.dataStart (absBytes b) := by
  rw [data_start] at h
  peel h as i, hi
  have := root_slot_eq hi
  have v := uscalar_add_eq h
  rw [v, this]
  unfold ConLeche.Frontend.Olean.dataStart
  have : (8#u64 : Std.U64).val = 8 := by decide
  rw [this]

/-- **`data_end` is `dataEnd`.** -/
theorem data_end_eq {b : Slice Std.U8} {x : Std.U64} (h : data_end b = ok x) :
    x.val = ConLeche.Frontend.Olean.dataEnd (absBytes b) := by
  rw [data_end] at h
  simp only [lift, bind_ok] at h
  have hn : (UScalar.cast UScalarTy.U64 (Slice.len b)).val = b.val.length := by
    rw [cast_u64_usize]; simp
  peel h as i1, hi1
  have e := rd_u8_eq hi1
  rw [show (5#u64 : Std.U64).val = 5 by decide] at e
  unfold ConLeche.Frontend.Olean.dataEnd
  split at h
  · rename_i h4
    have h4' : (rdU8 (absBytes b) 5 == 4) = true := by
      rw [← e, beq_iff_eq, absByte_eq_lit]
      have : i1.val = (4#u8 : Std.U8).val := by rw [h4]
      simpa using this
    peel h as i2, hi2
    peel h as i3, hi3
    peel h as e2, hee
    have v2 := uscalar_add_eq hi2
    rw [header_size_val, show (8#u64 : Std.U64).val = 8 by decide] at v2
    have e3 := rd_u64_eq hi3
    rw [header_size_val] at e3
    have v4 := sat_add_spec hee
    simp only [h4', ite_true, absBytes_size, ConLeche.Frontend.Olean.headerSize]
    have e3' : i3.val = (rdU64 (absBytes b) 88).toNat := by rw [← e3]; simp
    split at h
    · rename_i hlt
      cases Result.ok_injective h
      have : (UScalar.cast UScalarTy.U64 (Slice.len b)).val < e2.val := hlt
      rw [hn] at this
      show _ = min _ _
      omega
    · rename_i hge
      cases Result.ok_injective h
      have : ¬ (UScalar.cast UScalarTy.U64 (Slice.len b)).val < x.val := hge
      rw [hn] at this
      show _ = min _ _
      have hb := u64_lt i3
      have hb2 := u64_lt (UScalar.cast UScalarTy.U64 (Slice.len b))
      rw [hn] at hb2
      omega
  · rename_i h4
    have h4' : (rdU8 (absBytes b) 5 == 4) = false := by
      rw [← e, beq_eq_false_iff_ne]
      intro he
      apply h4
      apply UScalar.eq_of_val_eq
      have := absByte_eq_lit.mp he
      simpa using this
    cases Result.ok_injective h
    simp only [h4', Bool.false_eq_true, ite_false, absBytes_size]
    exact hn

theorem absRegion_segs_one (bs : Slice Std.U8) (r : frontend.olean.region.Region)
    {s : frontend.olean.region.Seg} (hs : r.segs.val = [s]) :
    (absRegion bs r).segs = #[absSeg s] := by
  simp [absRegion, hs]

theorem dataEnd_le (b : ByteArray) : ConLeche.Frontend.Olean.dataEnd b ≤ b.size := by
  unfold ConLeche.Frontend.Olean.dataEnd
  split <;> omega

/-- **`bytes_seg` is `Part.seg`.** -/
theorem bytes_seg_eq {base : Std.U64} {b : Slice Std.U8} {off : Std.U64} {fl : Bool} {s}
    (h : bytes_seg base b off fl = ok s) :
    absSeg s = ⟨absWord base, off.val, ConLeche.Frontend.Olean.dataStart (absBytes b),
      ConLeche.Frontend.Olean.dataEnd (absBytes b), ConLeche.Frontend.Olean.rdU8 (absBytes b) 5 == 4, fl⟩ ∧
      s.off = off ∧ s.size.val ≤ b.val.length := by
  rw [bytes_seg] at h
  peel h as i, hi
  peel h as i1, hi1
  peel h as i2, hi2
  cases Result.ok_injective h
  have e1 := data_start_eq hi
  have e2 := data_end_eq hi1
  have e3 := rd_u8_eq hi2
  rw [show (5#u64 : Std.U64).val = 5 by decide] at e3
  refine ⟨?_, rfl, ?_⟩
  · simp only [absSeg, e1, e2]
    have : (decide (i2 = 4#u8)) = (ConLeche.Frontend.Olean.rdU8 (absBytes b) 5 == 4) := by
      by_cases h4 : i2 = 4#u8
      · have : (ConLeche.Frontend.Olean.rdU8 (absBytes b) 5 == 4) = true := by
          rw [← e3, beq_iff_eq, absByte_eq_lit]
          have : i2.val = (4#u8 : Std.U8).val := by rw [h4]
          simpa using this
        simp [h4, this]
      · have : (ConLeche.Frontend.Olean.rdU8 (absBytes b) 5 == 4) = false := by
          rw [← e3, beq_eq_false_iff_ne]
          intro he
          apply h4
          apply UScalar.eq_of_val_eq
          have := absByte_eq_lit.mp he
          simpa using this
        simp [h4, this]
    simp only [this]
  · rw [e2]
    have := dataEnd_le (absBytes b)
    simpa using this

/-- **`part_seg` is `Part.seg`.** -/
theorem part_seg_eq {p : frontend.olean.region.Part} {off : Std.U64} {s}
    (h : part_seg p off = ok s) :
    absSeg s = (absPart p).seg off.val ∧ s.off = off ∧ s.size.val ≤ p.bytes.val.length := by
  rw [part_seg] at h
  obtain ⟨e, h2, h3⟩ := bytes_seg_eq h
  rw [deref_val] at h3
  exact ⟨e, h2, h3⟩

/-- **`region_single` is `Region.single`.** -/
theorem region_single_eq {p : frontend.olean.region.Part} {r} (hp : PartFits p)
    (h : region_single p = ok r) :
    absRegion (alloc.vec.Vec.deref p.bytes) r = ConLeche.Frontend.Olean.Region.single (absPart p) ∧
      RegionFits (alloc.vec.Vec.deref p.bytes) r := by
  rw [region_single] at h
  peel h as sg, hsg
  peel h as segs1, hs
  cases Result.ok_injective h
  have hv := ConRon.Refine.vec_push_val hs
  obtain ⟨e, hoff, hsz⟩ := part_seg_eq hsg
  have hsv : segs1.val = [sg] := by
    simpa [alloc.vec.Vec.with_capacity] using hv
  have hps := hp.size
  constructor
  · show (⟨absBytes _, (segs1.val.map absSeg).toArray⟩ : ConLeche.Frontend.Olean.Region) = _
    rw [hsv]
    simp only [List.map_cons, List.map_nil, e, ConLeche.Frontend.Olean.Region.single]
    have : (0#u64 : Std.U64).val = 0 := by decide
    rfl
  · intro s hm
    rw [hsv] at hm
    simp only [List.mem_singleton] at hm
    subst hm
    rw [hoff]
    simp only [deref_val]
    have : (0#u64 : Std.U64).val = 0 := by decide
    omega

/-- A part's module data address. -/
theorem part_module_data_addr_eq {p : frontend.olean.region.Part} {x : Std.U64}
    (h : part_module_data_addr p = ok x) : absWord x = (absPart p).moduleDataAddr := by
  rw [part_module_data_addr] at h
  peel h as y, hy
  have := rd_u64_eq h
  rw [root_slot_eq hy] at this
  exact this

/-- `parts_ordered`, a step of `partsOrdered`. -/
theorem parts_ordered_eq {a b : frontend.olean.region.Part} {o : Bool} (ha : PartFits a)
    (h : parts_ordered a b = ok o) :
    o = decide ((absPart a).base.toNat + (absPart a).bytes.size ≤ (absPart b).base.toNat) := by
  rw [parts_ordered] at h
  simp only [lift, bind_ok] at h
  peel h as x, hx
  cases Result.ok_injective h
  have hv := sat_add_spec hx
  rw [len_u64] at hv
  have hb := ha.base
  have hx' : x.val = a.base.val + a.bytes.val.length := by omega
  simp only [absPart, absWord_toNat, absBytes_size, deref_val, ← hx']
  by_cases hc : x.val ≤ b.base.val
  · have : x ≤ b.base := hc
    simp [this, hc]
  · have : ¬ x ≤ b.base := hc
    simp [this, hc]

/-- `region_push`: the bytes appended and the segment after them. -/
theorem region_push_eq {bytes : alloc.vec.Vec Std.U8} {segs p o}
    (h : region_push bytes segs p = ok o) :
    ∃ sg, part_seg p (UScalar.cast UScalarTy.U64 (alloc.vec.Vec.len bytes)) = ok sg ∧
      o.1.val = bytes.val ++ p.bytes.val ∧ o.2.val = segs.val ++ [sg] := by
  rw [region_push] at h
  simp only [lift, bind_ok] at h
  peel h as b1, hb1
  peel h as s1, hs1
  peel h as segs1, hsegs
  cases Result.ok_injective h
  exact ⟨s1, hs1, by rw [extend_u8_val hb1, deref_val], ConRon.Refine.vec_push_val hsegs⟩

/-- The bytes of a region of parts. -/
theorem absBytes_append {s : Slice Std.U8} {a b : Slice Std.U8} (h : s.val = a.val ++ b.val) :
    absBytes s = absBytes a ++ absBytes b := by
  apply ByteArray.ext
  simp [absBytes, h]

/-- The kinds of the error tails of `part_of_bytes`. -/
theorem err_step {α β : Type} {K : AErrKind} {f : Result β}
    {k : β → Result (core.result.Result α kernel.core_types.CheckError)}
    (hk : ∀ b, LSP (k b) (fun o => ∃ e, o = .Err e ∧ absAErrKind e = some K)) :
    LSP (Std.bind f k) (fun o => ∃ e, o = .Err e ∧ absAErrKind e = some K) :=
  ConRon.Refine2.Lockstep.LSP.bind_eq fun a _ => hk a

theorem err_internal {α : Type} {v} :
    LSP (do let ce ← kernel.core_types.internal v; ok (core.result.Result.Err ce : core.result.Result α _))
      (fun o => ∃ e, o = .Err e ∧ absAErrKind e = some .internal) := by
  intro o h
  simp only [kernel.core_types.internal, bind_ok, Result.ok.injEq] at h
  exact ⟨_, h.symm, rfl⟩

theorem err_notimpl {α : Type} {v} :
    LSP (do let ce ← kernel.core_types.not_implemented v; ok (core.result.Result.Err ce : core.result.Result α _))
      (fun o => ∃ e, o = .Err e ∧ absAErrKind e = some .notImplemented) := by
  intro o h
  simp only [kernel.core_types.not_implemented, bind_ok, Result.ok.injEq] at h
  exact ⟨_, h.symm, rfl⟩

theorem err_native {α : Type} {v} :
    LSP (do let ce ← kernel.core_types.native v; ok (core.result.Result.Err ce : core.result.Result α _))
      (fun o => ∃ e, o = .Err e ∧ absAErrKind e = some .native) := by
  intro o h
  simp only [kernel.core_types.native, bind_ok, Result.ok.injEq] at h
  exact ⟨_, h.symm, rfl⟩

/-- An error tail, of any of the messages `part_of_bytes` builds. -/
macro "err_tail" : tactic => `(tactic| (
  repeat' first
    | exact err_internal
    | exact err_notimpl
    | exact err_native
    | (refine err_step fun _ => ?_)))

theorem part_max_val {x : Std.U64} (h : PART_MAX = ok x) : x.val = 2 ^ 60 := by
  unfold PART_MAX at h
  have := (ConRon.Refine.Nat.ushiftLeftI_val h).2
  rw [this]; decide

theorem toUTF8_olean : ("olean".toUTF8).data = #[111, 108, 101, 97, 110] := by decide

theorem magic_list : ∀ (l : List Std.U8) (h : 5 ≤ l.length),
    ((l.take 5).map absByte).toArray = #[111, 108, 101, 97, 110] ↔
      (l[0]'(by omega)).val = 111 ∧ (l[1]'(by omega)).val = 108 ∧ (l[2]'(by omega)).val = 101 ∧
      (l[3]'(by omega)).val = 97 ∧ (l[4]'(by omega)).val = 110
  | c0 :: c1 :: c2 :: c3 :: c4 :: t, _ => by
    simp only [List.take_succ_cons, List.take_zero, List.map_cons, List.map_nil,
      List.getElem_cons_zero, List.getElem_cons_succ]
    constructor
    · intro he
      have := congrArg Array.toList he
      simp only [List.cons.injEq, absByte_eq_lit, and_true] at this
      exact this
    · rintro ⟨h0, h1, h2, h3, h4⟩
      apply Array.ext'
      simp only [List.cons.injEq, absByte_eq_lit, and_true]
      exact ⟨h0, h1, h2, h3, h4⟩

/-- The magic of the header, on the abstraction. -/
theorem magic_iff {b : Slice Std.U8} (h : 96 ≤ b.val.length) :
    ((absBytes b).extract 0 5 == "olean".toUTF8) = true ↔
      (b.val[0]'(by omega)).val = 111 ∧ (b.val[1]'(by omega)).val = 108 ∧ (b.val[2]'(by omega)).val = 101 ∧
      (b.val[3]'(by omega)).val = 97 ∧ (b.val[4]'(by omega)).val = 110 := by
  show (((absBytes b).extract 0 5).data == ("olean".toUTF8).data) = true ↔ _
  rw [toUTF8_olean, beq_iff_eq, ByteArray.data_extract]
  have e : (absBytes b).data.extract 0 5 = (((b.val.take 5).map absByte)).toArray := by
    apply Array.ext'
    simp [absBytes]
  rw [e]
  exact magic_list _ (by omega)

/-- The twin's `partOfBytes` of a file past the cap. -/
theorem partOfBytes_big {ov : Option String} {path : String} {b : ByteArray} (h : 2 ^ 60 ≤ b.size) :
    ∃ m, Arena.Frontend.Olean.partOfBytes ov path b = .error (.native m) :=
  ⟨_, by unfold Arena.Frontend.Olean.partOfBytes; rw [ite_eq_left h]⟩

/-- The twin's `partOfBytes` under the cap is upstream's `Part.ofBytes`. -/
theorem partOfBytes_small {ov : Option String} {path : String} {b : ByteArray}
    (h : ¬ 2 ^ 60 ≤ b.size) :
    Arena.Frontend.Olean.partOfBytes ov path b =
      match ConLeche.Frontend.Olean.Part.ofBytes ov (Arena.Frontend.Olean.displayPathF path) b with
      | .ok p => .ok p
      | .error e => .error (Arena.Frontend.Olean.toArenaError e) := by
  unfold Arena.Frontend.Olean.partOfBytes; rw [ite_eq_right h]; rfl

/-- The twin's reading of a header's validation: upstream's `headerOk`, its error as the arena's
(`hdrFin`'s match). -/
def hdrE (ov : Option String) (p : String) (B : ByteArray) : Except Arena.CheckError Unit :=
  match ConLeche.Frontend.Olean.headerOk ov p B with
  | .ok _ => .ok ()
  | .error e => .error (Arena.Frontend.Olean.toArenaError e)

/-- A header's validation fails at the kind `K`. -/
def HdrErr (K : AErrKind) (ov : Option String) (p : String) (B : ByteArray) : Prop :=
  ∃ e', ConLeche.Frontend.Olean.headerOk ov p B = .error e' ∧
    ConRon.Refine2.lAErrKind (Arena.Frontend.Olean.toArenaError e') = some K

theorem hdrErr_sim {K : AErrKind} {e : kernel.core_types.CheckError} {ov : Option String} {p : String}
    {B : ByteArray} (h : HdrErr K ov p B) (he : absAErrKind e = some K) :
    ConRon.Refine2.AErrSim e (hdrE ov p B) := by
  obtain ⟨e', h1, h2⟩ := h
  exact ConRon.Refine2.AErrSim.of_kind (le := Arena.Frontend.Olean.toArenaError e')
    (by unfold hdrE; rw [h1]) he h2

section hok
theorem hdrErr_internal {ov : Option String} {p : String} {b : ByteArray}
    (h : ∃ m, ConLeche.Frontend.Olean.headerOk ov p b = .error (.internal m)) :
    HdrErr .internal ov p b := by
  obtain ⟨m, h⟩ := h; exact ⟨_, h, rfl⟩

theorem hdrErr_notImpl {ov : Option String} {p : String} {b : ByteArray}
    (h : ∃ m, ConLeche.Frontend.Olean.headerOk ov p b = .error (.notImplemented m)) :
    HdrErr .notImplemented ov p b := by
  obtain ⟨m, h⟩ := h; exact ⟨_, h, rfl⟩

open ConLeche.Frontend.Olean (headerOk headerSize formatOfVersion)
variable {ov : Option String} {p : String} {b : ByteArray}

theorem hok_short (h : ¬ b.size ≥ headerSize + 8) : HdrErr .internal ov p b := by
  apply hdrErr_internal
  simp only [headerOk, h, ↓reduceIte]
  exact ⟨_, rfl⟩

theorem hok_magic (h0 : b.size ≥ headerSize + 8) (h : ¬ (b.extract 0 5 == "olean".toUTF8) = true) :
    HdrErr .internal ov p b := by
  apply hdrErr_internal
  simp only [headerOk, h0, h, ↓reduceIte]
  exact ⟨_, rfl⟩

theorem hok_ver (h0 : b.size ≥ headerSize + 8) (h1 : (b.extract 0 5 == "olean".toUTF8) = true)
    (h : ¬ (rdU8 b 5 == 2 || rdU8 b 5 == 4) = true) : HdrErr .notImplemented ov p b := by
  apply hdrErr_notImpl
  simp only [headerOk, h0, h1, h, ↓reduceIte]
  exact ⟨_, rfl⟩

theorem hok_ov (h0 : b.size ≥ headerSize + 8) (h1 : (b.extract 0 5 == "olean".toUTF8) = true)
    (h2 : (rdU8 b 5 == 2 || rdU8 b 5 == 4) = true)
    (h : ¬ ov.all (fun v => rdU8 b 5 == formatOfVersion v) = true) : HdrErr .internal ov p b := by
  apply hdrErr_internal
  simp only [headerOk, h0, h1, h2, h, ↓reduceIte]
  exact ⟨_, rfl⟩

theorem hok_gmp (h0 : b.size ≥ headerSize + 8) (h1 : (b.extract 0 5 == "olean".toUTF8) = true)
    (h2 : (rdU8 b 5 == 2 || rdU8 b 5 == 4) = true) (h3 : ov.all (fun v => rdU8 b 5 == formatOfVersion v) = true)
    (h : ¬ (rdU8 b 6 &&& 1 == 1) = true) : HdrErr .notImplemented ov p b := by
  apply hdrErr_notImpl
  simp only [headerOk, h0, h1, h2, h3, h, ↓reduceIte]
  exact ⟨_, rfl⟩

theorem hok_words (h0 : b.size ≥ headerSize + 8) (h1 : (b.extract 0 5 == "olean".toUTF8) = true)
    (h2 : (rdU8 b 5 == 2 || rdU8 b 5 == 4) = true) (h3 : ov.all (fun v => rdU8 b 5 == formatOfVersion v) = true)
    (h4 : (rdU8 b 6 &&& 1 == 1) = true) (h : ¬ (b.size % 8 == 0) = true) : HdrErr .internal ov p b := by
  apply hdrErr_internal
  simp only [headerOk, h0, h1, h2, h3, h4, h, ↓reduceIte]
  exact ⟨_, rfl⟩

theorem hok_base (h0 : b.size ≥ headerSize + 8) (h1 : (b.extract 0 5 == "olean".toUTF8) = true)
    (h2 : (rdU8 b 5 == 2 || rdU8 b 5 == 4) = true) (h3 : ov.all (fun v => rdU8 b 5 == formatOfVersion v) = true)
    (h4 : (rdU8 b 6 &&& 1 == 1) = true) (h5 : (b.size % 8 == 0) = true)
    (h : ¬ (rdU64 b 80 % 8 == 0 && decide ((rdU64 b 80).toNat + b.size < 2 ^ 64)) = true) :
    HdrErr .internal ov p b := by
  apply hdrErr_internal
  simp only [headerOk, h0, h1, h2, h3, h4, h5, h, ↓reduceIte]
  exact ⟨_, rfl⟩

theorem hok_ok (h0 : b.size ≥ headerSize + 8) (h1 : (b.extract 0 5 == "olean".toUTF8) = true)
    (h2 : (rdU8 b 5 == 2 || rdU8 b 5 == 4) = true) (h3 : ov.all (fun v => rdU8 b 5 == formatOfVersion v) = true)
    (h4 : (rdU8 b 6 &&& 1 == 1) = true) (h5 : (b.size % 8 == 0) = true)
    (h : (rdU64 b 80 % 8 == 0 && decide ((rdU64 b 80).toNat + b.size < 2 ^ 64)) = true) :
    headerOk ov p b = .ok () := by
  simp only [headerOk, h0, h1, h2, h3, h4, h5, h, ↓reduceIte]; rfl

end hok

/-- A validated header's file is of fewer than `2 ^ 64 - 1` bytes (a whole number of words,
the base address and the size summing below `2 ^ 64`). -/
theorem headerOk_len_lt {ov : Option String} {p : String} {B : ByteArray}
    (h : ConLeche.Frontend.Olean.headerOk ov p B = .ok ()) : B.size < 2 ^ 64 - 1 := by
  obtain ⟨-, -, -, -, -, c5, c6⟩ := ConLeche.Frontend.Olean.headerOk_checks h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at c6
  have := c6.2
  simp only [beq_iff_eq] at c5
  omega

/-- An error of the twin at the kind of the Rust's. -/
theorem twin_err_of_kind {α : Type} {e : kernel.core_types.CheckError} {K : AErrKind}
    {x : Except Arena.CheckError α} {le : Arena.CheckError} (hx : x = .error le)
    (he : absAErrKind e = some K) (hle : ConRon.Refine2.lAErrKind le = some K) :
    ConRon.Refine2.AErrSim e x :=
  ConRon.Refine2.AErrSim.of_kind hx he hle

theorem slice_index_eq {t : Slice Std.U8} {i : Std.Usize} {x : Std.U8}
    (h : Slice.index_usize t i = ok x) : ∃ hi : i.val < t.val.length, x = t.val[i.val] := by
  unfold Slice.index_usize at h
  rcases hq : t.val[i.val]? with _ | y
  · rw [show t[i]? = t.val[i.val]? from rfl, hq] at h; simp at h
  · rw [show t[i]? = t.val[i.val]? from rfl, hq] at h
    have := Result.ok_injective h
    subst this
    exact ⟨(List.getElem?_eq_some_iff.mp hq).1, ((List.getElem?_eq_some_iff.mp hq).2).symm⟩

theorem absByte_inj' {a b : Std.U8} (h : absByte a = absByte b) : a = b := by
  have := congrArg UInt8.toNat h
  simp only [absByte_toNat] at this
  exact UScalar.eq_of_val_eq this

/- The tail of `header_ok`, after the format version and `--olean-version` are checked: the
word-size bit, the whole number of words, the base address.  It is written out in four places of
the extraction (version 2 or 4, with or without an `ov`); the one proof serves all of them. -/
set_option hygiene false in
local macro "hdr_tail" : tactic => `(tactic| (
  peel h as c6, hc6
  have ec6 : rdU8 B 6 = absByte c6 := hdr hc6
  have eand : (absByte (c6 &&& 1#u8)) = (rdU8 B 6 &&& 1) := by
    apply UInt8.toNat_inj.mp
    rw [ec6, absByte_toNat, UInt8.toNat_and, absByte_toNat]
    rfl
  by_cases hg : ((c6 &&& 1#u8) != 1#u8) = true
  · rw [ite_eq_left hg] at h
    obtain ⟨e, rfl, hk⟩ := (show LSP _ (fun o => ∃ e, o = .Err e ∧ absAErrKind e = some .notImplemented) from by err_tail) o h
    have hn : ¬ (rdU8 B 6 &&& 1 == 1) = true := by
      rw [← eand, beq_iff_eq, absByte_eq_lit]
      intro he; simp only [bne_iff_ne, ne_eq] at hg; exact hg (UScalar.eq_of_val_eq he)
    exact hdrErr_sim (hok_gmp h0B hmag hverk hovk hn) hk
  · rw [ite_eq_right hg] at h
    have hg2 : (rdU8 B 6 &&& 1 == 1) = true := by
      rw [← eand, beq_iff_eq, absByte_eq_lit]
      simp only [bne_iff_ne, ne_eq, not_not] at hg
      rw [hg]; rfl
    peel h as m8, hm8
    have hm8v : m8.val = b.val.length % 8 := by
      rw [ConRon.Refine.CoreK.uscalar_rem_eq (by decide) hm8, hsz]; rfl
    by_cases hw : (m8 != 0#u64) = true
    · rw [ite_eq_left hw] at h
      obtain ⟨e, rfl, hk⟩ := (show LSP _ (fun o => ∃ e, o = .Err e ∧ absAErrKind e = some .internal) from by err_tail) o h
      have hn : ¬ (B.size % 8 == 0) = true := by
        rw [beq_iff_eq, hsize, ← hm8v]
        intro he; simp only [bne_iff_ne, ne_eq] at hw; exact hw (UScalar.eq_of_val_eq (by rw [he]; rfl))
      exact hdrErr_sim (hok_words h0B hmag hverk hovk hg2 hn) hk
    · rw [ite_eq_right hw] at h
      have hw2 : (B.size % 8 == 0) = true := by
        rw [beq_iff_eq, hsize, ← hm8v]
        simp only [bne_iff_ne, ne_eq, not_not] at hw
        rw [hw]; rfl
      peel h as base, hbase
      have ebase : rdU64 B 80 = absWord base := by
        rw [← hB]; exact (rd_u64_eq hbase).symm
      peel h as m10, hm10
      have hm10v : m10.val = base.val % 8 := ConRon.Refine.CoreK.uscalar_rem_eq (by decide) hm10
      have ebb : (rdU64 B 80 % 8 == 0) = decide (base.val % 8 = 0) := by
        rw [ebase]
        by_cases hc : base.val % 8 = 0
        · have : absWord base % 8 = 0 := by
            apply UInt64.toNat_inj.mp; rw [UInt64.toNat_mod, absWord_toNat]; exact hc
          simp [this, hc]
        · have : absWord base % 8 ≠ 0 := by
            intro he; apply hc
            have := congrArg UInt64.toNat he
            rwa [UInt64.toNat_mod, absWord_toNat] at this
          simp [this, hc]
      have hbt := u64_lt base
      have hl64 : b.val.length < 2 ^ 64 := by
        have := u64_lt (UScalar.cast UScalarTy.U64 (Slice.len b)); rwa [hsz] at this
      by_cases h10 : m10 = 0#u64
      · rw [ite_eq_left h10] at h
        have hb8 : base.val % 8 = 0 := by rw [← hm10v, h10]; rfl
        peel h as room, hroom
        have hroomv := uscalar_sub_eq hroom
        rw [u64_max_val, hsz] at hroomv
        by_cases hle : base ≤ room
        · rw [ite_eq_left hle] at h
          cases Result.ok_injective h
          have hle' : base.val ≤ room.val := hle
          have hsum : base.val + b.val.length < 2 ^ 64 := by omega
          have hOk : (rdU64 B 80 % 8 == 0 && decide ((rdU64 B 80).toNat + B.size < 2 ^ 64)) = true := by
            rw [ebb, ebase, absWord_toNat, hsize]
            simp only [Bool.and_eq_true, decide_eq_true_eq]
            exact ⟨hb8, hsum⟩
          exact hok_ok h0B hmag hverk hovk hg2 hw2 hOk
        · rw [ite_eq_right hle] at h
          obtain ⟨e, rfl, hk⟩ := (show LSP _ (fun o => ∃ e, o = .Err e ∧ absAErrKind e = some .internal) from by err_tail) o h
          have hle' : ¬ base.val ≤ room.val := hle
          have hn : ¬ (rdU64 B 80 % 8 == 0 && decide ((rdU64 B 80).toNat + B.size < 2 ^ 64)) = true := by
            rw [ebb, ebase, absWord_toNat, hsize]
            simp only [Bool.and_eq_true, decide_eq_true_eq]
            omega
          exact hdrErr_sim (hok_base h0B hmag hverk hovk hg2 hw2 hn) hk
      · rw [ite_eq_right h10] at h
        obtain ⟨e, rfl, hk⟩ := (show LSP _ (fun o => ∃ e, o = .Err e ∧ absAErrKind e = some .internal) from by err_tail) o h
        have hb8 : base.val % 8 ≠ 0 := by
          intro he; apply h10; apply UScalar.eq_of_val_eq; rw [hm10v, he]; rfl
        have hn : ¬ (rdU64 B 80 % 8 == 0 && decide ((rdU64 B 80).toNat + B.size < 2 ^ 64)) = true := by
          rw [ebb]; simp [hb8]
        exact hdrErr_sim (hok_base h0B hmag hverk hovk hg2 hw2 hn) hk))

/-- **`header_ok` is upstream's `headerOk`**, the path rendered by `p`: the same errors, up to the
message. -/
theorem header_ok_eq {ov : Option (alloc.vec.Vec Std.U32)} {path : alloc.vec.Vec Std.U32}
    {b : Slice Std.U8} {o} (p : String) (h : header_ok ov path b = ok o) :
    match o with
    | .Ok _ => ConLeche.Frontend.Olean.headerOk (ov.map ConRon.Refine.absString) p (absBytes b) = .ok ()
    | .Err e => ConRon.Refine2.AErrSim e (hdrE (ov.map ConRon.Refine.absString) p (absBytes b)) := by
  delta header_ok at h
  simp only [lift, bind_ok] at h
  have hsz : (UScalar.cast UScalarTy.U64 (Slice.len b)).val = b.val.length := by
    rw [cast_u64_usize]; simp
  have hsize : (absBytes b).size = b.val.length := absBytes_size b
  peel h as i1, hi1
  have hi1v : i1.val = 96 := by
    have := uscalar_add_eq hi1
    rw [header_size_val, show (8#u64 : Std.U64).val = 8 by decide] at this
    omega
  generalize hB : absBytes b = B at *
  by_cases hshort : UScalar.cast UScalarTy.U64 (Slice.len b) < i1
  · rw [ite_eq_left hshort] at h
    obtain ⟨e, rfl, hk⟩ := (show LSP _ (fun o => ∃ e, o = .Err e ∧ absAErrKind e = some .internal) from by err_tail) o h
    have : ¬ B.size ≥ ConLeche.Frontend.Olean.headerSize + 8 := by
      have : (UScalar.cast UScalarTy.U64 (Slice.len b)).val < i1.val := hshort
      show ¬ B.size ≥ 88 + 8
      omega
    exact hdrErr_sim (hok_short this) hk
  rw [ite_eq_right hshort] at h
  have hlong' : 96 ≤ b.val.length := by
    have : ¬ (UScalar.cast UScalarTy.U64 (Slice.len b)).val < i1.val := hshort
    omega
  have h0B : B.size ≥ ConLeche.Frontend.Olean.headerSize + 8 := by
    show B.size ≥ 88 + 8
    omega
  have hslice : 96 ≤ b.val.length := hlong'
  have hmag := magic_iff (b := b) hslice
  rw [hB] at hmag
  have bad_end : ∀ {e : kernel.core_types.CheckError},
      (¬ (B.extract 0 5 == "olean".toUTF8) = true) → absAErrKind e = some .internal →
      ConRon.Refine2.AErrSim e (hdrE (ov.map ConRon.Refine.absString) p B) := fun hn hk =>
    hdrErr_sim (hok_magic h0B hn) hk
  peel h as c0, hc0
  obtain ⟨z0, rfl⟩ := slice_index_eq hc0
  by_cases e0 : b.val[(0#usize : Std.Usize).val] = 111#u8
  swap
  · rw [ite_eq_right e0] at h
    obtain ⟨e, rfl, hk⟩ := (show LSP _ (fun o => ∃ e, o = .Err e ∧ absAErrKind e = some .internal) from by err_tail) o h
    exact bad_end (fun hm => e0 (UScalar.eq_of_val_eq (hmag.mp hm).1)) hk
  rw [ite_eq_left e0] at h
  peel h as c1, hc1
  obtain ⟨z1, rfl⟩ := slice_index_eq hc1
  by_cases e1 : b.val[(1#usize : Std.Usize).val] = 108#u8
  swap
  · rw [ite_eq_right e1] at h
    obtain ⟨e, rfl, hk⟩ := (show LSP _ (fun o => ∃ e, o = .Err e ∧ absAErrKind e = some .internal) from by err_tail) o h
    exact bad_end (fun hm => e1 (UScalar.eq_of_val_eq (hmag.mp hm).2.1)) hk
  rw [ite_eq_left e1] at h
  peel h as c2, hc2
  obtain ⟨z2, rfl⟩ := slice_index_eq hc2
  by_cases e2 : b.val[(2#usize : Std.Usize).val] = 101#u8
  swap
  · rw [ite_eq_right e2] at h
    obtain ⟨e, rfl, hk⟩ := (show LSP _ (fun o => ∃ e, o = .Err e ∧ absAErrKind e = some .internal) from by err_tail) o h
    exact bad_end (fun hm => e2 (UScalar.eq_of_val_eq (hmag.mp hm).2.2.1)) hk
  rw [ite_eq_left e2] at h
  peel h as c3, hc3
  obtain ⟨z3, rfl⟩ := slice_index_eq hc3
  by_cases e3 : b.val[(3#usize : Std.Usize).val] = 97#u8
  swap
  · rw [ite_eq_right e3] at h
    obtain ⟨e, rfl, hk⟩ := (show LSP _ (fun o => ∃ e, o = .Err e ∧ absAErrKind e = some .internal) from by err_tail) o h
    exact bad_end (fun hm => e3 (UScalar.eq_of_val_eq (hmag.mp hm).2.2.2.1)) hk
  rw [ite_eq_left e3] at h
  peel h as c4, hc4
  obtain ⟨z4, rfl⟩ := slice_index_eq hc4
  by_cases e4 : b.val[(4#usize : Std.Usize).val] = 110#u8
  swap
  · rw [ite_eq_right e4] at h
    obtain ⟨e, rfl, hk⟩ := (show LSP _ (fun o => ∃ e, o = .Err e ∧ absAErrKind e = some .internal) from by err_tail) o h
    exact bad_end (fun hm => e4 (UScalar.eq_of_val_eq (hmag.mp hm).2.2.2.2)) hk
  rw [ite_eq_left e4] at h
  have hmag' : (B.extract 0 5 == "olean".toUTF8) = true := hmag.mpr
    ⟨by rw [show (b.val[0]'(by omega)) = 111#u8 from e0]; rfl,
     by rw [show (b.val[1]'(by omega)) = 108#u8 from e1]; rfl,
     by rw [show (b.val[2]'(by omega)) = 101#u8 from e2]; rfl,
     by rw [show (b.val[3]'(by omega)) = 97#u8 from e3]; rfl,
     by rw [show (b.val[4]'(by omega)) = 110#u8 from e4]; rfl⟩
  clear hmag
  have hmag := hmag'
  have hdr : ∀ {i x}, rd_u8 b i = ok x → rdU8 B i.val = absByte x := by
    intro i x hx; rw [← hB]; exact (rd_u8_eq hx).symm
  peel h as ver, hver
  have ev : rdU8 B 5 = absByte ver := hdr hver
  have hv2iff : (rdU8 B 5 == 2) = true ↔ ver = 2#u8 := by
    rw [ev, beq_iff_eq, absByte_eq_lit]
    constructor
    · intro he; exact UScalar.eq_of_val_eq (by simpa using he)
    · intro he; rw [he]; rfl
  have hv4iff : (rdU8 B 5 == 4) = true ↔ ver = 4#u8 := by
    rw [ev, beq_iff_eq, absByte_eq_lit]
    constructor
    · intro he; exact UScalar.eq_of_val_eq (by simpa using he)
    · intro he; rw [he]; rfl
  have hfmt : ∀ {v : alloc.vec.Vec Std.U32} {f : Std.U8}, format_of_version v = ok f →
      ((rdU8 B 5 == ConLeche.Frontend.Olean.formatOfVersion (ConRon.Refine.absString v)) = true ↔ ver = f) := by
    intro v f hf
    have := format_of_version_eq hf
    rw [ev, beq_iff_eq, absStr_eq, ← this]
    constructor
    · intro he; exact absByte_inj' he
    · intro he; rw [he]
  by_cases hv2 : (ver != 2#u8) = true
  · rw [ite_eq_left hv2] at h
    by_cases hv4 : (ver != 4#u8) = true
    · rw [ite_eq_left hv4] at h
      obtain ⟨e, rfl, hk⟩ := (show LSP _ (fun o => ∃ e, o = .Err e ∧ absAErrKind e = some .notImplemented) from by err_tail) o h
      have hn : ¬ (rdU8 B 5 == 2 || rdU8 B 5 == 4) = true := by
        simp only [Bool.or_eq_true, hv2iff, hv4iff, not_or]
        simp only [bne_iff_ne, ne_eq] at hv2 hv4
        exact ⟨hv2, hv4⟩
      exact hdrErr_sim (hok_ver h0B hmag hn) hk
    · rw [ite_eq_right hv4] at h
      have hverk : (rdU8 B 5 == 2 || rdU8 B 5 == 4) = true := by
        simp only [Bool.or_eq_true, hv2iff, hv4iff]
        right; exact UScalar.eq_of_val_eq (by simpa using hv4)
      cases ov with
      | none =>
        have hovk : ((none : Option (alloc.vec.Vec Std.U32)).map ConRon.Refine.absString).all
            (fun v => rdU8 B 5 == ConLeche.Frontend.Olean.formatOfVersion v) = true := rfl
        dsimp only at h
        hdr_tail
      | some v =>
        dsimp only at h
        peel h as f, hf
        have hff := hfmt hf
        by_cases hfv : (ver != f) = true
        · rw [ite_eq_left hfv] at h
          obtain ⟨e, rfl, hk⟩ := (show LSP _ (fun o => ∃ e, o = .Err e ∧ absAErrKind e = some .internal) from by err_tail) o h
          have hn : ¬ ((some v).map ConRon.Refine.absString).all
              (fun v => rdU8 B 5 == ConLeche.Frontend.Olean.formatOfVersion v) = true := by
            simp only [Option.map_some, Option.all_some]
            rw [hff]
            intro he; subst he; simp at hfv
          exact hdrErr_sim (hok_ov h0B hmag hverk hn) hk
        · rw [ite_eq_right hfv] at h
          have hovk : ((some v).map ConRon.Refine.absString).all
              (fun v => rdU8 B 5 == ConLeche.Frontend.Olean.formatOfVersion v) = true := by
            simp only [Option.map_some, Option.all_some]
            rw [hff]
            exact UScalar.eq_of_val_eq (by simpa using hfv)
          hdr_tail
  · rw [ite_eq_right hv2] at h
    have hverk : (rdU8 B 5 == 2 || rdU8 B 5 == 4) = true := by
      simp only [Bool.or_eq_true, hv2iff, hv4iff]
      left; exact UScalar.eq_of_val_eq (by simpa using hv2)
    cases ov with
    | none =>
      have hovk : ((none : Option (alloc.vec.Vec Std.U32)).map ConRon.Refine.absString).all
          (fun v => rdU8 B 5 == ConLeche.Frontend.Olean.formatOfVersion v) = true := rfl
      dsimp only at h
      hdr_tail
    | some v =>
      dsimp only at h
      peel h as f, hf
      have hff := hfmt hf
      by_cases hfv : (ver != f) = true
      · rw [ite_eq_left hfv] at h
        obtain ⟨e, rfl, hk⟩ := (show LSP _ (fun o => ∃ e, o = .Err e ∧ absAErrKind e = some .internal) from by err_tail) o h
        have hn : ¬ ((some v).map ConRon.Refine.absString).all
            (fun v => rdU8 B 5 == ConLeche.Frontend.Olean.formatOfVersion v) = true := by
          simp only [Option.map_some, Option.all_some]
          rw [hff]
          intro he; subst he; simp at hfv
        exact hdrErr_sim (hok_ov h0B hmag hverk hn) hk
      · rw [ite_eq_right hfv] at h
        have hovk : ((some v).map ConRon.Refine.absString).all
            (fun v => rdU8 B 5 == ConLeche.Frontend.Olean.formatOfVersion v) = true := by
          simp only [Option.map_some, Option.all_some]
          rw [hff]
          exact UScalar.eq_of_val_eq (by simpa using hfv)
        hdr_tail

section ofBytes
open ConLeche.Frontend.Olean
variable {ov : Option String} {p : String} {B : ByteArray}

theorem ofBytes_hdr_err {e} (hq : headerOk ov p B = .error e) : Part.ofBytes ov p B = .error e := by
  unfold Part.ofBytes; rw [hq]; rfl

theorem ofBytes_size_err (hh : headerOk ov p B = .ok ()) (h4 : (rdU8 B 5 == 4) = true)
    (hn : ¬ (ConLeche.Frontend.Olean.dataEnd B + 8 == B.size) = true) : ∃ m, Part.ofBytes ov p B = .error (.internal m) := by
  unfold Part.ofBytes; rw [hh]
  simp only [h4, hn, ↓reduceIte]
  exact ⟨_, rfl⟩

theorem ofBytes_clos_err (hh : headerOk ov p B = .ok ()) (h4 : (rdU8 B 5 == 4) = true)
    (hs : (ConLeche.Frontend.Olean.dataEnd B + 8 == B.size) = true) (hn : ¬ (rdU64 B (B.size - 8) == 0) = true) :
    ∃ m, Part.ofBytes ov p B = .error (.internal m) := by
  unfold Part.ofBytes; rw [hh]
  simp only [h4, hs, hn, ↓reduceIte]
  exact ⟨_, rfl⟩

theorem ofBytes_ok4 (hh : headerOk ov p B = .ok ()) (h4 : (rdU8 B 5 == 4) = true)
    (hs : (ConLeche.Frontend.Olean.dataEnd B + 8 == B.size) = true) (hz : (rdU64 B (B.size - 8) == 0) = true) :
    Part.ofBytes ov p B = .ok ⟨rdU64 B 80, B, flagsLayout (rdU8 B 5) (ov.getD (headerVersion B))⟩ := by
  unfold Part.ofBytes; rw [hh]
  simp only [h4, hs, hz, ↓reduceIte]
  rfl

theorem ofBytes_ok2 (hh : headerOk ov p B = .ok ()) (h4 : ¬ (rdU8 B 5 == 4) = true) :
    Part.ofBytes ov p B = .ok ⟨rdU64 B 80, B, flagsLayout (rdU8 B 5) (ov.getD (headerVersion B))⟩ := by
  unfold Part.ofBytes; rw [hh]
  simp only [h4]
  rfl

end ofBytes

set_option hygiene false in
local macro "pob_fin" : tactic => `(tactic| (
  cases ov with
  | none =>
    peel h as flg, hflg
    peel hflg as vh, hvh
    peel h as i6, hi6
    cases Result.ok_injective h
    have e1 := header_version_eq hvh
    rw [hB] at e1
    have e2 := flags_layout_eq hflg
    have e3 := rd_u64_eq hi6
    rw [show (80#u64 : Std.U64).val = 80 by decide, hB] at e3
    refine ⟨?_, rfl, ⟨hbs', hbase i6 e3⟩⟩
    rw [hrw, hofb]
    subst e2
    simp only [absPart, Option.map_none, Option.getD_none]
    rw [hB, ← ev', e3, ← e1]
    rfl
  | some vv =>
    peel h as flg, hflg
    dsimp only at hflg
    peel h as i6, hi6
    cases Result.ok_injective h
    have e2 := flags_layout_eq hflg
    have e3 := rd_u64_eq hi6
    rw [show (80#u64 : Std.U64).val = 80 by decide, hB] at e3
    refine ⟨?_, rfl, ⟨hbs', hbase i6 e3⟩⟩
    rw [hrw, hofb]
    subst e2
    simp only [absPart, Option.map_some, Option.getD_some]
    rw [hB, ← ev', e3]
    rfl))

/-- **`part_of_bytes` is the twin's `partOfBytes`**, whatever the path: a message is not
compared. -/
theorem part_of_bytes_eq {ov : Option (alloc.vec.Vec Std.U32)} {path : alloc.vec.Vec Std.U32}
    {b : alloc.vec.Vec Std.U8} {o} (path' : String) (h : part_of_bytes ov path b = ok o) :
    match o with
    | .Ok p => Arena.Frontend.Olean.partOfBytes (ov.map ConRon.Refine.absString) path'
          (absBytes (alloc.vec.Vec.deref b)) = .ok (absPart p) ∧ p.bytes = b ∧ PartFits p
    | .Err e => ConRon.Refine2.AErrSim e (Arena.Frontend.Olean.partOfBytes (ov.map ConRon.Refine.absString)
          path' (absBytes (alloc.vec.Vec.deref b))) := by
  delta part_of_bytes at h
  dsimp only at h
  obtain ⟨size, hsize0, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
  cases Result.ok_injective (show ok _ = ok size from hsize0)
  peel h as mx, hmx
  have hmxv := part_max_val hmx
  have hsz := len_u64 b
  have hsize : (absBytes (alloc.vec.Vec.deref b)).size = b.val.length := by
    rw [absBytes_size, deref_val]
  generalize hB : absBytes (alloc.vec.Vec.deref b) = B at *
  by_cases hbig : mx ≤ UScalar.cast UScalarTy.U64 (alloc.vec.Vec.len b)
  · rw [ite_eq_left hbig] at h
    have hbig' : 2 ^ 60 ≤ b.val.length := by
      have : mx.val ≤ (UScalar.cast UScalarTy.U64 (alloc.vec.Vec.len b)).val := hbig
      omega
    obtain ⟨e, rfl, hk⟩ := (show LSP _ (fun o => ∃ e, o = .Err e ∧ absAErrKind e = some .native) from by err_tail) o h
    obtain ⟨m, hm⟩ := partOfBytes_big (ov := ov.map ConRon.Refine.absString) (path := path') (b := B) (by omega)
    exact twin_err_of_kind hm hk rfl
  rw [ite_eq_right hbig] at h
  have hbs' : b.val.length < 2 ^ 60 := by
    have : ¬ mx.val ≤ (UScalar.cast UScalarTy.U64 (alloc.vec.Vec.len b)).val := hbig
    omega
  have hbs : ¬ 2 ^ 60 ≤ B.size := by omega
  have hrw := partOfBytes_small (ov := ov.map ConRon.Refine.absString) (path := path') hbs
  peel h as r, hr
  have hh := header_ok_eq (ov := ov) (path := path) (Arena.Frontend.Olean.displayPathF path') hr
  rw [hB] at hh
  cases r with
  | Err e =>
    cases Result.ok_injective h
    rw [hrw]
    refine ConRon.Refine2.AErrSim.trans hh (fun le hx => ?_)
    unfold hdrE at hx
    cases hq : ConLeche.Frontend.Olean.headerOk (ov.map ConRon.Refine.absString)
        (Arena.Frontend.Olean.displayPathF path') B with
    | ok u => rw [hq] at hx; cases hx
    | error e' =>
      rw [hq] at hx
      cases hx
      rw [ofBytes_hdr_err hq]
  | Ok u =>
    dsimp only at hh
    obtain ⟨c0, c1, c2, c3, c4, c5, c6⟩ := ConLeche.Frontend.Olean.headerOk_checks hh
    have hbase : ∀ i6 : Std.U64, absWord i6 = rdU64 B 80 → i6.val + b.val.length ≤ 2 ^ 64 - 1 := by
      intro i6 he
      have := c6
      simp only [Bool.and_eq_true, decide_eq_true_eq] at this
      have e1 : (rdU64 B 80).toNat = i6.val := by rw [← he, absWord_toNat]
      omega
    peel h as ver, hver
    have ev : rdU8 B 5 = absByte ver := by
      rw [← hB]; have := rd_u8_eq hver
      rw [show (5#u64 : Std.U64).val = 5 by decide] at this
      exact this.symm
    have ev' : absByte ver = rdU8 B 5 := ev.symm
    by_cases h4 : ver = 4#u8
    · rw [ite_eq_left h4] at h
      have h4' : (rdU8 B 5 == 4) = true := by
        rw [ev, beq_iff_eq, absByte_eq_lit]; rw [h4]; rfl
      peel h as i2, hi2
      peel h as i3, hi3
      have ee2 := data_end_eq hi2
      have vv3 := uscalar_add_eq hi3
      rw [show (8#u64 : Std.U64).val = 8 by decide] at vv3
      rw [hB] at ee2
      by_cases hne : (i3 != UScalar.cast UScalarTy.U64 (alloc.vec.Vec.len b)) = true
      · rw [ite_eq_left hne] at h
        obtain ⟨e, rfl, hk⟩ := (show LSP _ (fun o => ∃ e, o = .Err e ∧ absAErrKind e = some .internal) from by err_tail) o h
        have hn : ¬ (ConLeche.Frontend.Olean.dataEnd B + 8 == B.size) = true := by
          rw [beq_iff_eq]
          intro he
          simp only [bne_iff_ne, ne_eq] at hne
          apply hne
          apply UScalar.eq_of_val_eq
          rw [vv3, hsz, ee2]; omega
        obtain ⟨m, hm⟩ := ofBytes_size_err hh h4' hn
        rw [hrw, hm]
        exact twin_err_of_kind rfl hk rfl
      · rw [ite_eq_right hne] at h
        have hs : (ConLeche.Frontend.Olean.dataEnd B + 8 == B.size) = true := by
          rw [beq_iff_eq]
          simp only [bne_iff_ne, ne_eq, not_not] at hne
          have := congrArg UScalar.val hne
          rw [vv3, hsz] at this
          omega
        peel h as i4, hi4
        peel h as i5, hi5
        have vi4 := uscalar_sub_eq hi4
        rw [hsz, show (8#u64 : Std.U64).val = 8 by decide] at vi4
        have e5 := rd_u64_eq hi5
        rw [vi4, ← hsize, hB] at e5
        by_cases hz : (i5 != 0#u64) = true
        · rw [ite_eq_left hz] at h
          obtain ⟨e, rfl, hk⟩ := (show LSP _ (fun o => ∃ e, o = .Err e ∧ absAErrKind e = some .internal) from by err_tail) o h
          have hn : ¬ (rdU64 B (B.size - 8) == 0) = true := by
            rw [beq_iff_eq, ← e5]
            intro he
            simp only [bne_iff_ne, ne_eq] at hz
            apply hz
            apply UScalar.eq_of_val_eq
            have := congrArg UInt64.toNat he
            rw [absWord_toNat] at this
            simpa using this
          obtain ⟨m, hm⟩ := ofBytes_clos_err hh h4' hs hn
          rw [hrw, hm]
          exact twin_err_of_kind rfl hk rfl
        · rw [ite_eq_right hz] at h
          have hz' : (rdU64 B (B.size - 8) == 0) = true := by
            rw [beq_iff_eq, ← e5]
            simp only [bne_iff_ne, ne_eq, not_not] at hz
            rw [hz]; rfl
          have hofb := ofBytes_ok4 hh h4' hs hz'
          pob_fin
    · rw [ite_eq_right h4] at h
      have h4' : ¬ (rdU8 B 5 == 4) = true := by
        rw [ev, beq_iff_eq, absByte_eq_lit]
        intro he; apply h4; exact UScalar.eq_of_val_eq (by simpa using he)
      have hofb := ofBytes_ok2 hh h4'
      pob_fin

/-- `Region.ofParts` of two files. -/
theorem ofParts2 (a b : ConLeche.Frontend.Olean.Part) :
    ConLeche.Frontend.Olean.Region.ofParts #[a, b] =
      if decide (a.base.toNat + a.bytes.size ≤ b.base.toNat) = true then
        .ok ⟨(ByteArray.emptyWithCapacity (a.bytes.size + b.bytes.size) ++ a.bytes) ++ b.bytes,
          #[a.seg (ByteArray.emptyWithCapacity (a.bytes.size + b.bytes.size)).size,
            b.seg (ByteArray.emptyWithCapacity (a.bytes.size + b.bytes.size) ++ a.bytes).size]⟩
      else .error (.internal "the .olean files of a module overlap") := by
  by_cases h : decide (a.base.toNat + a.bytes.size ≤ b.base.toNat) = true
  · simp only [ConLeche.Frontend.Olean.Region.ofParts, ConLeche.Frontend.Olean.partsOrdered, h]
    simp [Nat.add_comm]
    rfl
  · simp only [ConLeche.Frontend.Olean.Region.ofParts, ConLeche.Frontend.Olean.partsOrdered, h]
    simp
    rfl

/-- `Region.ofParts` of three files. -/
theorem ofParts3 (a b c : ConLeche.Frontend.Olean.Part) :
    ConLeche.Frontend.Olean.Region.ofParts #[a, b, c] =
      if (decide (a.base.toNat + a.bytes.size ≤ b.base.toNat) &&
          decide (b.base.toNat + b.bytes.size ≤ c.base.toNat)) = true then
        .ok ⟨(ByteArray.emptyWithCapacity (a.bytes.size + b.bytes.size + c.bytes.size) ++ a.bytes) ++ b.bytes ++ c.bytes,
          #[a.seg (ByteArray.emptyWithCapacity (a.bytes.size + b.bytes.size + c.bytes.size)).size,
            b.seg (ByteArray.emptyWithCapacity (a.bytes.size + b.bytes.size + c.bytes.size) ++ a.bytes).size,
            c.seg ((ByteArray.emptyWithCapacity (a.bytes.size + b.bytes.size + c.bytes.size) ++ a.bytes) ++ b.bytes).size]⟩
      else .error (.internal "the .olean files of a module overlap") := by
  by_cases h : (decide (a.base.toNat + a.bytes.size ≤ b.base.toNat) &&
      decide (b.base.toNat + b.bytes.size ≤ c.base.toNat)) = true
  · simp only [ConLeche.Frontend.Olean.Region.ofParts, ConLeche.Frontend.Olean.partsOrdered, Bool.and_true, h]
    simp [Nat.add_comm, Nat.add_left_comm]
    rfl
  · simp only [ConLeche.Frontend.Olean.Region.ofParts, ConLeche.Frontend.Olean.partsOrdered, Bool.and_true, h]
    simp
    rfl

theorem absPart_bytes_size (p : frontend.olean.region.Part) :
    (absPart p).bytes.size = p.bytes.val.length := by
  simp only [absPart]; rw [absBytes_size, deref_val]

theorem absBytes_size' (s : alloc.vec.Vec Std.U8) :
    (absBytes (alloc.vec.Vec.deref s)).size = s.val.length := by
  rw [absBytes_size, deref_val]

theorem emptyCap_append (n : Nat) (x : ByteArray) : ByteArray.emptyWithCapacity n ++ x = x := by
  apply ByteArray.ext
  simp only [ByteArray.data_append]
  show #[] ++ x.data = x.data
  simp

/-- The bytes of two parts. -/
theorem join_bytes {x a b : alloc.vec.Vec Std.U8} (h : x.val = a.val ++ b.val) :
    absBytes (alloc.vec.Vec.deref x) = absBytes (alloc.vec.Vec.deref a) ++ absBytes (alloc.vec.Vec.deref b) :=
  absBytes_append (by simp only [deref_val]; exact h)

/-- **`region_of_parts2` is `Region.ofParts`**, at two files. -/
theorem region_of_parts2_eq {a b : frontend.olean.region.Part} {o} (ha : PartFits a) (hb : PartFits b)
    (h : region_of_parts2 a b = ok o) :
    match (generalizing := false) o with
    | .Ok buf => ConLeche.Frontend.Olean.Region.ofParts #[absPart a, absPart b] =
        .ok (absRegion (alloc.vec.Vec.deref buf.bytes) buf.region) ∧
        RegionFits (alloc.vec.Vec.deref buf.bytes) buf.region
    | .Err e => absAErrKind e = some .internal ∧
        ∃ m, ConLeche.Frontend.Olean.Region.ofParts #[absPart a, absPart b] = .error (.internal m) := by
  rw [region_of_parts2] at h
  peel h as ord, hord
  have eo := parts_ordered_eq ha hord
  rw [ofParts2, ← eo]
  by_cases ho : ord = true
  · rw [ite_eq_left ho] at h ⊢
    dsimp only at h
    peel h as i2, hi2
    peel h as p1, hp1
    obtain ⟨bytes, segs⟩ := p1
    peel h as p2, hp2
    obtain ⟨bytes1, segs1⟩ := p2
    cases Result.ok_injective h
    obtain ⟨sa, hsa, v1, s1⟩ := region_push_eq hp1
    obtain ⟨sb, hsb, v2, s2⟩ := region_push_eq hp2
    obtain ⟨ea, hoffa, hsza⟩ := part_seg_eq hsa
    obtain ⟨eb, hoffb, hszb⟩ := part_seg_eq hsb
    have hnew : (alloc.vec.Vec.with_capacity Std.U8 i2).val = [] := rfl
    have hnewS : (alloc.vec.Vec.with_capacity frontend.olean.region.Seg 2#usize).val = [] := rfl
    simp only [hnew, hnewS, List.nil_append] at v1 s1
    have hla := len_u64 a.bytes
    have hlb := len_u64 b.bytes
    have hl0 : (UScalar.cast UScalarTy.U64 (alloc.vec.Vec.len (alloc.vec.Vec.with_capacity Std.U8 i2))).val = 0 := by
      rw [len_u64, hnew]; rfl
    have hl1 : (UScalar.cast UScalarTy.U64 (alloc.vec.Vec.len bytes)).val = a.bytes.val.length := by
      rw [len_u64, v1]
    have es : segs1.val = _ := s2
    rw [s1] at es
    rw [hl0] at ea
    rw [hl1] at eb
    have hA := ha.size
    have hB := hb.size
    refine ⟨?_, ?_⟩
    · simp only [emptyCap_append, (show ∀ n, (ByteArray.emptyWithCapacity n).size = 0 from fun _ => rfl),
        absPart_bytes_size, absRegion, es, List.map_cons, List.map_nil, ea, eb,
        List.cons_append, List.nil_append]
      congr 2
      exact (join_bytes (x := bytes1) (a := a.bytes) (b := b.bytes)
        (by rw [show bytes1.val = _ from v2, v1])).symm
    · intro s hm
      rw [es] at hm
      have hxl : bytes1.val.length = a.bytes.val.length + b.bytes.val.length := by
        rw [v2, v1]; simp
      simp only [deref_val, hxl]
      simp only [List.singleton_append, List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl
      · rw [hoffa, hl0]; omega
      · rw [hoffb, hl1]; omega
  · rw [ite_eq_right ho] at h ⊢
    peel h as s, -
    peel h as v, -
    peel h as ce, hce
    cases Result.ok_injective h
    rw [kernel.core_types.internal] at hce
    cases Result.ok_injective hce
    exact ⟨rfl, _, rfl⟩

/-- **`region_of_parts3` is `Region.ofParts`**, at all three files. -/
theorem region_of_parts3_eq {a b c : frontend.olean.region.Part} {o} (ha : PartFits a) (hb : PartFits b)
    (hc : PartFits c) (h : region_of_parts3 a b c = ok o) :
    match (generalizing := false) o with
    | .Ok buf => ConLeche.Frontend.Olean.Region.ofParts #[absPart a, absPart b, absPart c] =
        .ok (absRegion (alloc.vec.Vec.deref buf.bytes) buf.region) ∧
        RegionFits (alloc.vec.Vec.deref buf.bytes) buf.region
    | .Err e => absAErrKind e = some .internal ∧
        ∃ m, ConLeche.Frontend.Olean.Region.ofParts #[absPart a, absPart b, absPart c] = .error (.internal m) := by
  rw [region_of_parts3] at h
  peel h as ord, hord
  have eo := parts_ordered_eq ha hord
  rw [ofParts3, ← eo]
  by_cases ho : ord = true
  · rw [ite_eq_left ho] at h
    peel h as ord2, hord2
    have eo2 := parts_ordered_eq hb hord2
    rw [← eo2, ho, Bool.true_and]
    by_cases ho2 : ord2 = true
    · rw [ite_eq_left ho2] at h ⊢
      dsimp only at h
      peel h as i2, -
      peel h as i4, -
      peel h as p1, hp1
      obtain ⟨bytes, segs⟩ := p1
      peel h as p2, hp2
      obtain ⟨bytes1, segs1⟩ := p2
      peel h as p3, hp3
      obtain ⟨bytes2, segs2⟩ := p3
      cases Result.ok_injective h
      obtain ⟨sa, hsa, v1, s1⟩ := region_push_eq hp1
      obtain ⟨sb, hsb, v2, s2⟩ := region_push_eq hp2
      obtain ⟨sc, hsc, v3, s3⟩ := region_push_eq hp3
      obtain ⟨ea, hoffa, hsza⟩ := part_seg_eq hsa
      obtain ⟨eb, hoffb, hszb⟩ := part_seg_eq hsb
      obtain ⟨ec, hoffc, hszc⟩ := part_seg_eq hsc
      have hnew : (alloc.vec.Vec.with_capacity Std.U8 i4).val = [] := rfl
      have hnewS : (alloc.vec.Vec.with_capacity frontend.olean.region.Seg 3#usize).val = [] := rfl
      simp only [hnew, hnewS, List.nil_append] at v1 s1
      have hla := len_u64 a.bytes
      have hlb := len_u64 b.bytes
      have hlc := len_u64 c.bytes
      have hl0 : (UScalar.cast UScalarTy.U64 (alloc.vec.Vec.len (alloc.vec.Vec.with_capacity Std.U8 i4))).val = 0 := by
        rw [len_u64, hnew]; rfl
      have hl1 : (UScalar.cast UScalarTy.U64 (alloc.vec.Vec.len bytes)).val = a.bytes.val.length := by
        rw [len_u64, v1]
      have vb1 : bytes1.val = a.bytes.val ++ b.bytes.val := by rw [show bytes1.val = _ from v2, v1]
      have hl2 : (UScalar.cast UScalarTy.U64 (alloc.vec.Vec.len bytes1)).val = a.bytes.val.length + b.bytes.val.length := by
        rw [len_u64, vb1]; simp
      have vb2 : bytes2.val = bytes1.val ++ c.bytes.val := v3
      have es : segs2.val = _ := s3
      rw [show segs1.val = _ from s2, s1] at es
      rw [hl0] at ea
      rw [hl1] at eb
      rw [hl2] at ec
      have hA := ha.size
      have hB := hb.size
      have hC := hc.size
      refine ⟨?_, ?_⟩
      · simp only [emptyCap_append, (show ∀ n, (ByteArray.emptyWithCapacity n).size = 0 from fun _ => rfl),
        absPart_bytes_size, absRegion, es, List.map_cons,
          List.map_nil, ea, eb, ec, List.cons_append, List.nil_append,
          ByteArray.size_append]
        congr 2
        show absBytes (alloc.vec.Vec.deref a.bytes) ++ absBytes (alloc.vec.Vec.deref b.bytes) ++
          absBytes (alloc.vec.Vec.deref c.bytes) = _
        rw [← join_bytes (x := bytes1) (a := a.bytes) (b := b.bytes) vb1]
        exact (join_bytes (x := bytes2) (a := bytes1) (b := c.bytes) vb2).symm
      · intro s hm
        rw [es] at hm
        have hxl : bytes2.val.length = a.bytes.val.length + b.bytes.val.length + c.bytes.val.length := by
          rw [vb2, vb1]; simp; omega
        simp only [deref_val, hxl]
        simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with rfl | rfl | rfl
        · rw [hoffa, hl0]; omega
        · rw [hoffb, hl1]; omega
        · rw [hoffc, hl2]; omega
    · rw [ite_eq_right ho2] at h ⊢
      peel h as s, -
      peel h as v, -
      peel h as ce, hce
      cases Result.ok_injective h
      rw [kernel.core_types.internal] at hce
      cases Result.ok_injective hce
      exact ⟨rfl, _, rfl⟩
  · rw [ite_eq_right ho] at h
    rw [ite_eq_right (by simp [ho])]
    peel h as s, -
    peel h as v, -
    peel h as ce, hce
    cases Result.ok_injective h
    rw [kernel.core_types.internal] at hce
    cases Result.ok_injective hce
    exact ⟨rfl, _, rfl⟩

end ConRon.Refine2.Frontend.Olean
