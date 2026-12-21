import LeanSVM.Verify.TypedCodec
import LeanSVM.Verify.ChainLiveness
import LeanSVM.Verify.ProgramTrace

namespace LeanSVM.Verify

open LeanSVM

/-! ### 2. `TypedStructArray`: Header `svm_struct` + Trailing `N`-Slot `svm_struct` Array -/

private theorem spansDisjoint_mono_left {a s1 s1' b s2 : UInt64}
    (h : s1.toNat ≤ s1'.toNat) (hd : spansDisjoint a s1' b s2) :
    spansDisjoint a s1 b s2 := by
  unfold spansDisjoint at hd ⊢
  rcases hd with h1 | h2
  · left; omega
  · right; exact h2

private theorem spansDisjoint_mono_right {a s1 b s2 s2' : UInt64}
    (h : s2.toNat ≤ s2'.toNat) (hd : spansDisjoint a s1 b s2') :
    spansDisjoint a s1 b s2 :=
  spansDisjoint_symm (spansDisjoint_mono_left h (spansDisjoint_symm hd))

/-- Combined layout of a leading header `svm_struct H` followed immediately by a fixed-stride
    `count`-slot array of `svm_struct E` records inside one Solana account buffer. -/
structure TypedStructArray (H E : Type) where
  hdr      : TypedStructCodec H
  elem     : TypedStructCodec E
  stride   : UInt64
  count    : UInt64
  hElemFit : elem.size.toNat ≤ stride.toNat
  hTotNW   : hdr.size.toNat + count.toNat * stride.toNat < 2 ^ 64

namespace TypedStructArray

section Ops
variable {H E : Type} (sa : TypedStructArray H E)

/-- Exact total byte size (`hdr.size + count * stride`) of the combined account layout. -/
def totalSize : UInt64 := sa.hdr.size + sa.count * sa.stride

theorem totalSize_toNat :
    sa.totalSize.toNat = sa.hdr.size.toNat + sa.count.toNat * sa.stride.toNat := by
  have hnw := sa.hTotNW
  have hMul : (sa.count * sa.stride).toNat = sa.count.toNat * sa.stride.toNat := by
    rw [UInt64.toNat_mul, Nat.mod_eq_of_lt (by omega)]
  unfold totalSize
  rw [u64_add_toNat_noWrap (by rw [hMul]; exact hnw), hMul]

def arrBase (base : Ptr) : Ptr := base + sa.hdr.size
def slotPtr (base idx : Ptr) : Ptr := arraySlotPtr base sa.hdr.size sa.stride idx
def slotOffNat (idx : Nat) : Nat := sa.hdr.size.toNat + idx * sa.stride.toNat

def readHdr (s : SvmState) (base : Ptr) : H := sa.hdr.read s base
def readSlot (s : SvmState) (base idx : Ptr) : E := sa.elem.read s (sa.slotPtr base idx)
def slotView (s : SvmState) (base : Ptr) : ArrayView E sa.count.toNat :=
  arrayView s (sa.arrBase base) sa.count.toNat sa.stride sa.elem.read
def slotList (s : SvmState) (base : Ptr) : List E :=
  arraySnapshot s (sa.arrBase base) sa.count.toNat sa.stride sa.elem.read

def readHdrBytes (ba : ByteArray) : H := sa.hdr.readBytes ba
def readSlotBytes (ba : ByteArray) (idx : Nat) : E :=
  sa.elem.readBytes (sliceBytes ba (sa.slotOffNat idx) sa.elem.size.toNat)
def slotListBytes (ba : ByteArray) : List E :=
  List.ofFn (fun i : Fin sa.count.toNat => sa.readSlotBytes ba i.val)

theorem slotListBytes_length (ba : ByteArray) :
    (sa.slotListBytes ba).length = sa.count.toNat := by
  unfold slotListBytes; simp

theorem slotListBytes_getElem (ba : ByteArray) {i : Nat} (hi : i < sa.count.toNat) :
    (sa.slotListBytes ba)[i]'(by rw [sa.slotListBytes_length]; exact hi) = sa.readSlotBytes ba i := by
  unfold slotListBytes; simp

def frame (base : Ptr) : Prop := ArraySlotFrame base sa.hdr.size sa.stride sa.count

theorem frame_of_spanValid {base : Ptr} (hv : SpanValid base sa.totalSize) : sa.frame base :=
  ⟨hv.1, by have h := hv.2; rw [sa.totalSize_toNat] at h; omega⟩

theorem tailFrame {base : Ptr} (hf : sa.frame base) :
    ArraySlotFrame (sa.arrBase base) 0 sa.stride sa.count :=
  hf.tailFrame

theorem slotPtr_eq_slotAddr (base idx : Ptr) :
    sa.slotPtr base idx = slotAddr (sa.arrBase base) idx sa.stride := by
  unfold slotPtr arrBase arraySlotPtr slotAddr; rfl

theorem hdr_spanValid {base : Ptr} (hf : sa.frame base) : SpanValid base sa.hdr.size :=
  hf.hdr_spanValid

theorem slot_spanValid_stride {base idx : Ptr} (hf : sa.frame base) (hi : idx.toNat < sa.count.toNat) :
    SpanValid (sa.slotPtr base idx) sa.stride :=
  hf.arraySlot_spanValid hi

theorem slot_spanValid {base idx : Ptr} (hf : sa.frame base) (hi : idx.toNat < sa.count.toNat) :
    SpanValid (sa.slotPtr base idx) sa.elem.size :=
  have hs := hf.arraySlot_spanValid hi
  ⟨hs.1, Nat.lt_of_le_of_lt (Nat.add_le_add_left sa.hElemFit _) hs.2⟩

theorem elem_local {s1 s2 : SvmState} {p : Ptr}
    (hv : SpanValid p sa.stride) (hEq : memEqRange s1.mem s2.mem p sa.stride) :
    sa.elem.read s1 p = sa.elem.read s2 p := by
  have hvE : SpanValid p sa.elem.size := ⟨hv.1, Nat.lt_of_le_of_lt (Nat.add_le_add_left sa.hElemFit _) hv.2⟩
  have hSub := memEqRange_sub hEq (Nat.le_refl _) (Nat.add_le_add_left sa.hElemFit _)
  exact (sa.elem.read_local hvE hSub).symm

/-- Automatic disjointness between the full header and slot `idx < count`. -/
theorem hdr_disj_slot {base idx : Ptr} (hf : sa.frame base) (hi : idx.toNat < sa.count.toNat) :
    spansDisjoint base sa.hdr.size (sa.slotPtr base idx) sa.stride :=
  hf.arraySlot_disj_hdr hi

/-- Automatic disjointness between any header field `[base + fOff, +fSz)` and slot `idx < count`. -/
theorem hdrField_disj_slot {base fOff fSz idx : Ptr} (hf : sa.frame base)
    (hFit : fOff.toNat + fSz.toNat ≤ sa.hdr.size.toNat) (hi : idx.toNat < sa.count.toNat) :
    spansDisjoint (base + fOff) fSz (sa.slotPtr base idx) sa.stride :=
  spansDisjoint_sub_left hf.hdr_spanValid hFit (sa.hdr_disj_slot hf hi)

/-- Automatic disjointness between distinct slots `i ≠ j` (`i, j < count`). -/
theorem slot_disj_other {base i j : Ptr} (hf : sa.frame base)
    (hi : i.toNat < sa.count.toNat) (hj : j.toNat < sa.count.toNat) (hne : i ≠ j) :
    spansDisjoint (sa.slotPtr base i) sa.stride (sa.slotPtr base j) sa.stride :=
  hf.arraySlot_disj_other hi hj hne

/-- **1-line `header_read_after_slot_write`**: any `StructMemWrites` inside slot `idx < count`
    preserves `sa.readHdr` completely. -/
theorem header_read_after_slot_write {base idx : Ptr} {allowed : List FieldSpan} {s1 s2 : SvmState}
    (hf : sa.frame base) (hi : idx.toNat < sa.count.toNat)
    (hFit : ∀ g ∈ allowed, g.off.toNat + g.size.toNat ≤ sa.stride.toNat)
    (hW : StructMemWrites (sa.slotPtr base idx) allowed s1 s2) :
    sa.readHdr s2 base = sa.readHdr s1 base :=
  sa.hdr.read_local hf.hdr_spanValid (hf.arraySlot_write_preserves_hdr_struct hi hW hFit)

theorem header_read_after_slot_memStackOr {base idx : Ptr} {s1 s2 : SvmState}
    (hf : sa.frame base) (hi : idx.toNat < sa.count.toNat)
    (hMem : MemStackOr s1 s2 (inSpan (sa.slotPtr base idx) sa.stride)) :
    sa.readHdr s2 base = sa.readHdr s1 base :=
  sa.hdr.read_local hf.hdr_spanValid (hf.arraySlot_write_preserves_hdr hi hMem)

/-- **1-line `slot_read_after_header_write`**: any `StructMemWrites` inside header `[base, base + hdr.size)`
    preserves every slot `idx < count`. -/
theorem slot_read_after_header_write {base idx : Ptr} {allowed : List FieldSpan} {s1 s2 : SvmState}
    (hf : sa.frame base) (hi : idx.toNat < sa.count.toNat)
    (hFit : ∀ g ∈ allowed, g.off.toNat + g.size.toNat ≤ sa.hdr.size.toNat)
    (hW : StructMemWrites base allowed s1 s2) :
    sa.readSlot s2 base idx = sa.readSlot s1 base idx :=
  sa.elem.read_eq_of_structMemWrites (sa.slot_spanValid hf hi) hf.hdr_spanValid hFit
    (spansDisjoint_symm (spansDisjoint_mono_right sa.hElemFit (sa.hdr_disj_slot hf hi))) hW

theorem slotView_after_header_write {base : Ptr} {allowed : List FieldSpan} {s1 s2 : SvmState}
    (hf : sa.frame base) (hFit : ∀ g ∈ allowed, g.off.toNat + g.size.toNat ≤ sa.hdr.size.toNat)
    (hW : StructMemWrites base allowed s1 s2) :
    sa.slotView s2 base = sa.slotView s1 base := by
  funext j
  have hj : (UInt64.ofNat j.val).toNat < sa.count.toNat := by
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (Nat.lt_trans j.isLt sa.count.toNat_lt)]; exact j.isLt
  unfold slotView arrayView
  change sa.readSlot s2 base (UInt64.ofNat j.val) = sa.readSlot s1 base (UInt64.ofNat j.val)
  exact sa.slot_read_after_header_write hf hj hFit hW

theorem slotList_after_header_write {base : Ptr} {allowed : List FieldSpan} {s1 s2 : SvmState}
    (hf : sa.frame base) (hFit : ∀ g ∈ allowed, g.off.toNat + g.size.toNat ≤ sa.hdr.size.toNat)
    (hW : StructMemWrites base allowed s1 s2) :
    sa.slotList s2 base = sa.slotList s1 base := by
  unfold slotList arraySnapshot
  change List.ofFn (sa.slotView s2 base) = List.ofFn (sa.slotView s1 base)
  rw [sa.slotView_after_header_write hf hFit hW]

/-- Any `StructMemWrites` inside slot `i < count` preserves every other slot `j ≠ i`. -/
theorem slot_read_after_other_slot_write {base i j : Ptr} {allowed : List FieldSpan} {s1 s2 : SvmState}
    (hf : sa.frame base) (hi : i.toNat < sa.count.toNat) (hj : j.toNat < sa.count.toNat) (hne : i ≠ j)
    (hFit : ∀ g ∈ allowed, g.off.toNat + g.size.toNat ≤ sa.stride.toNat)
    (hW : StructMemWrites (sa.slotPtr base i) allowed s1 s2) :
    sa.readSlot s2 base j = sa.readSlot s1 base j :=
  sa.elem.read_eq_of_structMemWrites (sa.slot_spanValid hf hj) (sa.slot_spanValid_stride hf hi) hFit
    (spansDisjoint_symm (spansDisjoint_mono_right sa.hElemFit (sa.slot_disj_other hf hi hj hne))) hW

theorem slotView_after_slot_write {base : Ptr} {i : Nat} (hi : i < sa.count.toNat)
    {allowed : List FieldSpan} {s1 s2 : SvmState}
    (hf : sa.frame base) (hFit : ∀ g ∈ allowed, g.off.toNat + g.size.toNat ≤ sa.stride.toNat)
    (hW : StructMemWrites (sa.slotPtr base (UInt64.ofNat i)) allowed s1 s2) :
    sa.slotView s2 base = (sa.slotView s1 base).set ⟨i, hi⟩ (sa.readSlot s2 base (UInt64.ofNat i)) := by
  funext j
  unfold slotView arrayView ArrayView.set
  rw [← sa.slotPtr_eq_slotAddr]
  by_cases heq : j = ⟨i, hi⟩
  · subst heq; simp [readSlot]
  · have hneN : j.val ≠ i := fun h => heq (Fin.ext h)
    have hiU : (UInt64.ofNat i).toNat < sa.count.toNat := by
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (Nat.lt_trans hi sa.count.toNat_lt)]; exact hi
    have hjU : (UInt64.ofNat j.val).toNat < sa.count.toNat := by
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (Nat.lt_trans j.isLt sa.count.toNat_lt)]; exact j.isLt
    have hneU : UInt64.ofNat i ≠ UInt64.ofNat j.val := fun hEq => hneN (by
      have := congrArg UInt64.toNat hEq
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (Nat.lt_trans hi sa.count.toNat_lt),
          UInt64.toNat_ofNat', Nat.mod_eq_of_lt (Nat.lt_trans j.isLt sa.count.toNat_lt)] at this
      exact this.symm)
    simp only [heq, ↓reduceIte]
    exact sa.slot_read_after_other_slot_write hf hiU hjU hneU hFit hW

theorem slotList_after_slot_write {base : Ptr} {i : Nat} (hi : i < sa.count.toNat)
    {allowed : List FieldSpan} {s1 s2 : SvmState}
    (hf : sa.frame base) (hFit : ∀ g ∈ allowed, g.off.toNat + g.size.toNat ≤ sa.stride.toNat)
    (hW : StructMemWrites (sa.slotPtr base (UInt64.ofNat i)) allowed s1 s2) :
    sa.slotList s2 base = (sa.slotList s1 base).set i (sa.readSlot s2 base (UInt64.ofNat i)) := by
  apply List.ext_getElem
  · simp [slotList, arraySnapshot_length]
  · intro j hj1 hj2
    have hj : j < sa.count.toNat := by simpa [slotList, arraySnapshot_length] using hj1
    have hj2' : j < ((arraySnapshot s1 (sa.arrBase base) sa.count.toNat sa.stride sa.elem.read).set i
        (sa.readSlot s2 base (UInt64.ofNat i))).length := by
      simpa [slotList, arraySnapshot_length] using hj2
    change (arraySnapshot s2 (sa.arrBase base) sa.count.toNat sa.stride sa.elem.read)[j]'(by
        rw [arraySnapshot_length]; exact hj) =
      ((arraySnapshot s1 (sa.arrBase base) sa.count.toNat sa.stride sa.elem.read).set i
        (sa.readSlot s2 base (UInt64.ofNat i)))[j]'hj2'
    rw [arraySnapshot_getElem _ _ _ _ _ hj, List.getElem_set]
    have hView := congrFun (sa.slotView_after_slot_write hi hf hFit hW) ⟨j, hj⟩
    unfold slotView ArrayView.set at hView
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte, arrayView] at hView ⊢
      exact hView
    · simp only [hij, ↓reduceIte]
      have hne : (⟨j, hj⟩ : Fin sa.count.toNat) ≠ ⟨i, hi⟩ := fun h => hij (Fin.mk.inj h).symm
      simp only [hne, ↓reduceIte, arrayView] at hView
      rw [arraySnapshot_getElem _ _ _ _ _ hj]
      exact hView

theorem memStackOr_of_hdrWrite {base : Ptr} {allowed : List FieldSpan} {s1 s2 : SvmState}
    (hf : sa.frame base) (hFit : ∀ g ∈ allowed, g.off.toNat + g.size.toNat ≤ sa.hdr.size.toNat)
    (hW : StructMemWrites base allowed s1 s2) :
    MemStackOr s1 s2 (inSpan base sa.totalSize) := by
  have hnw := hf.noWrap
  have hTot := sa.totalSize_toNat
  refine hW.to_memStackOr.weaken fun x hx => ?_
  rcases hx with ⟨g, hg, hxg⟩
  have hSub := hf.hdr_spanValid.inSpan_sub (hFit g hg) hxg
  unfold inSpan at hSub ⊢; rw [hTot]; exact ⟨hSub.1, by omega⟩

theorem memStackOr_of_slotWrite {base idx : Ptr} {allowed : List FieldSpan} {s1 s2 : SvmState}
    (hf : sa.frame base) (hi : idx.toNat < sa.count.toNat)
    (hFit : ∀ g ∈ allowed, g.off.toNat + g.size.toNat ≤ sa.stride.toNat)
    (hW : StructMemWrites (sa.slotPtr base idx) allowed s1 s2) :
    MemStackOr s1 s2 (inSpan base sa.totalSize) := by
  have hSlot := hf.structWrites_in_slot hi hW hFit
  have hBH : (sa.arrBase base).toNat = base.toNat + sa.hdr.size.toNat := by
    have := hf.noWrap; unfold arrBase; exact u64_add_toNat_noWrap (by omega)
  have hTot := sa.totalSize_toNat
  have hMul : (sa.count * sa.stride).toNat = sa.count.toNat * sa.stride.toNat := (sa.tailFrame hf).totalBytes_toNat
  refine hSlot.weaken fun x hx => ?_
  have hxA := (sa.tailFrame hf).inSpan_slotAddr_sub hi (by
    change inSpan (sa.slotPtr base idx) sa.stride x at hx
    rwa [sa.slotPtr_eq_slotAddr] at hx)
  unfold inSpan at hxA ⊢; rw [hBH, hMul] at hxA; rw [hTot]
  exact ⟨by omega, by omega⟩

/-- Byte-free layout write footprint predicate for `TypedStructArray`. -/
@[reducible] def WritesWithinLayout (base : Ptr) (s1 s2 : SvmState) : Prop :=
  MemStackOr s1 s2 (inSpan base sa.totalSize)

/-- Lift a `WritesWithinLayout` frame on slot `i` to `b.inDirtyDataSlots [i.val]`. -/
theorem writesWithinLayout_dirty {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {progId : Pubkey} {k : Nat}
    (b : TxSlotBundle c metas signers ix progId k)
    {i : Fin k} (hnd : b.nonDup i = true) (hSz : sa.totalSize.toNat ≤ (b.acct i).data.size)
    {s1 s2 : SvmState} (hMem : sa.WritesWithinLayout (b.dataPtr i.val) s1 s2) :
    MemStackOr s1 s2 (b.inDirtyDataSlots [i.val]) := by
  have hI := b.slot_info hnd
  have hSzI : (b.acct i).data.size + ABI.accStrideRoundAdd.toNat < 2 ^ 64 :=
    b.hB.2.1 (b.accMeta i) (List.getElem_mem (Nat.lt_of_lt_of_le i.isLt b.hLen))
  have hR : ABI.accStrideRoundAdd.toNat = 10343 := rfl
  have hM : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
  refine hMem.weaken fun x hx => ?_
  refine ⟨i, by simp, hnd, ?_⟩
  unfold inSpan at hx; unfold inSpanNat
  exact ⟨hx.1, by omega⟩

/-- Bridge `sa.elem` directly to `TypedArraySlot E` for `TypedArray` combinators. -/
def toTypedArraySlot (write : Ptr → E → SolanaM Unit)
    (writeFrame : ∀ {p : Ptr} {v : E}, SpanValid p sa.stride → WritesWithin (inSpan p sa.stride) (write p v))
    (writeRead : ∀ {p : Ptr} {v : E} {s s' : SvmState},
      SpanValid p sa.stride → write p v s = .ok () s' → sa.elem.read s' p = v) :
    TypedArraySlot E where
  stride := sa.stride
  decode := sa.elem.read
  write := write
  decodeLocal := fun hv hEq => sa.elem_local hv hEq
  writeFrame := writeFrame
  writeRead := writeRead

private theorem slotPtr_ofNat_toNat {base : Ptr} (hf : sa.frame base) {j : Nat} (hj : j < sa.count.toNat) :
    (sa.slotPtr base (UInt64.ofNat j)).toNat = base.toNat + sa.slotOffNat j := by
  have hjU : (UInt64.ofNat j).toNat = j := by
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (Nat.lt_trans hj sa.count.toNat_lt)]
  have hp := hf.slotPtr_toNat (idx := UInt64.ofNat j) (by rw [hjU]; exact hj)
  unfold slotPtr slotOffNat; rw [hp, hjU]; omega

private theorem readBytes_slot_of_mem {ba : ByteArray} {s : SvmState} {base : Ptr}
    (hf : sa.frame base) (hMem : ∀ off : Nat, off < sa.totalSize.toNat →
      byteArrayRead ba off = s.mem (base + UInt64.ofNat off))
    {j : Nat} (hj : j < sa.count.toNat) :
    sa.readSlotBytes ba j = sa.readSlot s base (UInt64.ofNat j) := by
  have hjU : (UInt64.ofNat j).toNat = j := by
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (Nat.lt_trans hj sa.count.toNat_lt)]
  have hvJ := sa.slot_spanValid hf (idx := UInt64.ofNat j) (by rw [hjU]; exact hj)
  have hpJ := sa.slotPtr_ofNat_toNat hf hj
  have hStep : (j + 1) * sa.stride.toNat ≤ sa.count.toNat * sa.stride.toNat :=
    Nat.mul_le_mul_right sa.stride.toNat hj
  rw [Nat.add_mul, Nat.one_mul] at hStep
  have hFit : sa.slotOffNat j + sa.elem.size.toNat ≤ sa.totalSize.toNat := by
    rw [sa.totalSize_toNat]; unfold slotOffNat; have := sa.hElemFit; omega
  apply sa.elem.readBytes_eq hvJ
  intro k hk
  rw [byteArrayRead_sliceBytes ba (sa.slotOffNat j) sa.elem.size.toNat k hk, hMem _ (by omega)]
  congr 1
  apply UInt64.toNat_inj.mp
  have h1 := u64_add_ofNat_toNat_noWrap (a := base) (k := sa.slotOffNat j + k)
    (by rw [sa.totalSize_toNat] at hFit; have := hf.noWrap; omega)
  have h2 := u64_add_ofNat_toNat_noWrap (a := sa.slotPtr base (UInt64.ofNat j)) (k := k)
    (by have := hvJ.2; omega)
  rw [h1, h2, hpJ]; omega

/-- Pre-transaction `ByteArray` readback for both header and all array slots in a `TxSlotBundle`. -/
theorem readBytes_pre {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {progId : Pubkey} {k : Nat}
    (b : TxSlotBundle c metas signers ix progId k) {i : Fin k} (hnd : b.nonDup i = true)
    (hSz : sa.totalSize.toNat ≤ (b.acct i).data.size) :
    sa.readHdrBytes (b.acct i).data = sa.readHdr b.sPre (b.dataPtr i.val) ∧
    (∀ j : Nat, j < sa.count.toNat →
      sa.readSlotBytes (b.acct i).data j = sa.readSlot b.sPre (b.dataPtr i.val) (UInt64.ofNat j)) ∧
    sa.slotListBytes (b.acct i).data = sa.slotList b.sPre (b.dataPtr i.val) := by
  have hSv := (b.slot_spanValid hnd).1
  have hSzLt : (b.acct i).data.size + ABI.accStrideRoundAdd.toNat < 2 ^ 64 :=
    b.hB.2.1 (b.accMeta i) (List.getElem_mem (Nat.lt_of_lt_of_le i.isLt b.hLen))
  have hR : ABI.accStrideRoundAdd.toNat = 10343 := rfl
  have hTotLt : sa.totalSize.toNat < 2 ^ 64 := by
    rw [sa.totalSize_toNat]; exact sa.hTotNW
  have hSvTot : SpanValid (b.dataPtr i.val) sa.totalSize :=
    ⟨hSv.1, by have := hSv.2; rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)] at this; omega⟩
  have hf := sa.frame_of_spanValid hSvTot
  have hI := b.slot_info hnd
  have hMem : ∀ off : Nat, off < sa.totalSize.toNat →
      byteArrayRead (b.acct i).data off = b.sPre.mem (b.dataPtr i.val + UInt64.ofNat off) :=
    fun off hoff => (hI.2.2.2.2.2.2.2.2.2 off (by omega)).symm
  have hHdr : sa.readHdrBytes (b.acct i).data = sa.readHdr b.sPre (b.dataPtr i.val) :=
    sa.hdr.readBytes_eq hf.hdr_spanValid fun off hoff =>
      hMem off (by rw [sa.totalSize_toNat]; omega)
  have hSlots : ∀ j : Nat, j < sa.count.toNat →
      sa.readSlotBytes (b.acct i).data j = sa.readSlot b.sPre (b.dataPtr i.val) (UInt64.ofNat j) :=
    fun j hj => sa.readBytes_slot_of_mem hf hMem hj
  refine ⟨hHdr, hSlots, ?_⟩
  apply List.ext_getElem
  · simp [slotListBytes_length, slotList, arraySnapshot_length]
  · intro j hj1 hj2
    have hj : j < sa.count.toNat := by simpa [slotListBytes_length] using hj1
    rw [sa.slotListBytes_getElem _ hj, hSlots j hj]
    change sa.readSlot b.sPre (b.dataPtr i.val) (UInt64.ofNat j) =
      (arraySnapshot b.sPre (sa.arrBase (b.dataPtr i.val)) sa.count.toNat sa.stride sa.elem.read)[j]'(by
        rw [arraySnapshot_length]; exact hj)
    rw [arraySnapshot_getElem _ _ _ _ _ hj, ← sa.slotPtr_eq_slotAddr]
    rfl

/-- Post-`commitTx` `ByteArray` readback for both header and all array slots in a `TxSlotBundle`. -/
theorem readBytes_commitTx {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {progId : Pubkey} {k : Nat}
    (b : TxSlotBundle c metas signers ix progId k)
    {s0 sPost : SvmState} (hs0 : s0.mem = b.sPre.mem) {dirty : List Nat}
    (hFrame : MemStackOr s0 sPost (b.inDirtyDataSlots dirty))
    {i : Fin k} (hnd : b.nonDup i = true) {oldAcct : ChainAcct}
    (hOld : c.accts (b.key i) = some oldAcct)
    (hSz : sa.totalSize.toNat ≤ oldAcct.data.size)
    (hWrt : metaIsWritable metas (b.key i) = true)
    (hLive : oldAcct.lamports ≠ 0) :
    ∃ a', (commitTx c metas signers sPost).accts (b.key i) = some a' ∧
      a'.owner = oldAcct.owner ∧ a'.data.size = oldAcct.data.size ∧ a'.executable = oldAcct.executable ∧
      sa.readHdrBytes a'.data = sa.readHdr sPost (b.dataPtr i.val) ∧
      (∀ j : Nat, j < sa.count.toNat →
        sa.readSlotBytes a'.data j = sa.readSlot sPost (b.dataPtr i.val) (UInt64.ofNat j)) ∧
      sa.slotListBytes a'.data = sa.slotList sPost (b.dataPtr i.val) := by
  obtain ⟨a', hC, hO, hS, hE, hB8, _, _, _, _⟩ :=
    b.commitTx_dirty_readback_of_dataWrites hs0 hFrame hnd hOld hWrt hLive
  have hOr : b.acct i = oldAcct := by unfold TxSlotBundle.acct Chain.acctOrEmpty; rw [hOld]
  have hSv := (b.slot_spanValid hnd).1
  rw [hOr] at hSv
  have hSzLt : oldAcct.data.size + ABI.accStrideRoundAdd.toNat < 2 ^ 64 := by
    rw [← hOr]; exact b.hB.2.1 (b.accMeta i) (List.getElem_mem (Nat.lt_of_lt_of_le i.isLt b.hLen))
  have hR : ABI.accStrideRoundAdd.toNat = 10343 := rfl
  have hSvTot : SpanValid (b.dataPtr i.val) sa.totalSize :=
    ⟨hSv.1, by have := hSv.2; rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)] at this; omega⟩
  have hf := sa.frame_of_spanValid hSvTot
  have hMem : ∀ off : Nat, off < sa.totalSize.toNat →
      byteArrayRead a'.data off = sPost.mem (b.dataPtr i.val + UInt64.ofNat off) :=
    fun off hoff => hB8 off (by omega)
  have hHdr : sa.readHdrBytes a'.data = sa.readHdr sPost (b.dataPtr i.val) :=
    sa.hdr.readBytes_eq hf.hdr_spanValid fun off hoff =>
      hMem off (by rw [sa.totalSize_toNat]; omega)
  have hSlots : ∀ j : Nat, j < sa.count.toNat →
      sa.readSlotBytes a'.data j = sa.readSlot sPost (b.dataPtr i.val) (UInt64.ofNat j) :=
    fun j hj => sa.readBytes_slot_of_mem hf hMem hj
  refine ⟨a', hC, hO, hS, hE, hHdr, hSlots, ?_⟩
  apply List.ext_getElem
  · simp [slotListBytes_length, slotList, arraySnapshot_length]
  · intro j hj1 hj2
    have hj : j < sa.count.toNat := by simpa [slotListBytes_length] using hj1
    rw [sa.slotListBytes_getElem _ hj, hSlots j hj]
    change sa.readSlot sPost (b.dataPtr i.val) (UInt64.ofNat j) =
      (arraySnapshot sPost (sa.arrBase (b.dataPtr i.val)) sa.count.toNat sa.stride sa.elem.read)[j]'(by
        rw [arraySnapshot_length]; exact hj)
    rw [arraySnapshot_getElem _ _ _ _ _ hj, ← sa.slotPtr_eq_slotAddr]
    rfl

/-- Post-`commitTx` `ByteArray` readback from `AccMemUnchanged` on slot header (e.g. across CPIs). -/
theorem readBytes_commitTx_of_accUnch {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {progId : Pubkey} {k : Nat}
    (b : TxSlotBundle c metas signers ix progId k)
    {sMid sPost : SvmState}
    {i : Fin k} (hnd : b.nonDup i = true) {oldAcct : ChainAcct}
    (hOld : c.accts (b.key i) = some oldAcct)
    (hSz : sa.totalSize.toNat ≤ oldAcct.data.size)
    (hWrt : metaIsWritable metas (b.key i) = true)
    (hLive : oldAcct.lamports ≠ 0)
    (hHdrU : AccMemUnchanged b.sPre sPost (b.slotPtr i.val) 88)
    (hDataU : AccMemUnchanged sMid sPost (b.dataPtr i.val) (UInt64.ofNat (b.acct i).data.size)) :
    ∃ a', (commitTx c metas signers sPost).accts (b.key i) = some a' ∧
      a'.owner = oldAcct.owner ∧ a'.data.size = oldAcct.data.size ∧ a'.executable = oldAcct.executable ∧
      sa.readHdrBytes a'.data = sa.readHdr sMid (b.dataPtr i.val) ∧
      (∀ j : Nat, j < sa.count.toNat →
        sa.readSlotBytes a'.data j = sa.readSlot sMid (b.dataPtr i.val) (UInt64.ofNat j)) ∧
      sa.slotListBytes a'.data = sa.slotList sMid (b.dataPtr i.val) := by
  have hI := b.slot_info hnd
  have hSt : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  have h88 : (88 : UInt64).toNat = 88 := rfl
  have hSv88 : SpanValid (b.slotPtr i.val) 88 := ⟨by omega, by omega⟩
  have hOwnU : ∀ x : UInt64, inSpanNat (b.slotPtr i.val + 40) 32 x → sPost.mem x = b.sPre.mem x := fun x hx => by
    have h40 : (b.slotPtr i.val + 40).toNat = (b.slotPtr i.val).toNat + 40 :=
      u64_add_toNat_noWrap (by have : (40 : UInt64).toNat = 40 := rfl; omega)
    unfold inSpanNat at hx
    exact (hHdrU x (by unfold inSpan; rw [h88]; omega)).symm
  have hLenU : ∀ x : UInt64, inSpanNat (b.slotPtr i.val + 80) 8 x → sPost.mem x = b.sPre.mem x := fun x hx => by
    have h80 : (b.slotPtr i.val + 80).toNat = (b.slotPtr i.val).toNat + 80 :=
      u64_add_toNat_noWrap (by have : (80 : UInt64).toNat = 80 := rfl; omega)
    unfold inSpanNat at hx
    exact (hHdrU x (by unfold inSpan; rw [h88]; omega)).symm
  have hOr0 : b.acct i = oldAcct := by
    unfold TxSlotBundle.acct Chain.acctOrEmpty
    rw [hOld]
  have hLamNz : sPost.readU64 (b.slotPtr i.val + ABI.accLamportsOffset) ≠ 0 := by
    have hEq := (hHdrU.readU64 (off := ABI.accLamportsOffset) hSv88 (by decide)).symm
    change sPost.readU64 (b.slotPtr i.val + ABI.accLamportsOffset) =
        b.sPre.readU64 (b.slotPtr i.val + ABI.accLamportsOffset) at hEq
    rw [hEq, hI.2.2.2.2.2.1]
    exact (congrArg ChainAcct.lamports hOr0) ▸ hLive
  obtain ⟨a', hC, hO, hS, hE, hB8, _, _, _, _⟩ :=
    b.commitTx_dirty_readback sPost hnd hOld hWrt hLamNz hOwnU hLenU
  have hOr : b.acct i = oldAcct := by unfold TxSlotBundle.acct Chain.acctOrEmpty; rw [hOld]
  have hSv := (b.slot_spanValid hnd).1
  rw [hOr] at hSv
  have hSzLt : oldAcct.data.size + ABI.accStrideRoundAdd.toNat < 2 ^ 64 := by
    rw [← hOr]; exact b.hB.2.1 (b.accMeta i) (List.getElem_mem (Nat.lt_of_lt_of_le i.isLt b.hLen))
  have hR : ABI.accStrideRoundAdd.toNat = 10343 := rfl
  have hSData : (UInt64.ofNat (b.acct i).data.size).toNat = oldAcct.data.size := by
    rw [hOr, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  have hSvTot : SpanValid (b.dataPtr i.val) sa.totalSize :=
    ⟨hSv.1, by have := hSv.2; rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)] at this; omega⟩
  have hf := sa.frame_of_spanValid hSvTot
  have hMem : ∀ off : Nat, off < sa.totalSize.toNat →
      byteArrayRead a'.data off = sMid.mem (b.dataPtr i.val + UInt64.ofNat off) := fun off hoff => by
    have hPost := hB8 off (by omega)
    have hD := hDataU (b.dataPtr i.val + UInt64.ofNat off) (by
      have hTotLt : sa.totalSize.toNat < 2 ^ 64 := by rw [sa.totalSize_toNat]; exact sa.hTotNW
      have hOff : (b.dataPtr i.val + UInt64.ofNat off).toNat = (b.dataPtr i.val).toNat + off :=
        u64_add_ofNat_toNat_noWrap (by have := hSvTot.2; omega)
      unfold inSpan; rw [hOff, hSData]; exact ⟨Nat.le_add_right _ _, by omega⟩)
    exact hPost.trans hD.symm
  have hHdr : sa.readHdrBytes a'.data = sa.readHdr sMid (b.dataPtr i.val) :=
    sa.hdr.readBytes_eq hf.hdr_spanValid fun off hoff =>
      hMem off (by rw [sa.totalSize_toNat]; omega)
  have hSlots : ∀ j : Nat, j < sa.count.toNat →
      sa.readSlotBytes a'.data j = sa.readSlot sMid (b.dataPtr i.val) (UInt64.ofNat j) :=
    fun j hj => sa.readBytes_slot_of_mem hf hMem hj
  refine ⟨a', hC, hO, hS, hE, hHdr, hSlots, ?_⟩
  apply List.ext_getElem
  · simp [slotListBytes_length, slotList, arraySnapshot_length]
  · intro j hj1 hj2
    have hj : j < sa.count.toNat := by simpa [slotListBytes_length] using hj1
    rw [sa.slotListBytes_getElem _ hj, hSlots j hj]
    change sa.readSlot sMid (b.dataPtr i.val) (UInt64.ofNat j) =
      (arraySnapshot sMid (sa.arrBase (b.dataPtr i.val)) sa.count.toNat sa.stride sa.elem.read)[j]'(by
        rw [arraySnapshot_length]; exact hj)
    rw [arraySnapshot_getElem _ _ _ _ _ hj, ← sa.slotPtr_eq_slotAddr]
    rfl

end Ops

end TypedStructArray

/-! ### 3. Zero-Overhead Instruction Parsers, `svm_dispatch`, & Bounded `UInt64` Loops -/

@[inline] def readIxTag (ix : ByteSlice) (err : UInt64 := Err.invalidInstructionData) : SolanaM UInt8 := do
  SolanaM.require (ix.len >= 1) err
  loadU8 ix.ptr 0

@[inline] def readIxU8 (ix : ByteSlice) (off : UInt64) (err : UInt64 := Err.invalidInstructionData) : SolanaM UInt8 := do
  SolanaM.require (ix.len >= off + 1) err
  loadU8 ix.ptr off

@[inline] def readIxU64 (ix : ByteSlice) (off : UInt64) (err : UInt64 := Err.invalidInstructionData) : SolanaM UInt64 := do
  SolanaM.require (ix.len >= off + 8) err
  loadU64 ix.ptr off

theorem readIxTag_bundle {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {progId : Pubkey} {k : Nat}
    (b : TxSlotBundle c metas signers ix progId k)
    {err : UInt64} {op : UInt8} {s' : SvmState}
    (h : readIxTag { ptr := afterAccsPtr ACC_MEM_LO b.specs + 8, len := UInt64.ofNat ix.size } err b.sPre = .ok op s') :
    s' = b.sPre ∧ 1 ≤ ix.size ∧ op = byteArrayRead ix 0 := by
  unfold readIxTag at h
  rcases (bind_ok_iff ..).mp h with ⟨_, s1, hReq, hLd⟩
  obtain ⟨hGe, hs1⟩ := (require_ok_iff ..).mp hReq
  rw [hs1] at hLd
  obtain ⟨hOpEq, hs'⟩ := (loadU8_ok_iff ..).mp hLd
  have hIxNW := b.hB.2.2
  have hIxSz : (UInt64.ofNat ix.size).toNat = ix.size := by
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  have hFit : 1 ≤ ix.size := by
    have hLe := UInt64.le_iff_toNat_le.mp (of_decide_eq_true hGe)
    rw [hIxSz] at hLe; exact hLe
  have hB0 := serializeTx_ix_byte c metas signers ix progId hIxNW (i := 0) (by omega)
  rw [show (UInt64.ofNat 0) = 0 from rfl] at hB0
  exact ⟨hs', hFit, hOpEq.trans (by simpa [TxSlotBundle.specs, TxSlotBundle.sPre, SvmState.readU8] using hB0)⟩

theorem readIxU8_bundle {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {progId : Pubkey} {k : Nat}
    (b : TxSlotBundle c metas signers ix progId k)
    {off err : UInt64} (hOffNW : off.toNat + 1 < 2 ^ 64) {v : UInt8} {s s' : SvmState}
    (hMem : ∀ x, inSpan (afterAccsPtr ACC_MEM_LO b.specs + 8 + off) 1 x → s.mem x = b.sPre.mem x)
    (h : readIxU8 { ptr := afterAccsPtr ACC_MEM_LO b.specs + 8, len := UInt64.ofNat ix.size } off err s = .ok v s') :
    s' = s ∧ off.toNat + 1 ≤ ix.size ∧ v = byteArrayRead ix off.toNat := by
  unfold readIxU8 at h
  rcases (bind_ok_iff ..).mp h with ⟨_, s1, hReq, hLd⟩
  obtain ⟨hGe, hs1⟩ := (require_ok_iff ..).mp hReq
  rw [hs1] at hLd
  obtain ⟨hVEq, hs'⟩ := (loadU8_ok_iff ..).mp hLd
  have hIxNW := b.hB.2.2
  have hIxSz : (UInt64.ofNat ix.size).toNat = ix.size := by
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  have h1 : (1 : UInt64).toNat = 1 := rfl
  have hFit : off.toNat + 1 ≤ ix.size := by
    have hLe := UInt64.le_iff_toNat_le.mp (of_decide_eq_true hGe)
    rw [hIxSz, u64_add_toNat_noWrap (by rw [h1]; exact hOffNW), h1] at hLe; exact hLe
  have hAg : s.readU8 (afterAccsPtr ACC_MEM_LO b.specs + 8 + off) =
      b.sPre.readU8 (afterAccsPtr ACC_MEM_LO b.specs + 8 + off) :=
    hMem _ ⟨Nat.le_refl _, by omega⟩
  have hB0 := serializeTx_ix_byte c metas signers ix progId hIxNW (i := off.toNat) (by omega)
  rw [UInt64.ofNat_toNat] at hB0
  exact ⟨hs', hFit, hVEq.trans (hAg.trans hB0)⟩

theorem readIxU64_bundle {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {progId : Pubkey} {k : Nat}
    (b : TxSlotBundle c metas signers ix progId k)
    {off err : UInt64} (hOffNW : off.toNat + 8 < 2 ^ 64) {v : UInt64} {s s' : SvmState}
    (hMem : ∀ x, inSpan (afterAccsPtr ACC_MEM_LO b.specs + 8 + off) 8 x → s.mem x = b.sPre.mem x)
    (h : readIxU64 { ptr := afterAccsPtr ACC_MEM_LO b.specs + 8, len := UInt64.ofNat ix.size } off err s = .ok v s') :
    s' = s ∧ off.toNat + 8 ≤ ix.size ∧ v = byteArrayReadU64 ix off.toNat := by
  unfold readIxU64 at h
  rcases (bind_ok_iff ..).mp h with ⟨_, s1, hReq, hLd⟩
  obtain ⟨hGe, hs1⟩ := (require_ok_iff ..).mp hReq
  rw [hs1] at hLd
  obtain ⟨hVEq, hs'⟩ := (loadU64_ok_iff ..).mp hLd
  have hIxNW := b.hB.2.2
  have hIxSz : (UInt64.ofNat ix.size).toNat = ix.size := by
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have hFit : off.toNat + 8 ≤ ix.size := by
    have hLe := UInt64.le_iff_toNat_le.mp (of_decide_eq_true hGe)
    rw [hIxSz, u64_add_toNat_noWrap (by rw [h8]; exact hOffNW), h8] at hLe; exact hLe
  dsimp only [TxSlotBundle.specs] at *
  have hLo8 : (ACC_MEM_LO + 8).toNat = ACC_MEM_LO.toNat + 8 := by
    rw [u64_add_toNat_noWrap (by rw [h8]; omega), h8]
  have hAfter : (afterAccsPtr ACC_MEM_LO (txAccSpecs c metas signers)).toNat =
      ACC_MEM_LO.toNat + 8 + totalAccsBytes (txAccSpecs c metas signers) := by
    unfold afterAccsPtr accPtr
    change (ACC_MEM_LO + 8 + UInt64.ofNat (totalAccsBytes (txAccSpecs c metas signers))).toNat = _
    rw [u64_add_ofNat_toNat_noWrap (by rw [hLo8]; omega), hLo8]
  have hAfter8 : (afterAccsPtr ACC_MEM_LO (txAccSpecs c metas signers) + 8).toNat =
      ACC_MEM_LO.toNat + 8 + totalAccsBytes (txAccSpecs c metas signers) + 8 := by
    rw [u64_add_toNat_noWrap (by rw [hAfter, h8]; omega), hAfter, h8]
  have hOffAddr : (afterAccsPtr ACC_MEM_LO (txAccSpecs c metas signers) + 8 + off).toNat =
      ACC_MEM_LO.toNat + 8 + totalAccsBytes (txAccSpecs c metas signers) + 8 + off.toNat := by
    rw [u64_add_toNat_noWrap (by rw [hAfter8]; omega), hAfter8]
  have hAg : s.readU64 (afterAccsPtr ACC_MEM_LO (txAccSpecs c metas signers) + 8 + off) =
      b.sPre.readU64 (afterAccsPtr ACC_MEM_LO (txAccSpecs c metas signers) + 8 + off) :=
    readU64_eq_of_memEqRange (by rw [hOffAddr]; omega) hMem
  have hRb : byteArrayReadU64 ix off.toNat = b.sPre.readU64 (afterAccsPtr ACC_MEM_LO (txAccSpecs c metas signers) + 8 + off) := by
    have hEq := byteArrayReadU64_eq_of_bytes (a := ix)
      (b := readByteArray b.sPre (afterAccsPtr ACC_MEM_LO (txAccSpecs c metas signers) + 8) ix.size) (off := off.toNat)
      (fun j hj => by
        rw [byteArrayRead_readByteArray b.sPre _ ix.size (off.toNat + j) (by omega)]
        exact (serializeTx_ix_byte c metas signers ix progId hIxNW (i := off.toNat + j) (by omega)).symm)
    rw [hEq, byteArrayReadU64_readByteArray b.sPre _ ix.size off.toNat hFit (by rw [hAfter8]; omega),
        UInt64.ofNat_toNat]
  exact ⟨hs', hFit, hVEq.trans (hAg.trans hRb.symm)⟩

theorem readIxU8_pre {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {progId : Pubkey} {k : Nat}
    (b : TxSlotBundle c metas signers ix progId k)
    {off err : UInt64} (hOffNW : off.toNat + 1 < 2 ^ 64) {v : UInt8} {s' : SvmState}
    (h : readIxU8 { ptr := afterAccsPtr ACC_MEM_LO b.specs + 8, len := UInt64.ofNat ix.size } off err b.sPre = .ok v s') :
    s' = b.sPre ∧ off.toNat + 1 ≤ ix.size ∧ v = byteArrayRead ix off.toNat :=
  readIxU8_bundle b hOffNW (fun _ _ => rfl) h

theorem readIxU64_pre {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {progId : Pubkey} {k : Nat}
    (b : TxSlotBundle c metas signers ix progId k)
    {off err : UInt64} (hOffNW : off.toNat + 8 < 2 ^ 64) {v : UInt64} {s' : SvmState}
    (h : readIxU64 { ptr := afterAccsPtr ACC_MEM_LO b.specs + 8, len := UInt64.ofNat ix.size } off err b.sPre = .ok v s') :
    s' = b.sPre ∧ off.toNat + 8 ≤ ix.size ∧ v = byteArrayReadU64 ix off.toNat :=
  readIxU64_bundle b hOffNW (fun _ _ => rfl) h

@[inline] def dispatch2 (op t0 t1 : UInt8) (h0 h1 : SolanaM Unit)
    (err : UInt64 := Err.invalidInstructionData) : SolanaM Unit :=
  if op == t0 then h0 else if op == t1 then h1 else SolanaM.fail err

@[inline] def dispatch3 (op t0 t1 t2 : UInt8) (h0 h1 h2 : SolanaM Unit)
    (err : UInt64 := Err.invalidInstructionData) : SolanaM Unit :=
  if op == t0 then h0 else if op == t1 then h1 else if op == t2 then h2 else SolanaM.fail err

@[inline] def dispatch4 (op t0 t1 t2 t3 : UInt8) (h0 h1 h2 h3 : SolanaM Unit)
    (err : UInt64 := Err.invalidInstructionData) : SolanaM Unit :=
  if op == t0 then h0 else if op == t1 then h1 else if op == t2 then h2 else
  if op == t3 then h3 else SolanaM.fail err

@[inline] def dispatch5 (op t0 t1 t2 t3 t4 : UInt8) (h0 h1 h2 h3 h4 : SolanaM Unit)
    (err : UInt64 := Err.invalidInstructionData) : SolanaM Unit :=
  if op == t0 then h0 else if op == t1 then h1 else if op == t2 then h2 else
  if op == t3 then h3 else if op == t4 then h4 else SolanaM.fail err

@[inline] def dispatch6 (op t0 t1 t2 t3 t4 t5 : UInt8) (h0 h1 h2 h3 h4 h5 : SolanaM Unit)
    (err : UInt64 := Err.invalidInstructionData) : SolanaM Unit :=
  if op == t0 then h0 else if op == t1 then h1 else if op == t2 then h2 else
  if op == t3 then h3 else if op == t4 then h4 else if op == t5 then h5 else SolanaM.fail err

theorem dispatch2_preserves {P : SvmState → SvmState → Prop}
    {op t0 t1 : UInt8} {h0 h1 : SolanaM Unit} {err : UInt64} {s s' : SvmState}
    (h0Ok : op = t0 → h0 s = .ok () s' → P s s')
    (h1Ok : op = t1 → h1 s = .ok () s' → P s s')
    (h : dispatch2 op t0 t1 h0 h1 err s = .ok () s') : P s s' := by
  unfold dispatch2 at h
  by_cases c0 : op == t0
  · simp only [c0, ↓reduceIte] at h; exact h0Ok (beq_iff_eq.mp c0) h
  · simp only [c0, Bool.false_eq_true, ↓reduceIte] at h
    by_cases c1 : op == t1
    · simp only [c1, ↓reduceIte] at h; exact h1Ok (beq_iff_eq.mp c1) h
    · simp only [c1, Bool.false_eq_true, ↓reduceIte, fail_ok_iff] at h

theorem dispatch3_preserves {P : SvmState → SvmState → Prop}
    {op t0 t1 t2 : UInt8} {h0 h1 h2 : SolanaM Unit} {err : UInt64} {s s' : SvmState}
    (h0Ok : op = t0 → h0 s = .ok () s' → P s s')
    (h1Ok : op = t1 → h1 s = .ok () s' → P s s')
    (h2Ok : op = t2 → h2 s = .ok () s' → P s s')
    (h : dispatch3 op t0 t1 t2 h0 h1 h2 err s = .ok () s') : P s s' := by
  unfold dispatch3 at h
  by_cases c0 : op == t0
  · simp only [c0, ↓reduceIte] at h; exact h0Ok (beq_iff_eq.mp c0) h
  · simp only [c0, Bool.false_eq_true, ↓reduceIte] at h
    by_cases c1 : op == t1
    · simp only [c1, ↓reduceIte] at h; exact h1Ok (beq_iff_eq.mp c1) h
    · simp only [c1, Bool.false_eq_true, ↓reduceIte] at h
      by_cases c2 : op == t2
      · simp only [c2, ↓reduceIte] at h; exact h2Ok (beq_iff_eq.mp c2) h
      · simp only [c2, Bool.false_eq_true, ↓reduceIte, fail_ok_iff] at h

theorem dispatch4_preserves {P : SvmState → SvmState → Prop}
    {op t0 t1 t2 t3 : UInt8} {h0 h1 h2 h3 : SolanaM Unit} {err : UInt64} {s s' : SvmState}
    (h0Ok : op = t0 → h0 s = .ok () s' → P s s')
    (h1Ok : op = t1 → h1 s = .ok () s' → P s s')
    (h2Ok : op = t2 → h2 s = .ok () s' → P s s')
    (h3Ok : op = t3 → h3 s = .ok () s' → P s s')
    (h : dispatch4 op t0 t1 t2 t3 h0 h1 h2 h3 err s = .ok () s') : P s s' := by
  unfold dispatch4 at h
  by_cases c0 : op == t0
  · simp only [c0, ↓reduceIte] at h; exact h0Ok (beq_iff_eq.mp c0) h
  · simp only [c0, Bool.false_eq_true, ↓reduceIte] at h
    by_cases c1 : op == t1
    · simp only [c1, ↓reduceIte] at h; exact h1Ok (beq_iff_eq.mp c1) h
    · simp only [c1, Bool.false_eq_true, ↓reduceIte] at h
      by_cases c2 : op == t2
      · simp only [c2, ↓reduceIte] at h; exact h2Ok (beq_iff_eq.mp c2) h
      · simp only [c2, Bool.false_eq_true, ↓reduceIte] at h
        by_cases c3 : op == t3
        · simp only [c3, ↓reduceIte] at h; exact h3Ok (beq_iff_eq.mp c3) h
        · simp only [c3, Bool.false_eq_true, ↓reduceIte, fail_ok_iff] at h

theorem dispatch4_arm0 {t0 t1 t2 t3 : UInt8} {h0 h1 h2 h3 : SolanaM Unit} {err : UInt64}
    {s s' : SvmState} (h : dispatch4 t0 t0 t1 t2 t3 h0 h1 h2 h3 err s = .ok () s') :
    h0 s = .ok () s' := by
  unfold dispatch4 at h; simp only [beq_self_eq_true, ↓reduceIte] at h; exact h

theorem dispatch4_arm1 {t0 t1 t2 t3 : UInt8} {h0 h1 h2 h3 : SolanaM Unit} {err : UInt64}
    {s s' : SvmState} (hne0 : t1 ≠ t0)
    (h : dispatch4 t1 t0 t1 t2 t3 h0 h1 h2 h3 err s = .ok () s') :
    h1 s = .ok () s' := by
  unfold dispatch4 at h; simp only [beq_iff_eq, hne0, ↓reduceIte] at h; exact h

theorem dispatch4_arm2 {t0 t1 t2 t3 : UInt8} {h0 h1 h2 h3 : SolanaM Unit} {err : UInt64}
    {s s' : SvmState} (hne0 : t2 ≠ t0) (hne1 : t2 ≠ t1)
    (h : dispatch4 t2 t0 t1 t2 t3 h0 h1 h2 h3 err s = .ok () s') :
    h2 s = .ok () s' := by
  unfold dispatch4 at h; simp only [beq_iff_eq, hne0, hne1, ↓reduceIte] at h; exact h

theorem dispatch4_arm3 {t0 t1 t2 t3 : UInt8} {h0 h1 h2 h3 : SolanaM Unit} {err : UInt64}
    {s s' : SvmState} (hne0 : t3 ≠ t0) (hne1 : t3 ≠ t1) (hne2 : t3 ≠ t2)
    (h : dispatch4 t3 t0 t1 t2 t3 h0 h1 h2 h3 err s = .ok () s') :
    h3 s = .ok () s' := by
  unfold dispatch4 at h; simp only [beq_iff_eq, hne0, hne1, hne2, ↓reduceIte] at h; exact h

theorem dispatch5_preserves {P : SvmState → SvmState → Prop}
    {op t0 t1 t2 t3 t4 : UInt8} {h0 h1 h2 h3 h4 : SolanaM Unit} {err : UInt64} {s s' : SvmState}
    (h0Ok : op = t0 → h0 s = .ok () s' → P s s')
    (h1Ok : op = t1 → h1 s = .ok () s' → P s s')
    (h2Ok : op = t2 → h2 s = .ok () s' → P s s')
    (h3Ok : op = t3 → h3 s = .ok () s' → P s s')
    (h4Ok : op = t4 → h4 s = .ok () s' → P s s')
    (h : dispatch5 op t0 t1 t2 t3 t4 h0 h1 h2 h3 h4 err s = .ok () s') : P s s' := by
  unfold dispatch5 at h
  by_cases c0 : op == t0
  · simp only [c0, ↓reduceIte] at h; exact h0Ok (beq_iff_eq.mp c0) h
  · simp only [c0, Bool.false_eq_true, ↓reduceIte] at h
    by_cases c1 : op == t1
    · simp only [c1, ↓reduceIte] at h; exact h1Ok (beq_iff_eq.mp c1) h
    · simp only [c1, Bool.false_eq_true, ↓reduceIte] at h
      by_cases c2 : op == t2
      · simp only [c2, ↓reduceIte] at h; exact h2Ok (beq_iff_eq.mp c2) h
      · simp only [c2, Bool.false_eq_true, ↓reduceIte] at h
        by_cases c3 : op == t3
        · simp only [c3, ↓reduceIte] at h; exact h3Ok (beq_iff_eq.mp c3) h
        · simp only [c3, Bool.false_eq_true, ↓reduceIte] at h
          by_cases c4 : op == t4
          · simp only [c4, ↓reduceIte] at h; exact h4Ok (beq_iff_eq.mp c4) h
          · simp only [c4, Bool.false_eq_true, ↓reduceIte, fail_ok_iff] at h

theorem dispatch6_preserves {P : SvmState → SvmState → Prop}
    {op t0 t1 t2 t3 t4 t5 : UInt8} {h0 h1 h2 h3 h4 h5 : SolanaM Unit} {err : UInt64} {s s' : SvmState}
    (h0Ok : op = t0 → h0 s = .ok () s' → P s s')
    (h1Ok : op = t1 → h1 s = .ok () s' → P s s')
    (h2Ok : op = t2 → h2 s = .ok () s' → P s s')
    (h3Ok : op = t3 → h3 s = .ok () s' → P s s')
    (h4Ok : op = t4 → h4 s = .ok () s' → P s s')
    (h5Ok : op = t5 → h5 s = .ok () s' → P s s')
    (h : dispatch6 op t0 t1 t2 t3 t4 t5 h0 h1 h2 h3 h4 h5 err s = .ok () s') : P s s' := by
  unfold dispatch6 at h
  by_cases c0 : op == t0
  · simp only [c0, ↓reduceIte] at h; exact h0Ok (beq_iff_eq.mp c0) h
  · simp only [c0, Bool.false_eq_true, ↓reduceIte] at h
    by_cases c1 : op == t1
    · simp only [c1, ↓reduceIte] at h; exact h1Ok (beq_iff_eq.mp c1) h
    · simp only [c1, Bool.false_eq_true, ↓reduceIte] at h
      by_cases c2 : op == t2
      · simp only [c2, ↓reduceIte] at h; exact h2Ok (beq_iff_eq.mp c2) h
      · simp only [c2, Bool.false_eq_true, ↓reduceIte] at h
        by_cases c3 : op == t3
        · simp only [c3, ↓reduceIte] at h; exact h3Ok (beq_iff_eq.mp c3) h
        · simp only [c3, Bool.false_eq_true, ↓reduceIte] at h
          by_cases c4 : op == t4
          · simp only [c4, ↓reduceIte] at h; exact h4Ok (beq_iff_eq.mp c4) h
          · simp only [c4, Bool.false_eq_true, ↓reduceIte] at h
            by_cases c5 : op == t5
            · simp only [c5, ↓reduceIte] at h; exact h5Ok (beq_iff_eq.mp c5) h
            · simp only [c5, Bool.false_eq_true, ↓reduceIte, fail_ok_iff] at h

/-- Declarative zero-overhead `svm_dispatch op with | 0 => ... | 1 => ...` macro. -/
syntax svmDispatchArm := optional("|") term:arg "=>" term
syntax (name := svmDispatchTerm) "svm_dispatch " term " with " (colGt svmDispatchArm)+ : term

macro_rules
  | `(svm_dispatch $op with $arms:svmDispatchArm*) => do
    let mut pairs : List (Lean.Term × Lean.Term) := []
    for a in arms do
      match a with
      | `(svmDispatchArm| $[|]? $t => $h) => pairs := pairs ++ [(t, h)]
      | _ => Lean.Macro.throwUnsupported
    match pairs with
    | [(t0, h0), (t1, h1)] => `(LeanSVM.Verify.dispatch2 $op $t0 $t1 $h0 $h1)
    | [(t0, h0), (t1, h1), (t2, h2)] => `(LeanSVM.Verify.dispatch3 $op $t0 $t1 $t2 $h0 $h1 $h2)
    | [(t0, h0), (t1, h1), (t2, h2), (t3, h3)] => `(LeanSVM.Verify.dispatch4 $op $t0 $t1 $t2 $t3 $h0 $h1 $h2 $h3)
    | [(t0, h0), (t1, h1), (t2, h2), (t3, h3), (t4, h4)] =>
      `(LeanSVM.Verify.dispatch5 $op $t0 $t1 $t2 $t3 $t4 $h0 $h1 $h2 $h3 $h4)
    | [(t0, h0), (t1, h1), (t2, h2), (t3, h3), (t4, h4), (t5, h5)] =>
      `(LeanSVM.Verify.dispatch6 $op $t0 $t1 $t2 $t3 $t4 $t5 $h0 $h1 $h2 $h3 $h4 $h5)
    | ps =>
      let mut acc ← `(LeanSVM.SolanaM.fail LeanSVM.Err.invalidInstructionData)
      for (t, h) in ps.reverse do
        acc ← `(if $op == $t then $h else $acc)
      pure acc

/-- Exact `Nat` increment for a bounded `UInt64` loop counter (`idx < bound`). -/
theorem u64_succ_toNat {x bound : UInt64} (h : x < bound) :
    (x + 1).toNat = x.toNat + 1 := by
  have hlt := UInt64.lt_iff_toNat_lt.mp h
  have h1 : (1 : UInt64).toNat = 1 := rfl
  have hlt64 : x.toNat + 1 < 2 ^ 64 := Nat.lt_of_le_of_lt hlt bound.toNat_lt
  rw [u64_add_toNat_noWrap (by omega), h1]

/-- Lift `i < bound.toNat` to `UInt64.ofNat i < bound`. -/
theorem u64_ofNat_lt_of_lt {i : Nat} {bound : UInt64} (h : i < bound.toNat) :
    UInt64.ofNat i < bound := by
  apply UInt64.lt_iff_toNat_lt.mpr
  rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (Nat.lt_trans h bound.toNat_lt)]
  exact h

/-- Successor identity `UInt64.ofNat (i + 1) = UInt64.ofNat i + 1` for `i < bound.toNat`. -/
theorem u64_ofNat_succ_eq {i : Nat} {bound : UInt64} (h : i < bound.toNat) :
    UInt64.ofNat (i + 1) = UInt64.ofNat i + 1 := by
  have hLt := u64_ofNat_lt_of_lt h
  apply UInt64.toNat_inj.mp
  have hLt64 : i + 1 < 2 ^ 64 := Nat.lt_of_le_of_lt h bound.toNat_lt
  rw [u64_succ_toNat hLt, UInt64.toNat_ofNat', Nat.mod_eq_of_lt hLt64,
      UInt64.toNat_ofNat', Nat.mod_eq_of_lt (Nat.lt_trans h bound.toNat_lt)]

/-- Byte-free `Nat` arithmetic spec for `checkedAdd64`. -/
theorem checkedAdd64_toNat {a b r : UInt64} {s s' : SvmState}
    (h : checkedAdd64 a b s = .ok r s') :
    s' = s ∧ a.toNat + b.toNat < 2 ^ 64 ∧ r = a + b ∧ r.toNat = a.toNat + b.toNat := by
  obtain ⟨hnw, hr, hNat, hs⟩ := (checkedAdd64_ok_iff a b r s s').mp h
  exact ⟨hs, hnw, hr, hNat⟩

/-- Invariant rule for tail-recursive ascending `UInt64` loops (`idx = 0 .. count - 1`). -/
theorem u64CountLoop_inv {α : Type} (count : UInt64)
    (loop : UInt64 → α → SolanaM α) (Inv : Nat → α → SvmState → Prop)
    (hBase : ∀ (i : Nat) (a : α) (s : SvmState) (r : α) (s' : SvmState),
      count.toNat ≤ i → i ≤ count.toNat → Inv i a s → loop (UInt64.ofNat i) a s = .ok r s' → r = a ∧ s' = s)
    (hStep : ∀ (i : Nat) (a : α) (s : SvmState) (r : α) (s' : SvmState),
      i < count.toNat → Inv i a s → loop (UInt64.ofNat i) a s = .ok r s' →
      ∃ a1 s1, Inv (i + 1) a1 s1 ∧ loop (UInt64.ofNat (i + 1)) a1 s1 = .ok r s')
    {init : α} {s : SvmState} {res : α} {s' : SvmState}
    (hInit : Inv 0 init s) (hOk : loop 0 init s = .ok res s') :
    Inv count.toNat res s' :=
  boundedLoop_preserves_inv count.toNat (fun i a => loop (UInt64.ofNat i) a)
    (fun i a st => i ≤ count.toNat ∧ Inv i a st)
    (fun r st => Inv count.toNat r st)
    (fun i a st r st' hGe ⟨hLe, hI⟩ hL => by
      have hEq : i = count.toNat := Nat.le_antisymm hLe hGe
      subst hEq
      rcases hBase count.toNat a st r st' (Nat.le_refl _) (Nat.le_refl _) hI hL with ⟨rfl, rfl⟩
      exact hI)
    (fun i a st r st' hLt ⟨_, hI⟩ hL => by
      rcases hStep i a st r st' hLt hI hL with ⟨a1, s1, hI1, hL1⟩
      exact Or.inr ⟨a1, s1, ⟨hLt, hI1⟩, hL1⟩)
    0 init s res s' ⟨Nat.zero_le _, hInit⟩ hOk

/-- Functional `List.foldl` equivalence for pure ascending `UInt64` loops (`idx = 0 .. count - 1`). -/
theorem u64CountLoop_pure_fold {α : Type} (count : UInt64)
    (loop : UInt64 → α → SolanaM α) (step : UInt64 → α → α)
    (hBase : ∀ (a : α) (s : SvmState) (r : α) (s' : SvmState),
      loop count a s = .ok r s' → r = a ∧ s' = s)
    (hStep : ∀ (idx : UInt64) (a : α) (s : SvmState) (r : α) (s' : SvmState),
      idx < count → loop idx a s = .ok r s' →
      loop (idx + 1) (step idx a) s = .ok r s')
    {init : α} {s : SvmState} {res : α} {s' : SvmState}
    (hOk : loop 0 init s = .ok res s') :
    s' = s ∧ res = (List.finRange count.toNat).foldl (fun acc j => step (UInt64.ofNat j.val) acc) init := by
  have hInv := u64CountLoop_inv count loop
    (fun k a st => st = s ∧ a = ((List.finRange count.toNat).take k).foldl
      (fun acc j => step (UInt64.ofNat j.val) acc) init)
    (fun i a st r st' hGe hLe ⟨hSt, hAcc⟩ hL => by
      have hEq : i = count.toNat := Nat.le_antisymm hLe hGe
      subst hEq; rw [UInt64.ofNat_toNat] at hL
      exact hBase a st r st' hL)
    (fun i a st r st' hLt ⟨hSt, hAcc⟩ hL => by
      rw [hSt] at hL
      have hiU : UInt64.ofNat i < count := UInt64.lt_iff_toNat_lt.mpr (by
        rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (Nat.lt_trans hLt count.toNat_lt)]; exact hLt)
      have hSucc : UInt64.ofNat (i + 1) = UInt64.ofNat i + 1 := by
        apply UInt64.toNat_inj.mp
        have h1 : (1 : UInt64).toNat = 1 := rfl
        have hiN : (UInt64.ofNat i).toNat = i := by
          rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (Nat.lt_trans hLt count.toNat_lt)]
        have hLt64 : i + 1 < 2 ^ 64 := Nat.lt_of_le_of_lt hLt count.toNat_lt
        rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hLt64, u64_add_toNat_noWrap (by omega), hiN, h1]
      refine ⟨step (UInt64.ofNat i) a, s, ⟨rfl, ?_⟩, ?_⟩
      · rw [List.take_succ_eq_append_getElem (by simpa using hLt), List.foldl_append, List.foldl_cons, List.foldl_nil]
        simp [hAcc]
      · rw [hSucc]; exact hStep (UInt64.ofNat i) a s r st' hiU hL)
    ⟨rfl, by simp⟩ hOk
  simpa [List.take_of_length_le (by simp : (List.finRange count.toNat).length ≤ count.toNat)] using hInv

/-- Multi-transaction `ProgramAgaveTrace` lifter for standard top-level programs (`defaultCpiHandler`). -/
theorem programAgaveTrace_preserves_target {progId : Pubkey} {prog : SvmProgram}
    {isOffCurve : IsOffCurvePda} {isProgPda allowedSigners : Pubkey → Prop}
    {Inv : Chain → Prop}
    (hTarget : ∀ c metas signers ix sPost, Inv c →
      AgaveTxBounds c metas signers ix →
      (∀ k ∈ signers, allowedSigners k ∧ ¬ isOffCurve k) →
      prog ACC_MEM_LO (serializeTx c metas signers ix progId) = .ok () sPost →
      Inv (commitTx c metas signers sPost))
    (hTick : ∀ c1 c2, Inv c1 → c1.slot.toNat ≤ c2.slot.toNat → c2.accts = c1.accts → Inv c2)
    (hExt : ∀ extProgId c1 c2, Inv c1 → extProgId ≠ progId →
      AgaveExternalIxStep extProgId isOffCurve isProgPda allowedSigners c1 c2 → Inv c2)
    {c0 cN : Chain} (hInit : Inv c0)
    (hTr : ProgramAgaveTrace progId prog isOffCurve isProgPda allowedSigners (fun _ => False) (fun _ => False) c0 cN) :
    Inv cN := by
  refine trace_preserves_inv_of_step hTick hExt ?_ hInit hTr
  intro c metas signers ix hCpi hInv hB _ hKind hSign
  rcases hKind with rfl | hFalse
  · have hSign' : ∀ k ∈ signers, allowedSigners k ∧ ¬ isOffCurve k := fun k hk => by
      rcases hSign k hk with hOk | ⟨hF, _⟩
      · exact hOk
      · exact False.elim hF
    exact executeChainTxn_preserves hInv (fun sPost hOk => hTarget c metas signers ix sPost hInv hB hSign' hOk)
  · exact False.elim hFalse


end LeanSVM.Verify
