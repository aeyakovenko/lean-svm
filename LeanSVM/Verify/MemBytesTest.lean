import LeanSVM.Verify.MemBytes
import LeanSVM.Verify.Hygiene

/-!
Tests & hygiene audit for `LeanSVM.Verify.MemBytes` (`lean-svm#151`).
-/

set_option autoImplicit false

namespace LeanSVM.Verify.MemBytesTest

open LeanSVM LeanSVM.Verify LeanSVM.Verify.MemBytes

/-- Non-vacuous witness: writing u64/u32/u16/u8 and reading back bytes and disjoint fields. -/
theorem write_read_byte_roundtrip (s : SvmState) (base : Ptr)
    (hNW : base.toNat + 64 ≤ 2 ^ 64) (v64 : UInt64) (v32 : UInt32) (v16 : UInt16) :
    let s1 := s.writeU64 base v64
    let s2 := s1.writeU32 (base + 8) v32
    let s3 := s2.writeU16 (base + 12) v16
    s3.readU64 base = v64 ∧
    s3.readU32 (base + 8) = v32 ∧
    s3.readU16 (base + 12) = v16 ∧
    s3.mem (base + 3) = (v64 >>> 24).toUInt8 := by
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have h12 : (12 : UInt64).toNat = 12 := rfl
  have h3 : (3 : UInt64).toNat = 3 := rfl
  have hb8 : (base + 8).toNat = base.toNat + 8 := by rw [u64_add_toNat_noWrap (by omega), h8]
  have hb12 : (base + 12).toNat = base.toNat + 12 := by rw [u64_add_toNat_noWrap (by omega), h12]
  have hb3 : (base + 3).toNat = base.toNat + 3 := by rw [u64_add_toNat_noWrap (by omega), h3]
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hEq :
        (((s.writeU64 base v64).writeU32 (base + 8) v32).writeU16 (base + 12) v16).readU64 base =
          (s.writeU64 base v64).readU64 base :=
      readU64_of_mem_eq (by omega) (fun x hx1 hx2 => by
        rw [writeU16_mem_outside _ (base + 12) x v16 (by omega) (Or.inl (by omega)),
          writeU32_mem_outside _ (base + 8) x v32 (by omega) (Or.inl (by omega))])
    rw [hEq, readU64_writeU64_self]
  · have hEq :
        (((s.writeU64 base v64).writeU32 (base + 8) v32).writeU16 (base + 12) v16).readU32 (base + 8) =
          ((s.writeU64 base v64).writeU32 (base + 8) v32).readU32 (base + 8) :=
      readU32_of_mem_eq (by omega) (fun x hx1 hx2 =>
        writeU16_mem_outside _ (base + 12) x v16 (by omega) (Or.inl (by omega)))
    rw [hEq, readU32_writeU32_self]
  · exact readU16_writeU16_self _ (base + 12) v16
  · rw [writeU16_mem_outside _ (base + 12) (base + 3) v16 (by omega) (Or.inl (by omega)),
      writeU32_mem_outside _ (base + 8) (base + 3) v32 (by omega) (Or.inl (by omega))]
    exact writeU64_mem_byte s base v64 (k := 3) (by decide)

/-- Self-write idempotence simplifies directly under `simp` for all widths. -/
theorem self_write_idempotent_all (s : SvmState) (a : Ptr) :
    writePubkey ((((s.writeU8 a (s.readU8 a)).writeU16 a (s.readU16 a)).writeU32 a
      (s.readU32 a)).writeU64 a (s.readU64 a)) a (readPubkey s a) = s := by
  simp

/-- Memory-to-`ByteArray` readback across u16/u32/u64/Pubkey in one shot. -/
theorem mem_to_byteArray_all (s : SvmState) (base : Ptr) (ba : ByteArray)
    (hSz : 48 ≤ ba.size)
    (hMem : ∀ j < ba.size, s.mem (base + UInt64.ofNat j) = byteArrayRead ba j) :
    s.readU16 (base + 2) = byteArrayReadU16 ba 2 ∧
    s.readU32 (base + 4) = byteArrayReadU32 ba 4 ∧
    s.readU64 (base + 8) = byteArrayReadU64 ba 8 ∧
    readPubkey s (base + 16) = byteArrayReadPubkey ba 16 :=
  ⟨readU16_byteArray_at_of_mem (by
      change 2 + 2 ≤ ba.size
      omega) hMem,
   readU32_byteArray_at_of_mem (by
      change 4 + 4 ≤ ba.size
      omega) hMem,
   readU64_byteArray_at_of_mem (by
      change 8 + 8 ≤ ba.size
      omega) hMem,
   readPubkey_byteArray_at_of_mem (by
      change 16 + 32 ≤ ba.size
      omega) hMem⟩

/-- Byte-congruence transfers u16/u32/u64/Pubkey reads between two `ByteArray`s. -/
theorem byteArray_congr_all (ba1 ba2 : ByteArray)
    (h : ∀ i < 32, byteArrayRead ba1 i = byteArrayRead ba2 i) :
    byteArrayReadU16 ba1 0 = byteArrayReadU16 ba2 0 ∧
    byteArrayReadU32 ba1 0 = byteArrayReadU32 ba2 0 ∧
    byteArrayReadU64 ba1 0 = byteArrayReadU64 ba2 0 ∧
    byteArrayReadPubkey ba1 0 = byteArrayReadPubkey ba2 0 :=
  ⟨byteArrayReadU16_congr (fun i hi => by simpa using h i (by omega)),
   byteArrayReadU32_congr (fun i hi => by simpa using h i (by omega)),
   byteArrayReadU64_congr (fun i hi => by simpa using h i (by omega)),
   byteArrayReadPubkey_congr (fun i hi => by simpa using h i (by omega))⟩

/-- Zero-memory readback for u16/u32/u64/Pubkey (`lean-svm#151`). -/
theorem zero_of_mem_zero_all (s : SvmState) (p : Ptr)
    (h : ∀ i < 32, s.mem (p + UInt64.ofNat i) = 0) :
    s.readU16 p = 0 ∧ s.readU32 p = 0 ∧ s.readU64 p = 0 ∧ readPubkey s p = Pubkey.zero :=
  ⟨readU16_zero_of_mem_zero (fun i hi => h i (by omega)),
   readU32_zero_of_mem_zero (fun i hi => h i (by omega)),
   readU64_zero_of_mem_zero (fun i hi => h i (by omega)),
   readPubkey_zero_of_mem_zero h⟩

/-- 1-line fixed-stride slot-array preservation (`orderPtrAt` / `FillBooks` pattern). -/
theorem stride_slot_pres_example (s : SvmState) (base : Ptr) (v : UInt64)
    (hNW : base.toNat + 16 * 64 ≤ 2 ^ 64) :
    (s.writeU64 (base + UInt64.ofNat (2 * 64) + UInt64.ofNat 16) v).readU64
        (base + UInt64.ofNat (5 * 64) + UInt64.ofNat 16) =
      s.readU64 (base + UInt64.ofNat (5 * 64) + UInt64.ofNat 16) ∧
    (s.writeU64 (base + UInt64.ofNat (2 * 64) + UInt64.ofNat 16) v).readU64
        (base + UInt64.ofNat (2 * 64) + UInt64.ofNat 32) =
      s.readU64 (base + UInt64.ofNat (2 * 64) + UInt64.ofNat 32) :=
  ⟨readU64_writeU64_stride_ne s base v hNW (by decide) (by decide) (by decide) (by decide) (by decide),
   readU64_writeU64_stride_field_ne s base v hNW (by decide) (by decide) (by decide) (by decide)⟩

/-- Unified distinct-slot-OR-disjoint-field preservation, including `u8` write preserving `u64`. -/
theorem stride_slot_disj_u8_u64 (s : SvmState) (base : Ptr) (wIdx rIdx : Nat) (b : UInt8) (v : UInt64)
    (hNW : base.toNat + 16 * 64 ≤ 2 ^ 64) (hw : wIdx < 16) (hr : rIdx < 16) :
    (s.writeU8 (base + UInt64.ofNat (wIdx * 64) + UInt64.ofNat 0) b).readU64
        (base + UInt64.ofNat (rIdx * 64) + UInt64.ofNat 8) =
      s.readU64 (base + UInt64.ofNat (rIdx * 64) + UInt64.ofNat 8) ∧
    (s.writeU64 (base + UInt64.ofNat (wIdx * 64) + UInt64.ofNat 16) v).readU64
        (base + UInt64.ofNat (rIdx * 64) + UInt64.ofNat 24) =
      s.readU64 (base + UInt64.ofNat (rIdx * 64) + UInt64.ofNat 24) :=
  ⟨readU64_writeU8_stride_disj s base b hNW hw hr (by decide) (by decide) (Or.inr (Or.inr (by decide))),
   readU64_writeU64_stride_disj s base v hNW hw hr (by decide) (by decide) (Or.inr (Or.inr (by decide)))⟩

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.MemBytes."
#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.MemBytesTest."

end LeanSVM.Verify.MemBytesTest
