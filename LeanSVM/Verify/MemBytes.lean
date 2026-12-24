import LeanSVM.Verify.MemBytesCore

/-!
# LeanSVM.Verify.MemBytes

Outside-span write preservation, self-write idempotence, zero-memory readback, cross-width
disjoint read-after-write, and fixed-stride slot-array field-preservation lemmas (`lean-svm#151`).

Re-exports all byte-congruence, `ByteArray` readback, and byte-level read/write lemmas from
`LeanSVM.Verify.MemBytesCore` under the unified `LeanSVM.Verify.MemBytes` namespace.

Pure Lean 4 kernel proofs, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

namespace LeanSVM.Verify.MemBytes

open LeanSVM LeanSVM.Verify

/-! ### 5. Outside-Span Write Preservation (`@[simp]`-Ready) -/

@[simp] theorem writeU8_mem_outside (s : SvmState) (a x : UInt64) (v : UInt8)
    (h : x ≠ a) : (s.writeU8 a v).mem x = s.mem x :=
  mem_writeU8_ne s a x v h

@[simp] theorem writeU16_mem_outside (s : SvmState) (a x : UInt64) (v : UInt16)
    (hNW : a.toNat + 2 ≤ 2 ^ 64) (h : x.toNat < a.toNat ∨ a.toNat + 2 ≤ x.toNat) :
    (s.writeU16 a v).mem x = s.mem x :=
  mem_writeU16_outside s a x v hNW (by
    intro hin
    unfold inSpan at hin
    have h2 : (2 : UInt64).toNat = 2 := rfl
    omega)

@[simp] theorem writeU32_mem_outside (s : SvmState) (a x : UInt64) (v : UInt32)
    (hNW : a.toNat + 4 ≤ 2 ^ 64) (h : x.toNat < a.toNat ∨ a.toNat + 4 ≤ x.toNat) :
    (s.writeU32 a v).mem x = s.mem x :=
  mem_writeU32_outside s a x v hNW (by
    intro hin
    unfold inSpan at hin
    have h4 : (4 : UInt64).toNat = 4 := rfl
    omega)

@[simp] theorem writeU64_mem_outside (s : SvmState) (a x v : UInt64)
    (hNW : a.toNat + 8 ≤ 2 ^ 64) (h : x.toNat < a.toNat ∨ a.toNat + 8 ≤ x.toNat) :
    (s.writeU64 a v).mem x = s.mem x :=
  mem_writeU64_outside_span s a x v hNW (by
    intro hin
    unfold inSpan at hin
    have h8 : (8 : UInt64).toNat = 8 := rfl
    omega)

@[simp] theorem writePubkey_mem_outside (s : SvmState) (a x : UInt64) (k : Pubkey)
    (hNW : a.toNat + 32 ≤ 2 ^ 64) (h : x.toNat < a.toNat ∨ a.toNat + 32 ≤ x.toNat) :
    (writePubkey s a k).mem x = s.mem x :=
  mem_writePubkey_outside_span s a x k hNW (by
    intro hin
    unfold inSpan at hin
    have h32 : (32 : UInt64).toNat = 32 := rfl
    omega)

/-! ### 6. Self-Write Idempotence & Read-After-Write -/

@[simp] theorem writeU8_mem_self (s : SvmState) (a : UInt64) :
    s.writeU8 a (s.mem a) = s := by
  change { s with mem := (s.writeU8 a (s.mem a)).mem } = s
  apply svmState_with_mem_self
  funext x
  by_cases hx : x = a
  · subst hx
    simp [SvmState.writeU8]
  · simp [SvmState.writeU8, hx]

@[simp] theorem writeU8_readU8_self (s : SvmState) (a : UInt64) :
    s.writeU8 a (s.readU8 a) = s :=
  writeU8_mem_self s a

@[simp] theorem writeU16_readU16_self (s : SvmState) (a : UInt64) :
    s.writeU16 a (s.readU16 a) = s := by
  change { s with mem := (s.writeU16 a (s.readU16 a)).mem } = s
  apply svmState_with_mem_self
  funext x
  by_cases h0 : x = a
  · subst h0
    have h := writeU16_mem_byte s x (s.readU16 x) (k := 0) (by decide)
    rw [u64_add_ofNat_zero] at h
    rw [h]
    simpa [u64_add_ofNat_zero] using readU16_mem_byte s x (k := 0) (by decide)
  · by_cases h1 : x = a + 1
    · subst h1
      exact (writeU16_mem_byte s a (s.readU16 a) (k := 1) (by decide)).trans
        (readU16_mem_byte s a (k := 1) (by decide))
    · simp [SvmState.writeU16, SvmState.writeU8, h0, h1]

@[simp] theorem writeU32_readU32_self (s : SvmState) (a : UInt64) :
    s.writeU32 a (s.readU32 a) = s := by
  change { s with mem := (s.writeU32 a (s.readU32 a)).mem } = s
  apply svmState_with_mem_self
  funext x
  by_cases h0 : x = a
  · subst h0
    simpa [u64_add_ofNat_zero] using
      (writeU32_mem_byte s x (s.readU32 x) (k := 0) (by decide)).trans
        (readU32_mem_byte s x (k := 0) (by decide))
  · by_cases h1 : x = a + 1
    · subst h1
      exact (writeU32_mem_byte s a (s.readU32 a) (k := 1) (by decide)).trans
        (readU32_mem_byte s a (k := 1) (by decide))
    · by_cases h2 : x = a + 2
      · subst h2
        exact (writeU32_mem_byte s a (s.readU32 a) (k := 2) (by decide)).trans
          (readU32_mem_byte s a (k := 2) (by decide))
      · by_cases h3 : x = a + 3
        · subst h3
          exact (writeU32_mem_byte s a (s.readU32 a) (k := 3) (by decide)).trans
            (readU32_mem_byte s a (k := 3) (by decide))
        · exact writeU32_mem_ne_offsets s a x (s.readU32 a) h0 h1 h2 h3

@[simp] theorem writeU64_readU64_self (s : SvmState) (a : UInt64) :
    s.writeU64 a (s.readU64 a) = s := by
  change { s with mem := (s.writeU64 a (s.readU64 a)).mem } = s
  apply svmState_with_mem_self
  funext x
  by_cases hIn : ∃ k < 8, x = a + UInt64.ofNat k
  · obtain ⟨k, hk, rfl⟩ := hIn
    exact (writeU64_mem_byte s a (s.readU64 a) hk).trans (readU64_mem_byte s a hk)
  · have hNe : ∀ k < 8, x ≠ a + UInt64.ofNat k := fun k hk hx => hIn ⟨k, hk, hx⟩
    unfold SvmState.writeU64
    rw [writeU32_mem_ne_offsets _ (a + 4) x _
      (hNe 4 (by decide))
      (by
        have hp : a + 4 + 1 = a + UInt64.ofNat 5 := u64_add_ofNat_assoc a 4 1
        rw [hp]
        exact hNe 5 (by decide))
      (by
        have hp : a + 4 + 2 = a + UInt64.ofNat 6 := u64_add_ofNat_assoc a 4 2
        rw [hp]
        exact hNe 6 (by decide))
      (by
        have hp : a + 4 + 3 = a + UInt64.ofNat 7 := u64_add_ofNat_assoc a 4 3
        rw [hp]
        exact hNe 7 (by decide))]
    exact writeU32_mem_ne_offsets s a x _
      (by simpa [u64_add_ofNat_zero] using hNe 0 (by decide))
      (hNe 1 (by decide)) (hNe 2 (by decide)) (hNe 3 (by decide))

@[simp] theorem writePubkey_readPubkey_self (s : SvmState) (a : UInt64) :
    writePubkey s a (readPubkey s a) = s := by
  unfold writePubkey readPubkey
  simp only [writeU64_readU64_self]

@[simp] theorem readU8_writeU8_self (s : SvmState) (a : UInt64) (v : UInt8) :
    (s.writeU8 a v).readU8 a = v := readU8_writeU8_same s a v

@[simp] theorem readU16_writeU16_self (s : SvmState) (a : UInt64) (v : UInt16) :
    (s.writeU16 a v).readU16 a = v := readU16_writeU16_same s a v

@[simp] theorem readU32_writeU32_self (s : SvmState) (a : UInt64) (v : UInt32) :
    (s.writeU32 a v).readU32 a = v := readU32_writeU32_same s a v

@[simp] theorem readU64_writeU64_self (s : SvmState) (a v : UInt64) :
    (s.writeU64 a v).readU64 a = v := SvmState.readU64_writeU64_same s a v

theorem readPubkey_writePubkey_self (s : SvmState) (a : UInt64) (k : Pubkey)
    (hNW : a.toNat + 32 ≤ 2 ^ 64) :
    readPubkey (writePubkey s a k) a = k := readPubkey_writePubkey_same s a k hNW

/-! ### 7. Zero-Memory Readback Lemmas (`read*_zero_of_mem_zero`) -/

theorem readU16_zero_of_mem_zero {s : SvmState} {p : Ptr}
    (h : ∀ i < 2, s.mem (p + UInt64.ofNat i) = 0) : s.readU16 p = 0 := by
  rw [readU16_congr (s2 := SvmState.empty) h]
  simp [SvmState.readU16, SvmState.empty]

theorem readU32_zero_of_mem_zero {s : SvmState} {p : Ptr}
    (h : ∀ i < 4, s.mem (p + UInt64.ofNat i) = 0) : s.readU32 p = 0 := by
  rw [readU32_congr (s2 := SvmState.empty) h]
  simp [SvmState.readU32, SvmState.empty]

theorem readU64_zero_of_mem_zero {s : SvmState} {p : Ptr}
    (h : ∀ i < 8, s.mem (p + UInt64.ofNat i) = 0) : s.readU64 p = 0 := by
  rw [readU64_congr (s2 := SvmState.empty) h]
  simp [SvmState.readU64, SvmState.readU32, SvmState.empty]

theorem readPubkey_zero_of_mem_zero {s : SvmState} {p : Ptr}
    (h : ∀ i < 32, s.mem (p + UInt64.ofNat i) = 0) : readPubkey s p = Pubkey.zero := by
  rw [readPubkey_congr (s2 := SvmState.empty) h]
  simp [readPubkey, SvmState.readU64, SvmState.readU32, SvmState.empty, Pubkey.zero]

/-! ### 8. Cross-Width Disjoint Read-After-Write Preservation -/

theorem readU8_writeU8_disj (s : SvmState) (w r : UInt64) (v : UInt8)
    (hDisj : r ≠ w) : (s.writeU8 w v).readU8 r = s.readU8 r :=
  writeU8_mem_outside s w r v hDisj

theorem readU8_writeU32_disj (s : SvmState) (w r : UInt64) (v : UInt32)
    (hwNW : w.toNat + 4 ≤ 2 ^ 64)
    (hDisj : r.toNat + 1 ≤ w.toNat ∨ w.toNat + 4 ≤ r.toNat) :
    (s.writeU32 w v).readU8 r = s.readU8 r :=
  writeU32_mem_outside s w r v hwNW (by omega)

theorem readU8_writeU64_disj (s : SvmState) (w r v : UInt64)
    (hwNW : w.toNat + 8 ≤ 2 ^ 64)
    (hDisj : r.toNat + 1 ≤ w.toNat ∨ w.toNat + 8 ≤ r.toNat) :
    (s.writeU64 w v).readU8 r = s.readU8 r :=
  writeU64_mem_outside s w r v hwNW (by omega)

theorem readU32_writeU8_disj (s : SvmState) (w r : UInt64) (v : UInt8)
    (hrNW : r.toNat + 4 ≤ 2 ^ 64)
    (hDisj : r.toNat + 4 ≤ w.toNat ∨ w.toNat + 1 ≤ r.toNat) :
    (s.writeU8 w v).readU32 r = s.readU32 r :=
  readU32_of_mem_eq hrNW (fun x hx1 hx2 =>
    writeU8_mem_outside s w x v (fun h => by
      subst h
      omega))

theorem readU32_writeU32_disj (s : SvmState) (w r : UInt64) (v : UInt32)
    (hwNW : w.toNat + 4 ≤ 2 ^ 64) (hrNW : r.toNat + 4 ≤ 2 ^ 64)
    (hDisj : r.toNat + 4 ≤ w.toNat ∨ w.toNat + 4 ≤ r.toNat) :
    (s.writeU32 w v).readU32 r = s.readU32 r :=
  readU32_of_mem_eq hrNW (fun x hx1 hx2 => writeU32_mem_outside s w x v hwNW (by omega))

theorem readU32_writeU64_disj (s : SvmState) (w r v : UInt64)
    (hwNW : w.toNat + 8 ≤ 2 ^ 64) (hrNW : r.toNat + 4 ≤ 2 ^ 64)
    (hDisj : r.toNat + 4 ≤ w.toNat ∨ w.toNat + 8 ≤ r.toNat) :
    (s.writeU64 w v).readU32 r = s.readU32 r :=
  readU32_of_mem_eq hrNW (fun x hx1 hx2 => writeU64_mem_outside s w x v hwNW (by omega))

theorem readU64_writeU8_disj (s : SvmState) (w r : UInt64) (v : UInt8)
    (hrNW : r.toNat + 8 ≤ 2 ^ 64)
    (hDisj : r.toNat + 8 ≤ w.toNat ∨ w.toNat + 1 ≤ r.toNat) :
    (s.writeU8 w v).readU64 r = s.readU64 r :=
  readU64_of_mem_eq hrNW (fun x hx1 hx2 =>
    writeU8_mem_outside s w x v (fun h => by
      subst h
      omega))

theorem readU64_writeU16_disj (s : SvmState) (w r : UInt64) (v : UInt16)
    (hwNW : w.toNat + 2 ≤ 2 ^ 64) (hrNW : r.toNat + 8 ≤ 2 ^ 64)
    (hDisj : r.toNat + 8 ≤ w.toNat ∨ w.toNat + 2 ≤ r.toNat) :
    (s.writeU16 w v).readU64 r = s.readU64 r :=
  readU64_of_mem_eq hrNW (fun x hx1 hx2 => writeU16_mem_outside s w x v hwNW (by omega))

theorem readU64_writeU32_disj (s : SvmState) (w r : UInt64) (v : UInt32)
    (hwNW : w.toNat + 4 ≤ 2 ^ 64) (hrNW : r.toNat + 8 ≤ 2 ^ 64)
    (hDisj : r.toNat + 8 ≤ w.toNat ∨ w.toNat + 4 ≤ r.toNat) :
    (s.writeU32 w v).readU64 r = s.readU64 r :=
  readU64_of_mem_eq hrNW (fun x hx1 hx2 => writeU32_mem_outside s w x v hwNW (by omega))

theorem readU64_writeU64_disj (s : SvmState) (w r v : UInt64)
    (hwNW : w.toNat + 8 ≤ 2 ^ 64) (hrNW : r.toNat + 8 ≤ 2 ^ 64)
    (hDisj : r.toNat + 8 ≤ w.toNat ∨ w.toNat + 8 ≤ r.toNat) :
    (s.writeU64 w v).readU64 r = s.readU64 r :=
  readU64_of_mem_eq hrNW (fun x hx1 hx2 => writeU64_mem_outside s w x v hwNW (by omega))

theorem readU64_writePubkey_disj (s : SvmState) (w r : UInt64) (k : Pubkey)
    (hwNW : w.toNat + 32 ≤ 2 ^ 64) (hrNW : r.toNat + 8 ≤ 2 ^ 64)
    (hDisj : r.toNat + 8 ≤ w.toNat ∨ w.toNat + 32 ≤ r.toNat) :
    (writePubkey s w k).readU64 r = s.readU64 r :=
  readU64_of_mem_eq hrNW (fun x hx1 hx2 => writePubkey_mem_outside s w x k hwNW (by omega))

theorem readPubkey_writeU64_disj (s : SvmState) (w r v : UInt64)
    (hwNW : w.toNat + 8 ≤ 2 ^ 64) (hrNW : r.toNat + 32 ≤ 2 ^ 64)
    (hDisj : r.toNat + 32 ≤ w.toNat ∨ w.toNat + 8 ≤ r.toNat) :
    readPubkey (s.writeU64 w v) r = readPubkey s r :=
  readPubkey_of_mem_eq hrNW (fun x hx1 hx2 => writeU64_mem_outside s w x v hwNW (by omega))

/-! ### 9. Fixed-Stride Slot-Array Field Disjointness & 1-Line Preservation -/

/-- Exact address arithmetic for a field at byte offset `fOff` inside slot `idx` of a fixed-stride
    table `[base, base + cap * stride)` without wrapping `2^64`. -/
theorem stride_field_toNat {base : Ptr} {stride cap idx fOff width : Nat}
    (hNW : base.toNat + cap * stride ≤ 2 ^ 64)
    (hIdx : idx < cap) (hField : fOff + width ≤ stride) (hW : 0 < width) :
    (base + UInt64.ofNat (idx * stride) + UInt64.ofNat fOff).toNat =
      base.toNat + idx * stride + fOff ∧
    (base + UInt64.ofNat (idx * stride) + UInt64.ofNat fOff).toNat + width ≤ 2 ^ 64 := by
  have hEnd : (idx + 1) * stride ≤ cap * stride := Nat.mul_le_mul_right stride hIdx
  rw [Nat.add_mul, Nat.one_mul] at hEnd
  have hIS : (UInt64.ofNat (idx * stride)).toNat = idx * stride := by
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  have hF : (UInt64.ofNat fOff).toNat = fOff := by
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  have hSlot : (base + UInt64.ofNat (idx * stride)).toNat = base.toNat + idx * stride := by
    rw [u64_add_toNat_noWrap (by omega), hIS]
  have hFull : (base + UInt64.ofNat (idx * stride) + UInt64.ofNat fOff).toNat =
      base.toNat + idx * stride + fOff := by
    rw [u64_add_toNat_noWrap (by omega), hSlot, hF]
  exact ⟨hFull, by omega⟩

/-- Two distinct slots `i ≠ j` in a fixed-stride table have disjoint field byte spans for any
    in-slot fields `(off1, w1)` and `(off2, w2)`. -/
theorem stride_slots_fields_disj {base : Ptr} {stride cap i j off1 w1 off2 w2 : Nat}
    (hNW : base.toNat + cap * stride ≤ 2 ^ 64)
    (hi : i < cap) (hj : j < cap) (hne : i ≠ j)
    (hf1 : off1 + w1 ≤ stride) (hf2 : off2 + w2 ≤ stride) (hw1 : 0 < w1) (hw2 : 0 < w2) :
    (base + UInt64.ofNat (i * stride) + UInt64.ofNat off1).toNat + w1 ≤
      (base + UInt64.ofNat (j * stride) + UInt64.ofNat off2).toNat ∨
    (base + UInt64.ofNat (j * stride) + UInt64.ofNat off2).toNat + w2 ≤
      (base + UInt64.ofNat (i * stride) + UInt64.ofNat off1).toNat := by
  have ⟨h1, _⟩ := stride_field_toNat hNW hi hf1 hw1
  have ⟨h2, _⟩ := stride_field_toNat hNW hj hf2 hw2
  rw [h1, h2]
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · have hm : (i + 1) * stride ≤ j * stride := Nat.mul_le_mul_right stride hlt
    rw [Nat.add_mul, Nat.one_mul] at hm
    exact Or.inl (by omega)
  · have hm : (j + 1) * stride ≤ i * stride := Nat.mul_le_mul_right stride hgt
    rw [Nat.add_mul, Nat.one_mul] at hm
    exact Or.inr (by omega)

/-- 1-liner: writing a `u64` field in slot `wIdx` preserves any `u64` field in any other slot
    `rIdx ≠ wIdx` of a fixed-stride slot array. -/
theorem readU64_writeU64_stride_ne (s : SvmState) (base : Ptr)
    {stride cap wIdx rIdx wOff rOff : Nat} (v : UInt64)
    (hNW : base.toNat + cap * stride ≤ 2 ^ 64)
    (hw : wIdx < cap) (hr : rIdx < cap) (hne : rIdx ≠ wIdx)
    (hfw : wOff + 8 ≤ stride) (hfr : rOff + 8 ≤ stride) :
    (s.writeU64 (base + UInt64.ofNat (wIdx * stride) + UInt64.ofNat wOff) v).readU64
        (base + UInt64.ofNat (rIdx * stride) + UInt64.ofNat rOff) =
      s.readU64 (base + UInt64.ofNat (rIdx * stride) + UInt64.ofNat rOff) :=
  readU64_writeU64_disj s _ _ v
    (stride_field_toNat hNW hw hfw (by decide)).2
    (stride_field_toNat hNW hr hfr (by decide)).2
    (stride_slots_fields_disj hNW hr hw hne hfr hfw (by decide) (by decide))

/-- 1-liner: writing a `u8` field in slot `wIdx` preserves any `u64` field in any other slot
    `rIdx ≠ wIdx` of a fixed-stride slot array. -/
theorem readU64_writeU8_stride_ne (s : SvmState) (base : Ptr)
    {stride cap wIdx rIdx wOff rOff : Nat} (v : UInt8)
    (hNW : base.toNat + cap * stride ≤ 2 ^ 64)
    (hw : wIdx < cap) (hr : rIdx < cap) (hne : rIdx ≠ wIdx)
    (hfw : wOff + 1 ≤ stride) (hfr : rOff + 8 ≤ stride) :
    (s.writeU8 (base + UInt64.ofNat (wIdx * stride) + UInt64.ofNat wOff) v).readU64
        (base + UInt64.ofNat (rIdx * stride) + UInt64.ofNat rOff) =
      s.readU64 (base + UInt64.ofNat (rIdx * stride) + UInt64.ofNat rOff) :=
  readU64_writeU8_disj s _ _ v
    (stride_field_toNat hNW hr hfr (by decide)).2
    (stride_slots_fields_disj hNW hr hw hne hfr hfw (by decide) (by decide))

/-- 1-liner: writing a `u64` field in slot `wIdx` preserves any `u8` field in any other slot
    `rIdx ≠ wIdx` of a fixed-stride slot array. -/
theorem readU8_writeU64_stride_ne (s : SvmState) (base : Ptr)
    {stride cap wIdx rIdx wOff rOff : Nat} (v : UInt64)
    (hNW : base.toNat + cap * stride ≤ 2 ^ 64)
    (hw : wIdx < cap) (hr : rIdx < cap) (hne : rIdx ≠ wIdx)
    (hfw : wOff + 8 ≤ stride) (hfr : rOff + 1 ≤ stride) :
    (s.writeU64 (base + UInt64.ofNat (wIdx * stride) + UInt64.ofNat wOff) v).readU8
        (base + UInt64.ofNat (rIdx * stride) + UInt64.ofNat rOff) =
      s.readU8 (base + UInt64.ofNat (rIdx * stride) + UInt64.ofNat rOff) :=
  readU8_writeU64_disj s _ _ v
    (stride_field_toNat hNW hw hfw (by decide)).2
    (stride_slots_fields_disj hNW hr hw hne hfr hfw (by decide) (by decide))

/-- 1-liner: writing a `u64` field in slot `wIdx` preserves any `u32` field in any other slot
    `rIdx ≠ wIdx` of a fixed-stride slot array. -/
theorem readU32_writeU64_stride_ne (s : SvmState) (base : Ptr)
    {stride cap wIdx rIdx wOff rOff : Nat} (v : UInt64)
    (hNW : base.toNat + cap * stride ≤ 2 ^ 64)
    (hw : wIdx < cap) (hr : rIdx < cap) (hne : rIdx ≠ wIdx)
    (hfw : wOff + 8 ≤ stride) (hfr : rOff + 4 ≤ stride) :
    (s.writeU64 (base + UInt64.ofNat (wIdx * stride) + UInt64.ofNat wOff) v).readU32
        (base + UInt64.ofNat (rIdx * stride) + UInt64.ofNat rOff) =
      s.readU32 (base + UInt64.ofNat (rIdx * stride) + UInt64.ofNat rOff) :=
  readU32_writeU64_disj s _ _ v
    (stride_field_toNat hNW hw hfw (by decide)).2
    (stride_field_toNat hNW hr hfr (by decide)).2
    (stride_slots_fields_disj hNW hr hw hne hfr hfw (by decide) (by decide))

/-- 1-liner: writing a `u64` field at offset `wOff` preserves a disjoint `u64` field at `rOff`
    within the same slot of a fixed-stride slot array. -/
theorem readU64_writeU64_stride_field_ne (s : SvmState) (base : Ptr)
    {stride cap idx wOff rOff : Nat} (v : UInt64)
    (hNW : base.toNat + cap * stride ≤ 2 ^ 64)
    (hIdx : idx < cap) (hfw : wOff + 8 ≤ stride) (hfr : rOff + 8 ≤ stride)
    (hFieldDisj : rOff + 8 ≤ wOff ∨ wOff + 8 ≤ rOff) :
    (s.writeU64 (base + UInt64.ofNat (idx * stride) + UInt64.ofNat wOff) v).readU64
        (base + UInt64.ofNat (idx * stride) + UInt64.ofNat rOff) =
      s.readU64 (base + UInt64.ofNat (idx * stride) + UInt64.ofNat rOff) := by
  have ⟨hW, hWNW⟩ := stride_field_toNat hNW hIdx hfw (by decide)
  have ⟨hR, hRNW⟩ := stride_field_toNat hNW hIdx hfr (by decide)
  exact readU64_writeU64_disj s _ _ v hWNW hRNW (by
    rw [hW, hR]
    omega)

/-- 1-liner: writing a `u8` field at offset `wOff` preserves a disjoint `u64` field at `rOff`
    within the same slot of a fixed-stride slot array. -/
theorem readU64_writeU8_stride_field_ne (s : SvmState) (base : Ptr)
    {stride cap idx wOff rOff : Nat} (v : UInt8)
    (hNW : base.toNat + cap * stride ≤ 2 ^ 64)
    (hIdx : idx < cap) (hfw : wOff + 1 ≤ stride) (hfr : rOff + 8 ≤ stride)
    (hFieldDisj : rOff + 8 ≤ wOff ∨ wOff + 1 ≤ rOff) :
    (s.writeU8 (base + UInt64.ofNat (idx * stride) + UInt64.ofNat wOff) v).readU64
        (base + UInt64.ofNat (idx * stride) + UInt64.ofNat rOff) =
      s.readU64 (base + UInt64.ofNat (idx * stride) + UInt64.ofNat rOff) := by
  have ⟨hW, _⟩ := stride_field_toNat hNW hIdx hfw (by decide)
  have ⟨hR, hRNW⟩ := stride_field_toNat hNW hIdx hfr (by decide)
  exact readU64_writeU8_disj s _ _ v hRNW (by
    rw [hW, hR]
    omega)

/-- Combined slot-or-field disjointness in a fixed-stride table: either the slots differ (`i ≠ j`)
    or the two in-slot field ranges `(off1, w1)` and `(off2, w2)` are disjoint. -/
theorem stride_slots_or_fields_disj {base : Ptr} {stride cap i j off1 w1 off2 w2 : Nat}
    (hNW : base.toNat + cap * stride ≤ 2 ^ 64)
    (hi : i < cap) (hj : j < cap)
    (hf1 : off1 + w1 ≤ stride) (hf2 : off2 + w2 ≤ stride) (hw1 : 0 < w1) (hw2 : 0 < w2)
    (hDisj : i ≠ j ∨ off1 + w1 ≤ off2 ∨ off2 + w2 ≤ off1) :
    (base + UInt64.ofNat (i * stride) + UInt64.ofNat off1).toNat + w1 ≤
      (base + UInt64.ofNat (j * stride) + UInt64.ofNat off2).toNat ∨
    (base + UInt64.ofNat (j * stride) + UInt64.ofNat off2).toNat + w2 ≤
      (base + UInt64.ofNat (i * stride) + UInt64.ofNat off1).toNat := by
  rcases hDisj with hne | hfield
  · exact stride_slots_fields_disj hNW hi hj hne hf1 hf2 hw1 hw2
  · by_cases hEq : i = j
    · subst hEq
      have ⟨h1, _⟩ := stride_field_toNat hNW hi hf1 hw1
      have ⟨h2, _⟩ := stride_field_toNat hNW hi hf2 hw2
      rw [h1, h2]
      omega
    · exact stride_slots_fields_disj hNW hi hj hEq hf1 hf2 hw1 hw2

/-- Unified fixed-stride preservation: a `u64` write at `(wIdx, wOff)` preserves a `u64` read at
    `(rIdx, rOff)` whenever either slots differ (`rIdx ≠ wIdx`) or fields are disjoint. -/
theorem readU64_writeU64_stride_disj (s : SvmState) (base : Ptr)
    {stride cap wIdx rIdx wOff rOff : Nat} (v : UInt64)
    (hNW : base.toNat + cap * stride ≤ 2 ^ 64)
    (hw : wIdx < cap) (hr : rIdx < cap)
    (hfw : wOff + 8 ≤ stride) (hfr : rOff + 8 ≤ stride)
    (hDisj : rIdx ≠ wIdx ∨ rOff + 8 ≤ wOff ∨ wOff + 8 ≤ rOff) :
    (s.writeU64 (base + UInt64.ofNat (wIdx * stride) + UInt64.ofNat wOff) v).readU64
        (base + UInt64.ofNat (rIdx * stride) + UInt64.ofNat rOff) =
      s.readU64 (base + UInt64.ofNat (rIdx * stride) + UInt64.ofNat rOff) :=
  readU64_writeU64_disj s _ _ v
    (stride_field_toNat hNW hw hfw (by decide)).2
    (stride_field_toNat hNW hr hfr (by decide)).2
    (stride_slots_or_fields_disj hNW hr hw hfr hfw (by decide) (by decide) hDisj)

/-- Unified fixed-stride preservation: a `u8` write at `(wIdx, wOff)` preserves a `u64` read at
    `(rIdx, rOff)` whenever either slots differ (`rIdx ≠ wIdx`) or fields are disjoint. -/
theorem readU64_writeU8_stride_disj (s : SvmState) (base : Ptr)
    {stride cap wIdx rIdx wOff rOff : Nat} (v : UInt8)
    (hNW : base.toNat + cap * stride ≤ 2 ^ 64)
    (hw : wIdx < cap) (hr : rIdx < cap)
    (hfw : wOff + 1 ≤ stride) (hfr : rOff + 8 ≤ stride)
    (hDisj : rIdx ≠ wIdx ∨ rOff + 8 ≤ wOff ∨ wOff + 1 ≤ rOff) :
    (s.writeU8 (base + UInt64.ofNat (wIdx * stride) + UInt64.ofNat wOff) v).readU64
        (base + UInt64.ofNat (rIdx * stride) + UInt64.ofNat rOff) =
      s.readU64 (base + UInt64.ofNat (rIdx * stride) + UInt64.ofNat rOff) :=
  readU64_writeU8_disj s _ _ v
    (stride_field_toNat hNW hr hfr (by decide)).2
    (stride_slots_or_fields_disj hNW hr hw hfr hfw (by decide) (by decide) hDisj)

/-- Unified fixed-stride preservation: a `u64` write at `(wIdx, wOff)` preserves a `u8` read at
    `(rIdx, rOff)` whenever either slots differ (`rIdx ≠ wIdx`) or fields are disjoint. -/
theorem readU8_writeU64_stride_disj (s : SvmState) (base : Ptr)
    {stride cap wIdx rIdx wOff rOff : Nat} (v : UInt64)
    (hNW : base.toNat + cap * stride ≤ 2 ^ 64)
    (hw : wIdx < cap) (hr : rIdx < cap)
    (hfw : wOff + 8 ≤ stride) (hfr : rOff + 1 ≤ stride)
    (hDisj : rIdx ≠ wIdx ∨ rOff + 1 ≤ wOff ∨ wOff + 8 ≤ rOff) :
    (s.writeU64 (base + UInt64.ofNat (wIdx * stride) + UInt64.ofNat wOff) v).readU8
        (base + UInt64.ofNat (rIdx * stride) + UInt64.ofNat rOff) =
      s.readU8 (base + UInt64.ofNat (rIdx * stride) + UInt64.ofNat rOff) :=
  readU8_writeU64_disj s _ _ v
    (stride_field_toNat hNW hw hfw (by decide)).2
    (stride_slots_or_fields_disj hNW hr hw hfr hfw (by decide) (by decide) hDisj)

/-- Unified fixed-stride preservation: a `u64` write at `(wIdx, wOff)` preserves a `u32` read at
    `(rIdx, rOff)` whenever either slots differ (`rIdx ≠ wIdx`) or fields are disjoint. -/
theorem readU32_writeU64_stride_disj (s : SvmState) (base : Ptr)
    {stride cap wIdx rIdx wOff rOff : Nat} (v : UInt64)
    (hNW : base.toNat + cap * stride ≤ 2 ^ 64)
    (hw : wIdx < cap) (hr : rIdx < cap)
    (hfw : wOff + 8 ≤ stride) (hfr : rOff + 4 ≤ stride)
    (hDisj : rIdx ≠ wIdx ∨ rOff + 4 ≤ wOff ∨ wOff + 8 ≤ rOff) :
    (s.writeU64 (base + UInt64.ofNat (wIdx * stride) + UInt64.ofNat wOff) v).readU32
        (base + UInt64.ofNat (rIdx * stride) + UInt64.ofNat rOff) =
      s.readU32 (base + UInt64.ofNat (rIdx * stride) + UInt64.ofNat rOff) :=
  readU32_writeU64_disj s _ _ v
    (stride_field_toNat hNW hw hfw (by decide)).2
    (stride_field_toNat hNW hr hfr (by decide)).2
    (stride_slots_or_fields_disj hNW hr hw hfr hfw (by decide) (by decide) hDisj)

/-- Eight bytes that are those of `v` read as `v`. -/
theorem byteArrayReadU64_of_word {ba : ByteArray} {off : Nat} {v : UInt64}
    (h : ∀ k < 8, byteArrayRead ba (off + k) = u64Byte v k) : byteArrayReadU64 ba off = v := by
  let s0 : SvmState := { mem := fun _ => 0 }
  have hR := byteArrayReadU64_eq_of_readU64 (ba := ByteArray.mk (Array.ofFn fun i : Fin 8 =>
      u64Byte v i.val)) (s := s0.writeU64 ACC_MEM_LO v) (d := ACC_MEM_LO) (off := 0)
    (show 0 + 8 ≤ 8 by omega) (by decide) (fun i hi => by
      change i < 8 at hi
      rw [writeU64_mem_byte s0 ACC_MEM_LO v hi]
      unfold byteArrayRead
      rw [dite_eq_left (show i < (ByteArray.mk (Array.ofFn fun i : Fin 8 => u64Byte v i.val)).size from
        by simpa [ByteArray.size] using hi)]
      exact (Array.getElem_ofFn (f := fun j : Fin 8 => u64Byte v j.val)
        (by
            rw [Array.size_ofFn]
            exact hi)).symm)
  rw [show (UInt64.ofNat 0 : UInt64) = 0 from rfl, u64_add_0, SvmState.readU64_writeU64_same] at hR
  refine Eq.trans ?_ hR.symm
  refine byteArrayReadU64_eq_of_bytes fun k hk => ?_
  rw [h k hk, Nat.zero_add]
  unfold byteArrayRead
  rw [dite_eq_left (show k < (ByteArray.mk (Array.ofFn fun i : Fin 8 => u64Byte v i.val)).size from
    by simpa [ByteArray.size] using hk)]
  exact (Array.getElem_ofFn (f := fun j : Fin 8 => u64Byte v j.val)
    (by
        rw [Array.size_ofFn]
        exact hk)).symm

end LeanSVM.Verify.MemBytes
