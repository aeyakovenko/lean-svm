import LeanSVM.Verify.Memory
import LeanSVM.Verify.ChainExt
import LeanSVM.Verify.ReadBytesInverse

/-!
# LeanSVM.Verify.MemBytes

Canonical byte-congruence, memory-to-`ByteArray` readback, byte-level read/write extraction,
outside-span write preservation, and self-write idempotence lemmas (`lean-svm#151`).

Pure Lean 4 kernel proofs, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

namespace LeanSVM.Verify.MemBytes

open LeanSVM LeanSVM.Verify

private theorem u64_add_ne_of_lt {a : UInt64} {j k : Nat} (hj : j < 64) (hk : k < 64)
    (hne : j ≠ k) : a + UInt64.ofNat j ≠ a + UInt64.ofNat k := by
  intro heq
  have hnat := congrArg UInt64.toNat heq
  rw [UInt64.toNat_add, UInt64.toNat_add, UInt64.toNat_ofNat', UInt64.toNat_ofNat',
    Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hnat
  have ha := a.toNat_lt
  omega

theorem u64_add_ofNat_assoc (a : UInt64) (m n : Nat) :
    a + UInt64.ofNat m + UInt64.ofNat n = a + UInt64.ofNat (m + n) := by
  rw [u64_add_assoc, UInt64.ofNat_add]

theorem u64_add_ofNat_zero (a : UInt64) : a + UInt64.ofNat 0 = a :=
  u64_add_0 a

theorem svmState_with_mem_self (s : SvmState) (m : UInt64 → UInt8) (h : m = s.mem) :
    { s with mem := m } = s := by
  subst h
  rfl

/-! ### 1. Byte-Congruence on `ByteArray` -/

theorem byteArrayRead_eq_of_bytes {ba1 ba2 : ByteArray} {off1 off2 : Nat}
    (h : ∀ i < 1, byteArrayRead ba1 (off1 + i) = byteArrayRead ba2 (off2 + i)) :
    byteArrayRead ba1 off1 = byteArrayRead ba2 off2 := by
  simpa [Nat.add_zero] using h 0 (by decide)

theorem byteArrayReadU8_congr {ba1 ba2 : ByteArray} {off : Nat}
    (h : ∀ i < 1, byteArrayRead ba1 (off + i) = byteArrayRead ba2 (off + i)) :
    byteArrayRead ba1 off = byteArrayRead ba2 off :=
  byteArrayRead_eq_of_bytes h

theorem byteArrayReadU16_eq_of_bytes {ba1 ba2 : ByteArray} {off1 off2 : Nat}
    (h : ∀ i < 2, byteArrayRead ba1 (off1 + i) = byteArrayRead ba2 (off2 + i)) :
    byteArrayReadU16 ba1 off1 = byteArrayReadU16 ba2 off2 := by
  unfold byteArrayReadU16
  have h0 : byteArrayRead ba1 off1 = byteArrayRead ba2 off2 := by
    simpa [Nat.add_zero] using h 0 (by decide)
  have h1 := h 1 (by decide)
  rw [h0, h1]

theorem byteArrayReadU16_congr {ba1 ba2 : ByteArray} {off : Nat}
    (h : ∀ i < 2, byteArrayRead ba1 (off + i) = byteArrayRead ba2 (off + i)) :
    byteArrayReadU16 ba1 off = byteArrayReadU16 ba2 off :=
  byteArrayReadU16_eq_of_bytes h

theorem byteArrayReadU32_eq_of_bytes {ba1 ba2 : ByteArray} {off1 off2 : Nat}
    (h : ∀ i < 4, byteArrayRead ba1 (off1 + i) = byteArrayRead ba2 (off2 + i)) :
    byteArrayReadU32 ba1 off1 = byteArrayReadU32 ba2 off2 := by
  unfold byteArrayReadU32
  have h0 : byteArrayRead ba1 off1 = byteArrayRead ba2 off2 := by
    simpa [Nat.add_zero] using h 0 (by decide)
  have h1 := h 1 (by decide)
  have h2 := h 2 (by decide)
  have h3 := h 3 (by decide)
  rw [h0, h1, h2, h3]

theorem byteArrayReadU32_congr {ba1 ba2 : ByteArray} {off : Nat}
    (h : ∀ i < 4, byteArrayRead ba1 (off + i) = byteArrayRead ba2 (off + i)) :
    byteArrayReadU32 ba1 off = byteArrayReadU32 ba2 off :=
  byteArrayReadU32_eq_of_bytes h

theorem byteArrayReadU64_eq_of_bytes {ba1 ba2 : ByteArray} {off1 off2 : Nat}
    (h : ∀ i < 8, byteArrayRead ba1 (off1 + i) = byteArrayRead ba2 (off2 + i)) :
    byteArrayReadU64 ba1 off1 = byteArrayReadU64 ba2 off2 := by
  unfold byteArrayReadU64
  have hLo : byteArrayReadU32 ba1 off1 = byteArrayReadU32 ba2 off2 :=
    byteArrayReadU32_eq_of_bytes (fun i hi => h i (by omega))
  have hHi : byteArrayReadU32 ba1 (off1 + 4) = byteArrayReadU32 ba2 (off2 + 4) :=
    byteArrayReadU32_eq_of_bytes (fun i hi => by
      simpa [Nat.add_assoc] using h (4 + i) (by omega))
  rw [hLo, hHi]

theorem byteArrayReadU64_congr {ba1 ba2 : ByteArray} {off : Nat}
    (h : ∀ i < 8, byteArrayRead ba1 (off + i) = byteArrayRead ba2 (off + i)) :
    byteArrayReadU64 ba1 off = byteArrayReadU64 ba2 off :=
  byteArrayReadU64_eq_of_bytes h

theorem byteArrayReadU64_eq_of_readU64 {ba : ByteArray} {s : SvmState} {d : Ptr} {off : Nat}
    (hLen : off + 8 ≤ ba.size) (hNW : d.toNat + off + 8 < 2 ^ 64)
    (hByte : ∀ i : Nat, i < ba.size → s.mem (d + UInt64.ofNat i) = byteArrayRead ba i) :
    s.readU64 (d + UInt64.ofNat off) = byteArrayReadU64 ba off := by
  have hb : ∀ k : Nat, k < 8 →
      s.mem (d + UInt64.ofNat off + UInt64.ofNat k) = byteArrayRead ba (off + k) := by
    intro k hk
    have hPtr : d + UInt64.ofNat off + UInt64.ofNat k = d + UInt64.ofNat (off + k) := by
      apply UInt64.toNat_inj.mp
      rw [u64_add_ofNat_toNat_noWrap (by
        rw [u64_add_ofNat_toNat_noWrap (by omega)]
        omega),
          u64_add_ofNat_toNat_noWrap (by omega), u64_add_ofNat_toNat_noWrap (by omega)]
      omega
    rw [hPtr]
    exact hByte (off + k) (by omega)
  have h0 : s.mem (d + UInt64.ofNat off) = byteArrayRead ba off := by
    simpa [u64_add_0] using hb 0 (by decide)
  have h1 : s.mem (d + UInt64.ofNat off + 1) = byteArrayRead ba (off + 1) := hb 1 (by decide)
  have h2 : s.mem (d + UInt64.ofNat off + 2) = byteArrayRead ba (off + 2) := hb 2 (by decide)
  have h3 : s.mem (d + UInt64.ofNat off + 3) = byteArrayRead ba (off + 3) := hb 3 (by decide)
  have h4 : s.mem (d + UInt64.ofNat off + 4) = byteArrayRead ba (off + 4) := hb 4 (by decide)
  have h5 : s.mem (d + UInt64.ofNat off + 4 + 1) = byteArrayRead ba (off + 5) := by
    simpa [UInt64.add_assoc] using hb 5 (by decide)
  have h6 : s.mem (d + UInt64.ofNat off + 4 + 2) = byteArrayRead ba (off + 6) := by
    simpa [UInt64.add_assoc] using hb 6 (by decide)
  have h7 : s.mem (d + UInt64.ofNat off + 4 + 3) = byteArrayRead ba (off + 7) := by
    simpa [UInt64.add_assoc] using hb 7 (by decide)
  unfold SvmState.readU64 SvmState.readU32 byteArrayReadU64
  rw [h0, h1, h2, h3, h4, h5, h6, h7]
  rfl

theorem byteArrayReadPubkey_eq_of_bytes {ba1 ba2 : ByteArray} {off1 off2 : Nat}
    (h : ∀ i < 32, byteArrayRead ba1 (off1 + i) = byteArrayRead ba2 (off2 + i)) :
    byteArrayReadPubkey ba1 off1 = byteArrayReadPubkey ba2 off2 := by
  unfold byteArrayReadPubkey
  have h0 : byteArrayReadU64 ba1 off1 = byteArrayReadU64 ba2 off2 :=
    byteArrayReadU64_eq_of_bytes (fun i hi => h i (by omega))
  have h1 : byteArrayReadU64 ba1 (off1 + 8) = byteArrayReadU64 ba2 (off2 + 8) :=
    byteArrayReadU64_eq_of_bytes (fun i hi => by
      simpa [Nat.add_assoc] using h (8 + i) (by omega))
  have h2 : byteArrayReadU64 ba1 (off1 + 16) = byteArrayReadU64 ba2 (off2 + 16) :=
    byteArrayReadU64_eq_of_bytes (fun i hi => by
      simpa [Nat.add_assoc] using h (16 + i) (by omega))
  have h3 : byteArrayReadU64 ba1 (off1 + 24) = byteArrayReadU64 ba2 (off2 + 24) :=
    byteArrayReadU64_eq_of_bytes (fun i hi => by
      simpa [Nat.add_assoc] using h (24 + i) (by omega))
  rw [h0, h1, h2, h3]

theorem byteArrayReadPubkey_congr {ba1 ba2 : ByteArray} {off : Nat}
    (h : ∀ i < 32, byteArrayRead ba1 (off + i) = byteArrayRead ba2 (off + i)) :
    byteArrayReadPubkey ba1 off = byteArrayReadPubkey ba2 off :=
  byteArrayReadPubkey_eq_of_bytes h

/-! ### 2. Memory-to-`ByteArray` Readback -/

theorem readU8_byteArray_of_mem {s : SvmState} {p : Ptr} {ba : ByteArray} {off : Nat}
    (h : s.mem p = byteArrayRead ba off) :
    s.readU8 p = byteArrayRead ba off := h

theorem readU16_byteArray_of_mem {s : SvmState} {p : Ptr} {ba : ByteArray} {off : Nat}
    (h : ∀ i < 2, s.mem (p + UInt64.ofNat i) = byteArrayRead ba (off + i)) :
    s.readU16 p = byteArrayReadU16 ba off := by
  unfold SvmState.readU16 byteArrayReadU16
  have h0 : s.mem p = byteArrayRead ba off := by
    simpa [u64_add_ofNat_zero] using h 0 (by decide)
  have h1 : s.mem (p + 1) = byteArrayRead ba (off + 1) := h 1 (by decide)
  rw [h0, h1]

theorem readU32_byteArray_of_mem {s : SvmState} {p : Ptr} {ba : ByteArray} {off : Nat}
    (h : ∀ i < 4, s.mem (p + UInt64.ofNat i) = byteArrayRead ba (off + i)) :
    s.readU32 p = byteArrayReadU32 ba off := by
  unfold SvmState.readU32 byteArrayReadU32
  have h0 : s.mem p = byteArrayRead ba off := by
    simpa [u64_add_ofNat_zero] using h 0 (by decide)
  have h1 : s.mem (p + 1) = byteArrayRead ba (off + 1) := h 1 (by decide)
  have h2 : s.mem (p + 2) = byteArrayRead ba (off + 2) := h 2 (by decide)
  have h3 : s.mem (p + 3) = byteArrayRead ba (off + 3) := h 3 (by decide)
  rw [h0, h1, h2, h3]

theorem readU64_byteArray_of_mem {s : SvmState} {p : Ptr} {ba : ByteArray} {off : Nat}
    (h : ∀ i < 8, s.mem (p + UInt64.ofNat i) = byteArrayRead ba (off + i)) :
    s.readU64 p = byteArrayReadU64 ba off := by
  unfold SvmState.readU64 byteArrayReadU64
  have hLo : s.readU32 p = byteArrayReadU32 ba off :=
    readU32_byteArray_of_mem (fun i hi => h i (by omega))
  have hHi : s.readU32 (p + 4) = byteArrayReadU32 ba (off + 4) :=
    readU32_byteArray_of_mem (fun i hi => by
      have h4 : (p + 4) + UInt64.ofNat i = p + UInt64.ofNat (4 + i) :=
        u64_add_ofNat_assoc p 4 i
      rw [h4, Nat.add_assoc]
      exact h (4 + i) (by omega))
  rw [hLo, hHi]

theorem readPubkey_byteArray_of_mem {s : SvmState} {p : Ptr} {ba : ByteArray} {off : Nat}
    (h : ∀ i < 32, s.mem (p + UInt64.ofNat i) = byteArrayRead ba (off + i)) :
    readPubkey s p = byteArrayReadPubkey ba off := by
  unfold readPubkey byteArrayReadPubkey
  have hW : ∀ k, k + 8 ≤ 32 →
      s.readU64 (p + UInt64.ofNat k) = byteArrayReadU64 ba (off + k) := by
    intro k hk
    exact readU64_byteArray_of_mem (fun i hi => by
      rw [u64_add_ofNat_assoc, Nat.add_assoc]
      exact h (k + i) (by omega))
  have h0 : s.readU64 p = byteArrayReadU64 ba off := by
    simpa [u64_add_ofNat_zero] using hW 0 (by decide)
  have h1 : s.readU64 (p + 8) = byteArrayReadU64 ba (off + 8) := hW 8 (by decide)
  have h2 : s.readU64 (p + 16) = byteArrayReadU64 ba (off + 16) := hW 16 (by decide)
  have h3 : s.readU64 (p + 24) = byteArrayReadU64 ba (off + 24) := hW 24 (by decide)
  rw [h0, h1, h2, h3]

/-- Base-pointer readback for `UInt16`: given full buffer correspondence on `[0, ba.size)`,
    reading at `base + off` equals `byteArrayReadU16 ba off.toNat`. -/
theorem readU16_byteArray_at_of_mem {s : SvmState} {base off : UInt64} {ba : ByteArray}
    (hFit : off.toNat + 2 ≤ ba.size)
    (hMem : ∀ j < ba.size, s.mem (base + UInt64.ofNat j) = byteArrayRead ba j) :
    s.readU16 (base + off) = byteArrayReadU16 ba off.toNat :=
  readU16_byteArray_of_mem (fun i hi => by
    have haddr : base + off + UInt64.ofNat i = base + UInt64.ofNat (off.toNat + i) := by
      rw [u64_add_assoc, UInt64.ofNat_add, UInt64.ofNat_toNat]
    rw [haddr]
    exact hMem (off.toNat + i) (by omega))

/-- Base-pointer readback for `UInt32`: given full buffer correspondence on `[0, ba.size)`,
    reading at `base + off` equals `byteArrayReadU32 ba off.toNat`. -/
theorem readU32_byteArray_at_of_mem {s : SvmState} {base off : UInt64} {ba : ByteArray}
    (hFit : off.toNat + 4 ≤ ba.size)
    (hMem : ∀ j < ba.size, s.mem (base + UInt64.ofNat j) = byteArrayRead ba j) :
    s.readU32 (base + off) = byteArrayReadU32 ba off.toNat :=
  readU32_byteArray_of_mem (fun i hi => by
    have haddr : base + off + UInt64.ofNat i = base + UInt64.ofNat (off.toNat + i) := by
      rw [u64_add_assoc, UInt64.ofNat_add, UInt64.ofNat_toNat]
    rw [haddr]
    exact hMem (off.toNat + i) (by omega))

/-- Base-pointer readback for `UInt64`: given full buffer correspondence on `[0, ba.size)`,
    reading at `base + off` equals `byteArrayReadU64 ba off.toNat`. -/
theorem readU64_byteArray_at_of_mem {s : SvmState} {base off : UInt64} {ba : ByteArray}
    (hFit : off.toNat + 8 ≤ ba.size)
    (hMem : ∀ j < ba.size, s.mem (base + UInt64.ofNat j) = byteArrayRead ba j) :
    s.readU64 (base + off) = byteArrayReadU64 ba off.toNat :=
  readU64_byteArray_of_mem (fun i hi => by
    have haddr : base + off + UInt64.ofNat i = base + UInt64.ofNat (off.toNat + i) := by
      rw [u64_add_assoc, UInt64.ofNat_add, UInt64.ofNat_toNat]
    rw [haddr]
    exact hMem (off.toNat + i) (by omega))

/-- Base-pointer readback for `Pubkey`: given full buffer correspondence on `[0, ba.size)`,
    reading at `base + off` equals `byteArrayReadPubkey ba off.toNat`. -/
theorem readPubkey_byteArray_at_of_mem {s : SvmState} {base off : UInt64} {ba : ByteArray}
    (hFit : off.toNat + 32 ≤ ba.size)
    (hMem : ∀ j < ba.size, s.mem (base + UInt64.ofNat j) = byteArrayRead ba j) :
    readPubkey s (base + off) = byteArrayReadPubkey ba off.toNat :=
  readPubkey_byteArray_of_mem (fun i hi => by
    have haddr : base + off + UInt64.ofNat i = base + UInt64.ofNat (off.toNat + i) := by
      rw [u64_add_assoc, UInt64.ofNat_add, UInt64.ofNat_toNat]
    rw [haddr]
    exact hMem (off.toNat + i) (by omega))

/-! ### 3. Memory-to-Memory Read Congruence -/

theorem readU8_congr {s1 s2 : SvmState} {p : Ptr}
    (h : s1.mem p = s2.mem p) : s1.readU8 p = s2.readU8 p := h

theorem readU16_congr {s1 s2 : SvmState} {p : Ptr}
    (h : ∀ i < 2, s1.mem (p + UInt64.ofNat i) = s2.mem (p + UInt64.ofNat i)) :
    s1.readU16 p = s2.readU16 p := by
  unfold SvmState.readU16
  have h0 : s1.mem p = s2.mem p := by
    simpa [u64_add_ofNat_zero] using h 0 (by decide)
  have h1 : s1.mem (p + 1) = s2.mem (p + 1) := h 1 (by decide)
  rw [h0, h1]

theorem readU32_congr {s1 s2 : SvmState} {p : Ptr}
    (h : ∀ i < 4, s1.mem (p + UInt64.ofNat i) = s2.mem (p + UInt64.ofNat i)) :
    s1.readU32 p = s2.readU32 p := by
  unfold SvmState.readU32
  have h0 : s1.mem p = s2.mem p := by
    simpa [u64_add_ofNat_zero] using h 0 (by decide)
  have h1 : s1.mem (p + 1) = s2.mem (p + 1) := h 1 (by decide)
  have h2 : s1.mem (p + 2) = s2.mem (p + 2) := h 2 (by decide)
  have h3 : s1.mem (p + 3) = s2.mem (p + 3) := h 3 (by decide)
  rw [h0, h1, h2, h3]

theorem readU64_congr {s1 s2 : SvmState} {p : Ptr}
    (h : ∀ i < 8, s1.mem (p + UInt64.ofNat i) = s2.mem (p + UInt64.ofNat i)) :
    s1.readU64 p = s2.readU64 p := by
  unfold SvmState.readU64
  have hLo : s1.readU32 p = s2.readU32 p := readU32_congr (fun i hi => h i (by omega))
  have hHi : s1.readU32 (p + 4) = s2.readU32 (p + 4) :=
    readU32_congr (fun i hi => by
      have h4 : (p + 4) + UInt64.ofNat i = p + UInt64.ofNat (4 + i) :=
        u64_add_ofNat_assoc p 4 i
      rw [h4]
      exact h (4 + i) (by omega))
  rw [hLo, hHi]

theorem readPubkey_congr {s1 s2 : SvmState} {p : Ptr}
    (h : ∀ i < 32, s1.mem (p + UInt64.ofNat i) = s2.mem (p + UInt64.ofNat i)) :
    readPubkey s1 p = readPubkey s2 p := by
  unfold readPubkey
  have hW : ∀ k, k + 8 ≤ 32 → s1.readU64 (p + UInt64.ofNat k) = s2.readU64 (p + UInt64.ofNat k) := by
    intro k hk
    exact readU64_congr (fun i hi => by
      rw [u64_add_ofNat_assoc]
      exact h (k + i) (by omega))
  have h0 : s1.readU64 p = s2.readU64 p := by simpa [u64_add_ofNat_zero] using hW 0 (by decide)
  have h1 : s1.readU64 (p + 8) = s2.readU64 (p + 8) := hW 8 (by decide)
  have h2 : s1.readU64 (p + 16) = s2.readU64 (p + 16) := hW 16 (by decide)
  have h3 : s1.readU64 (p + 24) = s2.readU64 (p + 24) := hW 24 (by decide)
  rw [h0, h1, h2, h3]

theorem readU16_of_mem_eq {s1 s2 : SvmState} {p : Ptr}
    (hNW : p.toNat + 2 ≤ 2 ^ 64)
    (h : ∀ x : UInt64, p.toNat ≤ x.toNat → x.toNat < p.toNat + 2 → s1.mem x = s2.mem x) :
    s1.readU16 p = s2.readU16 p :=
  readU16_eq_of_memEqRange hNW (fun x hx => by
    have h2 : (2 : UInt64).toNat = 2 := rfl
    have hlt := hx.2
    exact h x hx.1 (by omega))

theorem readU32_of_mem_eq {s1 s2 : SvmState} {p : Ptr}
    (hNW : p.toNat + 4 ≤ 2 ^ 64)
    (h : ∀ x : UInt64, p.toNat ≤ x.toNat → x.toNat < p.toNat + 4 → s1.mem x = s2.mem x) :
    s1.readU32 p = s2.readU32 p :=
  readU32_eq_of_memEqRange hNW (fun x hx => by
    have h4 : (4 : UInt64).toNat = 4 := rfl
    have hlt := hx.2
    exact h x hx.1 (by omega))

theorem readU64_of_mem_eq {s1 s2 : SvmState} {p : Ptr}
    (hNW : p.toNat + 8 ≤ 2 ^ 64)
    (h : ∀ x : UInt64, p.toNat ≤ x.toNat → x.toNat < p.toNat + 8 → s1.mem x = s2.mem x) :
    s1.readU64 p = s2.readU64 p :=
  readU64_eq_of_memEqRange hNW (fun x hx => by
    have h8 : (8 : UInt64).toNat = 8 := rfl
    have hlt := hx.2
    exact h x hx.1 (by omega))

theorem readPubkey_of_mem_eq {s1 s2 : SvmState} {p : Ptr}
    (hNW : p.toNat + 32 ≤ 2 ^ 64)
    (h : ∀ x : UInt64, p.toNat ≤ x.toNat → x.toNat < p.toNat + 32 → s1.mem x = s2.mem x) :
    readPubkey s1 p = readPubkey s2 p :=
  readPubkey_eq_of_memEqRange hNW (fun x hx => by
    have h32 : (32 : UInt64).toNat = 32 := rfl
    have hlt := hx.2
    exact h x hx.1 (by omega))

/-! ### 4. Byte-Level Write & Read Extraction Lemmas -/

@[simp] theorem writeU8_mem_byte (s : SvmState) (a x : UInt64) (v : UInt8) :
    (s.writeU8 a v).mem x = if x == a then v else s.mem x := rfl

@[simp] theorem writeU16_mem_byte (s : SvmState) (a : UInt64) (v : UInt16) {k : Nat} (hk : k < 2) :
    (s.writeU16 a v).mem (a + UInt64.ofNat k) = (v >>> UInt16.ofNat (8 * k)).toUInt8 := by
  unfold SvmState.writeU16 SvmState.writeU8
  have hne01 : a ≠ a + 1 := by
    have h := u64_add_ne_of_lt (a := a) (j := 0) (k := 1) (by decide) (by decide) (by decide)
    rw [u64_add_ofNat_zero] at h
    exact h
  rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
  · simp [hne01]
  · simp

private theorem u32_shr_toUInt16_shr8 (v : UInt32) :
    (v.toUInt16 >>> 8).toUInt8 = (v >>> 8).toUInt8 := by
  apply UInt8.toBitVec_inj.mp
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [UInt16.toBitVec_toUInt8, UInt16.toBitVec_shiftRight, UInt32.toBitVec_toUInt16,
    UInt32.toBitVec_toUInt8, UInt32.toBitVec_shiftRight, BitVec.getLsbD_setWidth]
  simp [hi, show 8 + i < 16 by omega]

private theorem u32_shr16_toUInt16_toUInt8 (v : UInt32) :
    (v >>> 16).toUInt16.toUInt8 = (v >>> 16).toUInt8 := by
  apply UInt8.toBitVec_inj.mp
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [UInt16.toBitVec_toUInt8, UInt32.toBitVec_toUInt16, UInt32.toBitVec_toUInt8,
    BitVec.getLsbD_setWidth]
  simp [hi, show i < 16 by omega]

private theorem u32_shr16_toUInt16_shr8 (v : UInt32) :
    ((v >>> 16).toUInt16 >>> 8).toUInt8 = (v >>> 24).toUInt8 := by
  apply UInt8.toBitVec_inj.mp
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [UInt16.toBitVec_toUInt8, UInt16.toBitVec_shiftRight, UInt32.toBitVec_toUInt16,
    UInt32.toBitVec_toUInt8, UInt32.toBitVec_shiftRight, BitVec.getLsbD_setWidth]
  simp [hi, show 8 + i < 16 by omega, show 16 + (8 + i) = 24 + i by omega]

@[simp] theorem writeU32_mem_byte (s : SvmState) (a : UInt64) (v : UInt32) {k : Nat} (hk : k < 4) :
    (s.writeU32 a v).mem (a + UInt64.ofNat k) = (v >>> UInt32.ofNat (8 * k)).toUInt8 := by
  unfold SvmState.writeU32
  have hne : ∀ j m : Nat, j < 4 → m < 4 → j ≠ m → a + UInt64.ofNat j ≠ a + UInt64.ofNat m :=
    fun j m hj hm => u64_add_ne_of_lt (by omega) (by omega)
  rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl | rfl
  · have h02 : a ≠ a + 2 := by
      have h := hne 0 2 (by decide) (by decide) (by decide)
      rwa [u64_add_ofNat_zero] at h
    have h03 : a ≠ a + 2 + 1 := by
      have hp : a + 2 + 1 = a + UInt64.ofNat 3 := u64_add_ofNat_assoc a 2 1
      rw [hp]
      have h := hne 0 3 (by decide) (by decide) (by decide)
      rwa [u64_add_ofNat_zero] at h
    have hOut : ((s.writeU16 a v.toUInt16).writeU16 (a + 2) (v >>> 16).toUInt16).mem (a + UInt64.ofNat 0) =
        (s.writeU16 a v.toUInt16).mem (a + UInt64.ofNat 0) := by
      simp [SvmState.writeU16, SvmState.writeU8, h02, h03]
    rw [hOut, writeU16_mem_byte s a v.toUInt16 (by decide)]
    apply UInt8.toBitVec_inj.mp
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp [hi]
  · have h12 : a + 1 ≠ a + 2 := hne 1 2 (by decide) (by decide) (by decide)
    have h13 : a + 1 ≠ a + 2 + 1 := by
      have hp : a + 2 + 1 = a + UInt64.ofNat 3 := u64_add_ofNat_assoc a 2 1
      rw [hp]
      exact hne 1 3 (by decide) (by decide) (by decide)
    have hOut : ((s.writeU16 a v.toUInt16).writeU16 (a + 2) (v >>> 16).toUInt16).mem (a + UInt64.ofNat 1) =
        (s.writeU16 a v.toUInt16).mem (a + UInt64.ofNat 1) := by
      simp [SvmState.writeU16, SvmState.writeU8, h12, h13]
    rw [hOut, writeU16_mem_byte s a v.toUInt16 (by decide)]
    exact u32_shr_toUInt16_shr8 v
  · have hEq : a + UInt64.ofNat 2 = (a + 2) + UInt64.ofNat 0 := by
      rw [u64_add_ofNat_zero]
      rfl
    rw [hEq, writeU16_mem_byte _ (a + 2) (v >>> 16).toUInt16 (by decide)]
    simp
  · have hEq : a + UInt64.ofNat 3 = (a + 2) + UInt64.ofNat 1 :=
      (u64_add_ofNat_assoc a 2 1).symm
    rw [hEq, writeU16_mem_byte _ (a + 2) (v >>> 16).toUInt16 (by decide)]
    exact u32_shr16_toUInt16_shr8 v

private theorem u64_toUInt32_shr_toUInt8 (v : UInt64) {k : Nat} (hk : k < 4) :
    (v.toUInt32 >>> UInt32.ofNat (8 * k)).toUInt8 = (v >>> UInt64.ofNat (8 * k)).toUInt8 := by
  apply UInt8.toBitVec_inj.mp
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hLt32 : 8 * k + i < 32 := by omega
  simp [hi, hLt32, Nat.mod_eq_of_lt (show 8 * k < 32 by omega),
    Nat.mod_eq_of_lt (show 8 * k < 64 by omega)]

private theorem u64_shr32_toUInt32_shr_toUInt8 (v : UInt64) {k : Nat} (hk : k < 4) :
    ((v >>> 32).toUInt32 >>> UInt32.ofNat (8 * k)).toUInt8 =
      (v >>> UInt64.ofNat (8 * (k + 4))).toUInt8 := by
  apply UInt8.toBitVec_inj.mp
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hLt32 : 8 * k + i < 32 := by omega
  have hEq : 32 + (8 * k + i) = 8 * (k + 4) + i := by omega
  simp [hi, hLt32, hEq, Nat.mod_eq_of_lt (show 8 * k < 32 by omega),
    Nat.mod_eq_of_lt (show 8 * (k + 4) < 64 by omega)]

theorem writeU32_mem_ne_offsets (s : SvmState) (a x : UInt64) (v : UInt32)
    (h0 : x ≠ a) (h1 : x ≠ a + 1) (h2 : x ≠ a + 2) (h3 : x ≠ a + 3) :
    (s.writeU32 a v).mem x = s.mem x := by
  unfold SvmState.writeU32 SvmState.writeU16 SvmState.writeU8
  have p21 : a + 2 + 1 = a + 3 := u64_add_assoc a 2 1
  simp [p21, beq_false_of_ne h0, beq_false_of_ne h1, beq_false_of_ne h2, beq_false_of_ne h3]

@[simp] theorem writeU64_mem_byte (s : SvmState) (a v : UInt64) {k : Nat} (hk : k < 8) :
    (s.writeU64 a v).mem (a + UInt64.ofNat k) = (v >>> UInt64.ofNat (8 * k)).toUInt8 := by
  unfold SvmState.writeU64
  by_cases hlt : k < 4
  · have hne : ∀ m < 4, a + UInt64.ofNat k ≠ (a + 4) + UInt64.ofNat m := by
      intro m hm
      have hp : (a + 4) + UInt64.ofNat m = a + UInt64.ofNat (4 + m) := u64_add_ofNat_assoc a 4 m
      rw [hp]
      exact u64_add_ne_of_lt (by omega) (by omega) (by omega)
    have hOut :
        ((s.writeU32 a v.toUInt32).writeU32 (a + 4) (v >>> 32).toUInt32).mem (a + UInt64.ofNat k) =
          (s.writeU32 a v.toUInt32).mem (a + UInt64.ofNat k) :=
      writeU32_mem_ne_offsets _ (a + 4) (a + UInt64.ofNat k) _
        (by simpa [u64_add_ofNat_zero] using hne 0 (by decide))
        (hne 1 (by decide)) (hne 2 (by decide)) (hne 3 (by decide))
    rw [hOut, writeU32_mem_byte s a v.toUInt32 hlt]
    exact u64_toUInt32_shr_toUInt8 v hlt
  · have hk4 : k - 4 < 4 := by omega
    have hEq : a + UInt64.ofNat k = (a + 4) + UInt64.ofNat (k - 4) := by
      have hp : (a + 4) + UInt64.ofNat (k - 4) = a + UInt64.ofNat (4 + (k - 4)) :=
        u64_add_ofNat_assoc a 4 (k - 4)
      rw [hp, show 4 + (k - 4) = k by omega]
    rw [hEq, writeU32_mem_byte _ (a + 4) (v >>> 32).toUInt32 hk4]
    have hPlus : k - 4 + 4 = k := by omega
    rw [← hPlus]
    exact u64_shr32_toUInt32_shr_toUInt8 v hk4

@[simp] theorem readU8_mem_byte (s : SvmState) (a : UInt64) :
    s.readU8 a = s.mem a := rfl

private theorem u8_getLsbD_ge (b : UInt8) {n : Nat} (hn : 8 ≤ n) :
    b.toBitVec.getLsbD n = false :=
  BitVec.getLsbD_of_ge b.toBitVec n hn

@[simp] theorem readU16_mem_byte (s : SvmState) (a : UInt64) {k : Nat} (hk : k < 2) :
    (s.readU16 a >>> UInt16.ofNat (8 * k)).toUInt8 = s.mem (a + UInt64.ofNat k) := by
  unfold SvmState.readU16
  rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
  · rw [u64_add_ofNat_zero]
    apply UInt8.toBitVec_inj.mp
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp [hi]
  · apply UInt8.toBitVec_inj.mp
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp [hi, show 8 + i < 16 by omega]

@[simp] theorem readU32_mem_byte (s : SvmState) (a : UInt64) {k : Nat} (hk : k < 4) :
    (s.readU32 a >>> UInt32.ofNat (8 * k)).toUInt8 = s.mem (a + UInt64.ofNat k) := by
  unfold SvmState.readU32
  rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl | rfl
  · rw [u64_add_ofNat_zero]
    apply UInt8.toBitVec_inj.mp
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp [hi]
  · apply UInt8.toBitVec_inj.mp
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp [hi, show 8 + i < 32 by omega, show 8 + i < 16 by omega, show 8 + i < 24 by omega,
      show ¬ (8 + i < 8) by omega]
  · apply UInt8.toBitVec_inj.mp
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp [hi, show 16 + i < 32 by omega, show ¬ (16 + i < 8) by omega,
      show ¬ (16 + i < 16) by omega, show 16 + i < 24 by omega,
      u8_getLsbD_ge _ (by omega : 8 ≤ 16 + i),
      u8_getLsbD_ge _ (by omega : 8 ≤ 16 + i - 8)]
  · apply UInt8.toBitVec_inj.mp
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp [hi, show 24 + i < 32 by omega, show ¬ (24 + i < 8) by omega,
      show ¬ (24 + i < 16) by omega, show ¬ (24 + i < 24) by omega,
      u8_getLsbD_ge _ (by omega : 8 ≤ 24 + i),
      u8_getLsbD_ge _ (by omega : 8 ≤ 24 + i - 8),
      u8_getLsbD_ge _ (by omega : 8 ≤ 24 + i - 16)]

@[simp] theorem readU64_mem_byte (s : SvmState) (a : UInt64) {k : Nat} (hk : k < 8) :
    (s.readU64 a >>> UInt64.ofNat (8 * k)).toUInt8 = s.mem (a + UInt64.ofNat k) := by
  unfold SvmState.readU64
  by_cases hlt : k < 4
  · rw [← u64_toUInt32_shr_toUInt8 _ hlt, SvmState.u32_or_shl32_toUInt32]
    exact readU32_mem_byte s a hlt
  · have hk4 : k - 4 < 4 := by omega
    have hHi : (((s.readU32 a).toUInt64 ||| ((s.readU32 (a + 4)).toUInt64 <<< 32)) >>> 32).toUInt32 =
        s.readU32 (a + 4) := by
      apply UInt32.toBitVec_inj.mp
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      simp [hi, show ¬ (32 + i < 32) by omega, show 32 + i < 64 by omega, show i < 64 by omega]
    have hPlus : k - 4 + 4 = k := by omega
    have hAddr : (a + 4) + UInt64.ofNat (k - 4) = a + UInt64.ofNat k := by
      have hp : (a + 4) + UInt64.ofNat (k - 4) = a + UInt64.ofNat (4 + (k - 4)) :=
        u64_add_ofNat_assoc a 4 (k - 4)
      rw [hp, show 4 + (k - 4) = k by omega]
    rw [← hPlus, ← u64_shr32_toUInt32_shr_toUInt8 _ hk4, hHi, readU32_mem_byte s (a + 4) hk4,
      hAddr, hPlus]

end LeanSVM.Verify.MemBytes
