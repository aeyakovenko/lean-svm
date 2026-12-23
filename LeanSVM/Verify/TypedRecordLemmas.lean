import LeanSVM.Verify.DslLifecycle
import LeanSVM.Verify.TransactionKept
import LeanSVM.Verify.TypedStruct

/-!
Reading account data after word stores, and reading a field out of a packed word. `svm_struct` records use these to
prove that their `set` lists change the named fields only (`TypedRecord`).
-/
set_option autoImplicit false

namespace LeanSVM.Verify.TypedRecord
open LeanSVM.Verify LeanSVM.Verify.HandlerContract

/-- One 8-byte store into account data, as `applyWordsBytes` does it. -/
def store (a : ByteArray) (o : Nat) (v : UInt64) : ByteArray := patch a o (u64ToLeBytes v)

@[simp] theorem store_size (a : ByteArray) (o : Nat) (v : UInt64) : (store a o v).size = a.size := patch_size ..

theorem applyWordsBytes_cons (a : ByteArray) (o v : UInt64) (rest : Contract.Words) :
    DslLifecycle.applyWordsBytes a ((o, v) :: rest) = DslLifecycle.applyWordsBytes (store a o.toNat v) rest := rfl

theorem applyWordsBytes_nil (a : ByteArray) : DslLifecycle.applyWordsBytes a [] = a := rfl

theorem read8_out (a : ByteArray) (o j : Nat) (v : UInt64) (h : j < o ∨ o + 8 ≤ j) :
    byteArrayRead (store a o v) j = byteArrayRead a j := by
  by_cases hj : j < a.size
  · unfold store
    rw [patch_byte hj]
    split
    · have hlen : (u64ToLeBytes v).length = 8 := rfl
      rw [List.getElem?_eq_none (by omega)]
      simp [byteArrayRead, hj]
    · simp [byteArrayRead, hj]
  · simp [byteArrayRead, hj]

theorem read8_in (a : ByteArray) (o j : Nat) (v : UInt64) (h : o ≤ j ∧ j < o + 8 ∧ o + 8 ≤ a.size) :
    byteArrayRead (store a o v) j = (v >>> UInt64.ofNat (8 * (j - o))).toUInt8 := by
  obtain ⟨k, rfl⟩ : ∃ k, j = o + k := ⟨j - o, by omega⟩
  have hk : k < 8 := by omega
  unfold store
  rw [patch_byte (by omega : o + k < a.size), ite_eq_left (by omega : o ≤ o + k), Nat.add_sub_cancel_left]
  match k, hk with
  | 0, _ => simp [u64ToLeBytes]
  | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => rfl

theorem read16_out (a : ByteArray) (o j : Nat) (v : UInt64) (h : j + 2 ≤ o ∨ o + 8 ≤ j) :
    byteArrayReadU16 (store a o v) j = byteArrayReadU16 a j := by
  unfold byteArrayReadU16
  rw [read8_out a o j v (by omega), read8_out a o (j + 1) v (by omega)]

theorem read32_out (a : ByteArray) (o j : Nat) (v : UInt64) (h : j + 4 ≤ o ∨ o + 8 ≤ j) :
    byteArrayReadU32 (store a o v) j = byteArrayReadU32 a j := by
  unfold byteArrayReadU32
  rw [read8_out a o j v (by omega), read8_out a o (j + 1) v (by omega),
    read8_out a o (j + 2) v (by omega), read8_out a o (j + 3) v (by omega)]

theorem read64_out (a : ByteArray) (o j : Nat) (v : UInt64) (h : j + 8 ≤ o ∨ o + 8 ≤ j) :
    byteArrayReadU64 (store a o v) j = byteArrayReadU64 a j := by
  unfold byteArrayReadU64
  rw [read32_out a o j v (by omega), read32_out a o (j + 4) v (by omega)]

theorem readPubkey_out (a : ByteArray) (o j : Nat) (v : UInt64) (h : j + 32 ≤ o ∨ o + 8 ≤ j) :
    byteArrayReadPubkey (store a o v) j = byteArrayReadPubkey a j := by
  unfold byteArrayReadPubkey
  rw [read64_out a o j v (by omega), read64_out a o (j + 8) v (by omega),
    read64_out a o (j + 16) v (by omega), read64_out a o (j + 24) v (by omega)]

/-- The bits of byte, half word and word `n / 8` of `v`. -/
theorem bits8 (v : UInt64) (n : Nat) (h : n < 64) :
    (v >>> UInt64.ofNat n).toUInt8.toBitVec = v.toBitVec.extractLsb' n 8 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [hi, show i < 64 by omega, Nat.mod_eq_of_lt h, Nat.mod_eq_of_lt (show n < 2 ^ 64 by omega)]

theorem bits16 (v : UInt64) (n : Nat) (h : n < 64) :
    (v >>> UInt64.ofNat n).toUInt16.toBitVec = v.toBitVec.extractLsb' n 16 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [hi, show i < 64 by omega, Nat.mod_eq_of_lt h, Nat.mod_eq_of_lt (show n < 2 ^ 64 by omega)]

theorem bits32 (v : UInt64) (n : Nat) (h : n < 64) :
    (v >>> UInt64.ofNat n).toUInt32.toBitVec = v.toBitVec.extractLsb' n 32 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [hi, show i < 64 by omega, Nat.mod_eq_of_lt h, Nat.mod_eq_of_lt (show n < 2 ^ 64 by omega)]

theorem read16_in (a : ByteArray) (o j : Nat) (v : UInt64) (h : o ≤ j ∧ j + 2 ≤ o + 8 ∧ o + 8 ≤ a.size) :
    byteArrayReadU16 (store a o v) j = (v >>> UInt64.ofNat (8 * (j - o))).toUInt16 := by
  unfold byteArrayReadU16
  rw [read8_in a o j v (by omega), read8_in a o (j + 1) v (by omega),
    show 8 * (j + 1 - o) = 8 * (j - o) + 8 by omega]
  apply UInt16.toBitVec_inj.mp
  rw [bits16 v _ (by omega), UInt16.toBitVec_or, UInt16.toBitVec_shiftLeft, UInt8.toBitVec_toUInt16,
    UInt8.toBitVec_toUInt16, bits8 v _ (by omega), bits8 v _ (by omega)]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  by_cases h1 : i < 8
  · simp [h1, hi]
  · simp [h1, hi, show i - 8 < 8 by omega, show 8 * (j - o) + 8 + (i - 8) = 8 * (j - o) + i by omega]

theorem read32_in (a : ByteArray) (o j : Nat) (v : UInt64) (h : o ≤ j ∧ j + 4 ≤ o + 8 ∧ o + 8 ≤ a.size) :
    byteArrayReadU32 (store a o v) j = (v >>> UInt64.ofNat (8 * (j - o))).toUInt32 := by
  unfold byteArrayReadU32
  rw [read8_in a o j v (by omega), read8_in a o (j + 1) v (by omega),
    read8_in a o (j + 2) v (by omega), read8_in a o (j + 3) v (by omega),
    show 8 * (j + 1 - o) = 8 * (j - o) + 8 by omega,
    show 8 * (j + 2 - o) = 8 * (j - o) + 16 by omega,
    show 8 * (j + 3 - o) = 8 * (j - o) + 24 by omega]
  apply UInt32.toBitVec_inj.mp
  rw [bits32 v _ (by omega)]
  simp only [UInt32.toBitVec_or, UInt32.toBitVec_shiftLeft, UInt8.toBitVec_toUInt32]
  rw [bits8 v _ (by omega), bits8 v _ (by omega), bits8 v _ (by omega), bits8 v _ (by omega)]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  by_cases h1 : i < 8
  · simp [h1, hi, show i < 16 by omega, show i < 24 by omega]
  by_cases h2 : i < 16
  · simp [h1, h2, hi, show i < 24 by omega, show i - 8 < 8 by omega,
      show 8 * (j - o) + 8 + (i - 8) = 8 * (j - o) + i by omega]
  by_cases h3 : i < 24
  · simp [h1, h2, h3, hi, show i - 16 < 8 by omega, show ¬ i - 8 < 8 by omega,
      show 8 * (j - o) + 16 + (i - 16) = 8 * (j - o) + i by omega]
  · simp [h1, h2, h3, hi, show i - 24 < 8 by omega, show ¬ i - 8 < 8 by omega,
      show ¬ i - 16 < 8 by omega, show 8 * (j - o) + 24 + (i - 24) = 8 * (j - o) + i by omega]

theorem read64_in (a : ByteArray) (o : Nat) (v : UInt64) (h : o + 8 ≤ a.size) :
    byteArrayReadU64 (store a o v) o = v := by
  unfold byteArrayReadU64
  rw [read32_in a o o v (by omega), read32_in a o (o + 4) v (by omega),
    show 8 * (o - o) = 0 by omega, show 8 * (o + 4 - o) = 32 by omega]
  apply UInt64.toBitVec_inj.mp
  rw [UInt64.toBitVec_or, UInt64.toBitVec_shiftLeft, UInt32.toBitVec_toUInt64, UInt32.toBitVec_toUInt64,
    bits32 v _ (by omega), bits32 v _ (by omega)]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  by_cases h1 : i < 32
  · simp [h1, hi]
  · simp [h1, hi, show i - 32 < 32 by omega, show 32 + (i - 32) = i by omega]

/-! Stores that miss a range leave every read of it unchanged. -/

/-- Every store of `fs` misses the `n` bytes at `j`. -/
def Miss (fs : Contract.Words) (j n : Nat) : Prop := ∀ w ∈ fs, w.1.toNat + 8 ≤ j ∨ j + n ≤ w.1.toNat

theorem read8_miss (a : ByteArray) (fs : Contract.Words) (j : Nat) (h : Miss fs j 1) :
    byteArrayRead (DslLifecycle.applyWordsBytes a fs) j = byteArrayRead a j := by
  induction fs generalizing a with
  | nil => rfl
  | cons f rest ih =>
    obtain ⟨o, v⟩ := f
    rw [applyWordsBytes_cons, ih _ (fun w hw => h w (List.mem_cons_of_mem _ hw))]
    have := h (o, v) List.mem_cons_self
    exact read8_out a o.toNat j v (by simp only at this; omega)

theorem Miss.mono {fs : Contract.Words} {j n k m : Nat} (h : Miss fs j n) (lo : j ≤ k) (hi : k + m ≤ j + n) :
    Miss fs k m := fun w hw => by have := h w hw; omega

theorem read16_miss (a : ByteArray) (fs : Contract.Words) (j : Nat) (h : Miss fs j 2) :
    byteArrayReadU16 (DslLifecycle.applyWordsBytes a fs) j = byteArrayReadU16 a j := by
  unfold byteArrayReadU16
  rw [read8_miss a fs j (h.mono (by omega) (by omega)), read8_miss a fs (j + 1) (h.mono (by omega) (by omega))]

theorem read32_miss (a : ByteArray) (fs : Contract.Words) (j : Nat) (h : Miss fs j 4) :
    byteArrayReadU32 (DslLifecycle.applyWordsBytes a fs) j = byteArrayReadU32 a j := by
  unfold byteArrayReadU32
  rw [read8_miss a fs j (h.mono (by omega) (by omega)), read8_miss a fs (j + 1) (h.mono (by omega) (by omega)),
    read8_miss a fs (j + 2) (h.mono (by omega) (by omega)), read8_miss a fs (j + 3) (h.mono (by omega) (by omega))]

theorem read64_miss (a : ByteArray) (fs : Contract.Words) (j : Nat) (h : Miss fs j 8) :
    byteArrayReadU64 (DslLifecycle.applyWordsBytes a fs) j = byteArrayReadU64 a j := by
  unfold byteArrayReadU64
  rw [read32_miss a fs j (h.mono (by omega) (by omega)), read32_miss a fs (j + 4) (h.mono (by omega) (by omega))]

theorem readPubkey_miss (a : ByteArray) (fs : Contract.Words) (j : Nat) (h : Miss fs j 32) :
    byteArrayReadPubkey (DslLifecycle.applyWordsBytes a fs) j = byteArrayReadPubkey a j := by
  unfold byteArrayReadPubkey
  rw [read64_miss a fs j (h.mono (by omega) (by omega)), read64_miss a fs (j + 8) (h.mono (by omega) (by omega)),
    read64_miss a fs (j + 16) (h.mono (by omega) (by omega)), read64_miss a fs (j + 24) (h.mono (by omega) (by omega))]

/-- `Handler.ran`'s `Wrote` gives an account's new data as `afterWrites`. -/
theorem afterWrites_eq (a : ChainAcct) (fs : Contract.Words) :
    afterWrites a fs = DslLifecycle.applyWordsBytes a.data fs :=
  DslLifecycle.contract_words_apply_data ..

/-- A part `x` of a packed word, taken out at the place where it was put. -/
theorem field_same {w : Nat} (x : BitVec w) (s : Nat) (h : s + w ≤ 64) :
    (((x.setWidth 64) <<< s) >>> s).setWidth w = x := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [hi, show i < 64 by omega, show s + i < 64 by omega]

/-- A part `x` of a packed word adds nothing to a place that does not overlap it. -/
theorem field_other {w n : Nat} (x : BitVec w) (s t : Nat) (h : t + n ≤ s ∨ s + w ≤ t) :
    (((x.setWidth 64) <<< s) >>> t).setWidth n = 0#n := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_zero]
  cases h with
  | inl h => simp [show t + i < s by omega]
  | inr h => simp [BitVec.getLsbD_of_ge x (t + i - s) (by omega)]

/-- Close the goal that a field of a packed word is the value that was put there. -/
macro "record_bits " t:ident : tactic => `(tactic|
  (apply $t:ident
   apply BitVec.eq_of_getLsbD_eq
   intro i hi
   simp (disch := omega) [BitVec.getLsbD_of_ge, decide_eq_true, decide_eq_false, hi]))

/-- No position inside a record that fits its data wraps. -/
theorem toNat_at {base k size : UInt64} {n : Nat} (h : base.toNat + size.toNat ≤ n) (hn : n < 2 ^ 64)
    (hk : k ≤ size) : (base + k).toNat = base.toNat + k.toNat := by
  have := UInt64.le_iff_toNat_le.mp hk
  exact u64_add_toNat_noWrap (by omega)

/-- Byte ranges of one record stay apart wherever the record starts. -/
theorem apart (b : Nat) {j w o : Nat} (h : j + w ≤ o ∨ o + 8 ≤ j) : b + j + w ≤ b + o ∨ b + o + 8 ≤ b + j := by
  omega

/-- A `Pubkey` is read back when each of its four words is. -/
theorem pubkey_of_words {a : ByteArray} {j : Nat} {v : Pubkey} (h0 : byteArrayReadU64 a j = v.w0)
    (h1 : byteArrayReadU64 a (j + 8) = v.w1) (h2 : byteArrayReadU64 a (j + 16) = v.w2)
    (h3 : byteArrayReadU64 a (j + 24) = v.w3) : byteArrayReadPubkey a j = v := by
  unfold byteArrayReadPubkey
  rw [h0, h1, h2, h3]

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.TypedRecord."

end LeanSVM.Verify.TypedRecord
