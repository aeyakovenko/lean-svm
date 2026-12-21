/-
  LeanSVM.SBPF.RawBytes
  ByteArray append/push lemmas and little-endian integer reconstruction theorems for sBPF v3 decoding.
-/
import LeanSVM.SBPF.ISA

set_option autoImplicit false

namespace LeanSVM.SBPF.RawBytes

open LeanSVM.SBPF

abbrev rawWordBytes (o d s : UInt8) (off : Int16) (imm : UInt32) : ByteArray :=
  pushRawInsn ByteArray.empty o d s off imm

theorem ba_app_push (a b : ByteArray) (x : UInt8) : (a ++ b).push x = a ++ b.push x :=
  ByteArray.ext (by rw [ByteArray.data_push, ByteArray.data_append, ByteArray.data_append,
    ByteArray.data_push, Array.append_push])

theorem pushRawInsn_eq_app (buf : ByteArray) (o d s : UInt8) (off : Int16) (imm : UInt32) :
    pushRawInsn buf o d s off imm = buf ++ rawWordBytes o d s off imm := by
  have h1 : ∀ a b : ByteArray, ∀ v : UInt16, pushU16LE (a ++ b) v = a ++ pushU16LE b v :=
    fun a b v => by simp only [pushU16LE, ba_app_push]
  have h2 : ∀ a b : ByteArray, ∀ v : UInt32, pushU32LE (a ++ b) v = a ++ pushU32LE b v :=
    fun a b v => by simp only [pushU32LE, ba_app_push]
  simpa only [ByteArray.append_empty] using (by
    simp only [pushRawInsn, rawWordBytes, h2, h1, ba_app_push] :
      pushRawInsn (buf ++ ByteArray.empty) o d s off imm = buf ++ rawWordBytes o d s off imm)

theorem byte_at_append_mid (pre mid suf : ByteArray) (k : Nat) (hk : k < mid.size) :
    (pre ++ mid ++ suf)[pre.size + k]! = mid[k]! := by
  have hLt1 : pre.data.size + k < (pre ++ mid).data.size := by
    change pre.size + k < (pre ++ mid).size
    simp only [ByteArray.size_append]
    omega
  change ((pre ++ mid ++ suf).data[pre.data.size + k]?).getD 0 = (mid.data[k]?).getD 0
  rw [ByteArray.data_append, Array.getElem?_append_left hLt1,
    ByteArray.data_append, Array.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]

private theorem or_shl_eq_add {a b k : Nat} (ha : a < 2 ^ k) : (a ||| (b <<< k)) = a + b * 2 ^ k := by
  have hMod2 : ∀ x : Nat, (1 &&& x) = x % 2 := fun x => by
    rw [Nat.and_comm, Nat.and_two_pow_sub_one_eq_mod _ 1]
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_or, Nat.testBit_shiftLeft]
  by_cases hi : i < k
  · have hPow : 2 ^ i * 2 * 2 ^ (k - i - 1) = 2 ^ k := by
      rw [← Nat.pow_one 2, ← Nat.pow_add, ← Nat.pow_add, ← show k = i + 1 + (k - i - 1) by omega]
    have hMul : b * 2 ^ k = 2 ^ i * (2 * (b * 2 ^ (k - i - 1))) := by
      rw [← hPow]
      ac_rfl
    have hDiv : (a + b * 2 ^ k) / 2 ^ i = a / 2 ^ i + 2 * (b * 2 ^ (k - i - 1)) := by
      rw [hMul, Nat.add_mul_div_left _ _ (Nat.two_pow_pos i)]
    rw [decide_eq_false (by omega), Bool.false_and, Bool.or_false]
    simp only [Nat.testBit, Nat.shiftRight_eq_div_pow, hMod2, hDiv, Nat.add_mul_mod_self_left]
  · have hk : k ≤ i := by omega
    have hA : a / 2 ^ i = 0 := Nat.div_eq_of_lt (Nat.lt_of_lt_of_le ha (Nat.pow_le_pow_right (by decide) hk))
    have hPow : 2 ^ k * 2 ^ (i - k) = 2 ^ i := by rw [← Nat.pow_add, show k + (i - k) = i by omega]
    have hDiv : (a + b * 2 ^ k) / 2 ^ i = b / 2 ^ (i - k) := by
      rw [← hPow, ← Nat.div_div_eq_div_mul, Nat.mul_comm b (2 ^ k),
        Nat.add_mul_div_left _ _ (Nat.two_pow_pos k), Nat.div_eq_of_lt ha, Nat.zero_add]
    rw [decide_eq_true hk, Bool.true_and]
    simp only [Nat.testBit, Nat.shiftRight_eq_div_pow, hMod2, hA, hDiv]
    rfl

private theorem pack2_nat {n k p : Nat} (hp : p = 2 ^ k) (hn : n < p * p) :
    ((n % p) ||| (((n / p) % p) <<< k)) = n := by
  have h1 : n / p < p := by
    subst hp
    exact Nat.div_lt_of_lt_mul hn
  have h2 := Nat.div_add_mod n p
  rw [Nat.mul_comm p (n / p)] at h2
  rw [Nat.mod_eq_of_lt h1, or_shl_eq_add (k := k) (hp ▸ Nat.mod_lt n (hp ▸ Nat.two_pow_pos k)), ← hp]
  omega

private theorem pack4_nat {n : Nat} (hn : n < 4294967296) :
    ((((n % 256) ||| (((n / 256) % 256) <<< 8)) ||| (((n / 65536) % 256) <<< 16)) |||
      (((n / 16777216) % 256) <<< 24)) = n := by
  have hD1 := Nat.div_div_eq_div_mul n 256 256
  have hD2 := Nat.div_div_eq_div_mul n 65536 256
  have h1 : (n % 256) ||| (((n / 256) % 256) <<< 8) = n % 65536 := by
    rw [or_shl_eq_add (k := 8) (Nat.mod_lt _ (by decide)), show (2 : Nat) ^ 8 = 256 by rfl]
    omega
  have h2 : (n % 65536) ||| (((n / 65536) % 256) <<< 16) = n % 16777216 := by
    rw [or_shl_eq_add (k := 16) (Nat.mod_lt _ (by decide)), show (2 : Nat) ^ 16 = 65536 by rfl]
    omega
  have h3 : (n % 16777216) ||| (((n / 16777216) % 256) <<< 24) = n := by
    rw [Nat.mod_eq_of_lt (a := n / 16777216) (by omega),
      or_shl_eq_add (k := 24) (Nat.mod_lt _ (by decide)), show (2 : Nat) ^ 24 = 16777216 by rfl]
    omega
  rw [h1, h2, h3]

theorem u16_reconstruct (v : UInt16) :
    ((v &&& 0xFF).toUInt8.toUInt16 ||| ((v >>> 8) &&& 0xFF).toUInt8.toUInt16 <<< 8) = v := by
  apply UInt16.toNat_inj.mp
  have hv : v.toNat < 65536 := v.toNat_lt
  have hS : ((v.toNat / 256) % 256) <<< 8 < 65536 := by
    rw [Nat.shiftLeft_eq]
    omega
  rw [UInt16.toNat_or, UInt16.toNat_shiftLeft, UInt8.toNat_toUInt16, UInt8.toNat_toUInt16,
    UInt16.toNat_toUInt8, UInt16.toNat_toUInt8, UInt16.toNat_and, UInt16.toNat_and, UInt16.toNat_shiftRight,
    show (8 : UInt16).toNat = 8 by rfl, show (0xFF : UInt16).toNat = 255 by rfl,
    Nat.and_two_pow_sub_one_eq_mod _ 8, Nat.and_two_pow_sub_one_eq_mod _ 8, Nat.shiftRight_eq_div_pow,
    show (2 : Nat) ^ 8 = 256 by rfl, show (8 : Nat) % 16 = 8 by rfl, show (2 : Nat) ^ 16 = 65536 by rfl,
    Nat.mod_eq_of_lt (a := v.toNat % 256) (Nat.mod_lt _ (by decide)),
    Nat.mod_eq_of_lt (a := (v.toNat / 256) % 256) (Nat.mod_lt _ (by decide)),
    Nat.mod_eq_of_lt hS, pack2_nat (k := 8) rfl hv]

private theorem byte_shl_u32 (x k : Nat) (hk : k ≤ 24) : ((x % 256) <<< k) < 4294967296 := by
  have hm := Nat.mod_lt x (by decide : 0 < 256)
  have hp : 2 ^ k ≤ 2 ^ 24 := Nat.pow_le_pow_right (by decide) hk
  rw [Nat.shiftLeft_eq]
  exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hm (Nat.two_pow_pos k))
    (Nat.le_trans (Nat.mul_le_mul_left _ hp) (by decide))

theorem u32_reconstruct (v : UInt32) :
    ((v &&& 0xFF).toUInt8.toUInt32 ||| ((v >>> 8) &&& 0xFF).toUInt8.toUInt32 <<< 8 |||
     ((v >>> 16) &&& 0xFF).toUInt8.toUInt32 <<< 16 ||| ((v >>> 24) &&& 0xFF).toUInt8.toUInt32 <<< 24) = v := by
  apply UInt32.toNat_inj.mp
  have hv : v.toNat < 4294967296 := v.toNat_lt
  simp only [UInt32.toNat_or, UInt32.toNat_shiftLeft, UInt8.toNat_toUInt32, UInt32.toNat_toUInt8,
    UInt32.toNat_and, UInt32.toNat_shiftRight, show (0xFF : UInt32).toNat = 255 by rfl,
    show (8 : UInt32).toNat = 8 by rfl, show (16 : UInt32).toNat = 16 by rfl,
    show (24 : UInt32).toNat = 24 by rfl, Nat.and_two_pow_sub_one_eq_mod _ 8, Nat.shiftRight_eq_div_pow,
    show (2 : Nat) ^ 8 = 256 by rfl, show (2 : Nat) ^ 16 = 65536 by rfl, show (2 : Nat) ^ 24 = 16777216 by rfl,
    show (2 : Nat) ^ 32 = 4294967296 by rfl, show (8 : Nat) % 32 = 8 by rfl,
    show (16 : Nat) % 32 = 16 by rfl, show (24 : Nat) % 32 = 24 by rfl]
  rw [Nat.mod_eq_of_lt (a := v.toNat % 256) (Nat.mod_lt _ (by decide)),
    Nat.mod_eq_of_lt (a := (v.toNat / 256) % 256) (Nat.mod_lt _ (by decide)),
    Nat.mod_eq_of_lt (a := (v.toNat / 65536) % 256) (Nat.mod_lt _ (by decide)),
    Nat.mod_eq_of_lt (a := (v.toNat / 16777216) % 256) (Nat.mod_lt _ (by decide)),
    Nat.mod_eq_of_lt (byte_shl_u32 (v.toNat / 256) 8 (by decide)),
    Nat.mod_eq_of_lt (byte_shl_u32 (v.toNat / 65536) 16 (by decide)),
    Nat.mod_eq_of_lt (byte_shl_u32 (v.toNat / 16777216) 24 (by decide)), pack4_nat hv]

theorem u64_reconstruct_32 (imm : UInt64) :
    (imm.toUInt32.toUInt64 ||| ((imm >>> 32).toUInt32.toUInt64 <<< 32)) = imm := by
  apply UInt64.toNat_inj.mp
  have hImm : imm.toNat < 18446744073709551616 := imm.toNat_lt
  have hs : ((imm.toNat / 4294967296) % 4294967296) <<< 32 < 18446744073709551616 := by
    rw [Nat.shiftLeft_eq]
    have := Nat.mod_lt (imm.toNat / 4294967296) (by decide : 0 < 4294967296)
    omega
  rw [UInt64.toNat_or, UInt64.toNat_shiftLeft, UInt32.toNat_toUInt64, UInt32.toNat_toUInt64,
    UInt64.toNat_toUInt32, UInt64.toNat_toUInt32, UInt64.toNat_shiftRight,
    show (32 : UInt64).toNat = 32 by rfl, Nat.mod_eq_of_lt (by omega : (32 : Nat) < 64),
    Nat.shiftRight_eq_div_pow, show (2 : Nat) ^ 32 = 4294967296 by rfl,
    show (2 : Nat) ^ 64 = 18446744073709551616 by rfl, Nat.mod_eq_of_lt hs, pack2_nat (k := 32) rfl hImm]

theorem regs_lo_hi (d s : UInt8) (hd : d < 16) (hs : s < 16) :
    ((((s &&& 0x0F) <<< 4) ||| (d &&& 0x0F)) &&& 0x0F) = d ∧
    ((((s &&& 0x0F) <<< 4) ||| (d &&& 0x0F)) >>> 4) = s := by
  have hDec : ∀ a b : Fin 16,
      ((((UInt8.ofNat b.val &&& 0x0F) <<< 4) ||| (UInt8.ofNat a.val &&& 0x0F)) &&& 0x0F) = UInt8.ofNat a.val ∧
      ((((UInt8.ofNat b.val &&& 0x0F) <<< 4) ||| (UInt8.ofNat a.val &&& 0x0F)) >>> 4) = UInt8.ofNat b.val := by
    decide
  simpa [UInt8.ofNat_toNat] using hDec ⟨d.toNat, hd⟩ ⟨s.toNat, hs⟩

end LeanSVM.SBPF.RawBytes
