import LeanSVM.CPI
import LeanSVM.Verify.DslPubkeyQuery
import LeanSVM.Verify.DslSubWordAndSize
import LeanSVM.Verify.Hygiene

/-!
# LeanSVM.Verify.DslWritesExt

Composable `@[inline]` `LeanSVM.Writes` combinators, so they work seamlessly with every `Handler`,
`Query.UpdateN`, and straight-line sBPF lowering:
1. `Writes.putPubkey` and `Writes.putPubkeyWords` — 32-byte `Pubkey` / 4-word write, with
   `Contract.Fits`, `AccountDb` readback/frame, and `pubkeyCopy` equivalence.
2. `Writes.putZeroWords` — clear many words with a loop (`CPI.zeroWords`), with `Contract.Fits` and exact byte/`u64`
   readback/frame.
3. `Writes.putU32InWord` and `Writes.putU8sInWord` — full-word packed `u32` pair and 8-byte
   `u8` tuple writes (zero read-modify-write overhead on init/overwrite), with `Contract.Fits`,
   exact lane readback, and inter-word frame preservation.
-/
set_option autoImplicit false

namespace LeanSVM.Writes

open LeanSVM LeanSVM.Verify LeanSVM.Verify.HandlerContract

/-- Write 4 consecutive 64-bit words `(w0, w1, w2, w3)` at byte offset `off`. -/
@[inline] def putPubkeyWords (off w0 w1 w2 w3 : UInt64) (rest : Writes) : Writes :=
  Writes.put off w0
    (Writes.put (off + 8) w1
      (Writes.put (off + 16) w2
        (Writes.put (off + 24) w3 rest)))

/-- Write a 32-byte `Pubkey` at byte offset `off` via 4 consecutive `Writes.put` stores. -/
@[inline] def putPubkey (off : UInt64) (pk : Pubkey) (rest : Writes) : Writes :=
  putPubkeyWords off pk.w0 pk.w1 pk.w2 pk.w3 rest

/-- Word list for `count` consecutive zeroed 8-byte words starting at `off`. -/
@[inline] def zeroWordList (off : UInt64) : Nat → List (UInt64 × UInt64) → List (UInt64 × UInt64)
  | 0, rest => rest
  | n + 1, rest => (off, 0) :: zeroWordList (off + 8) n rest

/-- `CPI.zeroWords` stores the words of `zeroWordList`. -/
theorem zeroWords_then (p : Ptr) (words : List (UInt64 × UInt64)) (done : SolanaM Unit) :
    ∀ (n : Nat) (off : UInt64), n < UInt64.size →
      (CPI.zeroWords p off (UInt64.ofNat n) >>= fun _ => wordStores p words done) =
        wordStores p (zeroWordList off n words) done
  | 0, _, _ => funext fun s => by
    change SolanaM.bind (CPI.zeroWords p _ 0) _ s = wordStores p words done s
    rw [CPI.zeroWords.eq_def]
    rfl
  | n + 1, off, small => funext fun s => by
    have some_ : (UInt64.ofNat (n + 1) == 0) = false := beq_eq_false_iff_ne.mpr fun h => by
      have same := congrArg UInt64.toNat h
      rw [UInt64.toNat_ofNat_of_lt' small] at same
      exact Nat.succ_ne_zero n same
    have one : (1 : UInt64) ≤ UInt64.ofNat (n + 1) := by
      rw [UInt64.le_iff_toNat_le, UInt64.toNat_ofNat_of_lt' small]
      exact Nat.succ_pos n
    have less : UInt64.ofNat (n + 1) - 1 = UInt64.ofNat n := UInt64.toNat_inj.mp (by
      rw [UInt64.toNat_sub_of_le _ _ one, UInt64.toNat_ofNat_of_lt' small, UInt64.toNat_ofNat_of_lt' (by omega)]
      rfl)
    have step : (CPI.zeroWords p off (UInt64.ofNat (n + 1)) >>= fun _ => wordStores p words done) s =
        (storeU64 p off 0 >>= fun _ =>
          CPI.zeroWords p (off + 8) (UInt64.ofNat n) >>= fun _ => wordStores p words done) s := by
      change SolanaM.bind (CPI.zeroWords p off (UInt64.ofNat (n + 1))) _ s = _
      rw [CPI.zeroWords.eq_def]
      simp only [some_, Bool.false_eq_true, ↓reduceDIte, less, Bind.bind, SolanaM.bind]
      cases storeU64 p off 0 s with
      | ok _ _ => rfl
      | err _ _ => rfl
    rw [step, zeroWords_then p words done n (off + 8) (by omega)]
    rfl

/-- Clear `count` words of 8 bytes, from byte `off` on. The program stores them in a loop, so its size does not depend
on `count`. -/
@[inline] def putZeroWords (off count : UInt64) (rest : Writes) : Writes :=
  ⟨zeroWordList off count.toNat rest.words,
   fun p done => CPI.zeroWords p off count >>= fun _ => rest.emit p done,
   fun p done => by
     have stores := zeroWords_then p rest.words done count.toNat off count.toNat_lt
     rw [UInt64.ofNat_toNat] at stores
     rw [rest.valid, stores]⟩

/-- Pack two little-endian `UInt32` values (`lo` at bytes `0..3`, `hi` at bytes `4..7`) into one `UInt64`. -/
@[inline] def packU32Pair (lo hi : UInt32) : UInt64 :=
  lo.toUInt64 ||| (hi.toUInt64 <<< 32)

/-- Write two `UInt32` values packed into one aligned 8-byte word at `off`. -/
@[inline] def putU32InWord (off : UInt64) (lo hi : UInt32) (rest : Writes) : Writes :=
  Writes.put off (packU32Pair lo hi) rest

/-- Pack 8 bytes `(b0 .. b7)` into one little-endian 64-bit word. -/
@[inline] def packU8s (b0 b1 b2 b3 b4 b5 b6 b7 : UInt8) : UInt64 :=
  b0.toUInt64 ||| (b1.toUInt64 <<< 8) ||| (b2.toUInt64 <<< 16) ||| (b3.toUInt64 <<< 24) |||
  (b4.toUInt64 <<< 32) ||| (b5.toUInt64 <<< 40) ||| (b6.toUInt64 <<< 48) ||| (b7.toUInt64 <<< 56)

/-- Write 8 `UInt8` values packed into one aligned 8-byte word at `off`. -/
@[inline] def putU8sInWord (off : UInt64) (b0 b1 b2 b3 b4 b5 b6 b7 : UInt8)
    (rest : Writes) : Writes :=
  Writes.put off (packU8s b0 b1 b2 b3 b4 b5 b6 b7) rest

end LeanSVM.Writes

namespace LeanSVM.Verify.DslWritesExt

open LeanSVM LeanSVM.Verify LeanSVM.Verify.HandlerContract
open LeanSVM.Verify.DslSubWordAndSize LeanSVM.Verify.DslPubkeyQuery

/-! ### 1. Private Arithmetic & Bit-Lane Helpers -/

private theorem u64_add_ofNat_toNat {o : UInt64} {k : Nat} (h : o.toNat + k < 2 ^ 64) :
    (o + UInt64.ofNat k).toNat = o.toNat + k := by
  have hK : (UInt64.ofNat k).toNat = k := by
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  rw [UInt64.toNat_add, hK, Nat.mod_eq_of_lt h]

private theorem patch_u64_read_other_byte (a : ByteArray) (off : Nat) (w : UInt64)
    {j : Nat} (hOut : j < off ∨ off + 8 ≤ j) :
    byteArrayRead (patch a off (u64ToLeBytes w)) j = byteArrayRead a j := by
  by_cases hJ : j < a.size
  · rw [patch_byte hJ]
    by_cases hGe : off ≤ j
    · have hLen : (u64ToLeBytes w).length = 8 := rfl
      have hNone : (u64ToLeBytes w)[j - off]? = none := List.getElem?_eq_none (by omega)
      simp only [hGe, ↓reduceIte, hNone, Option.getD_none, byteArrayRead, hJ, ↓reduceDIte]
    · simp only [hGe, ↓reduceIte, byteArrayRead, hJ, ↓reduceDIte]
  · simp only [byteArrayRead, patch_size, hJ, ↓reduceDIte]

private theorem patch_u64_zero_byte (a : ByteArray) (off : Nat) (hFit : off + 8 ≤ a.size) (j : Nat) :
    byteArrayRead (patch a off (u64ToLeBytes 0)) j =
      if off ≤ j ∧ j < off + 8 then 0 else byteArrayRead a j := by
  by_cases hIn : off ≤ j ∧ j < off + 8
  · have hJ : j < a.size := by omega
    rw [patch_byte hJ]
    simp only [hIn, ↓reduceIte]
    have hk : j - off < 8 := by omega
    have hCases : j - off = 0 ∨ j - off = 1 ∨ j - off = 2 ∨ j - off = 3 ∨
        j - off = 4 ∨ j - off = 5 ∨ j - off = 6 ∨ j - off = 7 := by omega
    rcases hCases with h | h | h | h | h | h | h | h
    all_goals rw [h]
    all_goals rfl
  · rw [ite_eq_right_iff.mpr fun h => absurd h hIn]
    exact patch_u64_read_other_byte a off 0 (by omega)

private theorem u64_le_byte_eq (w : UInt64) {k : Nat} (hk : k < 8) :
    (u64ToLeBytes w)[k]'(by
      have hL : (u64ToLeBytes w).length = 8 := rfl
      omega) = (w >>> UInt64.ofNat (8 * k)).toUInt8 := by
  have hk' : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by omega
  rcases hk' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals rfl

private theorem patch_u64_read_byte (a : ByteArray) (off : Nat) (w : UInt64)
    (hFit : off + 8 ≤ a.size) {k : Nat} (hk : k < 8) :
    byteArrayRead (patch a off (u64ToLeBytes w)) (off + k) =
      (w >>> UInt64.ofNat (8 * k)).toUInt8 := by
  have hJ : off + k < a.size := by omega
  rw [patch_byte hJ]
  have hLen : k < (u64ToLeBytes w).length := by
    have hL : (u64ToLeBytes w).length = 8 := rfl
    omega
  simp only [Nat.le_add_right, ↓reduceIte, Nat.add_sub_cancel_left,
    List.getElem?_eq_getElem hLen, Option.getD_some]
  exact u64_le_byte_eq w hk

private theorem bv_getLsbD_shl {w : Nat} (a s : BitVec w) (i : Nat) :
    (a <<< s).getLsbD i = (decide (i < w) && !decide (i < s.toNat) && a.getLsbD (i - s.toNat)) := by
  change (a <<< s.toNat).getLsbD i = _
  exact BitVec.getLsbD_shiftLeft a s.toNat

private theorem u64_byte_getLsbD (w : UInt64) {k : Nat} (hk : k < 8) {b : Nat} (hb : b < 8) :
    ((w >>> UInt64.ofNat (8 * k)).toUInt8.toBitVec).getLsbD b = w.toBitVec.getLsbD (8 * k + b) := by
  have hMod : ((UInt64.ofNat (8 * k)).toBitVec % 64).toNat = 8 * k := by
    simp [BitVec.toNat_umod, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega : 8 * k < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : 8 * k < 64)]
  simp only [UInt64.toBitVec_toUInt8, UInt64.toBitVec_shiftRight, BitVec.getLsbD_setWidth,
    hb, decide_true, Bool.true_and]
  change (w.toBitVec >>> ((UInt64.ofNat (8 * k)).toBitVec % 64).toNat).getLsbD b = _
  rw [hMod, BitVec.getLsbD_ushiftRight, Nat.add_comm]

private theorem u32_of_readU32_getLsbD (a : ByteArray) (off : Nat) {idx : Nat} (hIdx : idx < 32) :
    (byteArrayReadU32 a off).toBitVec.getLsbD idx =
      (byteArrayRead a (off + idx / 8)).toBitVec.getLsbD (idx % 8) := by
  unfold byteArrayReadU32
  simp only [UInt32.toBitVec_or, UInt32.toBitVec_shiftLeft, UInt32.toBitVec_ofNat,
    UInt8.toBitVec_toUInt32, BitVec.getLsbD_or, bv_getLsbD_shl, BitVec.getLsbD_setWidth,
    hIdx, decide_true, Bool.true_and,
    show (8#32 % 32).toNat = 8 from rfl, show (16#32 % 32).toNat = 16 from rfl,
    show (24#32 % 32).toNat = 24 from rfl]
  have hC : idx < 8 ∨ (8 ≤ idx ∧ idx < 16) ∨ (16 ≤ idx ∧ idx < 24) ∨ (24 ≤ idx ∧ idx < 32) := by omega
  rcases hC with h0 | ⟨h1a, h1b⟩ | ⟨h2a, h2b⟩ | ⟨h3a, h3b⟩
  · have hD : idx / 8 = 0 := by omega
    have hM : idx % 8 = idx := by omega
    rw [hD, hM, Nat.add_zero]
    simp [h0, show idx < 16 by omega, show idx < 24 by omega]
  · have hD : idx / 8 = 1 := by omega
    have hM : idx % 8 = idx - 8 := by omega
    rw [hD, hM, BitVec.getLsbD_of_ge _ idx (by omega)]
    simp [show ¬ (idx < 8) by omega, h1b, show idx < 24 by omega, show idx - 8 < 32 by omega]
  · have hD : idx / 8 = 2 := by omega
    have hM : idx % 8 = idx - 16 := by omega
    rw [hD, hM, BitVec.getLsbD_of_ge _ idx (by omega), BitVec.getLsbD_of_ge _ (idx - 8) (by omega)]
    simp [show ¬ (idx < 8) by omega, show ¬ (idx < 16) by omega, h2b, show idx - 16 < 32 by omega]
  · have hD : idx / 8 = 3 := by omega
    have hM : idx % 8 = idx - 24 := by omega
    rw [hD, hM, BitVec.getLsbD_of_ge _ idx (by omega), BitVec.getLsbD_of_ge _ (idx - 8) (by omega),
      BitVec.getLsbD_of_ge _ (idx - 16) (by omega)]
    simp [show ¬ (idx < 8) by omega, show ¬ (idx < 16) by omega, show ¬ (idx < 24) by omega,
      show idx - 24 < 32 by omega]

/-! ### 2. `Writes.putPubkey` & `Writes.putPubkeyWords` Theorems -/

theorem putPubkey_eq_dslPubkey (off : UInt64) (pk : Pubkey) (rest : Writes) :
    Writes.putPubkey off pk rest = DslPubkeyQuery.putPubkey off pk rest := rfl

theorem putPubkeyWords_emit_eq (off w0 w1 w2 w3 : UInt64) (rest : Writes)
    (base : Ptr) (done : SolanaM Unit) :
    (Writes.putPubkeyWords off w0 w1 w2 w3 rest).emit base done =
      (do
        storeU64 base off w0
        storeU64 base (off + 8) w1
        storeU64 base (off + 16) w2
        storeU64 base (off + 24) w3
        rest.emit base done) := rfl

theorem putPubkeyWords_fits {sz : Nat} {off w0 w1 w2 w3 : UInt64} {rest : Writes}
    (hFit : off.toNat + 32 ≤ sz) (hNoWrap : off.toNat + 32 < 2 ^ 64)
    (hRest : Contract.Fits sz rest.words) :
    Contract.Fits sz (Writes.putPubkeyWords off w0 w1 w2 w3 rest).words :=
  DslPubkeyQuery.putPubkey_fits (pk := ⟨w0, w1, w2, w3⟩) hFit hNoWrap hRest

theorem putPubkey_fits {sz : Nat} {off : UInt64} {pk : Pubkey} {rest : Writes}
    (hFit : off.toNat + 32 ≤ sz) (hNoWrap : off.toNat + 32 < 2 ^ 64)
    (hRest : Contract.Fits sz rest.words) :
    Contract.Fits sz (Writes.putPubkey off pk rest).words :=
  DslPubkeyQuery.putPubkey_fits hFit hNoWrap hRest

theorem apply_putPubkey_read_self (db : AccountDb) (k : Pubkey) (off : UInt64) (pk : Pubkey)
    (hFit : off.toNat + 32 ≤ (db k).data.size) (hNoWrap : off.toNat + 32 < 2 ^ 64) :
    byteArrayReadPubkey
      (((Contract.words k (Writes.putPubkey off pk Writes.nil).words).apply db k).data) off.toNat =
      pk :=
  DslPubkeyQuery.apply_putPubkey_read_self db k off pk hFit hNoWrap

theorem apply_putPubkey_read_other_byte (db : AccountDb) (k : Pubkey) (off : UInt64) (pk : Pubkey)
    (hNoWrap : off.toNat + 32 < 2 ^ 64) {j : Nat} (hOut : j < off.toNat ∨ off.toNat + 32 ≤ j) :
    byteArrayRead
      (((Contract.words k (Writes.putPubkey off pk Writes.nil).words).apply db k).data) j =
      byteArrayRead (db k).data j :=
  DslPubkeyQuery.apply_putPubkey_read_other_byte db k off pk hNoWrap hOut

theorem apply_putPubkey_preserves_other_u64 (db : AccountDb) (k : Pubkey) (off : UInt64)
    (pk : Pubkey) (otherOff : Nat) (hNoWrap : off.toNat + 32 < 2 ^ 64)
    (hDisj : otherOff + 8 ≤ off.toNat ∨ off.toNat + 32 ≤ otherOff) :
    byteArrayReadU64
      (((Contract.words k (Writes.putPubkey off pk Writes.nil).words).apply db k).data) otherOff =
      byteArrayReadU64 (db k).data otherOff :=
  DslPubkeyQuery.apply_putPubkey_preserves_other_u64 db k off pk otherOff hNoWrap hDisj

/-- Equivalence between `Writes.putPubkey` and `LeanSVM.pubkeyCopy` on disjoint 32-byte spans. -/
theorem putPubkey_emit_eq_pubkeyCopy (base off src : Ptr) (s : SvmState)
    (hDstNW : (base + off).toNat + 32 < 2 ^ 64) (hSrcNW : src.toNat + 32 < 2 ^ 64)
    (hDisj : spansDisjoint (base + off) 32 src 32) :
    (Writes.putPubkey off (readPubkey s src) Writes.nil).emit base (Pure.pure ()) s =
      pubkeyCopy (base + off) src s := by
  have hReadDisj : ∀ (st : SvmState) (a b : Nat) (v : UInt64), a + 8 ≤ 32 → b + 8 ≤ 32 →
      (st.writeU64 (base + off + UInt64.ofNat a) v).readU64 (src + UInt64.ofNat b) =
        st.readU64 (src + UInt64.ofNat b) := by
    intro st a b v ha hb
    have hA : (base + off + UInt64.ofNat a).toNat = (base + off).toNat + a :=
      u64_add_ofNat_toNat (by omega)
    have hB : (src + UInt64.ofNat b).toNat = src.toNat + b :=
      u64_add_ofNat_toNat (by omega)
    have hA8 : (base + off + UInt64.ofNat a + 8).toNat = (base + off).toNat + a + 8 := by
      have hNW : (base + off + UInt64.ofNat a).toNat + 8 < 2 ^ 64 := by
        rw [hA]
        omega
      rw [show (8 : UInt64) = UInt64.ofNat 8 from rfl, u64_add_ofNat_toNat (k := 8) hNW, hA]
    have hB8 : (src + UInt64.ofNat b + 8).toNat = src.toNat + b + 8 := by
      have hNW : (src + UInt64.ofNat b).toNat + 8 < 2 ^ 64 := by
        rw [hB]
        omega
      rw [show (8 : UInt64) = UInt64.ofNat 8 from rfl, u64_add_ofNat_toNat (k := 8) hNW, hB]
    have h32 : (32 : UInt64).toNat = 32 := rfl
    have hMax : (0xFFFFFFFFFFFFFFF7 : UInt64).toNat = 2 ^ 64 - 9 := by decide
    have hDisjU : base + off + UInt64.ofNat a + 8 ≤ src + UInt64.ofNat b ∨
        src + UInt64.ofNat b + 8 ≤ base + off + UInt64.ofNat a := by
      unfold spansDisjoint at hDisj
      rcases hDisj with hL | hR
      · exact Or.inl (UInt64.le_iff_toNat_le.mpr (by omega))
      · exact Or.inr (UInt64.le_iff_toNat_le.mpr (by omega))
    exact SvmState.readU64_writeU64_disjoint st (base + off + UInt64.ofNat a)
      (src + UInt64.ofNat b) v hDisjU
      (UInt64.le_iff_toNat_le.mpr (by omega)) (UInt64.le_iff_toNat_le.mpr (by omega))
  have hDstAdd : ∀ k : UInt64, base + (off + k) = base + off + k := fun k => by
    rw [UInt64.add_assoc]
  let s1 := s.writeU64 (base + off) (s.readU64 src)
  have h1 : s1.readU64 (src + 8) = s.readU64 (src + 8) := by
    simpa [s1] using hReadDisj s 0 8 (s.readU64 src) (by decide) (by decide)
  let s2 := s1.writeU64 (base + off + 8) (s.readU64 (src + 8))
  have h2 : s2.readU64 (src + 16) = s.readU64 (src + 16) :=
    (hReadDisj s1 8 16 _ (by decide) (by decide)).trans
      (by simpa [s1] using hReadDisj s 0 16 _ (by decide) (by decide))
  let s3 := s2.writeU64 (base + off + 16) (s.readU64 (src + 16))
  have h3 : s3.readU64 (src + 24) = s.readU64 (src + 24) :=
    (hReadDisj s2 16 24 _ (by decide) (by decide)).trans
      ((hReadDisj s1 8 24 _ (by decide) (by decide)).trans
        (by simpa [s1] using hReadDisj s 0 24 _ (by decide) (by decide)))
  simp only [Writes.putPubkey, Writes.putPubkeyWords, Writes.put, Writes.nil,
    pubkeyCopy, readPubkey, Bind.bind, SolanaM.bind, Pure.pure, SolanaM.pure,
    storeU64, rawStoreU64, rawLoadU64, hDstAdd]
  rw [h1, h2, h3]

/-! ### 3. `Writes.putZeroWords` Theorems -/

private theorem zeroWordList_fits {sz : Nat} (off : UInt64) (count : Nat) (rest : Contract.Words)
    (hFit : off.toNat + 8 * count ≤ sz) (hNoWrap : off.toNat + 8 * count < 2 ^ 64)
    (hRest : Contract.Fits sz rest) :
    Contract.Fits sz (Writes.zeroWordList off count rest) := by
  induction count generalizing off with
  | zero => exact hRest
  | succ n ih =>
    have hNext : (off + 8).toNat = off.toNat + 8 := u64_add_ofNat_toNat (k := 8) (by omega)
    intro f hf
    simp only [Writes.zeroWordList, List.mem_cons] at hf
    rcases hf with rfl | hMem
    · dsimp only
      omega
    · exact ih (off + 8) (by omega) (by omega) f hMem

private theorem apply_zeroWordList_byte (db : AccountDb) (k : Pubkey) (off : UInt64) (count : Nat)
    (hFit : off.toNat + 8 * count ≤ (db k).data.size) (hNoWrap : off.toNat + 8 * count < 2 ^ 64)
    (j : Nat) :
    byteArrayRead
      (((Contract.words k (Writes.zeroWordList off count [])).apply db k).data) j =
      if off.toNat ≤ j ∧ j < off.toNat + 8 * count then 0 else byteArrayRead (db k).data j := by
  induction count generalizing off db with
  | zero =>
    simp only [Writes.zeroWordList, Contract.words, Contract.apply,
      Nat.mul_zero, Nat.add_zero]
    rw [ite_eq_right_iff.mpr fun h => by omega]
  | succ n ih =>
    have hNext : (off + 8).toNat = off.toNat + 8 := u64_add_ofNat_toNat (k := 8) (by omega)
    let db1 : AccountDb := (Contract.store k off.toNat (u64ToLeBytes 0)).apply db
    have hD1 : (db1 k).data = patch (db k).data off.toNat (u64ToLeBytes 0) := by
      simp [db1, Contract.apply]
    have hSz1 : (db1 k).data.size = (db k).data.size := by rw [hD1, patch_size]
    change byteArrayRead
      (((Contract.words k (Writes.zeroWordList (off + 8) n [])).apply db1 k).data) j = _
    rw [ih db1 (off + 8) (by omega) (by omega)]
    by_cases hTail : (off + 8).toNat ≤ j ∧ j < (off + 8).toNat + 8 * n
    · have hAll : off.toNat ≤ j ∧ j < off.toNat + 8 * (n + 1) := by omega
      rw [ite_eq_left hTail, ite_eq_left hAll]
    · rw [ite_eq_right hTail, hD1, patch_u64_zero_byte (db k).data off.toNat (by omega) j]
      by_cases hHd : off.toNat ≤ j ∧ j < off.toNat + 8
      · have hAll : off.toNat ≤ j ∧ j < off.toNat + 8 * (n + 1) := by omega
        rw [ite_eq_left hHd, ite_eq_left hAll]
      · have hNotAll : ¬ (off.toNat ≤ j ∧ j < off.toNat + 8 * (n + 1)) := by omega
        rw [ite_eq_right hHd, ite_eq_right hNotAll]

theorem putZeroWords_fits {sz : Nat} (off count : UInt64) (rest : Writes)
    (hFit : off.toNat + 8 * count.toNat ≤ sz) (hNoWrap : off.toNat + 8 * count.toNat < 2 ^ 64)
    (hRest : Contract.Fits sz rest.words) :
    Contract.Fits sz (Writes.putZeroWords off count rest).words :=
  zeroWordList_fits off count.toNat rest.words hFit hNoWrap hRest

theorem apply_putZeroWords_byte (db : AccountDb) (k : Pubkey) (off count : UInt64)
    (hFit : off.toNat + 8 * count.toNat ≤ (db k).data.size) (hNoWrap : off.toNat + 8 * count.toNat < 2 ^ 64)
    (j : Nat) :
    byteArrayRead
      (((Contract.words k (Writes.putZeroWords off count Writes.nil).words).apply db k).data) j =
      if off.toNat ≤ j ∧ j < off.toNat + 8 * count.toNat then 0 else byteArrayRead (db k).data j :=
  apply_zeroWordList_byte db k off count.toNat hFit hNoWrap j

theorem apply_putZeroWords_read_u64 (db : AccountDb) (k : Pubkey) (off count : UInt64)
    (hFit : off.toNat + 8 * count.toNat ≤ (db k).data.size) (hNoWrap : off.toNat + 8 * count.toNat < 2 ^ 64)
    {idx : Nat} (hIdx : idx < count.toNat) :
    byteArrayReadU64
      (((Contract.words k (Writes.putZeroWords off count Writes.nil).words).apply db k).data)
      (off.toNat + 8 * idx) = 0 := by
  have hB : ∀ m < 8, byteArrayRead
      (((Contract.words k (Writes.putZeroWords off count Writes.nil).words).apply db k).data)
      (off.toNat + 8 * idx + m) = 0 := fun m hm => by
    rw [apply_putZeroWords_byte db k off count hFit hNoWrap (off.toNat + 8 * idx + m)]
    have hIn : off.toNat ≤ off.toNat + 8 * idx + m ∧ off.toNat + 8 * idx + m < off.toNat + 8 * count.toNat := by
      omega
    exact ite_eq_left hIn
  let a := ((Contract.words k (Writes.putZeroWords off count Writes.nil).words).apply db k).data
  let p := off.toNat + 8 * idx
  have hB' : ∀ m < 8, byteArrayRead a (p + m) = 0 := hB
  change byteArrayReadU64 a p = 0
  unfold byteArrayReadU64 byteArrayReadU32
  have h0 : byteArrayRead a p = 0 := by simpa using hB' 0 (by decide)
  have h1 : byteArrayRead a (p + 1) = 0 := hB' 1 (by decide)
  have h2 : byteArrayRead a (p + 2) = 0 := hB' 2 (by decide)
  have h3 : byteArrayRead a (p + 3) = 0 := hB' 3 (by decide)
  have h4 : byteArrayRead a (p + 4) = 0 := hB' 4 (by decide)
  have h5 : byteArrayRead a (p + 4 + 1) = 0 := by simpa [Nat.add_assoc] using hB' 5 (by decide)
  have h6 : byteArrayRead a (p + 4 + 2) = 0 := by simpa [Nat.add_assoc] using hB' 6 (by decide)
  have h7 : byteArrayRead a (p + 4 + 3) = 0 := by simpa [Nat.add_assoc] using hB' 7 (by decide)
  rw [h0, h1, h2, h3, h4, h5, h6, h7]
  rfl

theorem apply_putZeroWords_read_other_byte (db : AccountDb) (k : Pubkey) (off count : UInt64)
    (hFit : off.toNat + 8 * count.toNat ≤ (db k).data.size) (hNoWrap : off.toNat + 8 * count.toNat < 2 ^ 64)
    {j : Nat} (hOut : j < off.toNat ∨ off.toNat + 8 * count.toNat ≤ j) :
    byteArrayRead
      (((Contract.words k (Writes.putZeroWords off count Writes.nil).words).apply db k).data) j =
      byteArrayRead (db k).data j := by
  rw [apply_putZeroWords_byte db k off count hFit hNoWrap j]
  exact ite_eq_right_iff.mpr fun h => by omega

theorem apply_putZeroWords_preserves_other_u64 (db : AccountDb) (k : Pubkey) (off count : UInt64)
    (otherOff : Nat) (hFit : off.toNat + 8 * count.toNat ≤ (db k).data.size)
    (hNoWrap : off.toNat + 8 * count.toNat < 2 ^ 64)
    (hDisj : otherOff + 8 ≤ off.toNat ∨ off.toNat + 8 * count.toNat ≤ otherOff) :
    byteArrayReadU64
      (((Contract.words k (Writes.putZeroWords off count Writes.nil).words).apply db k).data) otherOff =
      byteArrayReadU64 (db k).data otherOff :=
  byteArrayReadU64_congr fun m hm =>
    apply_putZeroWords_read_other_byte db k off count hFit hNoWrap (by omega)

/-! ### 4. `Writes.putU32InWord` & `Writes.putU8sInWord` Theorems -/

theorem putU32InWord_emit_eq (off : UInt64) (lo hi : UInt32) (rest : Writes)
    (base : Ptr) (done : SolanaM Unit) :
    (Writes.putU32InWord off lo hi rest).emit base done =
      (storeU64 base off (Writes.packU32Pair lo hi) >>= fun _ => rest.emit base done) := rfl

theorem putU32InWord_fits {sz : Nat} {off : UInt64} {lo hi : UInt32} {rest : Writes}
    (hFit : off.toNat + 8 ≤ sz) (hRest : Contract.Fits sz rest.words) :
    Contract.Fits sz (Writes.putU32InWord off lo hi rest).words := by
  intro f hf
  simp only [Writes.putU32InWord, Writes.put, List.mem_cons] at hf
  rcases hf with rfl | hMem
  · exact hFit
  · exact hRest f hMem

theorem putU8sInWord_fits {sz : Nat} {off : UInt64} {b0 b1 b2 b3 b4 b5 b6 b7 : UInt8}
    {rest : Writes} (hFit : off.toNat + 8 ≤ sz) (hRest : Contract.Fits sz rest.words) :
    Contract.Fits sz (Writes.putU8sInWord off b0 b1 b2 b3 b4 b5 b6 b7 rest).words := by
  intro f hf
  simp only [Writes.putU8sInWord, Writes.put, List.mem_cons] at hf
  rcases hf with rfl | hMem
  · exact hFit
  · exact hRest f hMem

theorem apply_putU32InWord_read_lo (db : AccountDb) (k : Pubkey) (off : UInt64) (lo hi : UInt32)
    (hFit : off.toNat + 8 ≤ (db k).data.size) :
    byteArrayReadU32
      (((Contract.words k (Writes.putU32InWord off lo hi Writes.nil).words).apply db k).data)
      off.toNat = lo := by
  simp only [Writes.putU32InWord, Writes.put, Writes.nil, Contract.words, Contract.apply, ↓reduceIte]
  apply UInt32.eq_of_toBitVec_eq
  apply BitVec.eq_of_getLsbD_eq
  intro b hb
  rw [u32_of_readU32_getLsbD _ off.toNat hb,
      patch_u64_read_byte (db k).data off.toNat (Writes.packU32Pair lo hi) hFit (k := b / 8) (by omega),
      u64_byte_getLsbD _ (k := b / 8) (by omega) (Nat.mod_lt b (by decide))]
  have hPos : 8 * (b / 8) + b % 8 = b := by omega
  rw [hPos]
  simp only [Writes.packU32Pair, UInt64.toBitVec_or, UInt64.toBitVec_shiftLeft,
    UInt64.toBitVec_ofNat, UInt32.toBitVec_toUInt64, BitVec.getLsbD_or, bv_getLsbD_shl,
    BitVec.getLsbD_setWidth, show (32#64 % 64).toNat = 32 from rfl,
    show b < 64 by omega, hb, decide_true, Bool.true_and, Bool.not_true, Bool.false_and, Bool.or_false]

theorem apply_putU32InWord_read_hi (db : AccountDb) (k : Pubkey) (off : UInt64) (lo hi : UInt32)
    (hFit : off.toNat + 8 ≤ (db k).data.size) :
    byteArrayReadU32
      (((Contract.words k (Writes.putU32InWord off lo hi Writes.nil).words).apply db k).data)
      (off.toNat + 4) = hi := by
  simp only [Writes.putU32InWord, Writes.put, Writes.nil, Contract.words, Contract.apply, ↓reduceIte]
  apply UInt32.eq_of_toBitVec_eq
  apply BitVec.eq_of_getLsbD_eq
  intro b hb
  rw [u32_of_readU32_getLsbD _ (off.toNat + 4) hb, Nat.add_assoc,
      patch_u64_read_byte (db k).data off.toNat (Writes.packU32Pair lo hi) hFit
        (k := 4 + b / 8) (by omega),
      u64_byte_getLsbD _ (k := 4 + b / 8) (by omega) (Nat.mod_lt b (by decide))]
  have hPos : 8 * (4 + b / 8) + b % 8 = 32 + b := by omega
  rw [hPos]
  simp only [Writes.packU32Pair, UInt64.toBitVec_or, UInt64.toBitVec_shiftLeft,
    UInt64.toBitVec_ofNat, UInt32.toBitVec_toUInt64, BitVec.getLsbD_or, bv_getLsbD_shl,
    BitVec.getLsbD_setWidth, show (32#64 % 64).toNat = 32 from rfl,
    show 32 + b < 64 by omega, show ¬ (32 + b < 32) by omega,
    show 32 + b - 32 = b by omega, show b < 64 by omega,
    decide_true, decide_false, Bool.true_and, Bool.not_false,
    BitVec.getLsbD_of_ge lo.toBitVec (32 + b) (by omega), Bool.false_or]

theorem apply_putU32InWord_read_other_byte (db : AccountDb) (k : Pubkey) (off : UInt64)
    (lo hi : UInt32) {j : Nat} (hOut : j < off.toNat ∨ off.toNat + 8 ≤ j) :
    byteArrayRead
      (((Contract.words k (Writes.putU32InWord off lo hi Writes.nil).words).apply db k).data) j =
      byteArrayRead (db k).data j := by
  simp only [Writes.putU32InWord, Writes.put, Writes.nil, Contract.words, Contract.apply, ↓reduceIte]
  exact patch_u64_read_other_byte (db k).data off.toNat (Writes.packU32Pair lo hi) hOut

theorem apply_putU32InWord_preserves_other_u64 (db : AccountDb) (k : Pubkey) (off : UInt64)
    (lo hi : UInt32) (otherOff : Nat) (hDisj : otherOff + 8 ≤ off.toNat ∨ off.toNat + 8 ≤ otherOff) :
    byteArrayReadU64
      (((Contract.words k (Writes.putU32InWord off lo hi Writes.nil).words).apply db k).data) otherOff =
      byteArrayReadU64 (db k).data otherOff :=
  byteArrayReadU64_congr fun m hm =>
    apply_putU32InWord_read_other_byte db k off lo hi (by omega)

private theorem packU8s_byte_eq (b0 b1 b2 b3 b4 b5 b6 b7 : UInt8) (lane : Nat) (hLane : lane < 8) :
    ((Writes.packU8s b0 b1 b2 b3 b4 b5 b6 b7) >>> UInt64.ofNat (8 * lane)).toUInt8 =
      match lane with
      | 0 => b0 | 1 => b1 | 2 => b2 | 3 => b3
      | 4 => b4 | 5 => b5 | 6 => b6 | _ => b7 := by
  apply UInt8.eq_of_toBitVec_eq
  apply BitVec.eq_of_getLsbD_eq
  intro b hb
  rw [u64_byte_getLsbD _ hLane hb]
  simp only [Writes.packU8s, UInt64.toBitVec_or, UInt64.toBitVec_shiftLeft,
    UInt64.toBitVec_ofNat, UInt8.toBitVec_toUInt64, BitVec.getLsbD_or, bv_getLsbD_shl,
    BitVec.getLsbD_setWidth,
    show (8#64 % 64).toNat = 8 from rfl, show (16#64 % 64).toNat = 16 from rfl,
    show (24#64 % 64).toNat = 24 from rfl, show (32#64 % 64).toNat = 32 from rfl,
    show (40#64 % 64).toNat = 40 from rfl, show (48#64 % 64).toNat = 48 from rfl,
    show (56#64 % 64).toNat = 56 from rfl]
  have hCases : lane = 0 ∨ lane = 1 ∨ lane = 2 ∨ lane = 3 ∨
      lane = 4 ∨ lane = 5 ∨ lane = 6 ∨ lane = 7 := by omega
  rcases hCases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp [show b < 64 by omega, show b < 8 by omega, show b < 16 by omega, show b < 24 by omega,
      show b < 32 by omega, show b < 40 by omega, show b < 48 by omega, show b < 56 by omega]
  · rw [show 8 * 1 + b = 8 + b by omega, BitVec.getLsbD_of_ge b0.toBitVec (8 + b) (by omega)]
    simp [show 8 + b < 64 by omega, show ¬ (8 + b < 8) by omega, show 8 + b < 16 by omega,
      show 8 + b < 24 by omega, show 8 + b < 32 by omega, show 8 + b < 40 by omega,
      show 8 + b < 48 by omega, show 8 + b < 56 by omega, show b < 64 by omega]
  · rw [show 8 * 2 + b = 16 + b by omega, BitVec.getLsbD_of_ge b0.toBitVec (16 + b) (by omega),
        BitVec.getLsbD_of_ge b1.toBitVec (16 + b - 8) (by omega)]
    simp [show 16 + b < 64 by omega, show ¬ (16 + b < 8) by omega, show ¬ (16 + b < 16) by omega,
      show 16 + b < 24 by omega, show 16 + b < 32 by omega, show 16 + b < 40 by omega,
      show 16 + b < 48 by omega, show 16 + b < 56 by omega, show b < 64 by omega]
  · rw [show 8 * 3 + b = 24 + b by omega, BitVec.getLsbD_of_ge b0.toBitVec (24 + b) (by omega),
        BitVec.getLsbD_of_ge b1.toBitVec (24 + b - 8) (by omega),
        BitVec.getLsbD_of_ge b2.toBitVec (24 + b - 16) (by omega)]
    simp [show 24 + b < 64 by omega, show ¬ (24 + b < 8) by omega, show ¬ (24 + b < 16) by omega,
      show ¬ (24 + b < 24) by omega, show 24 + b < 32 by omega, show 24 + b < 40 by omega,
      show 24 + b < 48 by omega, show 24 + b < 56 by omega, show b < 64 by omega]
  · rw [show 8 * 4 + b = 32 + b by omega, BitVec.getLsbD_of_ge b0.toBitVec (32 + b) (by omega),
        BitVec.getLsbD_of_ge b1.toBitVec (32 + b - 8) (by omega),
        BitVec.getLsbD_of_ge b2.toBitVec (32 + b - 16) (by omega),
        BitVec.getLsbD_of_ge b3.toBitVec (32 + b - 24) (by omega)]
    simp [show 32 + b < 64 by omega, show ¬ (32 + b < 8) by omega, show ¬ (32 + b < 16) by omega,
      show ¬ (32 + b < 24) by omega, show ¬ (32 + b < 32) by omega, show 32 + b < 40 by omega,
      show 32 + b < 48 by omega, show 32 + b < 56 by omega, show b < 64 by omega]
  · rw [show 8 * 5 + b = 40 + b by omega, BitVec.getLsbD_of_ge b0.toBitVec (40 + b) (by omega),
        BitVec.getLsbD_of_ge b1.toBitVec (40 + b - 8) (by omega),
        BitVec.getLsbD_of_ge b2.toBitVec (40 + b - 16) (by omega),
        BitVec.getLsbD_of_ge b3.toBitVec (40 + b - 24) (by omega),
        BitVec.getLsbD_of_ge b4.toBitVec (40 + b - 32) (by omega)]
    simp [show 40 + b < 64 by omega, show ¬ (40 + b < 8) by omega, show ¬ (40 + b < 16) by omega,
      show ¬ (40 + b < 24) by omega, show ¬ (40 + b < 32) by omega, show ¬ (40 + b < 40) by omega,
      show 40 + b < 48 by omega, show 40 + b < 56 by omega, show b < 64 by omega]
  · rw [show 8 * 6 + b = 48 + b by omega, BitVec.getLsbD_of_ge b0.toBitVec (48 + b) (by omega),
        BitVec.getLsbD_of_ge b1.toBitVec (48 + b - 8) (by omega),
        BitVec.getLsbD_of_ge b2.toBitVec (48 + b - 16) (by omega),
        BitVec.getLsbD_of_ge b3.toBitVec (48 + b - 24) (by omega),
        BitVec.getLsbD_of_ge b4.toBitVec (48 + b - 32) (by omega),
        BitVec.getLsbD_of_ge b5.toBitVec (48 + b - 40) (by omega)]
    simp [show 48 + b < 64 by omega, show ¬ (48 + b < 8) by omega, show ¬ (48 + b < 16) by omega,
      show ¬ (48 + b < 24) by omega, show ¬ (48 + b < 32) by omega, show ¬ (48 + b < 40) by omega,
      show ¬ (48 + b < 48) by omega, show 48 + b < 56 by omega, show b < 64 by omega]
  · rw [show 8 * 7 + b = 56 + b by omega, BitVec.getLsbD_of_ge b0.toBitVec (56 + b) (by omega),
        BitVec.getLsbD_of_ge b1.toBitVec (56 + b - 8) (by omega),
        BitVec.getLsbD_of_ge b2.toBitVec (56 + b - 16) (by omega),
        BitVec.getLsbD_of_ge b3.toBitVec (56 + b - 24) (by omega),
        BitVec.getLsbD_of_ge b4.toBitVec (56 + b - 32) (by omega),
        BitVec.getLsbD_of_ge b5.toBitVec (56 + b - 40) (by omega),
        BitVec.getLsbD_of_ge b6.toBitVec (56 + b - 48) (by omega)]
    simp [show 56 + b < 64 by omega, show ¬ (56 + b < 8) by omega, show ¬ (56 + b < 16) by omega,
      show ¬ (56 + b < 24) by omega, show ¬ (56 + b < 32) by omega, show ¬ (56 + b < 40) by omega,
      show ¬ (56 + b < 48) by omega, show ¬ (56 + b < 56) by omega, show b < 64 by omega]

theorem apply_putU8sInWord_read_byte (db : AccountDb) (k : Pubkey) (off : UInt64)
    (b0 b1 b2 b3 b4 b5 b6 b7 : UInt8) (hFit : off.toNat + 8 ≤ (db k).data.size)
    {lane : Nat} (hLane : lane < 8) :
    byteArrayRead
      (((Contract.words k (Writes.putU8sInWord off b0 b1 b2 b3 b4 b5 b6 b7 Writes.nil).words).apply
        db k).data) (off.toNat + lane) =
      match lane with
      | 0 => b0 | 1 => b1 | 2 => b2 | 3 => b3
      | 4 => b4 | 5 => b5 | 6 => b6 | _ => b7 := by
  simp only [Writes.putU8sInWord, Writes.put, Writes.nil, Contract.words, Contract.apply, ↓reduceIte]
  rw [patch_u64_read_byte (db k).data off.toNat _ hFit hLane]
  exact packU8s_byte_eq b0 b1 b2 b3 b4 b5 b6 b7 lane hLane

theorem apply_putU8sInWord_read_other_byte (db : AccountDb) (k : Pubkey) (off : UInt64)
    (b0 b1 b2 b3 b4 b5 b6 b7 : UInt8) {j : Nat} (hOut : j < off.toNat ∨ off.toNat + 8 ≤ j) :
    byteArrayRead
      (((Contract.words k (Writes.putU8sInWord off b0 b1 b2 b3 b4 b5 b6 b7 Writes.nil).words).apply
        db k).data) j =
      byteArrayRead (db k).data j := by
  simp only [Writes.putU8sInWord, Writes.put, Writes.nil, Contract.words, Contract.apply, ↓reduceIte]
  exact patch_u64_read_other_byte (db k).data off.toNat _ hOut

end LeanSVM.Verify.DslWritesExt

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.DslWritesExt."
#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Writes."
