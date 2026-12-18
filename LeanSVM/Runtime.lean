/-
  LeanSVM.Runtime
  Pure executable SVM memory/syscall semantics for Lean 4 formal verification,
  paired with `@[noinline]` hardware intrinsics recognized by the native Lean→sBPF compiler.

  Key design invariant:
  - In Lean 4 proofs: every operation has transparent, axiom-free semantics over `SvmState`.
  - In sBPF codegen: `SvmState` is a zero-cost ghost token (0 registers, 0 memory),
    and every `raw*` / `sys*` primitive compiles directly to 1 sBPF instruction or syscall.
-/
import LeanSVM.Types
import LeanSVM.Sha256
import LeanSVM.Keccak256
import LeanSVM.Blake3
import LeanSVM.Ed25519

namespace LeanSVM

/-! ### Raw Memory Helpers & Faithful CPI Invocation Model -/

/-- Read a little-endian `UInt32` directly from a raw byte map `mem`. -/
def memReadU32 (mem : UInt64 → UInt8) (addr : UInt64) : UInt32 :=
  let b0 := (mem addr).toUInt32
  let b1 := (mem (addr + 1)).toUInt32
  let b2 := (mem (addr + 2)).toUInt32
  let b3 := (mem (addr + 3)).toUInt32
  b0 ||| (b1 <<< 8) ||| (b2 <<< 16) ||| (b3 <<< 24)

/-- Read a little-endian `UInt64` directly from a raw byte map `mem`. -/
def memReadU64 (mem : UInt64 → UInt8) (addr : UInt64) : UInt64 :=
  (memReadU32 mem addr).toUInt64 ||| ((memReadU32 mem (addr + 4)).toUInt64 <<< 32)

/-- Write a single byte to a raw byte map `mem`. -/
def memWriteU8 (mem : UInt64 → UInt8) (addr : UInt64) (v : UInt8) : UInt64 → UInt8 :=
  fun a => if a == addr then v else mem a

/-- Write a little-endian `UInt32` to a raw byte map `mem`. -/
def memWriteU32 (mem : UInt64 → UInt8) (addr : UInt64) (v : UInt32) : UInt64 → UInt8 :=
  let m0 := memWriteU8 mem addr v.toUInt8
  let m1 := memWriteU8 m0 (addr + 1) (v >>> 8).toUInt8
  let m2 := memWriteU8 m1 (addr + 2) (v >>> 16).toUInt8
  memWriteU8 m2 (addr + 3) (v >>> 24).toUInt8

/-- Write a little-endian `UInt64` to a raw byte map `mem`. -/
def memWriteU64 (mem : UInt64 → UInt8) (addr v : UInt64) : UInt64 → UInt8 :=
  let m0 := memWriteU8 mem addr v.toUInt8
  let m1 := memWriteU8 m0 (addr + 1) (v >>> 8).toUInt8
  let m2 := memWriteU8 m1 (addr + 2) (v >>> 16).toUInt8
  let m3 := memWriteU8 m2 (addr + 3) (v >>> 24).toUInt8
  let m4 := memWriteU8 m3 (addr + 4) (v >>> 32).toUInt8
  let m5 := memWriteU8 m4 (addr + 5) (v >>> 40).toUInt8
  let m6 := memWriteU8 m5 (addr + 6) (v >>> 48).toUInt8
  memWriteU8 m6 (addr + 7) (v >>> 56).toUInt8

/-- Copy `len` bytes from `src` to `dst` inside a raw byte map `mem` (snapshot copy, O(1) lookup). -/
def memCopyBytes (mem : UInt64 → UInt8) (dst src : UInt64) (len : Nat) : UInt64 → UInt8 :=
  fun a =>
    let off := (a - dst).toNat
    if off < len then mem (src + UInt64.ofNat off) else mem a

/-- Fill `len` bytes starting at `dst` with `v` inside a raw byte map `mem` (O(1) lookup). -/
def memFillBytes (mem : UInt64 → UInt8) (dst : UInt64) (v : UInt8) (len : Nat) : UInt64 → UInt8 :=
  fun a =>
    if (a - dst).toNat < len then v else mem a

/-- Zero `len` bytes starting at `dst` inside a raw byte map `mem` (O(1) lookup). -/
def memZeroBytes (mem : UInt64 → UInt8) (dst : UInt64) (len : Nat) : UInt64 → UInt8 :=
  memFillBytes mem dst 0 len

/-- Read `n` consecutive bytes starting at `addr` from a raw byte map `mem`. -/
def memReadBytes (mem : UInt64 → UInt8) (addr : UInt64) : Nat → List UInt8
  | 0 => []
  | k + 1 => mem addr :: memReadBytes mem (addr + 1) k

/-- `(memReadBytes mem addr n).reverse ++ acc` in constant stack. -/
def memReadBytesRev (mem : UInt64 → UInt8) : UInt64 → Nat → List UInt8 → List UInt8
  | _, 0, acc => acc
  | addr, k + 1, acc => memReadBytesRev mem (addr + 1) k (mem addr :: acc)

theorem memReadBytesRev_eq (mem : UInt64 → UInt8) : ∀ (n : Nat) (addr : UInt64) (acc : List UInt8),
    memReadBytesRev mem addr n acc = (memReadBytes mem addr n).reverse ++ acc
  | 0, _, _ => rfl
  | k + 1, addr, acc => by
    rw [memReadBytesRev, memReadBytesRev_eq mem k, memReadBytes, List.reverse_cons, List.append_assoc]
    rfl

/-- Tail-recursive `memReadBytes`: accumulate in reverse, reverse once. -/
def memReadBytesTR (mem : UInt64 → UInt8) (addr : UInt64) (n : Nat) : List UInt8 :=
  (memReadBytesRev mem addr n []).reverse

@[csimp] theorem memReadBytes_eq_TR : @memReadBytes = @memReadBytesTR := by
  funext mem addr n
  rw [memReadBytesTR, memReadBytesRev_eq, List.append_nil, List.reverse_reverse]

/-- Returns `true` iff all 32 bytes at `ptr` are zero (canonical Solana System Program ID `1111...1111`). -/
def memIsZero32 (mem : UInt64 → UInt8) (ptr : UInt64) : Bool :=
  (memReadU64 mem ptr ||| memReadU64 mem (ptr + 8) |||
   memReadU64 mem (ptr + 16) ||| memReadU64 mem (ptr + 24)) == 0

/-- Returns `true` iff the 32-byte pubkeys at `a` and `b` are byte-for-byte identical. -/
def memEq32 (mem : UInt64 → UInt8) (a b : UInt64) : Bool :=
  memReadU64 mem a == memReadU64 mem b &&
  memReadU64 mem (a + 8) == memReadU64 mem (b + 8) &&
  memReadU64 mem (a + 16) == memReadU64 mem (b + 16) &&
  memReadU64 mem (a + 24) == memReadU64 mem (b + 24)

/-- Returns `true` iff all `n` bytes starting at `ptr` are zero (Agave `is_zeroed`). -/
def memAllZero (mem : UInt64 → UInt8) (ptr : UInt64) : Nat → Bool
  | 0 => true
  | k + 1 => mem ptr == 0 && memAllZero mem (ptr + 1) k

/-- Classic SPL Token native mint (`So11111111111111111111111111111111111111112`) as 4 LE `UInt64` words. -/
abbrev SPL_NATIVE_MINT_W0 : UInt64 := 0x8481abfe57889b06
abbrev SPL_NATIVE_MINT_W1 : UInt64 := 0x35c01846637f68fb
abbrev SPL_NATIVE_MINT_W2 : UInt64 := 0x553beb1adc39c4da
abbrev SPL_NATIVE_MINT_W3 : UInt64 := 0x0100000000f0a098

/-- Returns `true` iff the 32-byte pubkey at `keyPtr` equals `So11111111111111111111111111111111111111112`. -/
def isNativeMintKey (mem : UInt64 → UInt8) (keyPtr : UInt64) : Bool :=
  memReadU64 mem keyPtr == SPL_NATIVE_MINT_W0 &&
  memReadU64 mem (keyPtr + 8) == SPL_NATIVE_MINT_W1 &&
  memReadU64 mem (keyPtr + 16) == SPL_NATIVE_MINT_W2 &&
  memReadU64 mem (keyPtr + 24) == SPL_NATIVE_MINT_W3

/-- Agave `MAX_PERMITTED_DATA_INCREASE` (10 KiB per realloc / CPI allocate). -/
abbrev MAX_PERMITTED_DATA_INCREASE : UInt64 := 10240

/-- Agave `MAX_ACCOUNT_DATA_LEN` (10 MiB absolute per-account data-length cap). -/
abbrev MAX_ACCOUNT_DATA_LEN : UInt64 := 10 * 1024 * 1024

/-- Agave `MAX_PERMITTED_ACCOUNTS_DATA_ALLOCATIONS_PER_TRANSACTION` (20 MiB per tx). -/
abbrev MAX_TX_DATA_ALLOC : UInt64 := 20971520

/-- Agave `MAX_SIGNERS` (max PDA signer-seed groups in `sol_invoke_signed_c`). -/
abbrev MAX_CPI_SIGNERS : UInt64 := 16

/-- Agave `MAX_SEEDS` (max individual seeds per PDA signer group). -/
abbrev MAX_PDA_SEEDS : UInt64 := 16

/-- Agave `MAX_SEED_LEN` (max byte length of one PDA seed). -/
abbrev MAX_PDA_SEED_LEN : UInt64 := 32

/-- ASCII bytes of `"ProgramDerivedAddress"` (21 bytes). -/
def pdaMarkerBytes : List UInt8 :=
  [80, 114, 111, 103, 114, 97, 109, 68, 101, 114, 105, 118, 101, 100, 65, 100, 100, 114, 101, 115, 115]

/-- Decoded 16-byte `SolAccountMeta` struct (`[pubkey_ptr:u64, is_writable:u8, is_signer:u8, pad:6]`). -/
structure CpiAccountMeta where
  pubkeyPtr  : UInt64
  isWritable : Bool
  isSigner   : Bool
  deriving Repr, BEq

/-- Decoded 56-byte `SolAccountInfo` struct passed to `sol_invoke_signed_c`. -/
structure CpiAccountInfo where
  infoPtr     : UInt64
  keyPtr      : UInt64
  lamportsPtr : UInt64
  dataLen     : UInt64
  dataPtr     : UInt64
  ownerPtr    : UInt64
  isSigner    : Bool
  isWritable  : Bool
  deriving Repr, BEq

/-- SIMD-0459 pins account pointers to the serialized input header geometry. -/
def cpiAccountInfoPinned (info : CpiAccountInfo) : Bool :=
  info.lamportsPtr ≥ ACC_MEM_LO &&
  info.keyPtr == info.lamportsPtr - 64 &&
  info.ownerPtr == info.lamportsPtr - 32 &&
  info.dataPtr == info.lamportsPtr + 16

/-- Decoded serialized caller instruction-account slot at `ACC_MEM_LO` (non-duplicate entry). -/
structure CpiCallerSlot where
  info         : CpiAccountInfo
  isExecutable : Bool
  deriving Repr, BEq

/-- Walk `n` serialized caller instruction slots starting at `slotPtr`, extracting each
    non-duplicate slot's canonical `CpiAccountInfo` and `isExecutable` flag.
    Uses original serialized data length from `origLens slotPtr` when installed so resized
    (`realloc`'d) accounts preserve exact serialized stride alignment. -/
def decodeCpiCallerSlotsLoop (mem : UInt64 → UInt8) (slotPtr : UInt64) :
    Nat → (origLens : UInt64 → Option UInt64 := fun _ => none) → List CpiCallerSlot
  | 0, _ => []
  | k + 1, origLens =>
    if mem slotPtr == ABI.nonDupMarker then
      let dataLen := memReadU64 mem (slotPtr + ABI.accDataLenOffset)
      let origDataLen := (origLens slotPtr).getD dataLen
      let slot : CpiCallerSlot :=
        { info :=
            { infoPtr     := slotPtr + 64
              keyPtr      := slotPtr + ABI.accKeyOffset
              lamportsPtr := slotPtr + ABI.accLamportsOffset
              dataLen     := dataLen
              dataPtr     := slotPtr + ABI.accDataOffset
              ownerPtr    := slotPtr + ABI.accOwnerOffset
              isSigner    := mem (slotPtr + ABI.accIsSignerOffset) != 0
              isWritable  := mem (slotPtr + ABI.accIsWritableOffset) != 0 }
          isExecutable := mem (slotPtr + ABI.accIsExecutableOffset) != 0 }
      let nextPtr := slotPtr + ((origDataLen + ABI.accStrideRoundAdd) &&& ABI.align8Mask)
      slot :: decodeCpiCallerSlotsLoop mem nextPtr k origLens
    else
      decodeCpiCallerSlotsLoop mem (slotPtr + 8) k origLens

/-- Decode serialized caller instruction-account slots at `ACC_MEM_LO` when `numAccs ∈ [1, 255]`.
    Returns `[]` when `numAccs == 0` or `numAccs > 255` (preserving standalone test memories). -/
def decodeCpiCallerSlots (mem : UInt64 → UInt8)
    (origLens : UInt64 → Option UInt64 := fun _ => none) : List CpiCallerSlot :=
  let numAccs := memReadU64 mem ACC_MEM_LO
  if numAccs == 0 || numAccs > 255 then []
  else decodeCpiCallerSlotsLoop mem (ACC_MEM_LO + 8) numAccs.toNat origLens

/-- Solana `#[repr(C)]` 24-byte `Rent` sysvar fields (mainnet defaults: `3480`, `2.0`, `50`). -/
structure RentSysvar where
  /-- Rental rate in lamports per byte-year (default `3480`). -/
  lamportsPerByteYear    : UInt64 := 3480
  /-- Rent-exemption threshold as IEEE-754 `f64` bit pattern (default `2.0` = `0x4000000000000000`). -/
  exemptionThresholdBits : UInt64 := 0x4000000000000000
  /-- Percentage of collected rent burned (default `50`). -/
  burnPercent            : UInt8  := 50
  deriving Repr, BEq, DecidableEq

private def roundDivPow2Even (n : Nat) : Nat → Nat
  | 0 => n
  | k' + 1 =>
    let q := n / 2 ^ (k' + 1)
    let r := n % 2 ^ (k' + 1)
    let half := 2 ^ k'
    if r > half || (r == half && q % 2 == 1) then q + 1 else q

private def round53 (n : Nat) : Nat :=
  let k := Nat.log2 n - 52
  roundDivPow2Even n k * 2 ^ k

private theorem roundDivPow2Even_mono {a b : Nat} (h : a ≤ b) (k : Nat) :
    roundDivPow2Even a k ≤ roundDivPow2Even b k := by
  cases k with
  | zero => exact h
  | succ k' =>
    unfold roundDivPow2Even
    dsimp only
    have hDiv : a / 2 ^ (k' + 1) ≤ b / 2 ^ (k' + 1) := Nat.div_le_div_right h
    have ha := Nat.div_add_mod a (2 ^ (k' + 1))
    have hb := Nat.div_add_mod b (2 ^ (k' + 1))
    simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, beq_iff_eq]
    split
    · split
      · omega
      · next h1 h2 =>
        have hne : a / 2 ^ (k' + 1) ≠ b / 2 ^ (k' + 1) := by
          intro hq
          rw [hq] at ha h1
          omega
        omega
    · split
      · omega
      · exact hDiv

private theorem roundDivPow2Even_mul (c k : Nat) : roundDivPow2Even (c * 2 ^ k) k = c := by
  cases k with
  | zero => simp [roundDivPow2Even]
  | succ k' =>
    have hPos : 0 < 2 ^ k' := Nat.pow_pos (by decide)
    have hDiv : (c * 2 ^ (k' + 1)) / 2 ^ (k' + 1) = c := Nat.mul_div_cancel c (Nat.pow_pos (by decide))
    have hMod : (c * 2 ^ (k' + 1)) % 2 ^ (k' + 1) = 0 := Nat.mul_mod_left c _
    simp only [roundDivPow2Even, hDiv, hMod, Bool.or_eq_true, decide_eq_true_eq,
      Bool.and_eq_true, beq_iff_eq]
    split
    · omega
    · rfl

private theorem nat_log2_mono {a b : Nat} (h : a ≤ b) : Nat.log2 a ≤ Nat.log2 b := by
  by_cases ha : a = 0
  · subst ha
    have h0 : Nat.log2 0 = 0 := rfl
    rw [h0]
    exact Nat.zero_le _
  · have hlt : a < 2 ^ (Nat.log2 b + 1) := Nat.lt_of_le_of_lt h Nat.lt_log2_self
    exact Nat.le_of_lt_succ ((Nat.log2_lt ha).mpr hlt)

private theorem round53_mono {a b : Nat} (h : a ≤ b) : round53 a ≤ round53 b := by
  unfold round53
  dsimp only
  let ka := Nat.log2 a - 52
  let kb := Nat.log2 b - 52
  by_cases hEq : ka = kb
  · change roundDivPow2Even a ka * 2 ^ ka ≤ roundDivPow2Even b kb * 2 ^ kb
    rw [hEq]
    exact Nat.mul_le_mul_right _ (roundDivPow2Even_mono h kb)
  · have hLog : Nat.log2 a ≤ Nat.log2 b := nat_log2_mono h
    have hka_lt : ka < kb := Nat.lt_of_le_of_ne (Nat.sub_le_sub_right hLog 52) hEq
    have hLogB_gt : 52 < Nat.log2 b := by omega
    have hLogA_lt : Nat.log2 a < Nat.log2 b := by omega
    have hb_ne : b ≠ 0 := by
      intro hb0
      subst hb0
      have h0 : Nat.log2 0 = 0 := rfl
      omega
    have ha_lt_pow : a < 2 ^ Nat.log2 b := by
      by_cases ha0 : a = 0
      · subst ha0
        exact Nat.pow_pos (by decide)
      · exact (Nat.log2_lt ha0).mp hLogA_lt
    have hpow_le_b : 2 ^ Nat.log2 b ≤ b := Nat.log2_self_le hb_ne
    have hPowA : 2 ^ (Nat.log2 b - ka) * 2 ^ ka = 2 ^ Nat.log2 b := by
      rw [← Nat.pow_add, Nat.sub_add_cancel (by omega)]
    have hPowB : 2 ^ 52 * 2 ^ kb = 2 ^ Nat.log2 b := by
      rw [← Nat.pow_add, show 52 + kb = Nat.log2 b by omega]
    have hLeft : roundDivPow2Even a ka * 2 ^ ka ≤ 2 ^ Nat.log2 b := by
      rw [← hPowA]
      exact Nat.mul_le_mul_right _
        (Nat.le_trans (roundDivPow2Even_mono (hPowA.symm ▸ Nat.le_of_lt ha_lt_pow) ka)
          (Nat.le_of_eq (roundDivPow2Even_mul _ ka)))
    have hRight : 2 ^ Nat.log2 b ≤ roundDivPow2Even b kb * 2 ^ kb := by
      rw [← hPowB]
      exact Nat.mul_le_mul_right _
        (Nat.le_trans (Nat.le_of_eq (roundDivPow2Even_mul _ kb).symm)
          (roundDivPow2Even_mono (hPowB.symm ▸ hpow_le_b) kb))
    exact Nat.le_trans hLeft hRight

/-- Pure `Nat`/`UInt64` IEEE-754 `binary64` scaling of `base` by `exemptionThresholdBits`
    (avoids `Float` axioms and stays 100% kernel-reducible for `rfl`/`decide`).
    Matches Rust `f64 as u64`: `+∞` (`sign = 0, exp = 0x7ff, mant = 0`) with `base > 0`
    and finite overflow saturate to `2^64 - 1`, while `0 * +∞`, `-∞`, `NaN`, and `≤ 0` return `0`. -/
private def scaleF64Nat (base : Nat) (bits : UInt64) : Nat :=
  let bNat := bits.toNat
  let exp  := (bNat / 4503599627370496) % 2048
  let mant := bNat % 4503599627370496
  if bNat < 9223372036854775808 && exp == 2047 && mant == 0 then
    if base == 0 then 0 else 18446744073709551615
  else if bNat ≥ 9223372036854775808 || exp == 2047 || (exp == 0 && mant == 0) then 0
  else
    let sig := if exp == 0 then mant else 4503599627370496 + mant
    let prod := round53 (round53 base * sig)
    let raw :=
      if exp ≥ 1075 then prod * 2 ^ (exp - 1075)
      else prod / 2 ^ (if exp == 0 then 1074 else 1075 - exp)
    Nat.min raw 18446744073709551615

private theorem round53_of_lt_2p53 {n : Nat} (h : n < 9007199254740992) : round53 n = n := by
  unfold round53
  have hLog : Nat.log2 n ≤ 52 := by
    by_cases hn : n = 0
    · subst hn
      exact Nat.zero_le _
    · by_cases h53 : 53 ≤ Nat.log2 n
      · have hp : 9007199254740992 ≤ 2 ^ Nat.log2 n := Nat.pow_le_pow_right (by decide : 2 > 0) h53
        have hle := Nat.log2_self_le hn
        omega
      · omega
  have hk : Nat.log2 n - 52 = 0 := by omega
  simp [hk, roundDivPow2Even]

private theorem scaleF64Nat_two_eq_of_lt (base : Nat) (h : base < 9007199254740992) :
    scaleF64Nat base 0x4000000000000000 = Nat.min (base * 2) 18446744073709551615 := by
  by_cases hb0 : base = 0
  · subst hb0
    rfl
  · have hRoundBase : round53 base = base := round53_of_lt_2p53 h
    have h2pos : (0 : Nat) < 2 := Nat.succ_pos 1
    have hProdLt : base * 2 ^ 52 < 2 ^ 105 := by
      have h1 : base * 2 ^ 52 < 2 ^ 53 * 2 ^ 52 := Nat.mul_lt_mul_of_pos_right h (Nat.pow_pos h2pos)
      rwa [← Nat.pow_add] at h1
    have hLogProd : Nat.log2 (base * 2 ^ 52) ≤ 104 := by
      by_cases h105 : 105 ≤ Nat.log2 (base * 2 ^ 52)
      · have hp : 2 ^ 105 ≤ 2 ^ Nat.log2 (base * 2 ^ 52) := Nat.pow_le_pow_right h2pos h105
        have hle : 2 ^ 105 ≤ base * 2 ^ 52 :=
          Nat.le_trans hp (Nat.log2_self_le (Nat.mul_ne_zero hb0 (Nat.ne_of_gt (Nat.pow_pos h2pos))))
        omega
      · omega
    let k := Nat.log2 (base * 2 ^ 52) - 52
    have hkLe : k ≤ 52 := by omega
    have hMul : base * 2 ^ 52 = (base * 2 ^ (52 - k)) * 2 ^ k := by
      rw [Nat.mul_assoc, ← Nat.pow_add, Nat.sub_add_cancel hkLe]
    have hRoundProd : round53 (base * 4503599627370496) = base * 4503599627370496 := by
      have h52 : (4503599627370496 : Nat) = 2 ^ 52 := rfl
      rw [h52]
      change roundDivPow2Even (base * 2 ^ 52) k * 2 ^ k = base * 2 ^ 52
      rw [hMul, roundDivPow2Even_mul, ← hMul]
    have hDiv : (base * 4503599627370496) / 2 ^ 51 = base * 2 := by
      have h52 : (4503599627370496 : Nat) = 2 * 2 ^ 51 := rfl
      rw [h52, ← Nat.mul_assoc, Nat.mul_div_cancel _ (Nat.pow_pos h2pos)]
    unfold scaleF64Nat
    dsimp only
    rw [show (0x4000000000000000 : UInt64).toNat = 4611686018427387904 from rfl]
    have hC1 : (decide (4611686018427387904 < 9223372036854775808) &&
        ((4611686018427387904 / 4503599627370496) % 2048 == 2047) &&
        (4611686018427387904 % 4503599627370496 == 0)) = false := rfl
    have hC2 : (decide (4611686018427387904 ≥ 9223372036854775808) ||
        ((4611686018427387904 / 4503599627370496) % 2048 == 2047) ||
        ((4611686018427387904 / 4503599627370496) % 2048 == 0 &&
          4611686018427387904 % 4503599627370496 == 0)) = false := rfl
    have hE0 : ((4611686018427387904 / 4503599627370496) % 2048 == 0) = false := rfl
    have hSig : 4503599627370496 + 4611686018427387904 % 4503599627370496 = 4503599627370496 := rfl
    have hExpGe : ¬ ((4611686018427387904 / 4503599627370496) % 2048 ≥ 1075) := by decide
    have hExpSub : 1075 - (4611686018427387904 / 4503599627370496) % 2048 = 51 := rfl
    rw [hC1, hC2]
    simp only [hE0, hSig, hExpGe, hExpSub, hRoundBase, hRoundProd, hDiv,
      Bool.false_eq_true, ↓reduceIte]

private theorem scaleF64Nat_mono {a b : Nat} (h : a ≤ b) (bits : UInt64) :
    scaleF64Nat a bits ≤ scaleF64Nat b bits := by
  have hMin : ∀ {x y c : Nat}, x ≤ y → Nat.min x c ≤ Nat.min y c := fun hxy =>
    Nat.le_min.mpr ⟨Nat.le_trans (Nat.min_le_left _ _) hxy, Nat.min_le_right _ _⟩
  unfold scaleF64Nat
  dsimp only
  have hProd : ∀ sig, round53 (round53 a * sig) ≤ round53 (round53 b * sig) := fun sig =>
    round53_mono (Nat.mul_le_mul_right sig (round53_mono h))
  split
  · split
    · exact Nat.zero_le _
    · split
      · simp only [beq_iff_eq] at *
        omega
      · exact Nat.le_refl _
  · split
    · exact Nat.le_refl _
    · refine hMin ?_
      split
      · exact Nat.mul_le_mul_right _ (hProd _)
      · exact Nat.div_le_div_right (hProd _)

/-- Agave `Rent::minimum_balance(dataLen)` (`((128 + dataLen) * lamportsPerByteYear) * exemptionThreshold`):
    fast-paths default `exemptionThresholdBits = 0x4000000000000000` (`2.0`) when `base < 2^53`
    (where `f64` represents `base` and `base * 2` exactly), and decodes all other values
    via `scaleF64Nat` for exact IEEE-754 `f64` parity (including rounding when `base ≥ 2^53`). -/
def rentExemptMinBalance (r : RentSysvar) (dataLen : Nat) : Nat :=
  let base := (128 + dataLen) * r.lamportsPerByteYear.toNat
  if r.exemptionThresholdBits == 0x4000000000000000 && base < 9007199254740992 then
    Nat.min (base * 2) 18446744073709551615
  else scaleF64Nat base r.exemptionThresholdBits

theorem rentExemptMinBalance_eq_scaleF64Nat (r : RentSysvar) (dataLen : Nat) :
    rentExemptMinBalance r dataLen =
      scaleF64Nat ((128 + dataLen) * r.lamportsPerByteYear.toNat) r.exemptionThresholdBits := by
  unfold rentExemptMinBalance
  dsimp only
  split
  · next hc =>
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
    rw [hc.1, scaleF64Nat_two_eq_of_lt _ hc.2]
  · rfl

/-- `rentExemptMinBalance` is monotone in `dataLen` for any `RentSysvar`. -/
theorem rentExemptMinBalance_mono (r : RentSysvar) {a b : Nat} (h : a ≤ b) :
    rentExemptMinBalance r a ≤ rentExemptMinBalance r b := by
  rw [rentExemptMinBalance_eq_scaleF64Nat, rentExemptMinBalance_eq_scaleF64Nat]
  exact scaleF64Nat_mono (Nat.mul_le_mul_right _ (Nat.add_le_add_left h 128)) _

/-- Exact IEEE-754 `f64` round-to-nearest-even parity for non-dyadic threshold `1.2` (`0x3ff3333333333333`)
    on a 165-byte SPL Token account (`(128 + 165) * 3480 * 1.2 = 1_223_568`). -/
theorem rentExemptMinBalance_threshold_1_2 :
    rentExemptMinBalance { exemptionThresholdBits := 0x3ff3333333333333 } 165 = 1223568 := by
  rfl

/-- IEEE-754 `f64` overflow saturation and `+∞` parity with Rust `f64 as u64`:
    finite overflow saturates to `2^64 - 1`, `+∞` with `base > 0` saturates to `2^64 - 1`,
    default `2.0` overflow saturates to `2^64 - 1`, and `+∞` with `base = 0` (`0 * ∞ = NaN`) returns `0`. -/
theorem rentExemptMinBalance_saturation_rfl :
    rentExemptMinBalance { exemptionThresholdBits := 0x42c2d50a012d50a0 } 0 = 2 ^ 64 - 1 ∧
    rentExemptMinBalance { exemptionThresholdBits := 0x7ff0000000000000 } 0 = 2 ^ 64 - 1 ∧
    rentExemptMinBalance { lamportsPerByteYear := 0xffffffffffffffff } 0 = 2 ^ 64 - 1 ∧
    rentExemptMinBalance { lamportsPerByteYear := 0, exemptionThresholdBits := 0x7ff0000000000000 } 0 = 0 :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- Agave IEEE-754 `f64` rounding parity at `base ≥ 2^53` (`293 * 31479085450016299` rounds to `2^63`,
    and `2^63 * 2.0` saturates `as u64` to `2^64 - 1`). -/
theorem rentExemptMinBalance_large_base_rounds_rfl :
    rentExemptMinBalance { lamportsPerByteYear := 31479085450016299 } 165 = 18446744073709551615 :=
  rfl

/-- Serialize `RentSysvar` to Agave's exact 24-byte `#[repr(C)]` layout (little-endian `u64` +
    `f64` bits + `u8` + **7 zeroed alignment padding bytes `17..23`** matching Agave `CloneZeroed`). -/
def RentSysvar.toBytes (r : RentSysvar) : List UInt8 :=
  [ r.lamportsPerByteYear.toUInt8,
    (r.lamportsPerByteYear >>> 8).toUInt8,
    (r.lamportsPerByteYear >>> 16).toUInt8,
    (r.lamportsPerByteYear >>> 24).toUInt8,
    (r.lamportsPerByteYear >>> 32).toUInt8,
    (r.lamportsPerByteYear >>> 40).toUInt8,
    (r.lamportsPerByteYear >>> 48).toUInt8,
    (r.lamportsPerByteYear >>> 56).toUInt8,
    r.exemptionThresholdBits.toUInt8,
    (r.exemptionThresholdBits >>> 8).toUInt8,
    (r.exemptionThresholdBits >>> 16).toUInt8,
    (r.exemptionThresholdBits >>> 24).toUInt8,
    (r.exemptionThresholdBits >>> 32).toUInt8,
    (r.exemptionThresholdBits >>> 40).toUInt8,
    (r.exemptionThresholdBits >>> 48).toUInt8,
    (r.exemptionThresholdBits >>> 56).toUInt8,
    r.burnPercent,
    0, 0, 0, 0, 0, 0, 0 ]

theorem RentSysvar.toBytes_length (r : RentSysvar) : r.toBytes.length = 24 := rfl

/-- Decoded CPI call passed to `sol_invoke_signed_c(ixPtr, infosPtr, infosLen, seedsPtr, seedsLen)`. -/
structure CpiInvocation where
  progKeyPtr          : UInt64
  metasPtr            : UInt64
  metasLen            : UInt64
  dataPtr             : UInt64
  dataLen             : UInt64
  infos               : List CpiAccountInfo
  seedsPtr            : UInt64
  seedsLen            : UInt64
  callerProgramId     : List UInt8 := List.replicate 32 0
  txDataAllocated     : UInt64 := 0
  callerSlotPrivileges : UInt64 → Option (Bool × Bool) := fun _ => none
  callerSlots         : List CpiCallerSlot := []
  slot                : UInt64 := 0
  epochStartTimestamp : UInt64 := 0
  epoch               : UInt64 := 0
  leaderScheduleEpoch : UInt64 := 0
  unixTimestamp       : UInt64 := 0
  rent                : RentSysvar := {}

/-- Mark an authoritative caller slot table at address zero, which is never a pinned account pointer.
    This preserves the function-valued state ABI and distinguishes an absent table from an empty table. -/
def pinCpiCallerSlots (slots : UInt64 → Option (Bool × Bool)) : UInt64 → Option (Bool × Bool) :=
  fun p => if p == 0 then some (false, false) else slots p

/-- Decode `n` consecutive 16-byte `SolAccountMeta` entries starting at `metasPtr`. -/
def decodeCpiMetas (mem : UInt64 → UInt8) (metasPtr : UInt64) : Nat → List CpiAccountMeta
  | 0 => []
  | k + 1 =>
    let m : CpiAccountMeta :=
      { pubkeyPtr  := memReadU64 mem metasPtr
        isWritable := mem (metasPtr + 8) != 0
        isSigner   := mem (metasPtr + 9) != 0 }
    m :: decodeCpiMetas mem (metasPtr + 16) k

/-- Decode `n` consecutive 56-byte `SolAccountInfo` entries starting at `infosPtr`. -/
def decodeCpiInfos (mem : UInt64 → UInt8) (infosPtr : UInt64) : Nat → List CpiAccountInfo
  | 0 => []
  | k + 1 =>
    let info : CpiAccountInfo :=
      { infoPtr     := infosPtr
        keyPtr      := memReadU64 mem infosPtr
        lamportsPtr := memReadU64 mem (infosPtr + 8)
        dataLen     := memReadU64 mem (infosPtr + 16)
        dataPtr     := memReadU64 mem (infosPtr + 24)
        ownerPtr    := memReadU64 mem (infosPtr + 32)
        isSigner    := mem (infosPtr + 48) != 0
        isWritable  := mem (infosPtr + 49) != 0 }
    info :: decodeCpiInfos mem (infosPtr + 56) k

/-- Lookup a caller instruction slot matching `pubkeyPtr` from `inv.callerSlots`. -/
def cpiCallerSlotLookup (mem : UInt64 → UInt8) (inv : CpiInvocation)
    (pubkeyPtr : UInt64) : Option CpiCallerSlot :=
  inv.callerSlots.find? (fun cs => memEq32 mem cs.info.keyPtr pubkeyPtr)

/-- Returns `true` iff `pubkeyPtr`'s matching caller slot in `inv.callerSlots` is executable. -/
def cpiIsExecutableKey (mem : UInt64 → UInt8) (inv : CpiInvocation) (pubkeyPtr : UInt64) : Bool :=
  match cpiCallerSlotLookup mem inv pubkeyPtr with
  | some cs => cs.isExecutable
  | none => false

/-- Non-executable `SolAccountMeta`s in `inv` (excluding metas matching an executable caller slot). -/
def cpiNonExecMetas (mem : UInt64 → UInt8) (inv : CpiInvocation) : List CpiAccountMeta :=
  if inv.metasLen == 0 || inv.metasPtr == 0 || inv.metasLen > 255 then []
  else
    (decodeCpiMetas mem inv.metasPtr inv.metasLen.toNat).filter fun m =>
      !cpiIsExecutableKey mem inv m.pubkeyPtr

/-- Active `SolAccountInfo`s: keeps `inv.infos[idx]` iff it is the first info matching at least one
    non-executable `SolAccountMeta`, preserving original order with no duplicates. -/
def cpiActiveInfos (mem : UInt64 → UInt8) (inv : CpiInvocation) : List CpiAccountInfo :=
  let nonExec := cpiNonExecMetas mem inv
  inv.infos.zipIdx.filterMap fun (info, idx) =>
    if nonExec.any (fun m =>
        inv.infos.findIdx? (fun j => memEq32 mem j.keyPtr m.pubkeyPtr) == some idx) then
      some info
    else none

private theorem mem_filterMap_zipIdx {α : Type} (f : α × Nat → Option α)
    (hf : ∀ x i y, f (x, i) = some y → y = x) :
    ∀ (l : List α) (k : Nat) {a : α}, a ∈ (l.zipIdx k).filterMap f → a ∈ l
  | [], _, _, h => by cases h
  | x :: xs, k, a, h => by
    simp only [List.zipIdx_cons, List.filterMap_cons] at h
    cases hfx : f (x, k) with
    | none =>
      rw [hfx] at h
      exact List.mem_cons_of_mem x (mem_filterMap_zipIdx f hf xs (k + 1) h)
    | some y =>
      rw [hfx] at h
      cases List.mem_cons.mp h with
      | inl heq =>
        rw [heq, hf x k y hfx]
        exact List.mem_cons_self
      | inr htail =>
        exact List.mem_cons_of_mem x (mem_filterMap_zipIdx f hf xs (k + 1) htail)

private theorem sublist_filterMap_zipIdx {α : Type} (f : α × Nat → Option α)
    (hf : ∀ x i y, f (x, i) = some y → y = x) :
    ∀ (l : List α) (k : Nat), ((l.zipIdx k).filterMap f).Sublist l
  | [], _ => List.Sublist.slnil
  | x :: xs, k => by
    simp only [List.zipIdx_cons, List.filterMap_cons]
    cases hfx : f (x, k) with
    | none => exact List.Sublist.cons x (sublist_filterMap_zipIdx f hf xs (k + 1))
    | some y =>
      rw [hf x k y hfx]
      exact List.Sublist.cons_cons x (sublist_filterMap_zipIdx f hf xs (k + 1))

private theorem filterMap_ite_eq {α : Type} (c : Bool) (x y : α)
    (h : (if c = true then some x else none) = some y) : y = x := by
  by_cases hc : c = true
  · simp only [hc, ↓reduceIte, Option.some.injEq] at h
    exact h.symm
  · simp [hc] at h

/-- Every active CPI info belongs to `inv.infos`. -/
theorem cpiActiveInfos_mem {mem : UInt64 → UInt8} {inv : CpiInvocation} {info : CpiAccountInfo}
    (h : info ∈ cpiActiveInfos mem inv) : info ∈ inv.infos := by
  unfold cpiActiveInfos at h
  exact mem_filterMap_zipIdx _ (fun _ _ _ h1 => filterMap_ite_eq _ _ _ h1) inv.infos 0 h

/-- `cpiActiveInfos mem inv` is a sublist of `inv.infos`. -/
theorem cpiActiveInfos_sublist (mem : UInt64 → UInt8) (inv : CpiInvocation) :
    (cpiActiveInfos mem inv).Sublist inv.infos := by
  unfold cpiActiveInfos
  exact sublist_filterMap_zipIdx _ (fun _ _ _ h1 => filterMap_ite_eq _ _ _ h1) inv.infos 0

/-- Every active CPI info (first match of a non-executable meta) must have pinned geometry and
    name a serialized caller slot when a privilege map is installed. Unused and executable infos
    are ignored (matching Agave `cpi.rs:970-978, 1034-1041`). -/
def cpiAccountInfosValid (mem : UInt64 → UInt8) (inv : CpiInvocation) : Bool :=
  let active := cpiActiveInfos mem inv
  active.all cpiAccountInfoPinned && active.all fun info =>
    !(inv.callerSlotPrivileges 0).isSome || (inv.callerSlotPrivileges info.lamportsPtr).isSome

theorem cpiAccountInfosValid_of_all (mem : UInt64 → UInt8) (inv : CpiInvocation)
    (hPin : inv.infos.all cpiAccountInfoPinned = true)
    (hSlots : inv.infos.all (fun info =>
      !(inv.callerSlotPrivileges 0).isSome || (inv.callerSlotPrivileges info.lamportsPtr).isSome) = true) :
    cpiAccountInfosValid mem inv = true := by
  unfold cpiAccountInfosValid
  rw [Bool.and_eq_true, List.all_eq_true, List.all_eq_true]
  exact ⟨fun info hi => List.all_eq_true.mp hPin info (cpiActiveInfos_mem hi),
    fun info hi => List.all_eq_true.mp hSlots info (cpiActiveInfos_mem hi)⟩

/-- Decode a 40-byte `SolInstruction` + `infosLen` `SolAccountInfo` array from `mem`. -/
def decodeCpiInvocation (mem : UInt64 → UInt8)
    (ixPtr infosPtr infosLen seedsPtr seedsLen : UInt64)
    (callerProgramId : List UInt8 := List.replicate 32 0)
    (txDataAllocated : UInt64 := 0)
    (callerSlotPrivileges : UInt64 → Option (Bool × Bool) := fun _ => none)
    (slot : UInt64 := 0)
    (epochStartTimestamp : UInt64 := 0)
    (epoch : UInt64 := 0)
    (leaderScheduleEpoch : UInt64 := 0)
    (unixTimestamp : UInt64 := 0)
    (rent : RentSysvar := {})
    (callerSlotOrigDataLens : UInt64 → Option UInt64 := fun _ => none) : CpiInvocation :=
  { progKeyPtr          := memReadU64 mem ixPtr
    metasPtr            := memReadU64 mem (ixPtr + 8)
    metasLen            := memReadU64 mem (ixPtr + 16)
    dataPtr             := memReadU64 mem (ixPtr + 24)
    dataLen             := memReadU64 mem (ixPtr + 32)
    infos               := decodeCpiInfos mem infosPtr infosLen.toNat
    seedsPtr            := seedsPtr
    seedsLen            := seedsLen
    callerProgramId     := callerProgramId
    txDataAllocated     := txDataAllocated
    callerSlotPrivileges := callerSlotPrivileges
    callerSlots         := decodeCpiCallerSlots mem callerSlotOrigDataLens
    slot                := slot
    epochStartTimestamp := epochStartTimestamp
    epoch               := epoch
    leaderScheduleEpoch := leaderScheduleEpoch
    unixTimestamp       := unixTimestamp
    rent                := rent }

/-- Decode one PDA signer seed slice array (`numSeeds` × 16-byte `SolSignerSeedC [addr, len]`),
    enforcing Agave's `MAX_SEED_LEN = 32` bound on each seed. -/
def decodeSignerSeedGroup (mem : UInt64 → UInt8) (seedsArrPtr : UInt64) : Nat → Option (List UInt8)
  | 0 => some []
  | k + 1 =>
    let addr := memReadU64 mem seedsArrPtr
    let len  := memReadU64 mem (seedsArrPtr + 8)
    if len > MAX_PDA_SEED_LEN || (len != 0 && addr == 0) then none
    else
      match decodeSignerSeedGroup mem (seedsArrPtr + 16) k with
      | none => none
      | some rest => some (memReadBytes mem addr len.toNat ++ rest)

/-- Check whether any of `n` consecutive 16-byte `SolSignerSeedsC` groups derives `keyPtr`
    via `SHA256(seeds || callerProgramId || "ProgramDerivedAddress")` AND lies OFF the
    Ed25519 curve (matching Agave `Pubkey::create_program_address`, which rejects on-curve
    digests with `PubkeyError::InvalidSeeds`, and enforcing Agave's `MAX_SEEDS = 16` and
    `MAX_SEED_LEN = 32` bounds). -/
def cpiSignedBySeedsLoop (mem : UInt64 → UInt8) (callerProgId : List UInt8)
    (keyPtr signersPtr : UInt64) : Nat → Bool
  | 0 => false
  | k + 1 =>
    let seedsArrPtr := memReadU64 mem signersPtr
    let numSeeds    := memReadU64 mem (signersPtr + 8)
    let matched :=
      if numSeeds > MAX_PDA_SEEDS || (numSeeds != 0 && seedsArrPtr == 0) || callerProgId.length != 32 then
        false
      else
        match decodeSignerSeedGroup mem seedsArrPtr numSeeds.toNat with
        | none => false
        | some seedBytes =>
          let digest := LeanSVM.Sha256.hash (seedBytes ++ callerProgId ++ pdaMarkerBytes)
          digest == memReadBytes mem keyPtr 32 && LeanSVM.Ed25519.isOffCurveBytes digest
    matched || cpiSignedBySeedsLoop mem callerProgId keyPtr (signersPtr + 16) k

/-- Returns `true` iff `keyPtr` is validly authorized by one of `seedsLen` PDA signer-seed groups. -/
def cpiSignedBySeeds (mem : UInt64 → UInt8) (callerProgId : List UInt8)
    (keyPtr seedsPtr seedsLen : UInt64) : Bool :=
  if seedsLen == 0 || seedsLen > MAX_CPI_SIGNERS || seedsPtr == 0 then false
  else cpiSignedBySeedsLoop mem callerProgId keyPtr seedsPtr seedsLen.toNat

/-- Caller (original) `(isSigner, isWritable)` for `info`: ghost `priv` keyed by
    `lamportsPtr` (or `keyPtr`) wins, otherwise serialized header bytes at `acc+1`/`acc+2`
    (`acc = lamportsPtr - 72`). Never reads caller-mutable `SolAccountInfo` bytes 48/49. -/
def cpiCallerPrivileges (priv : UInt64 → Option (Bool × Bool)) (mem : UInt64 → UInt8)
    (info : CpiAccountInfo) : Bool × Bool :=
  match priv info.lamportsPtr with
  | some p => p
  | none =>
    match priv info.keyPtr with
    | some p => p
    | none => (mem (info.lamportsPtr - 71) != 0, mem (info.lamportsPtr - 70) != 0)

/-- Agave `translate_instruction_c` meta-flag check: every `is_writable` (`+8`) and
    `is_signer` (`+9`) byte must be `0` or `1` (`≤ 1`). -/
def cpiMetaFlagsValid (mem : UInt64 → UInt8) (metasPtr : UInt64) : Nat → Bool
  | 0 => true
  | k + 1 =>
    mem (metasPtr + 8) ≤ 1 && mem (metasPtr + 9) ≤ 1 &&
    cpiMetaFlagsValid mem (metasPtr + 16) k

/-- Validate all `n` consecutive 16-byte `SolSignerSeedsC` groups (`translate_signers`):
    every group must decode within `MAX_PDA_SEEDS = 16` / `MAX_PDA_SEED_LEN = 32` with
    `callerProgId.length == 32` and derive an off-curve SHA-256 PDA address. -/
def cpiSignerSeedsValidLoop (mem : UInt64 → UInt8) (callerProgId : List UInt8)
    (signersPtr : UInt64) : Nat → Bool
  | 0 => true
  | k + 1 =>
    let seedsArrPtr := memReadU64 mem signersPtr
    let numSeeds    := memReadU64 mem (signersPtr + 8)
    if numSeeds > MAX_PDA_SEEDS || (numSeeds != 0 && seedsArrPtr == 0) ||
        callerProgId.length != 32 then
      false
    else
      match decodeSignerSeedGroup mem seedsArrPtr numSeeds.toNat with
      | none => false
      | some seedBytes =>
        let digest := LeanSVM.Sha256.hash (seedBytes ++ callerProgId ++ pdaMarkerBytes)
        LeanSVM.Ed25519.isOffCurveBytes digest &&
        cpiSignerSeedsValidLoop mem callerProgId (signersPtr + 16) k

/-- Returns `true` iff `inv`'s signer-seed table is empty or every group is valid and off-curve. -/
def cpiSignerSeedsValid (mem : UInt64 → UInt8) (inv : CpiInvocation) : Bool :=
  if inv.seedsLen == 0 then true
  else if inv.seedsLen > MAX_CPI_SIGNERS || inv.seedsPtr == 0 then false
  else cpiSignerSeedsValidLoop mem inv.callerProgramId inv.seedsPtr inv.seedsLen.toNat

/-- Agave `sol_invoke_signed_c` privilege-escalation & input guard:
    - Validates every signer-seed group when `seedsLen > 0` (`cpiSignerSeedsValid`).
    - Enforces `metasLen <= 255`, non-null `metasPtr` when `metasLen > 0`, and valid
      boolean meta flags (`cpiMetaFlagsValid`, rejecting bytes `> 1`).
    - Validates every `SolAccountMeta` against caller slots (`inv.callerSlots` when populated,
      allowing executable caller slots without a `SolAccountInfo`, or `inv.infos` when
      `inv.callerSlots` is empty): no privilege escalation beyond caller privileges or
      valid PDA signer seeds. -/
def cpiPrivilegesValid (mem : UInt64 → UInt8) (inv : CpiInvocation) : Bool :=
  if !cpiSignerSeedsValid mem inv then false
  else if inv.metasLen > 255 || (inv.metasLen != 0 && inv.metasPtr == 0) then false
  else if inv.metasLen == 0 then true
  else if !cpiMetaFlagsValid mem inv.metasPtr inv.metasLen.toNat then false
  else
    let metas := decodeCpiMetas mem inv.metasPtr inv.metasLen.toNat
    metas.all fun m =>
      if inv.callerSlots.isEmpty then
        match inv.infos.find? (fun info => memEq32 mem info.keyPtr m.pubkeyPtr) with
        | none => false
        | some info =>
          let (origSigner, origWritable) :=
            cpiCallerPrivileges inv.callerSlotPrivileges mem info
          (!m.isWritable || origWritable) &&
          (!m.isSigner || origSigner ||
            cpiSignedBySeeds mem inv.callerProgramId info.keyPtr inv.seedsPtr inv.seedsLen)
      else
        match cpiCallerSlotLookup mem inv m.pubkeyPtr with
        | none => false
        | some cs =>
          let hasInfo := cs.isExecutable ||
            (inv.infos.find? (fun info => memEq32 mem info.keyPtr m.pubkeyPtr)).isSome
          let (origSigner, origWritable) :=
            cpiCallerPrivileges inv.callerSlotPrivileges mem cs.info
          hasInfo &&
          (!m.isWritable || (origWritable && !cs.isExecutable)) &&
          (!m.isSigner || origSigner ||
            cpiSignedBySeeds mem inv.callerProgramId cs.info.keyPtr inv.seedsPtr inv.seedsLen)

/-- Effective callee signer privilege for `inv.infos[idx]` (with Agave duplicate-meta flag merge):
    requires non-empty `SolAccountMeta` (`metasLen > 0 && metasPtr != 0`), matching pubkey at
    `metas[idx]`, some matching `SolAccountMeta` with `isSigner = true`, AND caller signer
    privilege OR valid PDA seeds. -/
def cpiCalleeIsSigner (mem : UInt64 → UInt8) (inv : CpiInvocation) (idx : Nat)
    (info : CpiAccountInfo) : Bool :=
  if inv.metasLen == 0 || inv.metasPtr == 0 then false
  else
    let metas := decodeCpiMetas mem inv.metasPtr inv.metasLen.toNat
    let auth := (cpiCallerPrivileges inv.callerSlotPrivileges mem info).1 ||
      cpiSignedBySeeds mem inv.callerProgramId info.keyPtr inv.seedsPtr inv.seedsLen
    match metas[idx]? with
    | some m =>
      memEq32 mem info.keyPtr m.pubkeyPtr && auth &&
      metas.any (fun m' => m'.isSigner && memEq32 mem info.keyPtr m'.pubkeyPtr)
    | none => false

/-- Effective callee writable privilege for `inv.infos[idx]` (with Agave duplicate-meta flag merge):
    requires caller writable privilege, non-empty `SolAccountMeta` (`metasLen > 0 && metasPtr != 0`),
    matching pubkey at `metas[idx]`, AND some matching `SolAccountMeta` with `isWritable = true`. -/
def cpiCalleeIsWritable (mem : UInt64 → UInt8) (inv : CpiInvocation) (idx : Nat)
    (info : CpiAccountInfo) : Bool :=
  if !(cpiCallerPrivileges inv.callerSlotPrivileges mem info).2 ||
      inv.metasLen == 0 || inv.metasPtr == 0 then false
  else
    let metas := decodeCpiMetas mem inv.metasPtr inv.metasLen.toNat
    match metas[idx]? with
    | some m =>
      memEq32 mem info.keyPtr m.pubkeyPtr &&
      metas.any (fun m' => m'.isWritable && memEq32 mem info.keyPtr m'.pubkeyPtr)
    | none => false

/-- Effective Agave callee writability for `info` across `inv`'s `SolAccountMeta` table:
    an account is writable by the CPI callee iff BOTH the caller holds it writable
    (`info.isWritable = true`) AND `inv`'s `SolAccountMeta` table passes it writable
    (`m.isWritable = true` for a matching pubkey). -/
def cpiMetaAllowsWrite (origMem : UInt64 → UInt8) (inv : CpiInvocation)
    (info : CpiAccountInfo) : Bool :=
  if !(cpiCallerPrivileges inv.callerSlotPrivileges origMem info).2 ||
      inv.metasLen == 0 || inv.metasPtr == 0 then false
  else
    (decodeCpiMetas origMem inv.metasPtr inv.metasLen.toNat).any
      (fun m => m.isWritable && memEq32 origMem info.keyPtr m.pubkeyPtr)

/-- CPI writeback mode: `.direct` (arbitrary `cpiHandler`, per-instruction ownership windows)
    vs `.committed` (linked nested execution in `CalleeLink`, copy back every writable account). -/
inductive CpiWritebackMode where
  | direct
  | committed
  deriving DecidableEq, Repr, Inhabited, BEq

/-- Precomputed per-account Agave write window for one CPI call (computed ONCE per account
    at CPI commit rather than re-evaluated on every byte read!). -/
structure CpiWriteWindow where
  lamportsPtr     : UInt64
  lamportsAllowed : Bool
  ownerPtr        : UInt64
  infoPtr         : UInt64
  dataPtr         : UInt64
  maxLen          : UInt64
  isOwned         : Bool

/-- Capped CPI writeback data length before the absolute Agave account-size clamp:
    growth beyond `origLen` is limited to `MAX_PERMITTED_DATA_INCREASE`. -/
def cpiCappedDataLen (origLen newLen : UInt64) : UInt64 :=
  if newLen > origLen then
    if newLen ≤ origLen + MAX_PERMITTED_DATA_INCREASE then newLen
    else origLen + MAX_PERMITTED_DATA_INCREASE
  else origLen

/-- Agave CPI writeback data length (`cpiWritebackDataLen`): the capped length clamped
    by `MAX_ACCOUNT_DATA_LEN` (`if capped ≤ MAX_ACCOUNT_DATA_LEN then capped else
    MAX_ACCOUNT_DATA_LEN`, where `capped = cpiCappedDataLen origLen newLen`). -/
def cpiWritebackDataLen (origLen newLen : UInt64) : UInt64 :=
  if cpiCappedDataLen origLen newLen ≤ MAX_ACCOUNT_DATA_LEN then
    cpiCappedDataLen origLen newLen
  else MAX_ACCOUNT_DATA_LEN

/-- The clamped writeback length never exceeds `origLen + MAX_PERMITTED_DATA_INCREASE`
    (assuming that sum does not wrap), matching the pre-clamp cap. -/
theorem cpiWritebackDataLen_le {origLen newLen : UInt64}
    (hNoWrap : origLen ≤ origLen + MAX_PERMITTED_DATA_INCREASE) :
    cpiWritebackDataLen origLen newLen ≤ origLen + MAX_PERMITTED_DATA_INCREASE := by
  have hcap : cpiCappedDataLen origLen newLen ≤ origLen + MAX_PERMITTED_DATA_INCREASE := by
    unfold cpiCappedDataLen
    split
    · split
      · assumption
      · exact UInt64.le_refl _
    · exact hNoWrap
  unfold cpiWritebackDataLen
  split
  · exact hcap
  · rename_i hNotLe
    have hlt : MAX_ACCOUNT_DATA_LEN ≤ cpiCappedDataLen origLen newLen := by
      rw [UInt64.le_iff_toNat_le] at hNotLe ⊢
      omega
    exact UInt64.le_trans hlt hcap

/-- Compute the Agave write window for one `SolAccountInfo` (returns `none` if not callee-writable).
    `.direct`: per-instruction ownership — `owner`/`data_len`/`data` require callee ownership;
    non-owned writable accounts may only receive non-decreasing lamport credits.
    `.committed`: linked nested execution already enforced per-instruction ownership, so every
    writable account's lamports/owner/data_len/data is copied back (subject to the guards in
    `cpiCommittedWritebackOk`). -/
def cpiWriteWindowOf (origMem proposedMem : UInt64 → UInt8) (inv : CpiInvocation)
    (info : CpiAccountInfo) (mode : CpiWritebackMode := .direct) : Option CpiWriteWindow :=
  if !cpiMetaAllowsWrite origMem inv info then none
  else
    let isOwned := memEq32 origMem info.ownerPtr inv.progKeyPtr
    let lamportsAllowed :=
      mode == .committed || isOwned ||
        memReadU64 proposedMem info.lamportsPtr ≥ memReadU64 origMem info.lamportsPtr
    let maxLen :=
      if mode == .committed || isOwned then
        let newLen := memReadU64 proposedMem (info.infoPtr + 16)
        cpiWritebackDataLen info.dataLen newLen
      else 0
    some {
      lamportsPtr     := info.lamportsPtr
      lamportsAllowed := lamportsAllowed
      ownerPtr        := info.ownerPtr
      infoPtr         := info.infoPtr
      dataPtr         := info.dataPtr
      maxLen          := maxLen
      isOwned         := isOwned || mode == .committed
    }

/-- O(1) address-membership check against a precomputed `CpiWriteWindow`. -/
@[inline] def CpiWriteWindow.contains (w : CpiWriteWindow) (a : UInt64) : Bool :=
  (w.lamportsAllowed && (a - w.lamportsPtr < 8)) ||
  (w.isOwned && (
    (a - w.ownerPtr < 32) ||
    (a - (w.infoPtr + 16) < 8) ||
    (a - (w.lamportsPtr + 8) < 8) ||
    (a - w.dataPtr < w.maxLen)))

/-- Agave write-protection & ownership predicate for one `SolAccountInfo`:
    - Only accounts writable in BOTH caller `SolAccountInfo` AND callee `SolAccountMeta`
      (`cpiMetaAllowsWrite`) may be modified at all.
    - **Agave Account-Ownership Rule (A3/C10)**: `owner` (32B), `data_len` (`infoPtr+16` &
      `lamportsPtr+8`), and `data` (up to `dataLen + 10240`) may ONLY be modified when the
      account is owned by the CPI callee (`memEq32 origMem info.ownerPtr inv.progKeyPtr = true`).
    - `lamports` (8B) may be modified freely by the account's owner, or credited (non-decreasing)
      by any callee holding the account writable. -/
def cpiAccountWritable (origMem proposedMem : UInt64 → UInt8) (inv : CpiInvocation)
    (info : CpiAccountInfo) (a : UInt64) (mode : CpiWritebackMode := .direct) : Bool :=
  match cpiWriteWindowOf origMem proposedMem inv info mode with
  | none => false
  | some w => w.contains a

/-- Returns `true` iff address `a` lies within an active callee-writable account field in `inv`. -/
def cpiAddrWritable (origMem proposedMem : UInt64 → UInt8) (inv : CpiInvocation) (a : UInt64)
    (mode : CpiWritebackMode := .direct) : Bool :=
  (cpiActiveInfos origMem inv).any (cpiAccountWritable origMem proposedMem inv · a mode)

theorem filterMap_any_contains_eq_cpiAddrWritable (origMem proposedMem : UInt64 → UInt8)
    (inv : CpiInvocation) (infos : List CpiAccountInfo) (a : UInt64)
    (mode : CpiWritebackMode := .direct) :
    (infos.filterMap (cpiWriteWindowOf origMem proposedMem inv · mode)).any (·.contains a) =
      infos.any (cpiAccountWritable origMem proposedMem inv · a mode) := by
  induction infos with
  | nil => rfl
  | cons info rest ih =>
    simp only [List.filterMap_cons, List.any_cons]
    cases h : cpiWriteWindowOf origMem proposedMem inv info mode with
    | none => simp [cpiAccountWritable, h, ih]
    | some w => simp [cpiAccountWritable, h, ih]

/-- Total clamped data-length growth across callee-owned writable `infos` (for Agave's 20 MiB per-tx budget). -/
def cpiTotalDataIncrease (origMem proposedMem : UInt64 → UInt8) (inv : CpiInvocation) :
    List CpiAccountInfo → UInt64
  | [] => 0
  | info :: rest =>
    let inc : UInt64 :=
      if !cpiMetaAllowsWrite origMem inv info || !memEq32 origMem info.ownerPtr inv.progKeyPtr then 0
      else
        let newLen := memReadU64 proposedMem (info.infoPtr + 16)
        if newLen > info.dataLen then
          let delta := newLen - info.dataLen
          if delta ≤ MAX_PERMITTED_DATA_INCREASE then delta else MAX_PERMITTED_DATA_INCREASE
        else 0
    inc + cpiTotalDataIncrease origMem proposedMem inv rest

/-- Agave CPI data-length validation for callee-owned writable accounts (`calleeKey` is the
    32-byte callee program-ID pointer `inv.progKeyPtr`): entry `dataLen` must match the
    account-view slot at `lamportsPtr + 8` and be within `MAX_ACCOUNT_DATA_LEN`, and the proposed
    `data_len` at `infoPtr + 16` and at `lamportsPtr + 8` must agree, grow by at most
    `MAX_PERMITTED_DATA_INCREASE`, and stay within `MAX_ACCOUNT_DATA_LEN`. -/
def cpiDataLensValid (origMem propMem : UInt64 → UInt8) (inv : CpiInvocation)
    (infos : List CpiAccountInfo) : Bool :=
  infos.all fun info =>
    if !cpiMetaAllowsWrite origMem inv info || !memEq32 origMem info.ownerPtr inv.progKeyPtr then true
    else
      let newInfoLen := memReadU64 propMem (info.infoPtr + 16)
      let newSlotLen := memReadU64 propMem (info.lamportsPtr + 8)
      (info.dataLen == memReadU64 origMem (info.lamportsPtr + 8)) &&
      (info.dataLen ≤ MAX_ACCOUNT_DATA_LEN) &&
      (newInfoLen == newSlotLen) &&
      (newInfoLen.toNat ≤ info.dataLen.toNat + MAX_PERMITTED_DATA_INCREASE.toNat) &&
      (newInfoLen ≤ MAX_ACCOUNT_DATA_LEN)

/-- Deduplicated lamport sum over writable infos, keyed by `lamportsPtr` (slot address):
    distinct-slot aliasing cannot mint lamports. -/
def cpiLamportsSumDedup (origMem proposedMem : UInt64 → UInt8) (inv : CpiInvocation)
    (mem : UInt64 → UInt8) : List CpiAccountInfo → Nat
  | [] => 0
  | info :: rest =>
    if !cpiMetaAllowsWrite origMem inv info then cpiLamportsSumDedup origMem proposedMem inv mem rest
    else if rest.any (fun j => cpiMetaAllowsWrite origMem inv j && j.lamportsPtr == info.lamportsPtr) then
      cpiLamportsSumDedup origMem proposedMem inv mem rest
    else (memReadU64 mem info.lamportsPtr).toNat +
      cpiLamportsSumDedup origMem proposedMem inv mem rest

/-- Repeating a writable lamport slot already present as writable in the suffix preserves its exact sum. -/
theorem lamports_sum_duplicate_invariant (origMem proposedMem mem : UInt64 → UInt8)
    (inv : CpiInvocation) (info : CpiAccountInfo) (infos : List CpiAccountInfo)
    (duplicate : ∃ other ∈ infos,
      cpiMetaAllowsWrite origMem inv other = true ∧ other.lamportsPtr = info.lamportsPtr) :
    cpiLamportsSumDedup origMem proposedMem inv mem (info :: infos) =
      cpiLamportsSumDedup origMem proposedMem inv mem infos := by
  have seen : infos.any (fun other =>
      cpiMetaAllowsWrite origMem inv other && other.lamportsPtr == info.lamportsPtr) = true := by
    obtain ⟨other, member, writable, same⟩ := duplicate
    exact List.any_eq_true.mpr ⟨other, member, by simp [writable, same]⟩
  simp [cpiLamportsSumDedup, seen]

/-- Byte-for-byte equality of 32 bytes at `a` in `m1` vs `b` in `m2`. -/
def memEq32Across (m1 m2 : UInt64 → UInt8) (a b : UInt64) : Bool :=
  memReadU64 m1 a == memReadU64 m2 b &&
  memReadU64 m1 (a + 8) == memReadU64 m2 (b + 8) &&
  memReadU64 m1 (a + 16) == memReadU64 m2 (b + 16) &&
  memReadU64 m1 (a + 24) == memReadU64 m2 (b + 24)

/-- Byte-range equality of `n` bytes at `base` in `m1` vs `m2` (Bool-valued `memEqRange`). -/
def memEqRangeBool (m1 m2 : UInt64 → UInt8) (base : UInt64) : Nat → Bool
  | 0 => true
  | k + 1 => m1 base == m2 base && memEqRangeBool m1 m2 (base + 1) k

/-- Agave-faithful direct-diff guard for a linked callee executing directly (without a
    nested CPI to the account owner): for every non-dup callee slot `(slotPtr, isWritable)`
    (slot layout: owner @ `+40`, lamports @ `+72`, data_len @ `+80`, data @ `+88`),
    - read-only slots must be completely unchanged,
    - writable slots NOT owned by `progId` may only be credited (`newLam ≥ oldLam`) with
      owner and data unchanged (non-owner cannot debit, change owner, resize, or mutate data),
    - writable slots owned by `progId` may only grow data by at most
      `MAX_PERMITTED_DATA_INCREASE`. -/
def cpiDirectDiffValid (baseMem curMem : UInt64 → UInt8) (progId : List UInt8)
    (slots : List (UInt64 × Bool)) : Bool :=
  slots.all fun slot =>
    let slotPtr := slot.1
    let isW := slot.2
    let oldLam := memReadU64 baseMem (slotPtr + 72)
    let newLam := memReadU64 curMem (slotPtr + 72)
    let oldLen := memReadU64 baseMem (slotPtr + 80)
    let newLen := memReadU64 curMem (slotPtr + 80)
    let oldOwnEq := memReadBytes baseMem (slotPtr + 40) 32 == progId
    let ownSame := memEqRangeBool baseMem curMem (slotPtr + 40) 32
    let dataSame := newLen == oldLen &&
      memEqRangeBool baseMem curMem (slotPtr + 88) oldLen.toNat
    if !isW then newLam == oldLam && ownSame && dataSame
    else if !oldOwnEq then newLam ≥ oldLam && ownSame && dataSame
    else newLen ≤ oldLen + MAX_PERMITTED_DATA_INCREASE

/-- Committed-writeback guards: lamport conservation (deduped by slot) and no owner change
    on non-zero-data accounts, evaluated strictly over `cpiActiveInfos origMem inv`. -/
def cpiCommittedWritebackOk (origMem proposedMem : UInt64 → UInt8) (inv : CpiInvocation) : Bool :=
  let active := cpiActiveInfos origMem inv
  cpiLamportsSumDedup origMem proposedMem inv origMem active ==
    cpiLamportsSumDedup origMem proposedMem inv proposedMem active &&
  active.all fun info =>
    !cpiMetaAllowsWrite origMem inv info ||
    info.dataLen == 0 ||
    memEq32 proposedMem info.ownerPtr inv.progKeyPtr ||
    memEq32 origMem info.ownerPtr inv.progKeyPtr ||
    memEq32Across proposedMem origMem info.ownerPtr info.ownerPtr

/-- Accepted committed proposals conserve mathematical lamports, without a word-size bound. -/
theorem committed_lamports_conserved_nat (origMem proposedMem : UInt64 → UInt8)
    (inv : CpiInvocation) (accepted : cpiCommittedWritebackOk origMem proposedMem inv = true) :
    cpiLamportsSumDedup origMem proposedMem inv proposedMem (cpiActiveInfos origMem inv) =
      cpiLamportsSumDedup origMem proposedMem inv origMem (cpiActiveInfos origMem inv) := by
  unfold cpiCommittedWritebackOk at accepted
  simp only [Bool.and_eq_true, beq_iff_eq] at accepted
  exact accepted.1.symm

/-- Resolve each `SolAccountMeta` in `ms` against `infos` by 32-byte pubkey equality
    (`memEq32 mem info.keyPtr m.pubkeyPtr`), falling back to executable caller slots in
    `callerSlots` when no `SolAccountInfo` is supplied (`Agave cpi.rs:1034-1041`). -/
def resolveCpiMetaInfos (mem : UInt64 → UInt8) (infos : List CpiAccountInfo)
    (ms : List CpiAccountMeta) (callerSlots : List CpiCallerSlot := []) :
    Option (List CpiAccountInfo) :=
  match ms with
  | [] => some []
  | m :: ms' =>
    let found :=
      match infos.find? (fun info => memEq32 mem info.keyPtr m.pubkeyPtr) with
      | some info => some info
      | none =>
        (callerSlots.find? (fun cs =>
          cs.isExecutable && memEq32 mem cs.info.keyPtr m.pubkeyPtr)).map (·.info)
    match found with
    | none => none
    | some info =>
      match resolveCpiMetaInfos mem infos ms' callerSlots with
      | none => none
      | some rest => some (info :: rest)

/-- Resolve `inv`'s decoded `SolAccountMeta`s against `inv.infos` (or executable
    `inv.callerSlots`). Returns `none` if `(metasLen > 0 && metasPtr == 0) || metasLen > 255`
    or if any non-executable meta's pubkey is missing from `inv.infos`. -/
def resolveDefaultCpiInfos (mem : UInt64 → UInt8) (inv : CpiInvocation) :
    Option (List CpiAccountInfo) :=
  if (inv.metasLen != 0 && inv.metasPtr == 0) || inv.metasLen > 255 then none
  else resolveCpiMetaInfos mem inv.infos
    (decodeCpiMetas mem inv.metasPtr inv.metasLen.toNat) inv.callerSlots

/-- Built-in Agave-faithful CPI handler for canonical Solana programs:
    - **System Program** (`1111...1111`):
      - `Transfer` (op 2): enforces `from` signer, both writable, `from.dataLen == 0`
        (`InvalidArgument`), `from.owner == SystemProgram` (`ExternalAccountLamportSpend`),
        sufficient lamports, and overflow-free destination credit.
      - `Allocate` (op 8): enforces signer, writable, `dataLen == 0` & System-owned
        (`AccountAlreadyInUse`), `space <= 10240`, and Agave's 20 MiB per-transaction
        data-allocation budget (`MAX_TX_DATA_ALLOC`).
      - `Assign` (op 1): matches Agave's exact no-op fast path (`acc.owner == newOwner`
        returns `0` even on read-only/non-signer/non-zero accounts); otherwise enforces
        signer, writable, System-owned, and all-zero account data (`memAllZero`).
    - **SPL Token v1 ONLY** (`Tokenkeg...` — Token-2022 `TokenzQd...` is explicitly rejected here
      and out of SPL v1 scope because extensions like `TransferFee`/`TransferHook` alter semantics):
      `Transfer` (op 3), `TransferChecked` (op 12), `MintTo` (op 7), `Burn` (op 8),
      `SetAuthority` (op 6), and `InitializeAccount3` (op 18), enforcing REAL `spl-token` v1 checks:
      - `account.owner == TOKEN_PROGRAM_ID`, exact account size `dataLen == 165` & mint size `82`
      - `src.mint == dst.mint` (and `== mint.key`, `mint.is_initialized == 1`, `mint.decimals == dec`
        for `TransferChecked`)
      - `state == 1` (`Initialized`) on both `src` and `dst` (rejecting `0` Uninitialized and `2` Frozen)
      - Native wSOL (`is_native` @ `+109..113`): rejected in `Burn` (`NativeNotSupported`);
        in `Transfer`/`TransferChecked`, rejects native/non-native mismatch and updates BOTH
        token `amount` AND account `lamports` when transferring native wSOL
      - Authority check: `auth` signed AND delegate-first precedence (if `delegateOption == 1` and
        `delegate == auth.key`, requires `delegatedAmount >= amount` and decrements allowance even
        when `owner == delegate`; otherwise falls back to `auth.key == src.owner`)
      - Self-transfer (`src.key == dst.key`): validates privileges/frozen/balance and returns `Ok`
        WITHOUT decrementing `delegated_amount` (matching real `spl-token`)
      - Delegate exhaustion (`newDelegated == 0`): sets `delegateOption` (`+72..76`) to `0`
        (`COption::None`, leaving the 32-byte `delegate` key `+76..108` unmodified per
        `spl-token`'s `pack_coption_key`)
      - `SetAuthority` (op 6, data `[6, authType, newOpt, newAuth?]` len 3/35): target writable
        Token-owned, current authority signer; `MintTokens`/`FreezeAccount` on 82B mint
        (`@45==1`, option `@0`/`@46` must be `1` and key match, so revoked `None` can never be
        re-enabled), `AccountOwner` on 165B account (`state@108==1`, owner match, `newOpt==1`
        required, clears delegate option `@72..76` & `@121..129` and native close-auth tag
        `@129..133` while leaving key slots untouched per `pack_coption_key`),
        `CloseAccount` on 165B account (close-auth if set else owner must sign)
      - `InitializeAccount3`: zeroes ALL remaining bytes `+72..165` before setting `state := 1`,
        and for the native wSOL mint (`So11111...2`) enforces `acc.lamports ≥ rentExemptMinBalance`,
        sets `amount := acc.lamports - reserve`, and sets `is_native := Some(reserve)` at `+109..121`
      **Explicit model abstractions**: SPL Token-2022 extensions (`TransferFee`, `TransferHook`,
      `ConfidentialTransfer`, etc.) and multisig (`355B`) authorities are not modeled;
      `cpiSignedBySeedsLoop` enforces BOTH exact SHA-256 PDA derivation AND exact Agave Ed25519
      off-curve decompression (`LeanSVM.Ed25519.isOffCurveBytes`).
    Returns `(1, mem)` for unknown programs (including Token-2022) or failed precondition checks.
    Note: Universal proofs over `∀ s : SvmState` quantify over arbitrary `s.cpiHandler`, so
    proving unsound "CPI leaves writable accounts unchanged" theorems is impossible! -/
def defaultCpiHandler (mem : UInt64 → UInt8) (inv : CpiInvocation) : UInt64 × (UInt64 → UInt8) :=
  match resolveDefaultCpiInfos mem inv with
  | none => (1, mem)
  | some resolved =>
  let w0 := memReadU64 mem inv.progKeyPtr
  let w1 := memReadU64 mem (inv.progKeyPtr + 8)
  let w2 := memReadU64 mem (inv.progKeyPtr + 16)
  let w3 := memReadU64 mem (inv.progKeyPtr + 24)
  let isSystem := (w0 ||| w1 ||| w2 ||| w3) == 0
  let isSplTokenV1 :=
    w0 == 0x93a165d7e1f6dd06 && w1 == 0xac79ebce46e1cbd9 &&
    w2 == 0x91375b5fed85b41c && w3 == 0xa900ff7e85f58c3a
  let validTokSize (len : UInt64) : Bool := len == 165
  let validMintSize (len : UInt64) : Bool := len == 82
  let execSplTransfer (src dst auth : CpiAccountInfo) (srcIdx dstIdx authIdx : Nat)
      (amt : UInt64) : UInt64 × (UInt64 → UInt8) :=
    let validAccs :=
      cpiCalleeIsWritable mem inv srcIdx src &&
      cpiCalleeIsWritable mem inv dstIdx dst &&
      cpiCalleeIsSigner mem inv authIdx auth &&
      memEq32 mem src.ownerPtr inv.progKeyPtr &&
      memEq32 mem dst.ownerPtr inv.progKeyPtr &&
      validTokSize src.dataLen &&
      validTokSize dst.dataLen &&
      mem (src.dataPtr + 108) == 1 &&
      mem (dst.dataPtr + 108) == 1 &&
      memEq32 mem src.dataPtr dst.dataPtr
    if !validAccs then (1, mem)
    else
      let srcIsNative := memReadU32 mem (src.dataPtr + 109) != 0
      let dstIsNative := memReadU32 mem (dst.dataPtr + 109) != 0
      if srcIsNative != dstIsNative then (1, mem)
      else
        let isOwner := memEq32 mem (src.dataPtr + 32) auth.keyPtr
        let delOpt := memReadU32 mem (src.dataPtr + 72)
        let delAmt := memReadU64 mem (src.dataPtr + 121)
        let isDelegate := delOpt == 1 && memEq32 mem (src.dataPtr + 76) auth.keyPtr && delAmt ≥ amt
        if !(if delOpt == 1 && memEq32 mem (src.dataPtr + 76) auth.keyPtr then
          decide (delAmt ≥ amt) else isOwner) then (1, mem)
        else
          let srcAmt := memReadU64 mem (src.dataPtr + 64)
          if srcAmt < amt then (1, mem)
          else if memEq32 mem src.keyPtr dst.keyPtr then
            -- Self-transfer: validate privileges/frozen/balance and return Ok WITHOUT decrementing delegate!
            (0, mem)
          else
            let m0 :=
              if isDelegate then
                let newDel := delAmt - amt
                let md := memWriteU64 mem (src.dataPtr + 121) newDel
                -- When delegate allowance hits 0, clear delegate_option (+72..76) only per pack_coption_key
                if newDel == 0 then memWriteU32 md (src.dataPtr + 72) 0 else md
              else mem
            let m1 := memWriteU64 m0 (src.dataPtr + 64) (srcAmt - amt)
            let dstAmt := memReadU64 m1 (dst.dataPtr + 64)
            if dstAmt + amt < dstAmt then (1, mem)
            else
              let m2 := memWriteU64 m1 (dst.dataPtr + 64) (dstAmt + amt)
              if srcIsNative then
                -- Native wSOL transfer: also move `amt` lamports from `src` to `dst`
                let srcLam := memReadU64 m2 src.lamportsPtr
                let dstLam := memReadU64 m2 dst.lamportsPtr
                if srcLam < amt || dstLam + amt < dstLam then (1, mem)
                else
                  let m3 := memWriteU64 m2 src.lamportsPtr (srcLam - amt)
                  (0, memWriteU64 m3 dst.lamportsPtr (dstLam + amt))
              else
                (0, m2)
  if isSystem then
    if inv.dataLen < 4 then (1, mem)
    else
      let op := memReadU32 mem inv.dataPtr
      if op == 2 then
        -- SystemProgram::Transfer(lamports: u64): [from(W,S), to(W)]
        if inv.dataLen < 12 then (1, mem)
        else match resolved with
          | src :: dst :: _ =>
            if !cpiCalleeIsSigner mem inv 0 src ||
               !cpiCalleeIsWritable mem inv 0 src ||
               !cpiCalleeIsWritable mem inv 1 dst ||
               src.dataLen != 0 ||
               !memIsZero32 mem src.ownerPtr then (1, mem)
            else
              let amt := memReadU64 mem (inv.dataPtr + 4)
              let srcLam := memReadU64 mem src.lamportsPtr
              if srcLam < amt then (1, mem)
              else
                let m1 := memWriteU64 mem src.lamportsPtr (srcLam - amt)
                let dstLam := memReadU64 m1 dst.lamportsPtr
                if dstLam + amt < dstLam then (1, mem)
                else (0, memWriteU64 m1 dst.lamportsPtr (dstLam + amt))
          | _ => (1, mem)
      else if op == 8 then
        -- SystemProgram::Allocate(space: u64): [acc(W,S)]
        if inv.dataLen < 12 then (1, mem)
        else match resolved with
          | acc :: _ =>
            let space := memReadU64 mem (inv.dataPtr + 4)
            let newTxAlloc := inv.txDataAllocated + space
            if !cpiCalleeIsSigner mem inv 0 acc ||
               !cpiCalleeIsWritable mem inv 0 acc ||
               acc.dataLen != 0 ||
               !memIsZero32 mem acc.ownerPtr ||
               space > MAX_PERMITTED_DATA_INCREASE ||
               newTxAlloc < inv.txDataAllocated ||
               newTxAlloc > MAX_TX_DATA_ALLOC then (1, mem)
            else
              let m1 := memWriteU64 mem (acc.infoPtr + 16) space
              let m2 := memWriteU64 m1 (acc.lamportsPtr + 8) space
              (0, memZeroBytes m2 acc.dataPtr space.toNat)
          | _ => (1, mem)
      else if op == 1 then
        -- SystemProgram::Assign(owner: Pubkey): [acc(W,S)] (no-op if already assigned to owner)
        if inv.dataLen < 36 then (1, mem)
        else match resolved with
          | acc :: _ =>
            if memEq32 mem acc.ownerPtr (inv.dataPtr + 4) then
              -- Agave fast path: assigning to the current owner is a no-op even on read-only accounts
              (0, mem)
            else if !cpiCalleeIsSigner mem inv 0 acc ||
                    !cpiCalleeIsWritable mem inv 0 acc ||
                    !memIsZero32 mem acc.ownerPtr ||
                    !memAllZero mem acc.dataPtr acc.dataLen.toNat then (1, mem)
            else (0, memCopyBytes mem acc.ownerPtr (inv.dataPtr + 4) 32)
          | _ => (1, mem)
      else (1, mem)
  else if isSplTokenV1 then
    if inv.dataLen < 1 then (1, mem)
    else
      let op := mem inv.dataPtr
      if op == 3 then
        -- SPL Token v1 Transfer(amount: u64): [src(W), dst(W), auth(S)]
        if inv.dataLen < 9 then (1, mem)
        else match resolved with
          | src :: dst :: auth :: _ =>
            execSplTransfer src dst auth 0 1 2 (memReadU64 mem (inv.dataPtr + 1))
          | _ => (1, mem)
      else if op == 12 then
        -- SPL Token v1 TransferChecked(amount: u64, decimals: u8): [src(W), mint, dst(W), auth(S)]
        if inv.dataLen < 10 then (1, mem)
        else match resolved with
          | src :: mint :: dst :: auth :: _ =>
            let amt := memReadU64 mem (inv.dataPtr + 1)
            let dec := mem (inv.dataPtr + 9)
            let mintDec := mem (mint.dataPtr + 44)
            let mintInit := mem (mint.dataPtr + 45)
            if !memEq32 mem mint.ownerPtr inv.progKeyPtr ||
               !validMintSize mint.dataLen ||
               mintInit != 1 ||
               mintDec != dec ||
               !memEq32 mem src.dataPtr mint.keyPtr then (1, mem)
            else
              execSplTransfer src dst auth 0 2 3 amt
          | _ => (1, mem)
      else if op == 7 then
        -- SPL Token v1 MintTo(amount: u64): [mint(W), dst(W), auth(S)]
        if inv.dataLen < 9 then (1, mem)
        else match resolved with
          | mint :: dst :: auth :: _ =>
            let amt := memReadU64 mem (inv.dataPtr + 1)
            if !cpiCalleeIsWritable mem inv 0 mint ||
               !cpiCalleeIsWritable mem inv 1 dst ||
               !cpiCalleeIsSigner mem inv 2 auth ||
               !memEq32 mem mint.ownerPtr inv.progKeyPtr ||
               !memEq32 mem dst.ownerPtr inv.progKeyPtr ||
               !validMintSize mint.dataLen ||
               !validTokSize dst.dataLen ||
               mem (mint.dataPtr + 45) != 1 ||
               memReadU32 mem mint.dataPtr != 1 ||
               !memEq32 mem (mint.dataPtr + 4) auth.keyPtr ||
               mem (dst.dataPtr + 108) != 1 ||
               !memEq32 mem dst.dataPtr mint.keyPtr then (1, mem)
            else
              let sup := memReadU64 mem (mint.dataPtr + 36)
              let dstAmt := memReadU64 mem (dst.dataPtr + 64)
              if sup + amt < sup || dstAmt + amt < dstAmt then (1, mem)
              else
                let m1 := memWriteU64 mem (mint.dataPtr + 36) (sup + amt)
                (0, memWriteU64 m1 (dst.dataPtr + 64) (dstAmt + amt))
          | _ => (1, mem)
      else if op == 8 then
        -- SPL Token v1 Burn(amount: u64): [src(W), mint(W), auth(S)]
        -- Rejects native wSOL accounts (`is_native != 0`, matching `TokenError::NativeNotSupported`)!
        if inv.dataLen < 9 then (1, mem)
        else match resolved with
          | src :: mint :: auth :: _ =>
            let amt := memReadU64 mem (inv.dataPtr + 1)
            if !cpiCalleeIsWritable mem inv 0 src ||
               !cpiCalleeIsWritable mem inv 1 mint ||
               !cpiCalleeIsSigner mem inv 2 auth ||
               !memEq32 mem src.ownerPtr inv.progKeyPtr ||
               !memEq32 mem mint.ownerPtr inv.progKeyPtr ||
               !validTokSize src.dataLen ||
               !validMintSize mint.dataLen ||
               mem (mint.dataPtr + 45) != 1 ||
               mem (src.dataPtr + 108) != 1 ||
               memReadU32 mem (src.dataPtr + 109) != 0 ||
               !memEq32 mem src.dataPtr mint.keyPtr then (1, mem)
            else
              let isOwner := memEq32 mem (src.dataPtr + 32) auth.keyPtr
              let delOpt := memReadU32 mem (src.dataPtr + 72)
              let delAmt := memReadU64 mem (src.dataPtr + 121)
              let isDelegate := delOpt == 1 && memEq32 mem (src.dataPtr + 76) auth.keyPtr && delAmt ≥ amt
              if !(if delOpt == 1 && memEq32 mem (src.dataPtr + 76) auth.keyPtr then
                decide (delAmt ≥ amt) else isOwner) then (1, mem)
              else
                let srcAmt := memReadU64 mem (src.dataPtr + 64)
                let sup := memReadU64 mem (mint.dataPtr + 36)
                if srcAmt < amt || sup < amt then (1, mem)
                else
                  let m0 :=
                    if isDelegate then
                      let newDel := delAmt - amt
                      let md := memWriteU64 mem (src.dataPtr + 121) newDel
                      if newDel == 0 then memWriteU32 md (src.dataPtr + 72) 0 else md
                    else mem
                  let m1 := memWriteU64 m0 (src.dataPtr + 64) (srcAmt - amt)
                  (0, memWriteU64 m1 (mint.dataPtr + 36) (sup - amt))
          | _ => (1, mem)
      else if op == 6 then
        -- SPL Token v1 SetAuthority(authType: u8, newAuth: COption<Pubkey>): [target(W), curAuth(S)]
        if inv.dataLen < 3 then (1, mem)
        else match resolved with
          | tgt :: auth :: _ =>
            let authType := mem (inv.dataPtr + 1)
            let newOpt := mem (inv.dataPtr + 2)
            let lenOk := (newOpt == 0 && inv.dataLen == 3) || (newOpt == 1 && inv.dataLen == 35)
            let baseOk := cpiCalleeIsWritable mem inv 0 tgt &&
              cpiCalleeIsSigner mem inv 1 auth &&
              memEq32 mem tgt.ownerPtr inv.progKeyPtr
            let setOpt (m : UInt64 → UInt8) (off : UInt64) : UInt64 → UInt8 :=
              let m1 := memWriteU32 m (tgt.dataPtr + off) newOpt.toUInt32
              if newOpt == 1 then memCopyBytes m1 (tgt.dataPtr + off + 4) (inv.dataPtr + 3) 32
              else m1
            if !lenOk || !baseOk then (1, mem)
            else if authType == 0 then
              -- MintTokens: 82B mint, mint_authority_option@0==1, mint_authority@4..36==auth
              if !validMintSize tgt.dataLen || mem (tgt.dataPtr + 45) != 1 ||
                 memReadU32 mem tgt.dataPtr != 1 ||
                 !memEq32 mem (tgt.dataPtr + 4) auth.keyPtr then (1, mem)
              else (0, setOpt mem 0)
            else if authType == 1 then
              -- FreezeAccount: 82B mint, freeze_authority_option@46==1, freeze_authority@50..82==auth
              if !validMintSize tgt.dataLen || mem (tgt.dataPtr + 45) != 1 ||
                 memReadU32 mem (tgt.dataPtr + 46) != 1 ||
                 !memEq32 mem (tgt.dataPtr + 50) auth.keyPtr then (1, mem)
              else (0, setOpt mem 46)
            else if authType == 2 then
              -- AccountOwner: 165B acct, state@108==1, owner@32..64==auth, newOpt must be 1
              if !validTokSize tgt.dataLen || mem (tgt.dataPtr + 108) != 1 ||
                 !memEq32 mem (tgt.dataPtr + 32) auth.keyPtr || newOpt != 1 then (1, mem)
              else
                let m1 := memCopyBytes mem (tgt.dataPtr + 32) (inv.dataPtr + 3) 32
                let m2 := memWriteU32 m1 (tgt.dataPtr + 72) 0
                let m3 := memWriteU64 m2 (tgt.dataPtr + 121) 0
                let m4 := if memReadU32 mem (tgt.dataPtr + 109) != 0 then
                  memWriteU32 m3 (tgt.dataPtr + 129) 0 else m3
                (0, m4)
            else if authType == 3 then
              -- CloseAccount: 165B acct, state@108==1, close-auth@133..165 if set else owner signs
              let closeOpt := memReadU32 mem (tgt.dataPtr + 129)
              let authOk := if closeOpt == 1 then memEq32 mem (tgt.dataPtr + 133) auth.keyPtr
                else memEq32 mem (tgt.dataPtr + 32) auth.keyPtr
              if !validTokSize tgt.dataLen || mem (tgt.dataPtr + 108) != 1 || !authOk then (1, mem)
              else (0, setOpt mem 129)
            else (1, mem)
          | _ => (1, mem)
      else if op == 18 then
        -- SPL Token v1 InitializeAccount3(owner: Pubkey): [acc(W), mint]
        -- Zeroes ALL remaining bytes `+72..165` (`delegate_option`, `delegate`, `is_native`,
        -- `delegated_amount`, `close_authority`) before setting `state := 1` so dirty buffers
        -- can NEVER leak stale authority/delegate/native flags! For the native wSOL mint,
        -- enforces `acc.lamports ≥ rentExemptMinBalance inv.rent 165`, sets
        -- `amount := acc.lamports - reserve`, and sets `is_native := Some(reserve)`.
        if inv.dataLen < 33 then (1, mem)
        else match resolved with
          | acc :: mint :: _ =>
            let isNativeMint := isNativeMintKey mem mint.keyPtr
            let reserveNat := rentExemptMinBalance inv.rent 165
            let accLam := memReadU64 mem acc.lamportsPtr
            if !cpiCalleeIsWritable mem inv 0 acc ||
               !memEq32 mem acc.ownerPtr inv.progKeyPtr ||
               !validTokSize acc.dataLen ||
               mem (acc.dataPtr + 108) != 0 ||
               (!isNativeMint &&
                 (!memEq32 mem mint.ownerPtr inv.progKeyPtr ||
                  !validMintSize mint.dataLen ||
                  mem (mint.dataPtr + 45) != 1)) ||
               (isNativeMint && accLam.toNat < reserveNat) then (1, mem)
            else
              let reserveU64 := UInt64.ofNat reserveNat
              let initAmt := if isNativeMint then accLam - reserveU64 else 0
              let m1 := memCopyBytes mem acc.dataPtr mint.keyPtr 32
              let m2 := memCopyBytes m1 (acc.dataPtr + 32) (inv.dataPtr + 1) 32
              let m3 := memWriteU64 m2 (acc.dataPtr + 64) initAmt
              let m4 := memZeroBytes m3 (acc.dataPtr + 72) 93
              let m5 :=
                if isNativeMint then
                  memWriteU64 (memWriteU32 m4 (acc.dataPtr + 109) 1) (acc.dataPtr + 113) reserveU64
                else m4
              (0, memWriteU8 m5 (acc.dataPtr + 108) 1)
          | _ => (1, mem)
      else (1, mem)
  else (1, mem)

/-- Agave `MAX_RETURN_DATA = 1024` bytes. -/
def MAX_RETURN_DATA : UInt64 := 1024

/-- Pure functional model of the Solana Virtual Machine state for kernel-checked proofs. -/
structure SvmState where
  /-- Byte-addressable virtual memory (`addr -> byte`). -/
  mem     : UInt64 → UInt8
  /-- Program log output buffer (newest appended at end). -/
  logs    : List String := []
  /-- Next available stack buffer address (grows downward from `0x200001000`). -/
  stackSp : UInt64 := 0x200001000
  /-- Mock clock slot (used by `sysGetClock` in pure Lean proofs). -/
  slot                : UInt64 := 0
  /-- Mock clock epoch start timestamp (signed i64 bit pattern). -/
  epochStartTimestamp : UInt64 := 0
  /-- Mock clock epoch. -/
  epoch               : UInt64 := 0
  /-- Mock clock leader schedule epoch. -/
  leaderScheduleEpoch : UInt64 := 0
  /-- Mock clock Unix timestamp (signed i64 bit pattern). -/
  unixTimestamp       : UInt64 := 0
  /-- Mock Rent sysvar (used by `sysGetRent` in pure Lean proofs). -/
  rent                : RentSysvar := {}
  /-- Program return data buffer set via `sysSetReturnData` (max `MAX_RETURN_DATA = 1024` bytes). -/
  returnData          : List UInt8 := []
  /-- Program ID that set `returnData`. -/
  returnDataProgramId : List UInt8 := []
  /-- 32-byte executing program ID (used to verify PDA signer seeds in `sysInvokeSignedC`). -/
  callerProgramId     : List UInt8 := List.replicate 32 0
  /-- Cumulative account data bytes allocated in the current transaction (Agave 20 MiB budget). -/
  txDataAllocated     : UInt64 := 0
  /-- Pluggable CPI callee semantics `(mem, inv) ↦ (rc, proposedMem)` constrained by
      Agave's writable-account writeback boundary in `sysInvokeSignedC`. -/
  cpiHandler : (UInt64 → UInt8) → CpiInvocation → UInt64 × (UInt64 → UInt8) := defaultCpiHandler
  /-- Programs registered by `withCalleeLinkedCpi` that receive `.committed` writeback mode
      in `sysInvokeSignedC`; every other program uses `.direct` mode. -/
  linkedCalleeProgs : List (List UInt8) := []
  /-- Baseline memory snapshot for the Agave-faithful direct-diff guard (`cpiDirectDiffValid`)
      while a linked callee executes; `none` outside linked execution. -/
  cpiBaselineMem : Option (UInt64 → UInt8) := none
  /-- Non-dup callee slots `(slotPtr, isWritable)` checked by `cpiDirectDiffValid`. -/
  cpiBaselineSlots : List (UInt64 × Bool) := []
  /-- Optional CPI callee return-data semantics `(mem, inv) ↦ Option (programId, data)`.
      Defaults to `fun _ _ => none` (callee sets no return data; any pre-CPI return data is cleared). -/
  cpiReturnDataHandler : (UInt64 → UInt8) → CpiInvocation → Option (List UInt8 × List UInt8) := fun _ _ => none
  /-- Ghost trace of committed (`rc = 0`) CPI invocations in chronological order. -/
  cpiTrace : List CpiInvocation := []
  /-- Pluggable `sol_secp256k1_recover` oracle `(hash32, recoveryId, sig64) ↦ Except code pubkey64`,
      returning `64`-byte uncompressed `X || Y` on `.ok` or error code `1/2/3` (`InvalidHash`,
      `InvalidRecoveryId`, `InvalidSignature`) leaving memory untouched. -/
  secp256k1RecoverHandler : ByteArray → UInt64 → ByteArray → Except UInt64 ByteArray :=
    fun _ recoveryId _ => if recoveryId > 3 then .error 2 else .error 3
  /-- Caller instruction-account privileges keyed by slot `lamportsPtr` (or `keyPtr`).
      Install authoritative tables with `pinCpiCallerSlots`: its reserved address-zero marker
      requires every CPI info to resolve at its lamports pointer. The default unmarked empty
      table uses serialized header privileges, never mutable `SolAccountInfo` flags 48/49. -/
  callerSlotPrivileges : UInt64 → Option (Bool × Bool) := fun _ => none
  /-- Original serialized data length per non-duplicate caller slot (`slotPtr ↦ some origDataLen`)
      so `decodeCpiCallerSlots` preserves exact slot strides even after `realloc`. -/
  callerSlotOrigDataLens : UInt64 → Option UInt64 := fun _ => none

namespace SvmState

def empty : SvmState := { mem := fun _ => 0 }

def readU8 (s : SvmState) (addr : UInt64) : UInt8 :=
  s.mem addr

def readU16 (s : SvmState) (addr : UInt64) : UInt16 :=
  let b0 := (s.mem addr).toUInt16
  let b1 := (s.mem (addr + 1)).toUInt16
  b0 ||| (b1 <<< 8)

def readU32 (s : SvmState) (addr : UInt64) : UInt32 :=
  let b0 := (s.mem addr).toUInt32
  let b1 := (s.mem (addr + 1)).toUInt32
  let b2 := (s.mem (addr + 2)).toUInt32
  let b3 := (s.mem (addr + 3)).toUInt32
  b0 ||| (b1 <<< 8) ||| (b2 <<< 16) ||| (b3 <<< 24)

def readU64 (s : SvmState) (addr : UInt64) : UInt64 :=
  let lo := (s.readU32 addr).toUInt64
  let hi := (s.readU32 (addr + 4)).toUInt64
  lo ||| (hi <<< 32)

def writeU8 (s : SvmState) (addr : UInt64) (v : UInt8) : SvmState :=
  { s with mem := fun a => if a == addr then v else s.mem a }

def writeU16 (s : SvmState) (addr : UInt64) (v : UInt16) : SvmState :=
  let s1 := s.writeU8 addr v.toUInt8
  s1.writeU8 (addr + 1) (v >>> 8).toUInt8

def writeU32 (s : SvmState) (addr : UInt64) (v : UInt32) : SvmState :=
  let s1 := s.writeU16 addr v.toUInt16
  s1.writeU16 (addr + 2) (v >>> 16).toUInt16

def writeU64 (s : SvmState) (addr : UInt64) (v : UInt64) : SvmState :=
  let s1 := s.writeU32 addr v.toUInt32
  s1.writeU32 (addr + 4) (v >>> 32).toUInt32

private theorem u64_add_cancel_beq (a k c : UInt64) : (a + k == a + c) = (k == c) := by
  by_cases h : k = c
  · subst h; simp
  · have hne : a + k ≠ a + c := fun heq => h (by
      have hnat := congrArg UInt64.toNat heq
      rw [UInt64.toNat_add, UInt64.toNat_add] at hnat
      have hk := k.toNat_lt; have hc := c.toNat_lt
      have hsz : UInt64.size = 2 ^ 64 := rfl
      exact UInt64.toNat_inj.mp (by omega))
    rw [beq_eq_false_iff_ne.mpr hne, beq_eq_false_iff_ne.mpr h]

private theorem u64_add_0 (a : UInt64) : a + 0 = a := by
  apply UInt64.toBitVec_inj.mp; exact BitVec.add_zero a.toBitVec

private theorem u64_add_assoc_const (a c1 c2 : UInt64) : a + c1 + c2 = a + (c1 + c2) := by
  apply UInt64.toBitVec_inj.mp; exact BitVec.add_assoc a.toBitVec c1.toBitVec c2.toBitVec

private theorem u64_disjoint_ne (a b k c : UInt64)
    (h : a + 8 ≤ b ∨ b + 8 ≤ a)
    (ha : a ≤ 0xFFFFFFFFFFFFFFF7) (hb : b ≤ 0xFFFFFFFFFFFFFFF7)
    (hk : k < 8) (hc : c.toNat < 8) :
    b + k ≠ a + c := by
  intro heq
  have ha' : a.toNat ≤ 2 ^ 64 - 9 := by
    have := UInt64.le_iff_toNat_le.mp ha
    have hmax : (0xFFFFFFFFFFFFFFF7 : UInt64).toNat = 2 ^ 64 - 9 := by decide
    omega
  have hb' : b.toNat ≤ 2 ^ 64 - 9 := by
    have := UInt64.le_iff_toNat_le.mp hb
    have hmax : (0xFFFFFFFFFFFFFFF7 : UInt64).toNat = 2 ^ 64 - 9 := by decide
    omega
  have hk' : k.toNat < 8 := UInt64.lt_iff_toNat_lt.mp hk
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have hbk : (b + k).toNat = b.toNat + k.toNat := by
    rw [UInt64.toNat_add, Nat.mod_eq_of_lt (by omega)]
  have hac : (a + c).toNat = a.toNat + c.toNat := by
    rw [UInt64.toNat_add, Nat.mod_eq_of_lt (by omega)]
  have hNat : b.toNat + k.toNat = a.toNat + c.toNat := by
    rw [← hbk, ← hac, heq]
  rcases h with h1 | h2
  · have h1' := UInt64.le_iff_toNat_le.mp h1
    rw [UInt64.toNat_add, Nat.mod_eq_of_lt (by omega), h8] at h1'
    omega
  · have h2' := UInt64.le_iff_toNat_le.mp h2
    rw [UInt64.toNat_add, Nat.mod_eq_of_lt (by omega), h8] at h2'
    omega

private theorem u64_outside_ne (a x c : UInt64)
    (ha : a ≤ 0xFFFFFFFFFFFFFFF7) (hout : x < a ∨ a + 8 ≤ x) (hc : c.toNat < 8) :
    x ≠ a + c := by
  intro heq
  have ha' : a.toNat ≤ 2 ^ 64 - 9 := by
    have := UInt64.le_iff_toNat_le.mp ha
    have hmax : (0xFFFFFFFFFFFFFFF7 : UInt64).toNat = 2 ^ 64 - 9 := by decide
    omega
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have hac : (a + c).toNat = a.toNat + c.toNat := by
    rw [UInt64.toNat_add, Nat.mod_eq_of_lt (by omega)]
  have hx : x.toNat = a.toNat + c.toNat := by rw [heq, hac]
  rcases hout with h1 | h2
  · have := UInt64.lt_iff_toNat_lt.mp h1; omega
  · have h2' := UInt64.le_iff_toNat_le.mp h2
    rw [UInt64.toNat_add, Nat.mod_eq_of_lt (by omega), h8] at h2'
    omega

private theorem mem_writeU64_at (s : SvmState) (a v : UInt64) (k : UInt64) :
    (s.writeU64 a v).mem (a + k) =
      if k == 7 then (v >>> 56).toUInt8
      else if k == 6 then (v >>> 48).toUInt8
      else if k == 5 then (v >>> 40).toUInt8
      else if k == 4 then (v >>> 32).toUInt8
      else if k == 3 then (v >>> 24).toUInt8
      else if k == 2 then (v >>> 16).toUInt8
      else if k == 1 then (v >>> 8).toUInt8
      else if k == 0 then v.toUInt8
      else s.mem (a + k) := by
  unfold writeU64 writeU32 writeU16 writeU8
  simp only
  have e7 : (a + k == a + 4 + 2 + 1) = (k == 7) := by
    rw [u64_add_assoc_const, u64_add_assoc_const]; exact u64_add_cancel_beq a k 7
  have e6 : (a + k == a + 4 + 2) = (k == 6) := by
    rw [u64_add_assoc_const]; exact u64_add_cancel_beq a k 6
  have e5 : (a + k == a + 4 + 1) = (k == 5) := by
    rw [u64_add_assoc_const]; exact u64_add_cancel_beq a k 5
  have e4 : (a + k == a + 4) = (k == 4) := u64_add_cancel_beq a k 4
  have e3 : (a + k == a + 2 + 1) = (k == 3) := by
    rw [u64_add_assoc_const]; exact u64_add_cancel_beq a k 3
  have e2 : (a + k == a + 2) = (k == 2) := u64_add_cancel_beq a k 2
  have e1 : (a + k == a + 1) = (k == 1) := u64_add_cancel_beq a k 1
  have e0 : (a + k == a) = (k == 0) := by
    conv => lhs; rhs; rw [← u64_add_0 a]
    exact u64_add_cancel_beq a k 0
  have b7 : (((v >>> 32).toUInt32 >>> 16).toUInt16 >>> 8).toUInt8 = (v >>> 56).toUInt8 := by
    apply UInt8.toBitVec_inj.mp; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp [hi, show 8 + i < 16 by omega, show 16 + (8 + i) < 32 by omega, show 32 + (16 + (8 + i)) = 56 + i by omega]
  have b6 : ((v >>> 32).toUInt32 >>> 16).toUInt16.toUInt8 = (v >>> 48).toUInt8 := by
    apply UInt8.toBitVec_inj.mp; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp [hi, show 16 + i < 32 by omega, show 32 + (16 + i) = 48 + i by omega]
  have b5 : ((v >>> 32).toUInt32.toUInt16 >>> 8).toUInt8 = (v >>> 40).toUInt8 := by
    apply UInt8.toBitVec_inj.mp; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp [hi, show 8 + i < 16 by omega, show 32 + (8 + i) = 40 + i by omega]
  have b4 : (v >>> 32).toUInt32.toUInt16.toUInt8 = (v >>> 32).toUInt8 := by
    apply UInt8.toBitVec_inj.mp; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp [hi]
  have b3 : ((v.toUInt32 >>> 16).toUInt16 >>> 8).toUInt8 = (v >>> 24).toUInt8 := by
    apply UInt8.toBitVec_inj.mp; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp [hi, show 8 + i < 16 by omega, show 16 + (8 + i) = 24 + i by omega, show 24 + i < 32 by omega]
  have b2 : (v.toUInt32 >>> 16).toUInt16.toUInt8 = (v >>> 16).toUInt8 := by
    apply UInt8.toBitVec_inj.mp; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp [hi, show 16 + i < 32 by omega]
  have b1 : (v.toUInt32.toUInt16 >>> 8).toUInt8 = (v >>> 8).toUInt8 := by
    apply UInt8.toBitVec_inj.mp; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp [hi, show 8 + i < 16 by omega]
  have b0 : v.toUInt32.toUInt16.toUInt8 = v.toUInt8 := by
    apply UInt8.toBitVec_inj.mp; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp [hi]
  simp only [e7, e6, e5, e4, e3, e2, e1, e0, b7, b6, b5, b4, b3, b2, b1, b0]

theorem readU64_writeU64_same (s : SvmState) (addr v : UInt64) :
    (s.writeU64 addr v).readU64 addr = v := by
  unfold readU64 readU32
  have p41 : addr + 4 + 1 = addr + 5 := u64_add_assoc_const addr 4 1
  have p42 : addr + 4 + 2 = addr + 6 := u64_add_assoc_const addr 4 2
  have p43 : addr + 4 + 3 = addr + 7 := u64_add_assoc_const addr 4 3
  have p0  : addr + 0 = addr := u64_add_0 addr
  have h0 : (s.writeU64 addr v).mem addr = v.toUInt8 := by
    have hm := mem_writeU64_at s addr v 0; rw [p0] at hm; simpa using hm
  have h1 : (s.writeU64 addr v).mem (addr + 1) = (v >>> 8).toUInt8 := by
    have hm := mem_writeU64_at s addr v 1; simpa using hm
  have h2 : (s.writeU64 addr v).mem (addr + 2) = (v >>> 16).toUInt8 := by
    have hm := mem_writeU64_at s addr v 2; simpa using hm
  have h3 : (s.writeU64 addr v).mem (addr + 3) = (v >>> 24).toUInt8 := by
    have hm := mem_writeU64_at s addr v 3; simpa using hm
  have h4 : (s.writeU64 addr v).mem (addr + 4) = (v >>> 32).toUInt8 := by
    have hm := mem_writeU64_at s addr v 4; simpa using hm
  have h5 : (s.writeU64 addr v).mem (addr + 5) = (v >>> 40).toUInt8 := by
    have hm := mem_writeU64_at s addr v 5; simpa using hm
  have h6 : (s.writeU64 addr v).mem (addr + 6) = (v >>> 48).toUInt8 := by
    have hm := mem_writeU64_at s addr v 6; simpa using hm
  have h7 : (s.writeU64 addr v).mem (addr + 7) = (v >>> 56).toUInt8 := by
    have hm := mem_writeU64_at s addr v 7; simpa using hm
  simp only [p41, p42, p43, h0, h1, h2, h3, h4, h5, h6, h7]
  apply UInt64.toBitVec_inj.mp; apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [UInt64.toBitVec_or, UInt64.toBitVec_shiftLeft, UInt32.toBitVec_toUInt64,
    UInt32.toBitVec_or, UInt32.toBitVec_shiftLeft, UInt8.toBitVec_toUInt32,
    UInt64.toBitVec_toUInt8, UInt64.toBitVec_shiftRight,
    BitVec.getLsbD_or, BitVec.getLsbD_setWidth]
  have hlt : i < 8 ∨ (8 ≤ i ∧ i < 16) ∨ (16 ≤ i ∧ i < 24) ∨ (24 ≤ i ∧ i < 32) ∨
             (32 ≤ i ∧ i < 40) ∨ (40 ≤ i ∧ i < 48) ∨ (48 ≤ i ∧ i < 56) ∨ (56 ≤ i ∧ i < 64) := by omega
  rcases hlt with h | h | h | h | h | h | h | h
  · simp [hi, h, show i < 32 by omega, show i < 16 by omega, show i < 24 by omega]
  · simp [hi, show i < 32 by omega, show ¬ (i < 8) by omega, show i - 8 < 8 by omega,
          show i < 16 by omega, show i < 24 by omega, show 8 + (i - 8) = i by omega]
  · simp [hi, show i < 32 by omega, show ¬ (i < 8) by omega, show ¬ (i - 8 < 8) by omega,
          show ¬ (i < 16) by omega, show i - 16 < 8 by omega, show i < 24 by omega,
          show 16 + (i - 16) = i by omega]
  · simp [hi, show i < 32 by omega, show ¬ (i < 8) by omega, show ¬ (i - 8 < 8) by omega,
          show ¬ (i < 16) by omega, show ¬ (i - 16 < 8) by omega, show ¬ (i < 24) by omega,
          show i - 24 < 8 by omega, show 24 + (i - 24) = i by omega]
  · simp [hi, show ¬ (i < 32) by omega, show i - 32 < 8 by omega, show i - 32 < 16 by omega,
          show i - 32 < 24 by omega, show 32 + (i - 32) = i by omega]
  · simp [hi, show ¬ (i < 32) by omega, show ¬ (i - 32 < 8) by omega, show i - 32 - 8 < 8 by omega,
          show i - 32 < 16 by omega, show i - 32 < 24 by omega, show i - 32 < 32 by omega,
          show 40 + (i - 32 - 8) = i by omega]
  · simp [hi, show ¬ (i < 32) by omega, show ¬ (i - 32 < 8) by omega, show ¬ (i - 32 - 8 < 8) by omega,
          show ¬ (i - 32 < 16) by omega, show i - 32 - 16 < 8 by omega, show i - 32 < 24 by omega,
          show i - 32 < 32 by omega, show 48 + (i - 32 - 16) = i by omega]
  · simp [hi, show ¬ (i < 32) by omega, show ¬ (i - 32 < 8) by omega, show ¬ (i - 32 - 8 < 8) by omega,
          show ¬ (i - 32 < 16) by omega, show ¬ (i - 32 - 16 < 8) by omega, show ¬ (i - 32 < 24) by omega,
          show i - 32 - 24 < 8 by omega, show i - 32 < 32 by omega, show 56 + (i - 32 - 24) = i by omega]

theorem readU64_writeU64_disjoint (s : SvmState) (a b v : UInt64)
    (h : a + 8 ≤ b ∨ b + 8 ≤ a)
    (ha : a ≤ 0xFFFFFFFFFFFFFFF7) (hb : b ≤ 0xFFFFFFFFFFFFFFF7) :
    (s.writeU64 a v).readU64 b = s.readU64 b := by
  have hmem : ∀ (k : UInt64), k < 8 →
      (s.writeU64 a v).mem (b + k) = s.mem (b + k) := by
    intro k hk
    unfold writeU64 writeU32 writeU16 writeU8
    simp only
    have c7 : (b + k == a + 4 + 2 + 1) = false := by
      rw [u64_add_assoc_const, u64_add_assoc_const, beq_eq_false_iff_ne]
      exact u64_disjoint_ne a b k 7 h ha hb hk (by decide)
    have c6 : (b + k == a + 4 + 2) = false := by
      rw [u64_add_assoc_const, beq_eq_false_iff_ne]
      exact u64_disjoint_ne a b k 6 h ha hb hk (by decide)
    have c5 : (b + k == a + 4 + 1) = false := by
      rw [u64_add_assoc_const, beq_eq_false_iff_ne]
      exact u64_disjoint_ne a b k 5 h ha hb hk (by decide)
    have c4 : (b + k == a + 4) = false := by
      rw [beq_eq_false_iff_ne]; exact u64_disjoint_ne a b k 4 h ha hb hk (by decide)
    have c3 : (b + k == a + 2 + 1) = false := by
      rw [u64_add_assoc_const, beq_eq_false_iff_ne]
      exact u64_disjoint_ne a b k 3 h ha hb hk (by decide)
    have c2 : (b + k == a + 2) = false := by
      rw [beq_eq_false_iff_ne]; exact u64_disjoint_ne a b k 2 h ha hb hk (by decide)
    have c1 : (b + k == a + 1) = false := by
      rw [beq_eq_false_iff_ne]; exact u64_disjoint_ne a b k 1 h ha hb hk (by decide)
    have c0 : (b + k == a) = false := by
      rw [← u64_add_0 a, beq_eq_false_iff_ne]
      exact u64_disjoint_ne a b k 0 h ha hb hk (by decide)
    simp [c7, c6, c5, c4, c3, c2, c1, c0]
  unfold readU64 readU32
  have p41 : b + 4 + 1 = b + 5 := u64_add_assoc_const b 4 1
  have p42 : b + 4 + 2 = b + 6 := u64_add_assoc_const b 4 2
  have p43 : b + 4 + 3 = b + 7 := u64_add_assoc_const b 4 3
  have e0 := hmem 0 (by decide)
  have e1 := hmem 1 (by decide)
  have e2 := hmem 2 (by decide)
  have e3 := hmem 3 (by decide)
  have e4 := hmem 4 (by decide)
  have e5 := hmem 5 (by decide)
  have e6 := hmem 6 (by decide)
  have e7 := hmem 7 (by decide)
  have b0 : b + 0 = b := u64_add_0 b
  rw [b0] at e0
  simp only [p41, p42, p43, e0, e1, e2, e3, e4, e5, e6, e7]

theorem mem_writeU64_outside (s : SvmState) (a x v : UInt64)
    (ha : a ≤ 0xFFFFFFFFFFFFFFF7) (hout : x < a ∨ a + 8 ≤ x) :
    (s.writeU64 a v).mem x = s.mem x := by
  unfold writeU64 writeU32 writeU16 writeU8
  simp only
  have c7 : (x == a + 4 + 2 + 1) = false := by
    rw [u64_add_assoc_const, u64_add_assoc_const, beq_eq_false_iff_ne]
    exact u64_outside_ne a x 7 ha hout (by decide)
  have c6 : (x == a + 4 + 2) = false := by
    rw [u64_add_assoc_const, beq_eq_false_iff_ne]
    exact u64_outside_ne a x 6 ha hout (by decide)
  have c5 : (x == a + 4 + 1) = false := by
    rw [u64_add_assoc_const, beq_eq_false_iff_ne]
    exact u64_outside_ne a x 5 ha hout (by decide)
  have c4 : (x == a + 4) = false := by
    rw [beq_eq_false_iff_ne]; exact u64_outside_ne a x 4 ha hout (by decide)
  have c3 : (x == a + 2 + 1) = false := by
    rw [u64_add_assoc_const, beq_eq_false_iff_ne]
    exact u64_outside_ne a x 3 ha hout (by decide)
  have c2 : (x == a + 2) = false := by
    rw [beq_eq_false_iff_ne]; exact u64_outside_ne a x 2 ha hout (by decide)
  have c1 : (x == a + 1) = false := by
    rw [beq_eq_false_iff_ne]; exact u64_outside_ne a x 1 ha hout (by decide)
  have c0 : (x == a) = false := by
    rw [← u64_add_0 a, beq_eq_false_iff_ne]
    exact u64_outside_ne a x 0 ha hout (by decide)
  simp [c7, c6, c5, c4, c3, c2, c1, c0]

end SvmState

/-!
## Hardware Intrinsics (`@[noinline]`)
These exact declarations are recognized by the native Lean→sBPF compiler and lowered
directly to single sBPF instructions / syscalls with zero `SvmState` runtime overhead.
In Lean 4 proofs, they remain completely transparent definitions over `SvmState`.
-/

/-- Result of an SVM step: either error code `err != 0` or `(value, nextState)`. -/
inductive SvmStep (α : Type) where
  | ok (val : α) (st : SvmState)
  | err (code : UInt64) (st : SvmState)

/-- Zero-cost Solana program monad with full executable Lean 4 verification semantics. -/
abbrev SolanaM (α : Type) := SvmState → SvmStep α

namespace SolanaM

@[inline] def pure (a : α) : SolanaM α := fun s => .ok a s

@[inline] def bind (m : SolanaM α) (f : α → SolanaM β) : SolanaM β := fun s =>
  match m s with
  | .ok a s' => f a s'
  | .err c s' => .err c s'

instance : Monad SolanaM where
  pure := SolanaM.pure
  bind := SolanaM.bind

/-- Fail immediately with Solana program error code `code`. -/
@[inline] def fail (code : UInt64) : SolanaM α := fun s => .err code s

/-- Assert condition `cond` or fail with `code`. -/
@[inline] def require (cond : Bool) (code : UInt64) : SolanaM Unit :=
  if cond then pure () else fail code

/-- Run a `SolanaM Unit` entrypoint to a raw Solana `UInt64` exit code (`0` = success). -/
@[inline] def runEntry (m : SolanaM Unit) (s : SvmState) : UInt64 × SvmState :=
  match m s with
  | .ok () s' => (0, s')
  | .err code s' => (if code == 0 then Err.customBase else code, s')

end SolanaM

/-! ### Low-Level Memory Load / Store Intrinsics -/

@[noinline] def rawLoadU8 (ptr : Ptr) (s : SvmState) : SvmStep UInt8 :=
  .ok (s.readU8 ptr) s

@[noinline] def rawLoadU16 (ptr : Ptr) (s : SvmState) : SvmStep UInt16 :=
  .ok (s.readU16 ptr) s

@[noinline] def rawLoadU32 (ptr : Ptr) (s : SvmState) : SvmStep UInt32 :=
  .ok (s.readU32 ptr) s

@[noinline] def rawLoadU64 (ptr : Ptr) (s : SvmState) : SvmStep UInt64 :=
  .ok (s.readU64 ptr) s

@[noinline] def rawStoreU8 (ptr : Ptr) (val : UInt8) (s : SvmState) : SvmStep Unit :=
  .ok () (s.writeU8 ptr val)

@[noinline] def rawStoreU16 (ptr : Ptr) (val : UInt16) (s : SvmState) : SvmStep Unit :=
  .ok () (s.writeU16 ptr val)

@[noinline] def rawStoreU32 (ptr : Ptr) (val : UInt32) (s : SvmState) : SvmStep Unit :=
  .ok () (s.writeU32 ptr val)

@[noinline] def rawStoreU64 (ptr : Ptr) (val : UInt64) (s : SvmState) : SvmStep Unit :=
  .ok () (s.writeU64 ptr val)

/-! ### Stack Buffer Allocation Intrinsic (Zero Heap Allocation!) -/

/-- Allocate `size` bytes (8-byte aligned) on the sBPF stack frame (`r10 - offset`).
    Compile-time constant `size` folds into a single `mov64 r, r10; add64 r, -off` pair.
    Zero heap usage!
    NOTE: Models each call as a fresh disjoint frame-local buffer (`s.stackSp - aligned`);
    `Lower.lean` enforces consistency by rejecting `rawStackAlloc` inside inlined tail-recursive loops
    (while outlined helpers receive a fresh sBPF call frame per call). -/
@[noinline] def rawStackAlloc (size : UInt64) (s : SvmState) : SvmStep Ptr :=
  let aligned := (size + 7) &&& 0xFFFFFFFFFFFFFFF8
  let nextSp := s.stackSp - aligned
  .ok nextSp { s with stackSp := nextSp }

/-! ### Solana Syscall Intrinsics -/

/-- Emit a UTF-8 log message via `sol_log_(ptr, len)`. String literal lives in `.rodata`. -/
@[noinline] def sysLog (msg : String) (s : SvmState) : SvmStep Unit :=
  .ok () { s with logs := s.logs ++ [msg] }

/-- Emit 5 `UInt64` values via `sol_log_64_(a, b, c, d, e)`. -/
@[noinline] def sysLog64 (a b c d e : UInt64) (s : SvmState) : SvmStep Unit :=
  .ok () { s with logs := s.logs ++ [s!"{a} {b} {c} {d} {e}"] }

/-- Log remaining compute units via `sol_log_compute_units_()`. -/
@[noinline] def sysLogComputeUnits (s : SvmState) : SvmStep Unit :=
  .ok () s

/-- `a` is the byte `k` past `dst` exactly when its wrapping offset from `dst` is `k`. -/
private theorem eq_add_ofNat_iff (a dst : UInt64) {k : Nat} (hk : k < 2 ^ 64) :
    a = dst + UInt64.ofNat k ↔ (a - dst).toNat = k := by
  have := a.toNat_lt
  have := dst.toNat_lt
  rw [← UInt64.toNat_inj, UInt64.toNat_add, UInt64.toNat_sub, UInt64.toNat_ofNat']
  omega

/-- Copy `len` bytes from `src` to `dst` via `sol_memcpy_(dst, src, len)`.
    Matches Agave `sol_memcpy_` (`SyscallError::CopyOverlapping`): traps/errors whenever
    `len ≠ 0` and `[dst, dst + len)` overlaps `[src, src + len)`!
    Ranges that do not wrap past `2^64` are copied as one `memCopyBytes` snapshot overlay (O(1) per
    later read), a wrapping range keeps the byte-at-a-time `loop` (`sysMemcpy_eq_loop`). -/
@[noinline] def sysMemcpy (dst src len : UInt64) (s : SvmState) : SvmStep Unit :=
  if len != 0 && !(dst.toNat + len.toNat ≤ src.toNat || src.toNat + len.toNat ≤ dst.toNat) then
    .err Err.invalidInstructionData s
  else
    let rec loop (i : Nat) (st : SvmState) : SvmState :=
      match i with
      | 0 => st
      | n + 1 =>
        let off := (len.toNat - (n + 1)).toUInt64
        loop n (st.writeU8 (dst + off) (st.readU8 (src + off)))
    if dst.toNat + len.toNat ≤ 2 ^ 64 && src.toNat + len.toNat ≤ 2 ^ 64 then
      .ok () { s with mem := memCopyBytes s.mem dst src len.toNat }
    else .ok () (loop len.toNat s)

/-- On disjoint non-wrapping ranges the byte-at-a-time copy is the `memCopyBytes` snapshot overlay. -/
private theorem sysMemcpy_loop_eq_overlay (dst src len : UInt64) (s : SvmState)
    (hg : ¬(len != 0 && !(dst.toNat + len.toNat ≤ src.toNat || src.toNat + len.toNat ≤ dst.toNat)) = true)
    (hDst : dst.toNat + len.toNat ≤ 2 ^ 64) (hSrc : src.toNat + len.toNat ≤ 2 ^ 64) :
    sysMemcpy.loop dst src len len.toNat s = { s with mem := memCopyBytes s.mem dst src len.toNat } := by
  have hd : len.toNat = 0 ∨ dst.toNat + len.toNat ≤ src.toNat ∨ src.toNat + len.toNat ≤ dst.toNat := by
    by_cases hl : len = 0
    · exact .inl (hl ▸ rfl)
    · simp [hl] at hg
      omega
  have h : ∀ (n : Nat) (st : SvmState), n ≤ len.toNat → sysMemcpy.loop dst src len n st =
      { st with mem := fun a => if len.toNat - n ≤ (a - dst).toNat ∧ (a - dst).toNat < len.toNat
          then st.mem (src + UInt64.ofNat (a - dst).toNat) else st.mem a } := by
    intro n
    induction n with
    | zero =>
      intro st _
      have : ∀ a : UInt64, ¬ (len.toNat ≤ (a - dst).toNat ∧ (a - dst).toNat < len.toNat) := by omega
      simp [sysMemcpy.loop, this]
    | succ n ih =>
      intro st hn
      rw [sysMemcpy.loop, ih _ (by omega)]
      congr 1
      funext a
      have hk := eq_add_ofNat_iff a dst (k := len.toNat - (n + 1)) (Nat.lt_of_le_of_lt (Nat.sub_le ..) len.toNat_lt)
      simp only [SvmState.writeU8, SvmState.readU8, beq_iff_eq, Nat.toUInt64, hk]
      split
      next hw =>
        have hne : src + UInt64.ofNat (a - dst).toNat ≠ dst + UInt64.ofNat (len.toNat - (n + 1)) := by
          rw [Ne, ← UInt64.toNat_inj, UInt64.toNat_add, UInt64.toNat_add, UInt64.toNat_ofNat',
            UInt64.toNat_ofNat']
          omega
        rw [ite_eq_right (fun h => absurd h hne), ite_eq_left (by omega)]
      · split
        next he => rw [ite_eq_left (by omega), he]
        · rw [ite_eq_right (by omega)]
  rw [h _ _ (Nat.le_refl _)]
  unfold memCopyBytes
  simp

/-- **THEOREM (`sysMemcpy` = byte-at-a-time reference)**: the snapshot overlay never changes the
    result of the original `sysMemcpy.loop` definition, for every `dst` / `src` / `len` / state. -/
theorem sysMemcpy_eq_loop (dst src len : UInt64) (s : SvmState) :
    sysMemcpy dst src len s =
      if len != 0 && !(dst.toNat + len.toNat ≤ src.toNat || src.toNat + len.toNat ≤ dst.toNat) then
        .err Err.invalidInstructionData s
      else .ok () (sysMemcpy.loop dst src len len.toNat s) := by
  unfold sysMemcpy
  split
  · rfl
  next hg =>
    split
    next hw =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hw
      rw [sysMemcpy_loop_eq_overlay dst src len s hg hw.1 hw.2]
    · rfl

/-- Overlapping ranges ALWAYS trap in `sysMemcpy`, matching Agave `sol_memcpy_` (`CopyOverlapping`). -/
theorem sysMemcpy_overlap_traps (dst src len : UInt64) (s : SvmState)
    (hLen : len ≠ 0)
    (hOv1 : src.toNat < dst.toNat + len.toNat)
    (hOv2 : dst.toNat < src.toNat + len.toNat) :
    sysMemcpy dst src len s = .err Err.invalidInstructionData s := by
  unfold sysMemcpy
  have hBne : (len != 0) = true := bne_iff_ne.mpr hLen
  have h1 : ¬(dst.toNat + len.toNat ≤ src.toNat) := by omega
  have h2 : ¬(src.toNat + len.toNat ≤ dst.toNat) := by omega
  simp [hBne, h1, h2]

/-- Byte-at-a-time reference fill of `sol_memset_`: writes offsets `len - i .. len - 1` in order. -/
def sysMemset.loop (dst val len : UInt64) (i : Nat) (st : SvmState) : SvmState :=
  match i with
  | 0 => st
  | n + 1 =>
    let off := (len.toNat - (n + 1)).toUInt64
    sysMemset.loop dst val len n (st.writeU8 (dst + off) val.toUInt8)

/-- Fill `len` bytes at `dst` with `val` via `sol_memset_(dst, val, len)`, as one `memFillBytes`
    overlay (O(1) per later read, exact also when `[dst, dst + len)` wraps: `sysMemset_eq_loop`). -/
@[noinline] def sysMemset (dst val len : UInt64) (s : SvmState) : SvmStep Unit :=
  if dst == 0 && len != 0 then .err Err.invalidInstructionData s
  else .ok () { s with mem := memFillBytes s.mem dst val.toUInt8 len.toNat }

/-- **THEOREM (`sysMemset` = byte-at-a-time reference)**: the `memFillBytes` overlay is exactly the
    result of the original `sysMemset.loop` definition, for every `dst` / `val` / `len` / state. -/
theorem sysMemset_eq_loop (dst val len : UInt64) (s : SvmState) :
    sysMemset dst val len s =
      if dst == 0 && len != 0 then .err Err.invalidInstructionData s
      else .ok () (sysMemset.loop dst val len len.toNat s) := by
  have h : ∀ (n : Nat) (st : SvmState), n ≤ len.toNat → sysMemset.loop dst val len n st =
      { st with mem := fun a => if len.toNat - n ≤ (a - dst).toNat ∧ (a - dst).toNat < len.toNat
          then val.toUInt8 else st.mem a } := by
    intro n
    induction n with
    | zero =>
      intro st _
      have : ∀ a : UInt64, ¬ (len.toNat ≤ (a - dst).toNat ∧ (a - dst).toNat < len.toNat) := by omega
      simp [sysMemset.loop, this]
    | succ n ih =>
      intro st hn
      rw [sysMemset.loop, ih _ (by omega)]
      congr 1
      funext a
      have hk := eq_add_ofNat_iff a dst (k := len.toNat - (n + 1)) (Nat.lt_of_le_of_lt (Nat.sub_le ..) len.toNat_lt)
      simp only [SvmState.writeU8, beq_iff_eq, Nat.toUInt64, hk]
      split
      · rw [ite_eq_left (by omega)]
      · split
        · rw [ite_eq_left (by omega)]
        · rw [ite_eq_right (by omega)]
  rw [h _ _ (Nat.le_refl _)]
  unfold sysMemset memFillBytes
  simp

/-- Pure byte-wise lexicographic comparison matching Solana `sol_memcmp_`:
    scans `remaining` bytes starting at `offset`, returning `(lhs - rhs : UInt32)` (the exact
    two's-complement i32 difference) at the first mismatch, or `0` if all bytes are equal. -/
def SvmState.memcmpLoop (s : SvmState) (a b : UInt64) : Nat → UInt64 → UInt32
  | 0, _ => 0
  | n + 1, off =>
    let lhs := s.readU8 (a + off)
    let rhs := s.readU8 (b + off)
    if lhs == rhs then
      s.memcmpLoop a b n (off + 1)
    else
      lhs.toUInt32 - rhs.toUInt32

/-- **THEOREM (`memcmpLoop` Exact Zero-iff-Equal)**:
    `s.memcmpLoop a b n off = 0` iff EVERY byte `i < n` at `a + off + i` equals `b + off + i`. -/
theorem SvmState.memcmpLoop_eq_zero_iff (s : SvmState) (a b : UInt64) (n : Nat) (off : UInt64) :
    s.memcmpLoop a b n off = 0 ↔
    ∀ i : Nat, i < n → s.readU8 (a + (off + UInt64.ofNat i)) = s.readU8 (b + (off + UInt64.ofNat i)) := by
  induction n generalizing off with
  | zero =>
    simp [memcmpLoop]
  | succ k ih =>
    unfold memcmpLoop
    dsimp only
    have h0 : off + UInt64.ofNat 0 = off := by simp [UInt64.ofNat]
    have hStep : ∀ j : Nat, off + 1 + UInt64.ofNat j = off + UInt64.ofNat (j + 1) := by
      intro j
      rw [UInt64.add_assoc]; congr 1
      apply UInt64.toBitVec_inj.mp; apply BitVec.eq_of_toNat_eq
      change (1 + j % 2 ^ 64) % 2 ^ 64 = (j + 1) % 2 ^ 64
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_comm]
    by_cases heq : s.readU8 (a + off) = s.readU8 (b + off)
    · have hbeq : (s.readU8 (a + off) == s.readU8 (b + off)) = true := beq_iff_eq.mpr heq
      rw [hbeq]; simp only [↓reduceIte, ih (off + 1)]
      constructor
      · intro hall i hi
        cases i with
        | zero => rwa [h0]
        | succ j =>
          rw [← hStep j]
          exact hall j (Nat.lt_of_succ_lt_succ hi)
      · intro hall j hj
        rw [hStep j]
        exact hall (j + 1) (Nat.succ_lt_succ hj)
    · have hbeq : (s.readU8 (a + off) == s.readU8 (b + off)) = false := beq_false_of_ne heq
      rw [hbeq]; simp only [Bool.false_eq_true, ↓reduceIte]
      have hne32 : (s.readU8 (a + off)).toUInt32 - (s.readU8 (b + off)).toUInt32 ≠ 0 := by
        intro hz
        have hsub : ∀ x y : UInt8, x.toUInt32 - y.toUInt32 = 0 → x = y := by
          intro x y h
          have h1 : x.toUInt32 = y.toUInt32 := by
            have := congrArg (· + y.toUInt32) h
            have hc1 : x.toUInt32 - y.toUInt32 + y.toUInt32 = x.toUInt32 := by
              apply UInt32.toBitVec_inj.mp; exact BitVec.sub_add_cancel x.toUInt32.toBitVec y.toUInt32.toBitVec
            have hc2 : (0 : UInt32) + y.toUInt32 = y.toUInt32 := by
              apply UInt32.toBitVec_inj.mp; exact BitVec.zero_add y.toUInt32.toBitVec
            simpa [hc1, hc2] using this
          apply UInt8.toNat_inj.mp
          have := congrArg UInt32.toNat h1
          simpa [UInt8.toNat_toUInt32] using this
        exact heq (hsub _ _ hz)
      constructor
      · intro hz; exact absurd hz hne32
      · intro hall
        have hzero := hall 0 (Nat.zero_lt_succ k)
        rw [h0] at hzero
        exact absurd hzero heq

/-- Compare `len` bytes at `a` and `b`, storing signed i32 first-byte difference at `resultPtr`,
    via `sol_memcmp_`. Aborts with `.err Err.invalidArgument s` when `resultPtr` is not
    4-byte aligned (`resultPtr.toNat % 4 != 0`, matching Agave `translate_type_mut::<i32>`). -/
@[noinline] def sysMemcmp (a b len resultPtr : UInt64) (s : SvmState) : SvmStep Unit :=
  if resultPtr.toNat % 4 != 0 then
    .err Err.invalidArgument s
  else
    .ok () (s.writeU32 resultPtr (s.memcmpLoop a b len.toNat 0))

theorem sysMemcmp_unaligned_aborts (a b len resultPtr : UInt64) (s : SvmState)
    (hUnaligned : resultPtr.toNat % 4 ≠ 0) :
    sysMemcmp a b len resultPtr s = .err Err.invalidArgument s := by
  unfold sysMemcmp
  simp [bne_iff_ne.mpr hUnaligned]

/-- Read `n` consecutive bytes starting at `addr`. -/
def SvmState.readBytes (s : SvmState) (addr : UInt64) : Nat → List UInt8
  | 0 => []
  | k + 1 => s.readU8 addr :: s.readBytes (addr + 1) k

/-- Write a byte list sequentially starting at `addr`. -/
def SvmState.writeBytes (s : SvmState) (addr : UInt64) : List UInt8 → SvmState
  | [] => s
  | b :: bs => (s.writeU8 addr b).writeBytes (addr + 1) bs

/-- Read and concatenate `n` Solana `SolBytes` slice descriptors `(ptr: u64, len: u64)` at `valsPtr`. -/
def SvmState.readSliceVec (s : SvmState) (valsPtr : UInt64) : Nat → List UInt8
  | 0 => []
  | k + 1 =>
    let ptr := s.readU64 valsPtr
    let len := s.readU64 (valsPtr + 8)
    s.readBytes ptr len.toNat ++ s.readSliceVec (valsPtr + 16) k

theorem SvmState.readBytes_eq_memReadBytes (s : SvmState) : ∀ (n : Nat) (addr : UInt64),
    s.readBytes addr n = memReadBytes s.mem addr n
  | 0, _ => rfl
  | k + 1, addr => congrArg (s.mem addr :: ·) (readBytes_eq_memReadBytes s k (addr + 1))

/-- Tail-recursive `SvmState.readBytes`: accumulate in reverse, reverse once. -/
def SvmState.readBytesTR (s : SvmState) (addr : UInt64) (n : Nat) : List UInt8 :=
  memReadBytesTR s.mem addr n

@[csimp] theorem SvmState.readBytes_eq_TR : @SvmState.readBytes = @SvmState.readBytesTR := by
  funext s addr n
  rw [readBytesTR, ← memReadBytes_eq_TR, readBytes_eq_memReadBytes]

/-- `(s.readSliceVec valsPtr n).reverse ++ acc` in constant stack, pushing every slice byte onto `acc`. -/
def SvmState.readSliceVecRev (s : SvmState) : UInt64 → Nat → List UInt8 → List UInt8
  | _, 0, acc => acc
  | valsPtr, k + 1, acc =>
    s.readSliceVecRev (valsPtr + 16) k
      (memReadBytesRev s.mem (s.readU64 valsPtr) (s.readU64 (valsPtr + 8)).toNat acc)

theorem SvmState.readSliceVecRev_eq (s : SvmState) : ∀ (n : Nat) (valsPtr : UInt64) (acc : List UInt8),
    s.readSliceVecRev valsPtr n acc = (s.readSliceVec valsPtr n).reverse ++ acc
  | 0, _, _ => rfl
  | k + 1, valsPtr, acc => by
    rw [readSliceVecRev, readSliceVecRev_eq s k, memReadBytesRev_eq, readSliceVec, readBytes_eq_memReadBytes,
      List.reverse_append, List.append_assoc]

/-- Tail-recursive `SvmState.readSliceVec`: accumulate in reverse, reverse once. -/
def SvmState.readSliceVecTR (s : SvmState) (valsPtr : UInt64) (n : Nat) : List UInt8 :=
  (s.readSliceVecRev valsPtr n []).reverse

@[csimp] theorem SvmState.readSliceVec_eq_TR : @SvmState.readSliceVec = @SvmState.readSliceVecTR := by
  funext s valsPtr n
  rw [readSliceVecTR, readSliceVecRev_eq, List.append_nil, List.reverse_reverse]

theorem SvmState.writeBytes_mem_outside (s : SvmState) (addr : UInt64) (bs : List UInt8) (x : UInt64)
    (hnoWrap : addr.toNat + bs.length ≤ 2 ^ 64)
    (hout : x.toNat < addr.toNat ∨ addr.toNat + bs.length ≤ x.toNat) :
    (s.writeBytes addr bs).mem x = s.mem x := by
  induction bs generalizing s addr with
  | nil => rfl
  | cons b rest ih =>
    simp only [SvmState.writeBytes, List.length_cons] at hnoWrap hout ⊢
    have hltMax : addr.toNat + 1 < 2 ^ 64 ∨ addr.toNat + 1 = 2 ^ 64 := by omega
    have hneq : x ≠ addr := by
      intro h; subst h; omega
    have hbeq : (x == addr) = false := beq_false_of_ne hneq
    cases rest with
    | nil =>
      simp [SvmState.writeBytes, SvmState.writeU8, hneq]
    | cons b2 rest2 =>
      have h1 : (addr + 1).toNat = addr.toNat + 1 := by
        rw [UInt64.toNat_add]
        have : (1 : UInt64).toNat = 1 := rfl
        rw [this, Nat.mod_eq_of_lt (by simp at hnoWrap; omega)]
      have hnoWrap' : (addr + 1).toNat + (b2 :: rest2).length ≤ 2 ^ 64 := by
        rw [h1]; simp at hnoWrap ⊢; omega
      have hout' : x.toNat < (addr + 1).toNat ∨ (addr + 1).toNat + (b2 :: rest2).length ≤ x.toNat := by
        rw [h1]; simp at hout ⊢; omega
      rw [ih (s.writeU8 addr b) (addr + 1) hnoWrap' hout']
      simp [SvmState.writeU8, hneq]

theorem SvmState.readBytes_writeBytes_same (s : SvmState) (addr : UInt64) (bs : List UInt8)
    (hnoWrap : addr.toNat + bs.length ≤ 2 ^ 64) :
    (s.writeBytes addr bs).readBytes addr bs.length = bs := by
  induction bs generalizing s addr with
  | nil => rfl
  | cons b rest ih =>
    simp only [SvmState.writeBytes, SvmState.readBytes, List.length_cons] at hnoWrap ⊢
    cases rest with
    | nil =>
      simp [SvmState.writeBytes, SvmState.readBytes, SvmState.readU8, SvmState.writeU8]
    | cons b2 rest2 =>
      have h1 : (addr + 1).toNat = addr.toNat + 1 := by
        rw [UInt64.toNat_add]
        have : (1 : UInt64).toNat = 1 := rfl
        rw [this, Nat.mod_eq_of_lt (by simp at hnoWrap; omega)]
      have hnoWrap' : (addr + 1).toNat + (b2 :: rest2).length ≤ 2 ^ 64 := by
        rw [h1]; simp at hnoWrap ⊢; omega
      have hhead : ((s.writeU8 addr b).writeBytes (addr + 1) (b2 :: rest2)).readU8 addr = b := by
        unfold SvmState.readU8
        rw [SvmState.writeBytes_mem_outside (s.writeU8 addr b) (addr + 1) (b2 :: rest2) addr hnoWrap'
              (Or.inl (by rw [h1]; omega))]
        simp [SvmState.writeU8]
      rw [hhead, ih (s.writeU8 addr b) (addr + 1) hnoWrap']

/-- Compute byte-exact FIPS 180-4 SHA-256 over `valsLen` `(ptr, len)` slice descriptors at `valsPtr`,
    writing all 32 digest bytes into `resultPtr`, via `sol_sha256`.
    Aborts with `.err Err.invalidArgument s` (matching Agave `SyscallHash::rust` /
    `translate_slice::<VmSlice<u8>>`) on null `resultPtr`, null or misaligned
    (`valsPtr.toNat % 8 != 0`) `valsPtr` with `valsLen > 0`, or `valsLen > 20000`
    (Agave `HASH_BYTES_MAX_SLICES`). -/
@[noinline] def sysSha256 (valsPtr valsLen resultPtr : UInt64) (s : SvmState) : SvmStep UInt64 :=
  if resultPtr == 0 || (valsLen != 0 && (valsPtr == 0 || valsPtr.toNat % 8 != 0)) || valsLen > 20000 then
    .err Err.invalidArgument s
  else
    let msg := s.readSliceVec valsPtr valsLen.toNat
    let digest := Sha256.hash msg
    .ok 0 (s.writeBytes resultPtr digest)

/-- **THEOREM (`sysSha256_spec` — Abort-on-Invalid-Args, Exact 32-Byte FIPS 180-4 Digest & Frame)**:
    1. Invalid arguments (`resultPtr = 0`, `valsLen ≠ 0 ∧ (valsPtr = 0 ∨ valsPtr.toNat % 8 ≠ 0)`,
       or `valsLen > 20000`) abort with `.err Err.invalidArgument s` without mutating memory.
    2. For valid non-wrapping `resultPtr`, 8-byte aligned non-null `valsPtr` (when `valsLen ≠ 0`),
       and `valsLen ≤ 20000`, `sysSha256` returns `.ok 0 s'`
       where `s'.readBytes resultPtr 32 = Sha256.hash (s.readSliceVec valsPtr valsLen.toNat)`
       and every byte outside `[resultPtr, resultPtr + 32)` is preserved unchanged! -/
theorem sysSha256_spec (valsPtr valsLen resultPtr : UInt64) (s : SvmState) :
    ((resultPtr = 0 ∨ (valsLen ≠ 0 ∧ (valsPtr = 0 ∨ valsPtr.toNat % 8 ≠ 0)) ∨ valsLen > 20000) →
      sysSha256 valsPtr valsLen resultPtr s = .err Err.invalidArgument s) ∧
    (resultPtr ≠ 0 → (valsLen = 0 ∨ (valsPtr ≠ 0 ∧ valsPtr.toNat % 8 = 0)) → valsLen ≤ 20000 →
      resultPtr.toNat + 32 ≤ 2 ^ 64 →
      ∃ s', sysSha256 valsPtr valsLen resultPtr s = .ok 0 s' ∧
        s'.readBytes resultPtr 32 = Sha256.hash (s.readSliceVec valsPtr valsLen.toNat) ∧
        ∀ x : UInt64, (x.toNat < resultPtr.toNat ∨ resultPtr.toNat + 32 ≤ x.toNat) →
          s'.mem x = s.mem x) := by
  constructor
  · intro hBad
    unfold sysSha256
    have hcond : (resultPtr == 0 || (valsLen != 0 && (valsPtr == 0 || valsPtr.toNat % 8 != 0)) ||
        valsLen > 20000) = true := by
      rcases hBad with rfl | ⟨hv, hp⟩ | hgt
      · simp
      · have h1 : (valsLen != 0) = true := bne_iff_ne.mpr hv
        rcases hp with rfl | hmod
        · simp [h1]
        · simp [h1, bne_iff_ne.mpr hmod]
      · simp [decide_eq_true hgt]
    simp [hcond]
  · intro hres hvp hlen hnoWrap
    have hcond : (resultPtr == 0 || (valsLen != 0 && (valsPtr == 0 || valsPtr.toNat % 8 != 0)) ||
        valsLen > 20000) = false := by
      have h1 : (resultPtr == 0) = false := beq_false_of_ne hres
      have h2 : (valsLen != 0 && (valsPtr == 0 || valsPtr.toNat % 8 != 0)) = false := by
        rcases hvp with hv0 | ⟨hpn, hmod⟩
        · subst hv0; rfl
        · simp [beq_false_of_ne hpn, hmod]
      have h3 : decide (valsLen > 20000) = false :=
        decide_eq_false (UInt64.not_lt.mpr hlen)
      simp [h1, h2, h3]
    unfold sysSha256
    rw [hcond]; simp only [Bool.false_eq_true, ↓reduceIte]
    refine ⟨_, rfl, ?_, ?_⟩
    · have hlen32 : (Sha256.hash (s.readSliceVec valsPtr valsLen.toNat)).length = 32 :=
        Sha256.hash_length _
      have hnw : resultPtr.toNat + (Sha256.hash (s.readSliceVec valsPtr valsLen.toNat)).length ≤ 2 ^ 64 := by
        rw [hlen32]; exact hnoWrap
      have hrb := SvmState.readBytes_writeBytes_same s resultPtr
        (Sha256.hash (s.readSliceVec valsPtr valsLen.toNat)) hnw
      rwa [hlen32] at hrb
    · intro x hout
      have hlen32 : (Sha256.hash (s.readSliceVec valsPtr valsLen.toNat)).length = 32 :=
        Sha256.hash_length _
      exact SvmState.writeBytes_mem_outside s resultPtr _ x
        (by rw [hlen32]; exact hnoWrap) (by rw [hlen32]; exact hout)

set_option maxRecDepth 20000 in
/-- **THEOREM (`sysSha256_multislice_and_distinct_same_ptr`)**:
    Closes Issue #3 directly:
    1. Hashing multi-slice `["ab", "c"]` through `sysSha256` produces all 32 bytes of NIST `SHA-256("abc")`.
    2. Hashing two DIFFERENT byte payloads stored at the EXACT SAME pointer address produces
       DIFFERENT 32-byte digests (no pointer-only collision, and bytes `8..32` are written!). -/
theorem sysSha256_multislice_and_distinct_same_ptr :
    let descPtr : UInt64 := 0x200000100
    let dataA   : UInt64 := 0x200000200
    let dataB   : UInt64 := 0x200000210
    let outPtr  : UInt64 := 0x200000300
    -- State 1: two slices ["ab", "c"]
    let s1 : SvmState :=
      ((((((SvmState.empty.writeBytes dataA [0x61, 0x62]).writeBytes dataB [0x63]).writeU64
        descPtr dataA).writeU64 (descPtr + 8) 2).writeU64 (descPtr + 16) dataB).writeU64 (descPtr + 24) 1)
    -- State 2: same slice pointer `dataA`, different bytes ["ab", "d"]!
    let s2 : SvmState := s1.writeU8 dataB 0x64
    (match sysSha256 descPtr 2 outPtr s1 with
     | .ok 0 s1' =>
       s1'.readBytes outPtr 32 ==
         [0xba, 0x78, 0x16, 0xbf, 0x8f, 0x01, 0xcf, 0xea,
          0x41, 0x41, 0x40, 0xde, 0x5d, 0xae, 0x22, 0x23,
          0xb0, 0x03, 0x61, 0xa3, 0x96, 0x17, 0x7a, 0x9c,
          0xb4, 0x10, 0xff, 0x61, 0xf2, 0x00, 0x15, 0xad]
     | _ => false) = true ∧
    (match sysSha256 descPtr 2 outPtr s1, sysSha256 descPtr 2 outPtr s2 with
     | .ok 0 s1', .ok 0 s2' =>
       (s1'.readBytes outPtr 32 != s2'.readBytes outPtr 32) &&
       (s1'.readU8 (outPtr + 31) == 0xad)
     | _, _ => false) = true := by
  exact ⟨rfl, rfl⟩

/-- Compute byte-exact Original Keccak-256 (pad `0x01`, final `|= 0x80`, rate `136`) over
    `valsLen` `(ptr, len)` slice descriptors at `valsPtr`, writing all 32 digest bytes into
    `resultPtr`, via `sol_keccak256`.
    Aborts with `.err Err.invalidArgument s` (matching Agave `SyscallHash::rust` /
    `translate_slice::<VmSlice<u8>>`) on null `resultPtr`, null or misaligned
    (`valsPtr.toNat % 8 != 0`) `valsPtr` with `valsLen > 0`, or `valsLen > 20000`
    (Agave `HASH_BYTES_MAX_SLICES`). -/
@[noinline] def sysKeccak256 (valsPtr valsLen resultPtr : UInt64) (s : SvmState) : SvmStep UInt64 :=
  if resultPtr == 0 || (valsLen != 0 && (valsPtr == 0 || valsPtr.toNat % 8 != 0)) || valsLen > 20000 then
    .err Err.invalidArgument s
  else
    let msg := s.readSliceVec valsPtr valsLen.toNat
    let digest := Keccak256.hash msg
    .ok 0 (s.writeBytes resultPtr digest)

/-- **THEOREM (`sysKeccak256_spec` — Abort-on-Invalid-Args, Exact 32-Byte Keccak-256 Digest & Frame)**:
    1. Invalid arguments (`resultPtr = 0`, `valsLen ≠ 0 ∧ (valsPtr = 0 ∨ valsPtr.toNat % 8 ≠ 0)`,
       or `valsLen > 20000`) abort with `.err Err.invalidArgument s` without mutating memory.
    2. For valid non-wrapping `resultPtr`, 8-byte aligned non-null `valsPtr` (when `valsLen ≠ 0`),
       and `valsLen ≤ 20000`, `sysKeccak256` returns `.ok 0 s'`
       where `s'.readBytes resultPtr 32 = Keccak256.hash (s.readSliceVec valsPtr valsLen.toNat)`
       and every byte outside `[resultPtr, resultPtr + 32)` is preserved unchanged. -/
theorem sysKeccak256_spec (valsPtr valsLen resultPtr : UInt64) (s : SvmState) :
    ((resultPtr = 0 ∨ (valsLen ≠ 0 ∧ (valsPtr = 0 ∨ valsPtr.toNat % 8 ≠ 0)) ∨ valsLen > 20000) →
      sysKeccak256 valsPtr valsLen resultPtr s = .err Err.invalidArgument s) ∧
    (resultPtr ≠ 0 → (valsLen = 0 ∨ (valsPtr ≠ 0 ∧ valsPtr.toNat % 8 = 0)) → valsLen ≤ 20000 →
      resultPtr.toNat + 32 ≤ 2 ^ 64 →
      ∃ s', sysKeccak256 valsPtr valsLen resultPtr s = .ok 0 s' ∧
        s'.readBytes resultPtr 32 = Keccak256.hash (s.readSliceVec valsPtr valsLen.toNat) ∧
        ∀ x : UInt64, (x.toNat < resultPtr.toNat ∨ resultPtr.toNat + 32 ≤ x.toNat) →
          s'.mem x = s.mem x) := by
  constructor
  · intro hBad
    unfold sysKeccak256
    have hcond : (resultPtr == 0 || (valsLen != 0 && (valsPtr == 0 || valsPtr.toNat % 8 != 0)) ||
        valsLen > 20000) = true := by
      rcases hBad with rfl | ⟨hv, hp⟩ | hgt
      · simp
      · have h1 : (valsLen != 0) = true := bne_iff_ne.mpr hv
        rcases hp with rfl | hmod
        · simp [h1]
        · simp [h1, bne_iff_ne.mpr hmod]
      · simp [decide_eq_true hgt]
    simp [hcond]
  · intro hres hvp hlen hnoWrap
    have hcond : (resultPtr == 0 || (valsLen != 0 && (valsPtr == 0 || valsPtr.toNat % 8 != 0)) ||
        valsLen > 20000) = false := by
      have h1 : (resultPtr == 0) = false := beq_false_of_ne hres
      have h2 : (valsLen != 0 && (valsPtr == 0 || valsPtr.toNat % 8 != 0)) = false := by
        rcases hvp with hv0 | ⟨hpn, hmod⟩
        · subst hv0; rfl
        · simp [beq_false_of_ne hpn, hmod]
      have h3 : decide (valsLen > 20000) = false :=
        decide_eq_false (UInt64.not_lt.mpr hlen)
      simp [h1, h2, h3]
    unfold sysKeccak256
    rw [hcond]; simp only [Bool.false_eq_true, ↓reduceIte]
    refine ⟨_, rfl, ?_, ?_⟩
    · have hlen32 : (Keccak256.hash (s.readSliceVec valsPtr valsLen.toNat)).length = 32 :=
        Keccak256.hash_length _
      have hnw : resultPtr.toNat + (Keccak256.hash (s.readSliceVec valsPtr valsLen.toNat)).length ≤ 2 ^ 64 := by
        rw [hlen32]; exact hnoWrap
      have hrb := SvmState.readBytes_writeBytes_same s resultPtr
        (Keccak256.hash (s.readSliceVec valsPtr valsLen.toNat)) hnw
      rwa [hlen32] at hrb
    · intro x hout
      have hlen32 : (Keccak256.hash (s.readSliceVec valsPtr valsLen.toNat)).length = 32 :=
        Keccak256.hash_length _
      exact SvmState.writeBytes_mem_outside s resultPtr _ x
        (by rw [hlen32]; exact hnoWrap) (by rw [hlen32]; exact hout)

/-- **THEOREM (`sysKeccak256_multislice_and_distinct_same_ptr`)**:
    1. Hashing multi-slice `["ab", "c"]` through `sysKeccak256` produces all 32 bytes of
       Original `Keccak-256("abc")`.
    2. Hashing two different byte payloads stored at the exact same pointer address produces
       distinct 32-byte digests with all 32 bytes written. -/
theorem sysKeccak256_multislice_and_distinct_same_ptr :
    let descPtr : UInt64 := 0x200000100
    let dataA   : UInt64 := 0x200000200
    let dataB   : UInt64 := 0x200000210
    let outPtr  : UInt64 := 0x200000300
    -- State 1: two slices ["ab", "c"]
    let s1 : SvmState :=
      ((((((SvmState.empty.writeBytes dataA [0x61, 0x62]).writeBytes dataB [0x63]).writeU64
        descPtr dataA).writeU64 (descPtr + 8) 2).writeU64 (descPtr + 16) dataB).writeU64 (descPtr + 24) 1)
    -- State 2: same slice pointer `dataA`, different bytes ["ab", "d"]
    let s2 : SvmState := s1.writeU8 dataB 0x64
    (match sysKeccak256 descPtr 2 outPtr s1 with
     | .ok 0 s1' =>
       s1'.readBytes outPtr 32 ==
         [0x4e, 0x03, 0x65, 0x7a, 0xea, 0x45, 0xa9, 0x4f,
          0xc7, 0xd4, 0x7b, 0xa8, 0x26, 0xc8, 0xd6, 0x67,
          0xc0, 0xd1, 0xe6, 0xe3, 0x3a, 0x64, 0xa0, 0x36,
          0xec, 0x44, 0xf5, 0x8f, 0xa1, 0x2d, 0x6c, 0x45]
     | _ => false) = true ∧
    (match sysKeccak256 descPtr 2 outPtr s1, sysKeccak256 descPtr 2 outPtr s2 with
     | .ok 0 s1', .ok 0 s2' =>
       (s1'.readBytes outPtr 32 != s2'.readBytes outPtr 32) &&
       (s1'.readU8 (outPtr + 31) == 0x45)
     | _, _ => false) = true := by
  exact ⟨rfl, rfl⟩

/-- Compute byte-exact BLAKE3-256 over `valsLen` `(ptr, len)` slice descriptors at `valsPtr`,
    writing all 32 digest bytes into `resultPtr`, via `sol_blake3`.
    Aborts with `.err Err.invalidArgument s` (matching Agave `SyscallHash::<Blake3Hasher>` /
    `translate_slice::<VmSlice<u8>>`) on null `resultPtr`, null or misaligned
    (`valsPtr.toNat % 8 != 0`) `valsPtr` with `valsLen > 0`, or `valsLen > 20000`
    (Agave `HASH_BYTES_MAX_SLICES`). -/
@[noinline] def sysBlake3 (valsPtr valsLen resultPtr : UInt64) (s : SvmState) : SvmStep UInt64 :=
  if resultPtr == 0 || (valsLen != 0 && (valsPtr == 0 || valsPtr.toNat % 8 != 0)) || valsLen > 20000 then
    .err Err.invalidArgument s
  else
    let msg := s.readSliceVec valsPtr valsLen.toNat
    let digest := Blake3.hash msg
    .ok 0 (s.writeBytes resultPtr digest)

/-- **THEOREM (`sysBlake3_spec` — Abort-on-Invalid-Args, Exact 32-Byte BLAKE3 Digest & Frame)**:
    1. Invalid arguments (`resultPtr = 0`, `valsLen ≠ 0 ∧ (valsPtr = 0 ∨ valsPtr.toNat % 8 ≠ 0)`,
       or `valsLen > 20000`) abort with `.err Err.invalidArgument s` without mutating memory.
    2. For valid non-wrapping `resultPtr`, 8-byte aligned non-null `valsPtr` (when `valsLen ≠ 0`),
       and `valsLen ≤ 20000`, `sysBlake3` returns `.ok 0 s'`
       where `s'.readBytes resultPtr 32 = Blake3.hash (s.readSliceVec valsPtr valsLen.toNat)`
       and every byte outside `[resultPtr, resultPtr + 32)` is preserved unchanged. -/
theorem sysBlake3_spec (valsPtr valsLen resultPtr : UInt64) (s : SvmState) :
    ((resultPtr = 0 ∨ (valsLen ≠ 0 ∧ (valsPtr = 0 ∨ valsPtr.toNat % 8 ≠ 0)) ∨ valsLen > 20000) →
      sysBlake3 valsPtr valsLen resultPtr s = .err Err.invalidArgument s) ∧
    (resultPtr ≠ 0 → (valsLen = 0 ∨ (valsPtr ≠ 0 ∧ valsPtr.toNat % 8 = 0)) → valsLen ≤ 20000 →
      resultPtr.toNat + 32 ≤ 2 ^ 64 →
      ∃ s', sysBlake3 valsPtr valsLen resultPtr s = .ok 0 s' ∧
        s'.readBytes resultPtr 32 = Blake3.hash (s.readSliceVec valsPtr valsLen.toNat) ∧
        ∀ x : UInt64, (x.toNat < resultPtr.toNat ∨ resultPtr.toNat + 32 ≤ x.toNat) →
          s'.mem x = s.mem x) := by
  constructor
  · intro hBad
    unfold sysBlake3
    have hcond : (resultPtr == 0 || (valsLen != 0 && (valsPtr == 0 || valsPtr.toNat % 8 != 0)) ||
        valsLen > 20000) = true := by
      rcases hBad with rfl | ⟨hv, hp⟩ | hgt
      · simp
      · have h1 : (valsLen != 0) = true := bne_iff_ne.mpr hv
        rcases hp with rfl | hmod
        · simp [h1]
        · simp [h1, bne_iff_ne.mpr hmod]
      · simp [decide_eq_true hgt]
    simp [hcond]
  · intro hres hvp hlen hnoWrap
    have hcond : (resultPtr == 0 || (valsLen != 0 && (valsPtr == 0 || valsPtr.toNat % 8 != 0)) ||
        valsLen > 20000) = false := by
      have h1 : (resultPtr == 0) = false := beq_false_of_ne hres
      have h2 : (valsLen != 0 && (valsPtr == 0 || valsPtr.toNat % 8 != 0)) = false := by
        rcases hvp with hv0 | ⟨hpn, hmod⟩
        · subst hv0; rfl
        · simp [beq_false_of_ne hpn, hmod]
      have h3 : decide (valsLen > 20000) = false :=
        decide_eq_false (UInt64.not_lt.mpr hlen)
      simp [h1, h2, h3]
    unfold sysBlake3
    rw [hcond]; simp only [Bool.false_eq_true, ↓reduceIte]
    refine ⟨_, rfl, ?_, ?_⟩
    · have hlen32 : (Blake3.hash (s.readSliceVec valsPtr valsLen.toNat)).length = 32 :=
        Blake3.hash_length _
      have hnw : resultPtr.toNat + (Blake3.hash (s.readSliceVec valsPtr valsLen.toNat)).length ≤ 2 ^ 64 := by
        rw [hlen32]; exact hnoWrap
      have hrb := SvmState.readBytes_writeBytes_same s resultPtr
        (Blake3.hash (s.readSliceVec valsPtr valsLen.toNat)) hnw
      rwa [hlen32] at hrb
    · intro x hout
      have hlen32 : (Blake3.hash (s.readSliceVec valsPtr valsLen.toNat)).length = 32 :=
        Blake3.hash_length _
      exact SvmState.writeBytes_mem_outside s resultPtr _ x
        (by rw [hlen32]; exact hnoWrap) (by rw [hlen32]; exact hout)

/-- **THEOREM (`sysBlake3_multislice_and_distinct_same_ptr`)**:
    1. Hashing multi-slice `["ab", "c"]` through `sysBlake3` produces all 32 bytes of `BLAKE3("abc")`.
    2. Hashing two different byte payloads stored at the exact same pointer address produces
       distinct 32-byte digests with all 32 bytes written. -/
theorem sysBlake3_multislice_and_distinct_same_ptr :
    let descPtr : UInt64 := 0x200000100
    let dataA   : UInt64 := 0x200000200
    let dataB   : UInt64 := 0x200000210
    let outPtr  : UInt64 := 0x200000300
    let s1 : SvmState :=
      ((((((SvmState.empty.writeBytes dataA [0x61, 0x62]).writeBytes dataB [0x63]).writeU64
        descPtr dataA).writeU64 (descPtr + 8) 2).writeU64 (descPtr + 16) dataB).writeU64 (descPtr + 24) 1)
    let s2 : SvmState := s1.writeU8 dataB 0x64
    (match sysBlake3 descPtr 2 outPtr s1 with
     | .ok 0 s1' =>
       s1'.readBytes outPtr 32 ==
         [0x64, 0x37, 0xb3, 0xac, 0x38, 0x46, 0x51, 0x33,
          0xff, 0xb6, 0x3b, 0x75, 0x27, 0x3a, 0x8d, 0xb5,
          0x48, 0xc5, 0x58, 0x46, 0x5d, 0x79, 0xdb, 0x03,
          0xfd, 0x35, 0x9c, 0x6c, 0xd5, 0xbd, 0x9d, 0x85]
     | _ => false) = true ∧
    (match sysBlake3 descPtr 2 outPtr s1, sysBlake3 descPtr 2 outPtr s2 with
     | .ok 0 s1', .ok 0 s2' =>
       (s1'.readBytes outPtr 32 != s2'.readBytes outPtr 32) &&
       (s1'.readU8 (outPtr + 31) == 0x85)
     | _, _ => false) = true := by
  exact ⟨rfl, rfl⟩

/-- Secp256k1 ECDSA public-key recovery via `sol_secp256k1_recover(hashPtr, recoveryId, sigPtr, resultPtr)`.
    Matches Agave `SyscallSecp256k1Recover`:
    - Aborts with `.err Err.invalidArgument s` on null `resultPtr`, `hashPtr`, or `sigPtr`.
    - Returns `.ok 2 s` (`Secp256k1RecoverError::InvalidRecoveryId`) without mutating memory
      when `recoveryId > 3`.
    - Reads 32-byte `hash` and 64-byte `signature` (`r || s`), invokes `s.secp256k1RecoverHandler`:
      - On `.ok pk` with `pk.size == 64`, writes 64-byte uncompressed `X || Y` into `resultPtr`
        and returns `.ok 0 s'`.
      - On `.error code` (normalized to `1 | 2 | 3`, defaulting to `3` = `InvalidSignature`),
        returns `.ok code s` without mutating memory. -/
@[noinline] def sysSecp256k1Recover (hashPtr recoveryId sigPtr resultPtr : UInt64)
    (s : SvmState) : SvmStep UInt64 :=
  if resultPtr == 0 || hashPtr == 0 || sigPtr == 0 then
    .err Err.invalidArgument s
  else if recoveryId > 3 then
    .ok 2 s
  else
    let hashBytes := ByteArray.mk (s.readBytes hashPtr 32).toArray
    let sigBytes  := ByteArray.mk (s.readBytes sigPtr 64).toArray
    match s.secp256k1RecoverHandler hashBytes recoveryId sigBytes with
    | .ok pk =>
      if pk.size == 64 then
        .ok 0 (s.writeBytes resultPtr pk.data.toList)
      else
        .ok 3 s
    | .error code =>
      if code == 1 || code == 2 || code == 3 then
        .ok code s
      else
        .ok 3 s

/-- **THEOREM (`sysSecp256k1Recover_spec` — Null Safety, RecoveryId Bound, Exact 64B Write & Frame)**:
    1. Null `resultPtr`, `hashPtr`, or `sigPtr` aborts with `.err Err.invalidArgument s`.
    2. With non-null pointers and `recoveryId > 3`, returns `.ok 2 s` without mutating memory.
    3. With non-null pointers and `recoveryId ≤ 3`:
       - If `s.secp256k1RecoverHandler hashBytes recoveryId sigBytes = .ok pk` with `pk.size = 64`
         and `resultPtr.toNat + 64 ≤ 2 ^ 64`, returns `.ok 0 s'` where
         `s'.readBytes resultPtr 64 = pk.data.toList` and every byte outside `[resultPtr, resultPtr + 64)`
         is preserved unchanged.
       - If `s.secp256k1RecoverHandler hashBytes recoveryId sigBytes = .error code`, returns
         `.ok (if code == 1 || code == 2 || code == 3 then code else 3) s` without mutating memory. -/
theorem sysSecp256k1Recover_spec (hashPtr recoveryId sigPtr resultPtr : UInt64) (s : SvmState) :
    ((resultPtr = 0 ∨ hashPtr = 0 ∨ sigPtr = 0) →
      sysSecp256k1Recover hashPtr recoveryId sigPtr resultPtr s = .err Err.invalidArgument s) ∧
    (resultPtr ≠ 0 → hashPtr ≠ 0 → sigPtr ≠ 0 → recoveryId > 3 →
      sysSecp256k1Recover hashPtr recoveryId sigPtr resultPtr s = .ok 2 s) ∧
    (resultPtr ≠ 0 → hashPtr ≠ 0 → sigPtr ≠ 0 → recoveryId ≤ 3 →
      let hashBytes := ByteArray.mk (s.readBytes hashPtr 32).toArray
      let sigBytes  := ByteArray.mk (s.readBytes sigPtr 64).toArray
      (∀ pk, s.secp256k1RecoverHandler hashBytes recoveryId sigBytes = .ok pk → pk.size = 64 →
        resultPtr.toNat + 64 ≤ 2 ^ 64 →
        ∃ s', sysSecp256k1Recover hashPtr recoveryId sigPtr resultPtr s = .ok 0 s' ∧
          s'.readBytes resultPtr 64 = pk.data.toList ∧
          ∀ x : UInt64, (x.toNat < resultPtr.toNat ∨ resultPtr.toNat + 64 ≤ x.toNat) →
            s'.mem x = s.mem x) ∧
      (∀ code, s.secp256k1RecoverHandler hashBytes recoveryId sigBytes = .error code →
        sysSecp256k1Recover hashPtr recoveryId sigPtr resultPtr s =
          .ok (if code == 1 || code == 2 || code == 3 then code else 3) s)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro hBad
    unfold sysSecp256k1Recover
    rcases hBad with rfl | rfl | rfl <;> simp
  · intro hres hh hs hgt
    have hcond : (resultPtr == 0 || hashPtr == 0 || sigPtr == 0) = false := by
      simp [beq_false_of_ne hres, beq_false_of_ne hh, beq_false_of_ne hs]
    unfold sysSecp256k1Recover
    rw [hcond]; simp [hgt]
  · intro hres hh hs hle
    have hcond : (resultPtr == 0 || hashPtr == 0 || sigPtr == 0) = false := by
      simp [beq_false_of_ne hres, beq_false_of_ne hh, beq_false_of_ne hs]
    have hnotGt : ¬ (recoveryId > 3) := UInt64.not_lt.mpr hle
    dsimp only
    constructor
    · intro pk hpk hsz hnw
      unfold sysSecp256k1Recover
      rw [hcond]; simp only [Bool.false_eq_true, ↓reduceIte, hnotGt]
      rw [hpk]; dsimp only
      have hszB : (pk.size == 64) = true := beq_iff_eq.mpr hsz
      rw [hszB]; simp only [↓reduceIte]
      have hlen64 : pk.data.toList.length = 64 := by
        rw [Array.length_toList]; exact hsz
      refine ⟨_, rfl, ?_, ?_⟩
      · have hrb := SvmState.readBytes_writeBytes_same s resultPtr pk.data.toList
          (by rw [hlen64]; exact hnw)
        rwa [hlen64] at hrb
      · intro x hout
        exact SvmState.writeBytes_mem_outside s resultPtr pk.data.toList x
          (by rw [hlen64]; exact hnw) (by rw [hlen64]; exact hout)
    · intro code herr
      unfold sysSecp256k1Recover
      rw [hcond]; simp only [Bool.false_eq_true, ↓reduceIte, hnotGt]
      rw [herr]; dsimp only
      split <;> rfl

/-- Read the Solana Clock sysvar (40 bytes: `slot`, `epoch_start_timestamp`, `epoch`,
    `leader_schedule_epoch`, `unix_timestamp`) into `outPtr` via `sol_get_clock_sysvar`.
    Returns `.ok 1 s` without mutating memory when `outPtr == 0`; aborts with
    `.err Err.invalidArgument s` when `outPtr` lies in the input region
    (`outPtr.toNat ≥ ACC_MEM_LO.toNat`) or is not 8-byte aligned (`outPtr.toNat % 8 != 0`). -/
@[noinline] def sysGetClock (outPtr : UInt64) (s : SvmState) : SvmStep UInt64 :=
  if outPtr == 0 then
    .ok 1 s
  else if outPtr.toNat ≥ ACC_MEM_LO.toNat || outPtr.toNat % 8 != 0 then
    .err Err.invalidArgument s
  else
    let s1 := s.writeU64 outPtr        s.slot
    let s2 := s1.writeU64 (outPtr + 8)  s.epochStartTimestamp
    let s3 := s2.writeU64 (outPtr + 16) s.epoch
    let s4 := s3.writeU64 (outPtr + 24) s.leaderScheduleEpoch
    let s5 := s4.writeU64 (outPtr + 32) s.unixTimestamp
    .ok 0 s5

/-- Aborts with `.err Err.invalidArgument s` when `outPtr` lies in the input region
    (`outPtr.toNat ≥ ACC_MEM_LO.toNat`) or is misaligned (`outPtr.toNat % 8 ≠ 0`). -/
theorem sysGetClock_abort (outPtr : UInt64) (s : SvmState)
    (hBad : outPtr.toNat ≥ ACC_MEM_LO.toNat ∨ outPtr.toNat % 8 ≠ 0) :
    sysGetClock outPtr s = .err Err.invalidArgument s := by
  have hAcc : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have hne : outPtr ≠ 0 := by
    intro h0; subst h0; simp [hAcc] at hBad
  have hbeq : (outPtr == 0) = false := beq_false_of_ne hne
  have hcond : (decide (outPtr.toNat ≥ ACC_MEM_LO.toNat) || (outPtr.toNat % 8 != 0)) = true := by
    rcases hBad with hge | hmod
    · simp [decide_eq_true hge]
    · simp [bne_iff_ne.mpr hmod]
  unfold sysGetClock
  simp [hbeq, hcond]

/-- **THEOREM (`sysGetClock` Null-Pointer Safety & Full 40-Byte Spec)**:
    1. `sysGetClock 0 s = .ok 1 s` (returns error without mutating memory).
    2. For valid non-input-region, 8-byte aligned `outPtr ≠ 0`, `sysGetClock outPtr s` returns `.ok 0 s'`
       writing ALL 5 `Clock` fields (`slot`, `epochStartTimestamp`, `epoch`,
       `leaderScheduleEpoch`, `unixTimestamp`) at offsets `0, 8, 16, 24, 32`. -/
theorem sysGetClock_spec (outPtr : UInt64) (s : SvmState) :
    (outPtr = 0 → sysGetClock outPtr s = .ok 1 s) ∧
    (outPtr ≠ 0 → outPtr.toNat < ACC_MEM_LO.toNat → outPtr.toNat % 8 = 0 →
      ∃ s', sysGetClock outPtr s = .ok 0 s' ∧
        s'.readU64 outPtr = s.slot ∧
        s'.readU64 (outPtr + 8) = s.epochStartTimestamp ∧
        s'.readU64 (outPtr + 16) = s.epoch ∧
        s'.readU64 (outPtr + 24) = s.leaderScheduleEpoch ∧
        s'.readU64 (outPtr + 32) = s.unixTimestamp) := by
  constructor
  · intro h0; subst h0; rfl
  · intro hne hAcc hAlign
    have hbeq : (outPtr == 0) = false := beq_false_of_ne hne
    have hcond : (decide (outPtr.toNat ≥ ACC_MEM_LO.toNat) || (outPtr.toNat % 8 != 0)) = false := by
      have h1 : decide (outPtr.toNat ≥ ACC_MEM_LO.toNat) = false :=
        decide_eq_false (Nat.not_le.mpr hAcc)
      simp [h1, hAlign]
    unfold sysGetClock; rw [hbeq]; simp only [Bool.false_eq_true, ↓reduceIte, hcond]
    have hleNat : outPtr.toNat ≤ 2 ^ 64 - 41 := by
      have hAccVal : ACC_MEM_LO.toNat = 0x400000000 := rfl
      omega
    have hOffLe : ∀ c : UInt64, c.toNat ≤ 32 → outPtr + c ≤ 0xFFFFFFFFFFFFFFF7 := fun c hc => by
      apply UInt64.le_iff_toNat_le.mpr
      have hmax : (0xFFFFFFFFFFFFFFF7 : UInt64).toNat = 2 ^ 64 - 9 := by decide
      rw [UInt64.toNat_add, Nat.mod_eq_of_lt (by omega)]; omega
    have hDisj : ∀ c1 c2 : UInt64, c1.toNat + 8 ≤ c2.toNat → c2.toNat ≤ 32 →
        (outPtr + c1) + 8 ≤ outPtr + c2 := fun c1 c2 h12 h2 => by
      apply UInt64.le_iff_toNat_le.mpr
      have h8 : (8 : UInt64).toNat = 8 := rfl
      rw [UInt64.toNat_add, UInt64.toNat_add, Nat.mod_eq_of_lt (by omega),
          Nat.mod_eq_of_lt (by omega), UInt64.toNat_add, Nat.mod_eq_of_lt (by omega), h8]
      omega
    have hDisj0 : ∀ c2 : UInt64, 8 ≤ c2.toNat → c2.toNat ≤ 32 → outPtr + 8 ≤ outPtr + c2 := fun c2 h12 h2 => by
      have := hDisj 0 c2 (by simpa using h12) h2
      have h0 : outPtr + 0 = outPtr := by apply UInt64.toBitVec_inj.mp; exact BitVec.add_zero outPtr.toBitVec
      simpa [h0] using this
    have hLe0 : outPtr ≤ 0xFFFFFFFFFFFFFFF7 := by
      have := hOffLe 0 (by decide)
      have h0 : outPtr + 0 = outPtr := by apply UInt64.toBitVec_inj.mp; exact BitVec.add_zero outPtr.toBitVec
      simpa [h0] using this
    refine ⟨_, rfl, ?_, ?_, ?_, ?_, ?_⟩
    · rw [SvmState.readU64_writeU64_disjoint _ _ _ _ (Or.inr (hDisj0 32 (by decide) (by decide))) (hOffLe 32 (by decide)) hLe0,
          SvmState.readU64_writeU64_disjoint _ _ _ _ (Or.inr (hDisj0 24 (by decide) (by decide))) (hOffLe 24 (by decide)) hLe0,
          SvmState.readU64_writeU64_disjoint _ _ _ _ (Or.inr (hDisj0 16 (by decide) (by decide))) (hOffLe 16 (by decide)) hLe0,
          SvmState.readU64_writeU64_disjoint _ _ _ _ (Or.inr (hDisj0 8 (by decide) (by decide))) (hOffLe 8 (by decide)) hLe0,
          SvmState.readU64_writeU64_same]
    · rw [SvmState.readU64_writeU64_disjoint _ _ _ _ (Or.inr (hDisj 8 32 (by decide) (by decide))) (hOffLe 32 (by decide)) (hOffLe 8 (by decide)),
          SvmState.readU64_writeU64_disjoint _ _ _ _ (Or.inr (hDisj 8 24 (by decide) (by decide))) (hOffLe 24 (by decide)) (hOffLe 8 (by decide)),
          SvmState.readU64_writeU64_disjoint _ _ _ _ (Or.inr (hDisj 8 16 (by decide) (by decide))) (hOffLe 16 (by decide)) (hOffLe 8 (by decide)),
          SvmState.readU64_writeU64_same]
    · rw [SvmState.readU64_writeU64_disjoint _ _ _ _ (Or.inr (hDisj 16 32 (by decide) (by decide))) (hOffLe 32 (by decide)) (hOffLe 16 (by decide)),
          SvmState.readU64_writeU64_disjoint _ _ _ _ (Or.inr (hDisj 16 24 (by decide) (by decide))) (hOffLe 24 (by decide)) (hOffLe 16 (by decide)),
          SvmState.readU64_writeU64_same]
    · rw [SvmState.readU64_writeU64_disjoint _ _ _ _ (Or.inr (hDisj 24 32 (by decide) (by decide))) (hOffLe 32 (by decide)) (hOffLe 24 (by decide)),
          SvmState.readU64_writeU64_same]
    · rw [SvmState.readU64_writeU64_same]

/-- Read the Solana `#[repr(C)]` 24-byte Rent sysvar into `outPtr` via `sol_get_rent_sysvar`.
    Writes `lamportsPerByteYear` (bytes `0..7`), `exemptionThresholdBits` (bytes `8..15`),
    `burnPercent` (byte `16`), AND all 7 zeroed alignment padding bytes `17..23` (matching
    Agave's `#[repr(C)]` `CloneZeroed` behavior on dirty buffers!).
    Returns `.ok 1 s` without mutating memory when `outPtr == 0`; aborts with
    `.err Err.invalidArgument s` when `outPtr` lies in the input region
    (`outPtr.toNat ≥ ACC_MEM_LO.toNat`) or is not 8-byte aligned (`outPtr.toNat % 8 != 0`). -/
@[noinline] def sysGetRent (outPtr : Ptr) (s : SvmState) : SvmStep UInt64 :=
  if outPtr == 0 then
    .ok 1 s
  else if outPtr.toNat ≥ ACC_MEM_LO.toNat || outPtr.toNat % 8 != 0 then
    .err Err.invalidArgument s
  else
    .ok 0 (s.writeBytes outPtr s.rent.toBytes)

/-- Aborts with `.err Err.invalidArgument s` when `outPtr` lies in the input region
    (`outPtr.toNat ≥ ACC_MEM_LO.toNat`) or is misaligned (`outPtr.toNat % 8 ≠ 0`). -/
theorem sysGetRent_abort (outPtr : Ptr) (s : SvmState)
    (hBad : outPtr.toNat ≥ ACC_MEM_LO.toNat ∨ outPtr.toNat % 8 ≠ 0) :
    sysGetRent outPtr s = .err Err.invalidArgument s := by
  have hAcc : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have hne : outPtr ≠ 0 := by
    intro h0; subst h0; simp [hAcc] at hBad
  have hbeq : (outPtr == 0) = false := beq_false_of_ne hne
  have hcond : (decide (outPtr.toNat ≥ ACC_MEM_LO.toNat) || (outPtr.toNat % 8 != 0)) = true := by
    rcases hBad with hge | hmod
    · simp [decide_eq_true hge]
    · simp [bne_iff_ne.mpr hmod]
  unfold sysGetRent
  simp [hbeq, hcond]

private theorem u64_reconstruct_le_bytes (v : UInt64) :
    ((v.toUInt8.toUInt32 ||| ((v >>> 8).toUInt8.toUInt32 <<< 8) |||
      ((v >>> 16).toUInt8.toUInt32 <<< 16) ||| ((v >>> 24).toUInt8.toUInt32 <<< 24)).toUInt64 |||
     ((((v >>> 32).toUInt8.toUInt32 ||| ((v >>> 40).toUInt8.toUInt32 <<< 8) |||
       ((v >>> 48).toUInt8.toUInt32 <<< 16) ||| ((v >>> 56).toUInt8.toUInt32 <<< 24)).toUInt64) <<< 32)) = v := by
  apply UInt64.toNat_inj.mp
  apply Nat.eq_of_testBit_eq
  intro i
  have hlt : v.toNat < 2 ^ 64 := v.toBitVec.isLt
  have hb8  : (8  : UInt32).toNat % 32 = 8  := rfl
  have hb16 : (16 : UInt32).toNat % 32 = 16 := rfl
  have hb24 : (24 : UInt32).toNat % 32 = 24 := rfl
  have hw8  : (8  : UInt64).toNat % 64 = 8  := rfl
  have hw16 : (16 : UInt64).toNat % 64 = 16 := rfl
  have hw24 : (24 : UInt64).toNat % 64 = 24 := rfl
  have hw32 : (32 : UInt64).toNat % 64 = 32 := rfl
  have hw40 : (40 : UInt64).toNat % 64 = 40 := rfl
  have hw48 : (48 : UInt64).toNat % 64 = 48 := rfl
  have hw56 : (56 : UInt64).toNat % 64 = 56 := rfl
  simp only [UInt64.toNat_or, UInt64.toNat_shiftLeft, UInt32.toNat_toUInt64,
    UInt32.toNat_or, UInt32.toNat_shiftLeft, UInt8.toNat_toUInt32,
    UInt64.toNat_toUInt8, UInt64.toNat_shiftRight,
    hb8, hb16, hb24, hw8, hw16, hw24, hw32, hw40, hw48, hw56,
    Nat.testBit_or, Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft, Nat.testBit_shiftRight]
  by_cases h64 : i < 64
  · by_cases h32 : i < 32
    · by_cases h16 : i < 16
      · by_cases h8 : i < 8
        · simp [h64, h32, h8, show ¬(8 ≤ i) by omega, show ¬(16 ≤ i) by omega,
            show ¬(24 ≤ i) by omega, show ¬(32 ≤ i) by omega]
        · simp [h64, h32, h8, show 8 ≤ i by omega, show i - 8 < 8 by omega,
            show ¬(16 ≤ i) by omega, show ¬(24 ≤ i) by omega, show ¬(32 ≤ i) by omega,
            show 8 + (i - 8) = i by omega]
      · by_cases h24 : i < 24
        · simp [h64, h32, show ¬(i < 8) by omega, show ¬(i - 8 < 8) by omega,
            show 16 ≤ i by omega, show i - 16 < 8 by omega, show ¬(24 ≤ i) by omega,
            show ¬(32 ≤ i) by omega, show 16 + (i - 16) = i by omega]
        · simp [h64, h32, show ¬(i < 8) by omega, show ¬(i - 8 < 8) by omega,
            show ¬(i - 16 < 8) by omega, show 24 ≤ i by omega, show i - 24 < 8 by omega,
            show ¬(32 ≤ i) by omega, show 24 + (i - 24) = i by omega]
    · by_cases h48 : i < 48
      · by_cases h40 : i < 40
        · simp [h64, h32, show 32 ≤ i by omega, show i - 32 < 32 by omega, show i - 32 < 8 by omega,
            show ¬(i < 8) by omega, show ¬(8 ≤ i - 32) by omega,
            show ¬(16 ≤ i - 32) by omega, show ¬(24 ≤ i - 32) by omega,
            show 32 + (i - 32) = i by omega]
        · simp [h64, h32, show 32 ≤ i by omega, show i - 32 < 32 by omega, show ¬(i < 8) by omega,
            show ¬(i - 32 < 8) by omega, show 8 ≤ i - 32 by omega, show i - 32 - 8 < 8 by omega,
            show ¬(16 ≤ i - 32) by omega, show ¬(24 ≤ i - 32) by omega,
            show 40 + (i - 32 - 8) = i by omega]
      · by_cases h56 : i < 56
        · simp [h64, h32, show 32 ≤ i by omega, show i - 32 < 32 by omega, show ¬(i < 8) by omega,
            show ¬(i - 32 < 8) by omega, show ¬(i - 32 - 8 < 8) by omega,
            show 16 ≤ i - 32 by omega, show i - 32 - 16 < 8 by omega,
            show ¬(24 ≤ i - 32) by omega, show 48 + (i - 32 - 16) = i by omega]
        · simp [h64, h32, show 32 ≤ i by omega, show i - 32 < 32 by omega, show ¬(i < 8) by omega,
            show ¬(i - 32 < 8) by omega, show ¬(i - 32 - 8 < 8) by omega,
            show ¬(i - 32 - 16 < 8) by omega, show 24 ≤ i - 32 by omega,
            show i - 32 - 24 < 8 by omega, show 56 + (i - 32 - 24) = i by omega]
  · have hge : 64 ≤ i := Nat.le_of_not_lt h64
    have hV : v.toNat.testBit i = false := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by decide) hge))
    simp [h64, hV, show ¬(i < 8) by omega, show ¬(i < 32) by omega]

private theorem readBytes_getElem_eq (s : SvmState) (addr : UInt64) (n : Nat) :
    ∀ (k : Nat) (hk : k < n),
      (s.readBytes addr n)[k]'(by
        have hlen : (s.readBytes addr n).length = n := by
          clear hk; induction n generalizing addr with
          | zero => rfl
          | succ m ih => simp [SvmState.readBytes, ih]
        omega) = s.readU8 (addr + UInt64.ofNat k) := by
  induction n generalizing addr with
  | zero => intro k hk; omega
  | succ m ih =>
    intro k hk
    cases k with
    | zero =>
      simp [SvmState.readBytes, show UInt64.ofNat 0 = 0 from rfl]
    | succ j =>
      simp only [SvmState.readBytes, List.getElem_cons_succ]
      rw [ih (addr + 1) j (Nat.lt_of_succ_lt_succ hk)]
      congr 1
      rw [UInt64.add_assoc]; congr 1
      apply UInt64.toNat_inj.mp
      have hOf : ∀ t : Nat, (UInt64.ofNat t).toNat = t % 2 ^ 64 := fun _ => rfl
      simp only [UInt64.toNat_add, hOf]
      rw [show (1 : UInt64).toNat = 1 from rfl, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_comm]

/-- **THEOREM (`sysGetRent_spec` — Null-Safety, Exact 24-Byte Layout, Zeroed Padding `17..23` & Frame)**:
    Pure kernel Lean (ZERO `bv_decide`)!
    1. `sysGetRent 0 s = .ok 1 s` (returns error without mutating memory).
    2. For valid non-input-region, 8-byte aligned `outPtr ≠ 0` (`outPtr.toNat < ACC_MEM_LO.toNat ∧ outPtr.toNat % 8 = 0`),
       `sysGetRent outPtr s` returns `.ok 0 s'` with:
       - `s'.readBytes outPtr 24 = s.rent.toBytes`,
       - `s'.readU64 outPtr = s.rent.lamportsPerByteYear`,
       - `s'.readU64 (outPtr + 8) = s.rent.exemptionThresholdBits`,
       - `s'.readU8 (outPtr + 16) = s.rent.burnPercent`,
       - **every trailing alignment padding byte `17 ≤ k < 24` is zeroed (`0x00`)**, and
       - every byte outside `[outPtr, outPtr + 24)` is preserved unchanged! -/
theorem sysGetRent_spec (outPtr : Ptr) (s : SvmState) :
    (outPtr = 0 → sysGetRent outPtr s = .ok 1 s) ∧
    (outPtr ≠ 0 → outPtr.toNat < ACC_MEM_LO.toNat → outPtr.toNat % 8 = 0 →
      ∃ s', sysGetRent outPtr s = .ok 0 s' ∧
        s'.readBytes outPtr 24 = s.rent.toBytes ∧
        s'.readU64 outPtr = s.rent.lamportsPerByteYear ∧
        s'.readU64 (outPtr + 8) = s.rent.exemptionThresholdBits ∧
        s'.readU8 (outPtr + 16) = s.rent.burnPercent ∧
        (∀ k : Nat, 17 ≤ k → k < 24 → s'.readU8 (outPtr + UInt64.ofNat k) = 0) ∧
        (∀ x : UInt64, (x.toNat < outPtr.toNat ∨ outPtr.toNat + 24 ≤ x.toNat) → s'.mem x = s.mem x)) := by
  constructor
  · intro h0; subst h0; rfl
  · intro hne hAcc hAlign
    have hbeq : (outPtr == 0) = false := beq_false_of_ne hne
    have hcond : (decide (outPtr.toNat ≥ ACC_MEM_LO.toNat) || (outPtr.toNat % 8 != 0)) = false := by
      have h1 : decide (outPtr.toNat ≥ ACC_MEM_LO.toNat) = false :=
        decide_eq_false (Nat.not_le.mpr hAcc)
      simp [h1, hAlign]
    have hnoWrap : outPtr.toNat + 24 ≤ 2 ^ 64 := by
      have hAccVal : ACC_MEM_LO.toNat = 0x400000000 := rfl
      omega
    unfold sysGetRent; rw [hbeq]; simp only [Bool.false_eq_true, ↓reduceIte, hcond]
    let s' := s.writeBytes outPtr s.rent.toBytes
    have hBytes : s'.readBytes outPtr 24 = s.rent.toBytes := by
      have hnw : outPtr.toNat + s.rent.toBytes.length ≤ 2 ^ 64 := by
        rw [RentSysvar.toBytes_length]; exact hnoWrap
      have hrb := SvmState.readBytes_writeBytes_same s outPtr s.rent.toBytes hnw
      rwa [RentSysvar.toBytes_length] at hrb
    have hByteAt : ∀ (k : Nat) (hk : k < 24),
        s'.readU8 (outPtr + UInt64.ofNat k) = s.rent.toBytes[k]'(by rw [RentSysvar.toBytes_length]; exact hk) := by
      intro k hk
      rw [← readBytes_getElem_eq s' outPtr 24 k hk]
      simp [hBytes]
    have hAddAssoc : ∀ (a b : Nat), (outPtr + UInt64.ofNat a) + UInt64.ofNat b = outPtr + UInt64.ofNat (a + b) := by
      intro a b
      rw [UInt64.add_assoc]; congr 1
      apply UInt64.toNat_inj.mp
      have hOf : ∀ t : Nat, (UInt64.ofNat t).toNat = t % 2 ^ 64 := fun _ => rfl
      simp only [UInt64.toNat_add, hOf, ← Nat.add_mod]
    have hMemAt : ∀ (k : Nat) (hk : k < 24),
        s'.mem (outPtr + UInt64.ofNat k) = s.rent.toBytes[k]'(by rw [RentSysvar.toBytes_length]; exact hk) :=
      hByteAt
    refine ⟨s', rfl, hBytes, ?_, ?_, ?_, ?_, ?_⟩
    · unfold SvmState.readU64 SvmState.readU32
      have h0 : outPtr = outPtr + UInt64.ofNat 0 := by simp [UInt64.ofNat]
      have hMem0 : s'.mem outPtr = s.rent.toBytes[0]'(by rw [RentSysvar.toBytes_length]; decide) := by
        rw [h0]; exact hMemAt 0 (by decide)
      have h1 : outPtr + 1 = outPtr + UInt64.ofNat 1 := rfl
      have h2 : outPtr + 2 = outPtr + UInt64.ofNat 2 := rfl
      have h3 : outPtr + 3 = outPtr + UInt64.ofNat 3 := rfl
      have h4 : outPtr + 4 = outPtr + UInt64.ofNat 4 := rfl
      have h5 : outPtr + 4 + 1 = outPtr + UInt64.ofNat 5 := hAddAssoc 4 1
      have h6 : outPtr + 4 + 2 = outPtr + UInt64.ofNat 6 := hAddAssoc 4 2
      have h7 : outPtr + 4 + 3 = outPtr + UInt64.ofNat 7 := hAddAssoc 4 3
      rw [h1, h2, h3, h5, h6, h7, h4]
      rw [hMem0, hMemAt 1 (by decide), hMemAt 2 (by decide), hMemAt 3 (by decide),
          hMemAt 4 (by decide), hMemAt 5 (by decide), hMemAt 6 (by decide), hMemAt 7 (by decide)]
      exact u64_reconstruct_le_bytes s.rent.lamportsPerByteYear
    · unfold SvmState.readU64 SvmState.readU32
      have h8  : outPtr + 8 = outPtr + UInt64.ofNat 8 := rfl
      have h9  : outPtr + 8 + 1 = outPtr + UInt64.ofNat 9 := hAddAssoc 8 1
      have h10 : outPtr + 8 + 2 = outPtr + UInt64.ofNat 10 := hAddAssoc 8 2
      have h11 : outPtr + 8 + 3 = outPtr + UInt64.ofNat 11 := hAddAssoc 8 3
      have h12 : outPtr + 8 + 4 = outPtr + UInt64.ofNat 12 := hAddAssoc 8 4
      have h13 : outPtr + 8 + 4 + 1 = outPtr + UInt64.ofNat 13 := by rw [h12]; exact hAddAssoc 12 1
      have h14 : outPtr + 8 + 4 + 2 = outPtr + UInt64.ofNat 14 := by rw [h12]; exact hAddAssoc 12 2
      have h15 : outPtr + 8 + 4 + 3 = outPtr + UInt64.ofNat 15 := by rw [h12]; exact hAddAssoc 12 3
      rw [h9, h10, h11, h13, h14, h15, h12, h8]
      rw [hMemAt 8 (by decide), hMemAt 9 (by decide), hMemAt 10 (by decide), hMemAt 11 (by decide),
          hMemAt 12 (by decide), hMemAt 13 (by decide), hMemAt 14 (by decide), hMemAt 15 (by decide)]
      exact u64_reconstruct_le_bytes s.rent.exemptionThresholdBits
    · exact hByteAt 16 (by decide)
    · intro k hlo hhi
      rw [hByteAt k hhi]
      have hCases : k = 17 ∨ k = 18 ∨ k = 19 ∨ k = 20 ∨ k = 21 ∨ k = 22 ∨ k = 23 := by omega
      rcases hCases with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    · intro x hout
      exact SvmState.writeBytes_mem_outside s outPtr s.rent.toBytes x
        (by rw [RentSysvar.toBytes_length]; exact hnoWrap)
        (by rw [RentSysvar.toBytes_length]; exact hout)

/-- Set program return data (`bytesPtr[0..len)`) via `sol_set_return_data`.
    Matches Agave `sol_set_return_data`: traps/errors when `len > 1024` (`MAX_RETURN_DATA`) or
    when `len ≠ 0 && bytesPtr == 0`; otherwise copies `len` bytes from `s.mem` into `s.returnData`
    (recording `returnDataProgramId := s.callerProgramId`) without modifying `s.mem`. -/
@[noinline] def sysSetReturnData (bytesPtr len : UInt64) (s : SvmState) : SvmStep Unit :=
  if len > MAX_RETURN_DATA || (len != 0 && bytesPtr == 0) then
    .err Err.invalidInstructionData s
  else
    .ok () { s with
      returnData := s.readBytes bytesPtr len.toNat
      returnDataProgramId := s.callerProgramId
    }

/-- **THEOREM (`sysSetReturnData_spec` — `MAX_RETURN_DATA = 1024` Bound, Exact Payload & Memory Frame)**:
    Pure kernel Lean (ZERO `bv_decide`)!
    1. `len > 1024` ALWAYS traps with `.err Err.invalidInstructionData s`.
    2. For `len ≤ 1024` and `(len = 0 ∨ bytesPtr ≠ 0)`, `sysSetReturnData bytesPtr len s`
       returns `.ok () s'` with `s'.returnData = s.readBytes bytesPtr len.toNat`,
       `s'.returnDataProgramId = s.callerProgramId`, and `s'.mem = s.mem`! -/
theorem sysSetReturnData_spec (bytesPtr len : UInt64) (s : SvmState) :
    (len > MAX_RETURN_DATA → sysSetReturnData bytesPtr len s = .err Err.invalidInstructionData s) ∧
    (len ≤ MAX_RETURN_DATA → (len = 0 ∨ bytesPtr ≠ 0) →
      ∃ s', sysSetReturnData bytesPtr len s = .ok () s' ∧
        s'.returnData = s.readBytes bytesPtr len.toNat ∧
        s'.returnDataProgramId = s.callerProgramId ∧
        s'.mem = s.mem) := by
  constructor
  · intro hGt
    unfold sysSetReturnData
    have hT : decide (len > MAX_RETURN_DATA) = true := decide_eq_true hGt
    simp [hT]
  · intro hLe hPtr
    unfold sysSetReturnData
    have hF1 : decide (len > MAX_RETURN_DATA) = false := decide_eq_false (UInt64.not_lt.mpr hLe)
    have hF2 : (len != 0 && bytesPtr == 0) = false := by
      rcases hPtr with rfl | hNe
      · rfl
      · simp [beq_false_of_ne hNe]
    simp [hF1, hF2]

theorem SvmState.readBytes_eq_of_mem_eq (s1 s2 : SvmState) (addr : UInt64) (n : Nat)
    (hnoWrap : addr.toNat + n ≤ 2 ^ 64)
    (heq : ∀ x : UInt64, addr.toNat ≤ x.toNat → x.toNat < addr.toNat + n → s1.mem x = s2.mem x) :
    s1.readBytes addr n = s2.readBytes addr n := by
  induction n generalizing addr with
  | zero => rfl
  | succ k ih =>
    simp only [SvmState.readBytes, SvmState.readU8]
    have h0 : s1.mem addr = s2.mem addr := heq addr (Nat.le_refl _) (by omega)
    rw [h0]
    cases k with
    | zero => rfl
    | succ k' =>
      have h1 : (addr + 1).toNat = addr.toNat + 1 := by
        rw [UInt64.toNat_add]
        have : (1 : UInt64).toNat = 1 := rfl
        rw [this, Nat.mod_eq_of_lt (by omega)]
      congr 1
      apply ih (addr + 1) (by rw [h1]; omega)
      intro x hlo hhi
      exact heq x (by rw [h1] at hlo; omega) (by rw [h1] at hhi; omega)

/-- Pad or truncate a byte list to exact length 32 (trailing zero bytes if shorter than 32). -/
def pad32 (bs : List UInt8) : List UInt8 :=
  bs.take 32 ++ List.replicate (32 - bs.length) 0

theorem pad32_length (bs : List UInt8) : (pad32 bs).length = 32 := by
  unfold pad32
  simp only [List.length_append, List.length_take, List.length_replicate]
  omega

theorem pad32_eq_self {bs : List UInt8} (h : bs.length = 32) : pad32 bs = bs := by
  unfold pad32
  rw [h, Nat.sub_self, List.replicate_zero, List.append_nil, ← h, List.take_length]

/-- Read program return data via `sol_get_return_data(dataOutPtr, len, programIdOutPtr)`.
    Matches Agave `SyscallGetReturnData` 100%:
    - Let `retLen = s.returnData.length` and `copyLen = min len.toNat retLen`.
    - When `copyLen == 0` (either `s.returnData` is empty OR `len == 0` size probe):
      touches ZERO memory (even if `dataOutPtr == 0` or `programIdOutPtr == 0`!) and returns
      `UInt64.ofNat retLen`.
    - When `copyLen > 0`:
      traps with `.err Err.invalidInstructionData s` on null pointers (`dataOutPtr == 0` or
      `programIdOutPtr == 0`) or overlapping output buffers (`[dataOutPtr, dataOutPtr + copyLen)`
      and `[programIdOutPtr, programIdOutPtr + 32)`, matching Agave `translate_mut!` `CopyOverlapping`).
      Otherwise copies `copyLen` bytes of `s.returnData` to `dataOutPtr`, writes 32 bytes of
      `pad32 s.returnDataProgramId` to `programIdOutPtr`, and returns the FULL `UInt64.ofNat retLen`. -/
@[noinline] def sysGetReturnData (dataOutPtr len programIdOutPtr : UInt64)
    (s : SvmState) : SvmStep UInt64 :=
  let retLen := s.returnData.length
  let copyLen := min len.toNat retLen
  if copyLen == 0 then
    .ok (UInt64.ofNat retLen) s
  else if dataOutPtr == 0 || programIdOutPtr == 0 ||
          !(dataOutPtr.toNat + copyLen ≤ programIdOutPtr.toNat ||
            programIdOutPtr.toNat + 32 ≤ dataOutPtr.toNat) then
    .err Err.invalidInstructionData s
  else
    let s1 := s.writeBytes dataOutPtr (s.returnData.take copyLen)
    let s2 := s1.writeBytes programIdOutPtr (pad32 s.returnDataProgramId)
    .ok (UInt64.ofNat retLen) s2

/-- **THEOREM (`sysGetReturnData_spec` — Empty/Size-Probe No-Write, Null/Overlap Safety, Exact Copy & Frame)**:
    Pure kernel Lean (ZERO `bv_decide`):
    1. When `s.returnData = []`, returns `.ok 0 s` without mutating memory (even if pointers are 0).
    2. When `len = 0` (size probe!), returns `.ok (UInt64.ofNat s.returnData.length) s` without
       mutating memory (even `programIdOutPtr` is NOT written!).
    3. When `copyLen = min len.toNat s.returnData.length > 0`, null pointers trap with
       `.err Err.invalidInstructionData s`.
    4. When `copyLen > 0` with valid non-null, non-overlapping, non-wrapping output buffers,
       returns `.ok (UInt64.ofNat s.returnData.length) s'` (the FULL return-data length!),
       with `s'.readBytes dataOutPtr copyLen = s.returnData.take copyLen`,
       `s'.readBytes programIdOutPtr 32 = pad32 s.returnDataProgramId`,
       and every byte outside both output spans preserved unchanged! -/
theorem sysGetReturnData_spec (dataOutPtr len programIdOutPtr : UInt64) (s : SvmState) :
    (s.returnData = [] → sysGetReturnData dataOutPtr len programIdOutPtr s = .ok 0 s) ∧
    (len = 0 → sysGetReturnData dataOutPtr len programIdOutPtr s = .ok (UInt64.ofNat s.returnData.length) s) ∧
    (0 < min len.toNat s.returnData.length → (dataOutPtr = 0 ∨ programIdOutPtr = 0) →
      sysGetReturnData dataOutPtr len programIdOutPtr s = .err Err.invalidInstructionData s) ∧
    (let copyLen := min len.toNat s.returnData.length
     0 < copyLen → dataOutPtr ≠ 0 → programIdOutPtr ≠ 0 →
      (dataOutPtr.toNat + copyLen ≤ programIdOutPtr.toNat ∨
       programIdOutPtr.toNat + 32 ≤ dataOutPtr.toNat) →
      dataOutPtr.toNat + copyLen ≤ 2 ^ 64 →
      programIdOutPtr.toNat + 32 ≤ 2 ^ 64 →
      ∃ s', sysGetReturnData dataOutPtr len programIdOutPtr s =
          .ok (UInt64.ofNat s.returnData.length) s' ∧
        s'.readBytes dataOutPtr copyLen = s.returnData.take copyLen ∧
        s'.readBytes programIdOutPtr 32 = pad32 s.returnDataProgramId ∧
        (∀ x : UInt64,
          (x.toNat < dataOutPtr.toNat ∨ dataOutPtr.toNat + copyLen ≤ x.toNat) →
          (x.toNat < programIdOutPtr.toNat ∨ programIdOutPtr.toNat + 32 ≤ x.toNat) →
          s'.mem x = s.mem x)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hEmpty
    unfold sysGetReturnData
    rw [hEmpty]
    simp
  · intro hLen0
    subst hLen0
    unfold sysGetReturnData
    simp
  · intro hPos hNull
    unfold sysGetReturnData
    have hNe0 : (min len.toNat s.returnData.length == 0) = false :=
      beq_false_of_ne (Nat.ne_of_gt hPos)
    rcases hNull with rfl | rfl <;> simp [hNe0]
  · intro copyLen hPos hDataNe hProgNe hDisj hDataNW hProgNW
    unfold sysGetReturnData
    have hNe0 : (min len.toNat s.returnData.length == 0) = false :=
      beq_false_of_ne (Nat.ne_of_gt hPos)
    have hD : (dataOutPtr == 0) = false := beq_false_of_ne hDataNe
    have hP : (programIdOutPtr == 0) = false := beq_false_of_ne hProgNe
    simp only [hNe0, hD, hP, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
    have hNoOv : (!(decide (dataOutPtr.toNat + min len.toNat s.returnData.length ≤ programIdOutPtr.toNat) ||
        decide (programIdOutPtr.toNat + 32 ≤ dataOutPtr.toNat))) = false := by
      rcases hDisj with h1 | h2
      · have h1' : dataOutPtr.toNat + min len.toNat s.returnData.length ≤ programIdOutPtr.toNat := h1
        simp [decide_eq_true h1']
      · simp [decide_eq_true h2]
    rw [hNoOv]; simp only [Bool.false_eq_true, ↓reduceIte]
    refine ⟨_, rfl, ?_, ?_, ?_⟩
    · have hTakeLen : (s.returnData.take copyLen).length = copyLen := by
        rw [List.length_take]; omega
      have hPadLen : (pad32 s.returnDataProgramId).length = 32 := pad32_length _
      have hEq1 : ((s.writeBytes dataOutPtr (s.returnData.take copyLen)).writeBytes
            programIdOutPtr (pad32 s.returnDataProgramId)).readBytes dataOutPtr copyLen =
          (s.writeBytes dataOutPtr (s.returnData.take copyLen)).readBytes dataOutPtr copyLen := by
        apply SvmState.readBytes_eq_of_mem_eq _ _ dataOutPtr copyLen hDataNW
        intro x hlo hhi
        apply SvmState.writeBytes_mem_outside _ programIdOutPtr (pad32 s.returnDataProgramId) x
          (by rw [hPadLen]; exact hProgNW)
        rw [hPadLen]
        rcases hDisj with h1 | h2
        · exact Or.inl (by omega)
        · exact Or.inr (by omega)
      rw [hEq1]
      have hrb := SvmState.readBytes_writeBytes_same s dataOutPtr (s.returnData.take copyLen)
        (by rw [hTakeLen]; exact hDataNW)
      rwa [hTakeLen] at hrb
    · have hPadLen : (pad32 s.returnDataProgramId).length = 32 := pad32_length _
      have hrb := SvmState.readBytes_writeBytes_same
        (s.writeBytes dataOutPtr (s.returnData.take copyLen))
        programIdOutPtr (pad32 s.returnDataProgramId) (by rw [hPadLen]; exact hProgNW)
      rwa [hPadLen] at hrb
    · intro x hOutData hOutProg
      have hTakeLen : (s.returnData.take copyLen).length = copyLen := by
        rw [List.length_take]; omega
      have hPadLen : (pad32 s.returnDataProgramId).length = 32 := pad32_length _
      rw [SvmState.writeBytes_mem_outside _ programIdOutPtr (pad32 s.returnDataProgramId) x
            (by rw [hPadLen]; exact hProgNW) (by rw [hPadLen]; exact hOutProg)]
      exact SvmState.writeBytes_mem_outside s dataOutPtr (s.returnData.take copyLen) x
        (by rw [hTakeLen]; exact hDataNW) (by rw [hTakeLen]; exact hOutData)

/-- Derive a Program Derived Address via
    `sol_create_program_address(seedsPtr, seedsLen, programIdPtr, addressPtr)`.
    Matches Agave `SyscallCreateProgramAddress`:
    - Returns `.err Err.invalidInstructionData s` on null `programIdPtr`,
      `seedsLen > MAX_PDA_SEEDS` (`16`), `(seedsLen != 0 && seedsPtr == 0)`, or any seed slice
      with `len > MAX_PDA_SEED_LEN` (`32`) or `(len != 0 && ptr == 0)`.
    - Returns `.err Err.invalidInstructionData s` when `seedsLen != 0 && seedsPtr.toNat % 8 != 0`
      (Agave `translate_slice::<VmSlice<u8>>` 8-byte alignment check).
    - Computes `digest = SHA256(seedBytes ++ programId ++ "ProgramDerivedAddress")`.
    - Checks `LeanSVM.Ed25519.isOffCurveBytes digest`: if ON-CURVE, returns `.ok 1 s` WITHOUT
      writing `addressPtr`. If OFF-CURVE, validates the output pointer, writes 32 bytes,
      and returns `.ok 0 s'`. -/
@[noinline] def sysCreateProgramAddress (seedsPtr seedsLen programIdPtr addressPtr : UInt64)
    (s : SvmState) : SvmStep UInt64 :=
  if programIdPtr == 0 || seedsLen > MAX_PDA_SEEDS ||
     (seedsLen != 0 && seedsPtr == 0) then
    .err Err.invalidInstructionData s
  else if seedsLen != 0 && seedsPtr.toNat % 8 != 0 then
    .err Err.invalidInstructionData s
  else
    match decodeSignerSeedGroup s.mem seedsPtr seedsLen.toNat with
    | none => .err Err.invalidInstructionData s
    | some seedBytes =>
      let progId := s.readBytes programIdPtr 32
      let digest := Sha256.hash (seedBytes ++ progId ++ pdaMarkerBytes)
      if LeanSVM.Ed25519.isOffCurveBytes digest then
        if addressPtr == 0 then .err Err.invalidInstructionData s
        else .ok 0 (s.writeBytes addressPtr digest)
      else
        .ok 1 s

/-- Input validation precedes derivation. Output pointers are checked only for an off-curve PDA.
    Successful derivation writes exactly the digest and preserves every byte outside its span. -/
theorem sysCreateProgramAddress_spec (seedsPtr seedsLen programIdPtr addressPtr : UInt64)
    (s : SvmState) :
    ((programIdPtr = 0 ∨ seedsLen > MAX_PDA_SEEDS ∨ (seedsLen ≠ 0 ∧ seedsPtr = 0) ∨
      (seedsLen ≠ 0 ∧ seedsPtr.toNat % 8 ≠ 0)) →
      sysCreateProgramAddress seedsPtr seedsLen programIdPtr addressPtr s = .err Err.invalidInstructionData s) ∧
    (∀ seedBytes,
      programIdPtr ≠ 0 → seedsLen ≤ MAX_PDA_SEEDS →
      (seedsLen = 0 ∨ (seedsPtr ≠ 0 ∧ seedsPtr.toNat % 8 = 0)) →
      decodeSignerSeedGroup s.mem seedsPtr seedsLen.toNat = some seedBytes →
      let digest := Sha256.hash (seedBytes ++ s.readBytes programIdPtr 32 ++ pdaMarkerBytes)
      (LeanSVM.Ed25519.isOffCurveBytes digest = false →
        sysCreateProgramAddress seedsPtr seedsLen programIdPtr addressPtr s = .ok 1 s) ∧
      (LeanSVM.Ed25519.isOffCurveBytes digest = true →
        addressPtr ≠ 0 → addressPtr.toNat + 32 ≤ 2 ^ 64 →
        ∃ s', sysCreateProgramAddress seedsPtr seedsLen programIdPtr addressPtr s = .ok 0 s' ∧
          s'.readBytes addressPtr 32 = digest ∧
          ∀ x : UInt64, (x.toNat < addressPtr.toNat ∨ addressPtr.toNat + 32 ≤ x.toNat) →
            s'.mem x = s.mem x)) := by
  constructor
  · intro hBad
    rcases hBad with hProg | hLen | ⟨hLen, hPtr⟩ | ⟨hLen, hAlign⟩
    · simp [sysCreateProgramAddress, hProg]
    · simp [sysCreateProgramAddress, hLen]
    · simp [sysCreateProgramAddress, hLen, hPtr]
    · simp [sysCreateProgramAddress, hLen, hAlign]
  · intro seedBytes hProg hLen hSp hDec
    have hInput : (programIdPtr == 0 || seedsLen > MAX_PDA_SEEDS ||
        (seedsLen != 0 && seedsPtr == 0)) = false := by
      rcases hSp with hZero | ⟨hPtr, _⟩
      · simp [hProg, hZero]
      · simp [hProg, UInt64.not_lt.mpr hLen, hPtr]
    have hAlign : (seedsLen != 0 && seedsPtr.toNat % 8 != 0) = false := by
      rcases hSp with hZero | ⟨_, hMod⟩
      · simp [hZero]
      · simp [hMod]
    dsimp only
    constructor
    · intro hOn
      unfold sysCreateProgramAddress
      rw [hInput]
      simp only [Bool.false_eq_true, ↓reduceIte, hAlign, hDec, hOn]
    · intro hOff hAddr hNoWrap
      unfold sysCreateProgramAddress
      rw [hInput]
      simp only [Bool.false_eq_true, ↓reduceIte, hAlign, hDec, hOff, beq_false_of_ne hAddr]
      refine ⟨_, rfl, ?_, ?_⟩
      · have h32 : (Sha256.hash (seedBytes ++ s.readBytes programIdPtr 32 ++ pdaMarkerBytes)).length = 32 :=
          Sha256.hash_length _
        have hrb := SvmState.readBytes_writeBytes_same s addressPtr _
          (by
            rw [h32]
            exact hNoWrap)
        rwa [h32] at hrb
      · intro x hout
        have h32 : (Sha256.hash (seedBytes ++ s.readBytes programIdPtr 32 ++ pdaMarkerBytes)).length = 32 :=
          Sha256.hash_length _
        exact SvmState.writeBytes_mem_outside s addressPtr _ x
          (by
            rw [h32]
            exact hNoWrap)
          (by
            rw [h32]
            exact hout)

/-- Agave `sol_try_find_program_address` bump search (`for _ in 0..u8::MAX`, i.e.,
    `bump = 255, 254, ..., 1`): returns the first `(digest, bump)` whose SHA-256 PDA digest
    `SHA256(seedBytes ++ [bump] ++ progId ++ "ProgramDerivedAddress")` lies OFF the Ed25519 curve,
    or `none` if all `n` candidates (`n..=1`) lie on-curve. -/
def tryFindPdaLoop (seedBytes progId : List UInt8) : Nat → Option (List UInt8 × UInt8)
  | 0 => none
  | k + 1 =>
    let bump : UInt8 := UInt8.ofNat (k + 1)
    let digest := Sha256.hash (seedBytes ++ [bump] ++ progId ++ pdaMarkerBytes)
    if LeanSVM.Ed25519.isOffCurveBytes digest then
      some (digest, bump)
    else
      tryFindPdaLoop seedBytes progId k

/-- **THEOREM (`tryFindPdaLoop_some_spec`)**:
    Whenever `tryFindPdaLoop seedBytes progId n = some (digest, bump)` (for `n ≤ 255`),
    `1 ≤ bump ≤ n`, `digest` is the exact 32-byte SHA-256 PDA hash for `bump`,
    `digest` lies OFF the Ed25519 curve, AND every strictly larger bump `b ∈ (bump, n]` lies ON-curve! -/
theorem tryFindPdaLoop_some_spec (seedBytes progId : List UInt8) (n : Nat) (hn : n ≤ 255)
    {digest : List UInt8} {bump : UInt8}
    (h : tryFindPdaLoop seedBytes progId n = some (digest, bump)) :
    1 ≤ bump.toNat ∧ bump.toNat ≤ n ∧
    digest = Sha256.hash (seedBytes ++ [bump] ++ progId ++ pdaMarkerBytes) ∧
    digest.length = 32 ∧
    LeanSVM.Ed25519.isOffCurveBytes digest = true ∧
    (∀ b : Nat, bump.toNat < b → b ≤ n →
      LeanSVM.Ed25519.isOffCurveBytes
        (Sha256.hash (seedBytes ++ [UInt8.ofNat b] ++ progId ++ pdaMarkerBytes)) = false) := by
  induction n with
  | zero => simp [tryFindPdaLoop] at h
  | succ k ih =>
    unfold tryFindPdaLoop at h
    dsimp only at h
    have hToNat : (UInt8.ofNat (k + 1)).toNat = k + 1 := by
      have : (UInt8.ofNat (k + 1)).toNat = (k + 1) % 256 := rfl
      rw [this, Nat.mod_eq_of_lt (by omega)]
    by_cases hOff : LeanSVM.Ed25519.isOffCurveBytes
        (Sha256.hash (seedBytes ++ [UInt8.ofNat (k + 1)] ++ progId ++ pdaMarkerBytes)) = true
    · rw [hOff] at h; simp only [↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      refine ⟨by omega, by omega, rfl, Sha256.hash_length _, hOff, ?_⟩
      intro b hgt hle; omega
    · have hFalse : LeanSVM.Ed25519.isOffCurveBytes
          (Sha256.hash (seedBytes ++ [UInt8.ofNat (k + 1)] ++ progId ++ pdaMarkerBytes)) = false :=
        Bool.eq_false_iff.mpr hOff
      rw [hFalse] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
      rcases ih (by omega) h with ⟨h1, h2, h3, h4, h5, hMax⟩
      refine ⟨h1, by omega, h3, h4, h5, ?_⟩
      intro b hgt hle
      by_cases hEq : b = k + 1
      · subst hEq; exact hFalse
      · exact hMax b hgt (by omega)

/-- **THEOREM (`tryFindPdaLoop_none_spec`)**:
    If `tryFindPdaLoop seedBytes progId n = none`, then EVERY bump `1 ≤ b ≤ n` lies ON the Ed25519 curve. -/
theorem tryFindPdaLoop_none_spec (seedBytes progId : List UInt8) (n : Nat)
    (h : tryFindPdaLoop seedBytes progId n = none) :
    ∀ b : Nat, 1 ≤ b → b ≤ n →
      LeanSVM.Ed25519.isOffCurveBytes
        (Sha256.hash (seedBytes ++ [UInt8.ofNat b] ++ progId ++ pdaMarkerBytes)) = false := by
  induction n with
  | zero => intro b h1 h2; omega
  | succ k ih =>
    unfold tryFindPdaLoop at h
    dsimp only at h
    by_cases hOff : LeanSVM.Ed25519.isOffCurveBytes
        (Sha256.hash (seedBytes ++ [UInt8.ofNat (k + 1)] ++ progId ++ pdaMarkerBytes)) = true
    · rw [hOff] at h; simp at h
    · have hFalse : LeanSVM.Ed25519.isOffCurveBytes
          (Sha256.hash (seedBytes ++ [UInt8.ofNat (k + 1)] ++ progId ++ pdaMarkerBytes)) = false :=
        Bool.eq_false_iff.mpr hOff
      rw [hFalse] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
      intro b h1 h2
      by_cases hEq : b = k + 1
      · subst hEq; exact hFalse
      · exact ih h b h1 (by omega)

/-- Agave `sol_try_find_program_address` canonical search over `bump = 255, 254, ..., 1`. -/
def tryFindPda (seedBytes progId : List UInt8) : Option (List UInt8 × UInt8) :=
  tryFindPdaLoop seedBytes progId 255

theorem tryFindPda_some_spec (seedBytes progId : List UInt8)
    {digest : List UInt8} {bump : UInt8}
    (h : tryFindPda seedBytes progId = some (digest, bump)) :
    1 ≤ bump.toNat ∧ bump.toNat ≤ 255 ∧
    digest = Sha256.hash (seedBytes ++ [bump] ++ progId ++ pdaMarkerBytes) ∧
    digest.length = 32 ∧
    LeanSVM.Ed25519.isOffCurveBytes digest = true ∧
    (∀ b : Nat, bump.toNat < b → b ≤ 255 →
      LeanSVM.Ed25519.isOffCurveBytes
        (Sha256.hash (seedBytes ++ [UInt8.ofNat b] ++ progId ++ pdaMarkerBytes)) = false) :=
  tryFindPdaLoop_some_spec seedBytes progId 255 (Nat.le_refl _) h

theorem tryFindPda_none_spec (seedBytes progId : List UInt8)
    (h : tryFindPda seedBytes progId = none) :
    ∀ b : Nat, 1 ≤ b → b ≤ 255 →
      LeanSVM.Ed25519.isOffCurveBytes
        (Sha256.hash (seedBytes ++ [UInt8.ofNat b] ++ progId ++ pdaMarkerBytes)) = false :=
  tryFindPdaLoop_none_spec seedBytes progId 255 h

/-- Commit a `tryFindPda` result to `(addressPtr, bumpPtr)` or return error `1` unchanged. -/
def applyPdaResult (addressPtr bumpPtr : UInt64) (s : SvmState) :
    Option (List UInt8 × UInt8) → SvmStep UInt64
  | none => .ok 1 s
  | some (digest, bump) =>
    if addressPtr == 0 || bumpPtr == 0 ||
        (addressPtr.toNat ≤ bumpPtr.toNat && bumpPtr.toNat < addressPtr.toNat + 32) then
      .err Err.invalidInstructionData s
    else .ok 0 ((s.writeU8 bumpPtr bump).writeBytes addressPtr digest)

/-- Run `tryFindPda` on decoded seed bytes and commit via `applyPdaResult`. -/
def tryFindPdaDecoded (programIdPtr addressPtr bumpPtr : UInt64) (s : SvmState) :
    Option (List UInt8) → SvmStep UInt64
  | none => .err Err.invalidInstructionData s
  | some seedBytes =>
    applyPdaResult addressPtr bumpPtr s (tryFindPda seedBytes (s.readBytes programIdPtr 32))

/-- Find the canonical Program Derived Address and bump seed via
    `sol_try_find_program_address(seedsPtr, seedsLen, programIdPtr, addressPtr, bumpPtr)`.
    Matches Agave `SyscallTryFindProgramAddress`:
    - Validates at most 16 input seeds and their pointers and alignment before derivation.
      With 16 seeds every appended bump exceeds the seed bound, so it returns `.ok 1`.
    - Validates output pointers and their disjointness only after finding an off-curve digest.
    - Searches `bump = 255` down to `1` (`tryFindPda seedBytes progId`); on first off-curve
      digest, writes 1B `bump` to `bumpPtr` and 32B `digest` to `addressPtr` and returns `.ok 0 s'`.
    - Invalid pointers, seed lengths, alignment, or overlap return `.err Err.invalidInstructionData s`.
      If no bump succeeds, returns `.ok 1 s` without modifying memory. -/
@[noinline] def sysTryFindProgramAddress
    (seedsPtr seedsLen programIdPtr addressPtr bumpPtr : UInt64)
    (s : SvmState) : SvmStep UInt64 :=
  if programIdPtr == 0 || seedsLen > MAX_PDA_SEEDS ||
     (seedsLen != 0 && (seedsPtr == 0 || seedsPtr.toNat % 8 != 0)) then
    .err Err.invalidInstructionData s
  else
    match decodeSignerSeedGroup s.mem seedsPtr seedsLen.toNat with
    | none => .err Err.invalidInstructionData s
    | some seedBytes =>
      if seedsLen == MAX_PDA_SEEDS then .ok 1 s
      else tryFindPdaDecoded programIdPtr addressPtr bumpPtr s (some seedBytes)

/-- Input null, bounds and alignment checks precede derivation. Output validation follows
    successful derivation, whose writes preserve all bytes outside the address and bump spans. -/
theorem sysTryFindProgramAddress_spec
    (seedsPtr seedsLen programIdPtr addressPtr bumpPtr : UInt64) (s : SvmState) :
    ((programIdPtr = 0 ∨ seedsLen > MAX_PDA_SEEDS ∨ (seedsLen ≠ 0 ∧ seedsPtr = 0) ∨
      (seedsLen ≠ 0 ∧ seedsPtr.toNat % 8 ≠ 0)) →
      sysTryFindProgramAddress seedsPtr seedsLen programIdPtr addressPtr bumpPtr s =
        .err Err.invalidInstructionData s) ∧
    (∀ seedBytes,
      programIdPtr ≠ 0 → seedsLen ≤ MAX_PDA_SEEDS →
      (seedsLen = 0 ∨ (seedsPtr ≠ 0 ∧ seedsPtr.toNat % 8 = 0)) →
      decodeSignerSeedGroup s.mem seedsPtr seedsLen.toNat = some seedBytes →
      ((seedsLen = MAX_PDA_SEEDS ∨ tryFindPda seedBytes (s.readBytes programIdPtr 32) = none) →
        sysTryFindProgramAddress seedsPtr seedsLen programIdPtr addressPtr bumpPtr s = .ok 1 s) ∧
      (∀ digest bump,
        seedsLen < MAX_PDA_SEEDS → addressPtr ≠ 0 → bumpPtr ≠ 0 →
        (bumpPtr.toNat < addressPtr.toNat ∨ addressPtr.toNat + 32 ≤ bumpPtr.toNat) →
        tryFindPda seedBytes (s.readBytes programIdPtr 32) = some (digest, bump) →
        addressPtr.toNat + 32 ≤ 2 ^ 64 →
        ∃ s', sysTryFindProgramAddress seedsPtr seedsLen programIdPtr addressPtr bumpPtr s = .ok 0 s' ∧
          s'.readBytes addressPtr 32 = digest ∧
          s'.readU8 bumpPtr = bump ∧
          LeanSVM.Ed25519.isOffCurveBytes digest = true ∧
          ∀ x : UInt64,
            (x.toNat < addressPtr.toNat ∨ addressPtr.toNat + 32 ≤ x.toNat) →
            x ≠ bumpPtr → s'.mem x = s.mem x)) := by
  constructor
  · intro hBad
    have hInput : (programIdPtr == 0 || seedsLen > MAX_PDA_SEEDS ||
        (seedsLen != 0 && (seedsPtr == 0 || seedsPtr.toNat % 8 != 0))) = true := by
      rcases hBad with hProg | hLen | ⟨hLen, hPtr⟩ | ⟨hLen, hAlign⟩
      · simp [hProg]
      · simp [hLen]
      · simp [hLen, hPtr]
      · simp [hLen, hAlign]
    unfold sysTryFindProgramAddress
    rw [hInput]
    rfl
  · intro seedBytes hProg hLen hSp hDec
    have hInput : (programIdPtr == 0 || seedsLen > MAX_PDA_SEEDS ||
        (seedsLen != 0 && (seedsPtr == 0 || seedsPtr.toNat % 8 != 0))) = false := by
      rcases hSp with hZero | ⟨hPtr, hMod⟩
      · simp [hProg, hZero]
      · simp [hProg, UInt64.not_lt.mpr hLen, hPtr, hMod]
    constructor
    · intro hNone
      unfold sysTryFindProgramAddress
      rw [hInput]
      simp only [Bool.false_eq_true, ↓reduceIte, hDec]
      rcases hNone with hFull | hNone
      · rw [beq_iff_eq.mpr hFull]
        rfl
      · split
        · rfl
        · unfold tryFindPdaDecoded
          dsimp only
          rw [hNone]
          rfl
    · intro digest bump hLt hAddr hBump hDisj hSome hNoWrap
      rcases tryFindPda_some_spec seedBytes (s.readBytes programIdPtr 32) hSome with
        ⟨_, _, _, h32, hOff, _⟩
      have hOverlap : (decide (addressPtr.toNat ≤ bumpPtr.toNat) &&
          decide (bumpPtr.toNat < addressPtr.toNat + 32)) = false := by
        rcases hDisj with hLo | hHi
        · simp [Nat.not_le.mpr hLo]
        · simp [Nat.not_lt.mpr hHi]
      have hEq : sysTryFindProgramAddress seedsPtr seedsLen programIdPtr addressPtr bumpPtr s =
          SvmStep.ok 0 ((s.writeU8 bumpPtr bump).writeBytes addressPtr digest) := by
        unfold sysTryFindProgramAddress
        rw [hInput]
        simp only [Bool.false_eq_true, ↓reduceIte, hDec]
        rw [beq_false_of_ne (UInt64.ne_of_lt hLt)]
        simp only [Bool.false_eq_true, ↓reduceIte]
        unfold tryFindPdaDecoded
        dsimp only
        rw [hSome]
        unfold applyPdaResult
        simp only [beq_false_of_ne hAddr, beq_false_of_ne hBump, hOverlap,
          Bool.false_or, Bool.false_eq_true, ↓reduceIte]
      refine ⟨(s.writeU8 bumpPtr bump).writeBytes addressPtr digest, hEq, ?_, ?_, hOff, ?_⟩
      · have hrb := SvmState.readBytes_writeBytes_same (s.writeU8 bumpPtr bump) addressPtr digest
          (by
            rw [h32]
            exact hNoWrap)
        rwa [h32] at hrb
      · unfold SvmState.readU8
        rw [SvmState.writeBytes_mem_outside (s.writeU8 bumpPtr bump) addressPtr digest bumpPtr
              (by
                rw [h32]
                exact hNoWrap)
              (by
                rw [h32]
                exact hDisj)]
        simp [SvmState.writeU8]
      · intro x hOutAddr hNeBump
        rw [SvmState.writeBytes_mem_outside (s.writeU8 bumpPtr bump) addressPtr digest x
              (by
                rw [h32]
                exact hNoWrap)
              (by
                rw [h32]
                exact hOutAddr)]
        simp [SvmState.writeU8, hNeBump]

/-- Writeback mode for a CPI from `s` to `inv`: `.committed` iff the callee program is
    registered in `s.linkedCalleeProgs`, else `.direct`. -/
def cpiModeOf (s : SvmState) (inv : CpiInvocation) : CpiWritebackMode :=
  if s.linkedCalleeProgs.contains (memReadBytes s.mem inv.progKeyPtr 32) then
    .committed
  else .direct

theorem cpiModeOf_with_cpiHandler (s : SvmState)
    (h : (UInt64 → UInt8) → CpiInvocation → UInt64 × (UInt64 → UInt8)) (inv : CpiInvocation) :
    cpiModeOf { s with cpiHandler := h } inv = cpiModeOf s inv := rfl

theorem cpiModeOf_with_cpiReturnDataHandler (s : SvmState)
    (h : (UInt64 → UInt8) → CpiInvocation → Option (List UInt8 × List UInt8))
    (inv : CpiInvocation) :
    cpiModeOf { s with cpiReturnDataHandler := h } inv = cpiModeOf s inv := rfl

/-- Cross-program invocation via `sol_invoke_signed_c`.
    Decodes `SolInstruction` and all `infosLen` `SolAccountInfo` structs from `s.mem`,
    pins every account pointer and authoritative caller slot (`cpiAccountInfosValid`),
    enforces Agave's CPI privilege-escalation guard (`cpiPrivilegesValid`),
    invokes `s.cpiHandler`, enforces Agave's 20 MiB per-transaction data-allocation budget
    (`MAX_TX_DATA_ALLOC`), and commits memory updates strictly within Agave's
    writable-account writeback boundary (`cpiAddrWritable`). -/
@[noinline] def sysInvokeSignedC (ixPtr infosPtr infosLen seedsPtr seedsLen : UInt64)
    (s : SvmState) : SvmStep UInt64 :=
  if ixPtr == 0 || (infosLen != 0 && infosPtr == 0) || infosLen > 255 then
    .err 1 s
  else
    let inv := decodeCpiInvocation s.mem ixPtr infosPtr infosLen seedsPtr seedsLen
      s.callerProgramId s.txDataAllocated s.callerSlotPrivileges
      s.slot s.epochStartTimestamp s.epoch s.leaderScheduleEpoch s.unixTimestamp s.rent
      s.callerSlotOrigDataLens
    if !cpiPrivilegesValid s.mem inv || !cpiAccountInfosValid s.mem inv then
      .err 1 s
    else if s.cpiBaselineMem.isSome &&
        !cpiDirectDiffValid (s.cpiBaselineMem.getD s.mem) s.mem s.callerProgramId
          s.cpiBaselineSlots then
      .err 1 s
    else
      let (rc, proposedMem) := s.cpiHandler s.mem inv
      if rc != 0 then
        .err rc s
      else if cpiModeOf s inv == .committed &&
          !cpiCommittedWritebackOk s.mem proposedMem inv then
        .err 1 s
      else
        let active := cpiActiveInfos s.mem inv
        let growth := cpiTotalDataIncrease s.mem proposedMem inv active
        let newTxAlloc := s.txDataAllocated + growth
        if !cpiDataLensValid s.mem proposedMem inv active then
          .err 1 s
        else if newTxAlloc < s.txDataAllocated || newTxAlloc > MAX_TX_DATA_ALLOC then
          .err 1 s
        else
          let windows := active.filterMap (cpiWriteWindowOf s.mem proposedMem inv · (cpiModeOf s inv))
          let (nextRetData, nextRetProgId) :=
            match s.cpiReturnDataHandler s.mem inv with
            | none => ([], [])
            | some (pid, rdata) =>
              if rdata.isEmpty then ([], []) else (rdata, pid)
          let newMem := fun a =>
            if windows.any (·.contains a) then proposedMem a else s.mem a
          .ok 0 { s with
            mem := newMem,
            txDataAllocated := newTxAlloc,
            returnData := nextRetData,
            returnDataProgramId := nextRetProgId,
            cpiBaselineMem := if s.cpiBaselineMem.isSome then some newMem else s.cpiBaselineMem,
            cpiTrace := s.cpiTrace ++ [inv] }

/-- Invalid pointer geometry or an unknown authoritative caller slot rejects before the callee runs. -/
theorem sysInvokeSignedC_rejects_invalid_account_infos
    (ixPtr infosPtr infosLen seedsPtr seedsLen : UInt64) (s : SvmState)
    (invalid : cpiAccountInfosValid s.mem
      (decodeCpiInvocation s.mem ixPtr infosPtr infosLen seedsPtr seedsLen
        s.callerProgramId s.txDataAllocated s.callerSlotPrivileges
        s.slot s.epochStartTimestamp s.epoch s.leaderScheduleEpoch s.unixTimestamp s.rent
        s.callerSlotOrigDataLens) = false) :
    sysInvokeSignedC ixPtr infosPtr infosLen seedsPtr seedsLen s = .err 1 s := by
  unfold sysInvokeSignedC
  split
  · rfl
  · dsimp only
    simp only [invalid, Bool.not_false, Bool.or_true, ↓reduceIte]

/-- Every successful CPI has pinned pointers and resolves every authoritative caller slot. -/
theorem sysInvokeSignedC_account_infos_valid
    (ixPtr infosPtr infosLen seedsPtr seedsLen : UInt64) (s t : SvmState) (rc : UInt64)
    (run : sysInvokeSignedC ixPtr infosPtr infosLen seedsPtr seedsLen s = .ok rc t) :
    cpiAccountInfosValid s.mem (decodeCpiInvocation s.mem ixPtr infosPtr infosLen seedsPtr seedsLen
      s.callerProgramId s.txDataAllocated s.callerSlotPrivileges
      s.slot s.epochStartTimestamp s.epoch s.leaderScheduleEpoch s.unixTimestamp s.rent
      s.callerSlotOrigDataLens) = true := by
  cases valid : cpiAccountInfosValid s.mem (decodeCpiInvocation s.mem ixPtr infosPtr infosLen seedsPtr seedsLen
      s.callerProgramId s.txDataAllocated s.callerSlotPrivileges
      s.slot s.epochStartTimestamp s.epoch s.leaderScheduleEpoch s.unixTimestamp s.rent
      s.callerSlotOrigDataLens) with
  | true => rfl
  | false =>
    rw [sysInvokeSignedC_rejects_invalid_account_infos ixPtr infosPtr infosLen seedsPtr seedsLen s valid] at run
    cases run

/-- **THEOREM (`sysInvokeSignedC_preserves_non_writable` — Universal Agave Write-Protection Frame)**:
    For ANY `s : SvmState` (quantified over ALL possible `s.cpiHandler` callees — even adversarial
    unknown programs!), if `sysInvokeSignedC` succeeds with `(rc, s')`, then:
    - If `rc ≠ 0`, `s' = s` (failed CPI mutates nothing).
    - If `rc = 0`, EVERY address `a` outside the callee-writable `SolAccountInfo` fields (read-only
      accounts, accounts passed read-only in `SolAccountMeta`, stack buffers, and non-CPI accounts)
      satisfies `s'.mem a = s.mem a`! -/
theorem sysInvokeSignedC_preserves_non_writable
    (ixPtr infosPtr infosLen seedsPtr seedsLen : UInt64) (s s' : SvmState) (rc : UInt64)
    (hstep : sysInvokeSignedC ixPtr infosPtr infosLen seedsPtr seedsLen s = .ok rc s') :
    (rc ≠ 0 → s' = s) ∧
    (∀ a : UInt64,
      let inv := decodeCpiInvocation s.mem ixPtr infosPtr infosLen seedsPtr seedsLen
        s.callerProgramId s.txDataAllocated s.callerSlotPrivileges
        s.slot s.epochStartTimestamp s.epoch s.leaderScheduleEpoch s.unixTimestamp s.rent
        s.callerSlotOrigDataLens
      let proposedMem := (s.cpiHandler s.mem inv).2
      cpiAddrWritable s.mem proposedMem inv a (cpiModeOf s inv) = false →
      s'.mem a = s.mem a) := by
  unfold sysInvokeSignedC at hstep
  split at hstep
  · cases hstep
  · dsimp only at hstep
    split at hstep
    · cases hstep
    · split at hstep
      · cases hstep
      · split at hstep
        · cases hstep
        · split at hstep
          · cases hstep
          · split at hstep
            · cases hstep
            · split at hstep
              · cases hstep
              · cases hstep
                constructor
                · intro hne
                  exact absurd rfl hne
                · intro a inv proposedMem hnw
                  dsimp only at hnw ⊢
                  rw [filterMap_any_contains_eq_cpiAddrWritable (mode := cpiModeOf s inv)]
                  change (if cpiAddrWritable s.mem proposedMem inv a (cpiModeOf s inv) then
                    proposedMem a else s.mem a) = s.mem a
                  rw [hnw]
                  rfl

private theorem cpiMetaAllowsWrite_decode_extra (mem m2 : UInt64 → UInt8)
    (ixPtr infosPtr infosLen seedsPtr seedsLen : UInt64)
    (pid : List UInt8) (tx : UInt64) (priv : UInt64 → Option (Bool × Bool))
    (slot ets ep ldr uts : UInt64) (rent : RentSysvar) (orig : UInt64 → Option UInt64)
    (info : CpiAccountInfo) :
    cpiMetaAllowsWrite m2
      (decodeCpiInvocation mem ixPtr infosPtr infosLen seedsPtr seedsLen pid tx priv
        slot ets ep ldr uts rent orig) info =
    cpiMetaAllowsWrite m2
      (decodeCpiInvocation mem ixPtr infosPtr infosLen seedsPtr seedsLen pid tx priv) info := by
  unfold cpiMetaAllowsWrite decodeCpiInvocation
  rfl

private theorem cpiModeOf_decode_extra (s : SvmState) (mem : UInt64 → UInt8)
    (ixPtr infosPtr infosLen seedsPtr seedsLen : UInt64)
    (pid : List UInt8) (tx : UInt64) (priv : UInt64 → Option (Bool × Bool))
    (slot ets ep ldr uts : UInt64) (rent : RentSysvar) (orig : UInt64 → Option UInt64) :
    cpiModeOf s
      (decodeCpiInvocation mem ixPtr infosPtr infosLen seedsPtr seedsLen pid tx priv
        slot ets ep ldr uts rent orig) =
    cpiModeOf s
      (decodeCpiInvocation mem ixPtr infosPtr infosLen seedsPtr seedsLen pid tx priv) := by
  unfold cpiModeOf decodeCpiInvocation
  rfl

private theorem decodeCpiInvocation_infos_extra (mem : UInt64 → UInt8)
    (ixPtr infosPtr infosLen seedsPtr seedsLen : UInt64)
    (pid : List UInt8) (tx : UInt64) (priv : UInt64 → Option (Bool × Bool))
    (slot ets ep ldr uts : UInt64) (rent : RentSysvar) (orig : UInt64 → Option UInt64) :
    (decodeCpiInvocation mem ixPtr infosPtr infosLen seedsPtr seedsLen pid tx priv
        slot ets ep ldr uts rent orig).infos =
    (decodeCpiInvocation mem ixPtr infosPtr infosLen seedsPtr seedsLen pid tx priv).infos := by
  unfold decodeCpiInvocation
  rfl

private theorem decodeCpiInvocation_progKeyPtr_extra (mem : UInt64 → UInt8)
    (ixPtr infosPtr infosLen seedsPtr seedsLen : UInt64)
    (pid : List UInt8) (tx : UInt64) (priv : UInt64 → Option (Bool × Bool))
    (slot ets ep ldr uts : UInt64) (rent : RentSysvar) (orig : UInt64 → Option UInt64) :
    (decodeCpiInvocation mem ixPtr infosPtr infosLen seedsPtr seedsLen pid tx priv
        slot ets ep ldr uts rent orig).progKeyPtr =
    (decodeCpiInvocation mem ixPtr infosPtr infosLen seedsPtr seedsLen pid tx priv).progKeyPtr := by
  unfold decodeCpiInvocation
  rfl

private theorem decodeCpiInvocation_metasPtr_extra (mem : UInt64 → UInt8)
    (ixPtr infosPtr infosLen seedsPtr seedsLen : UInt64)
    (pid : List UInt8) (tx : UInt64) (priv : UInt64 → Option (Bool × Bool))
    (slot ets ep ldr uts : UInt64) (rent : RentSysvar) (orig : UInt64 → Option UInt64) :
    (decodeCpiInvocation mem ixPtr infosPtr infosLen seedsPtr seedsLen pid tx priv
        slot ets ep ldr uts rent orig).metasPtr =
    (decodeCpiInvocation mem ixPtr infosPtr infosLen seedsPtr seedsLen pid tx priv).metasPtr := by
  unfold decodeCpiInvocation
  rfl

private theorem decodeCpiInvocation_metasLen_extra (mem : UInt64 → UInt8)
    (ixPtr infosPtr infosLen seedsPtr seedsLen : UInt64)
    (pid : List UInt8) (tx : UInt64) (priv : UInt64 → Option (Bool × Bool))
    (slot ets ep ldr uts : UInt64) (rent : RentSysvar) (orig : UInt64 → Option UInt64) :
    (decodeCpiInvocation mem ixPtr infosPtr infosLen seedsPtr seedsLen pid tx priv
        slot ets ep ldr uts rent orig).metasLen =
    (decodeCpiInvocation mem ixPtr infosPtr infosLen seedsPtr seedsLen pid tx priv).metasLen := by
  unfold decodeCpiInvocation
  rfl

/-- **THEOREM (`sysInvokeSignedC_readonly_account_preserved`)**:
    Corollary of `sysInvokeSignedC_preserves_non_writable`: if EVERY `SolAccountInfo` in a CPI
    call has `isWritable = false`, then `s'.mem = s.mem` for ALL `cpiHandler`s. -/
theorem sysInvokeSignedC_readonly_account_preserved
    (ixPtr infosPtr infosLen seedsPtr seedsLen : UInt64) (s s' : SvmState) (rc : UInt64)
    (hstep : sysInvokeSignedC ixPtr infosPtr infosLen seedsPtr seedsLen s = .ok rc s')
    (hro : ∀ info ∈ (decodeCpiInvocation s.mem ixPtr infosPtr infosLen seedsPtr seedsLen
      s.callerProgramId s.txDataAllocated s.callerSlotPrivileges).infos,
      (cpiCallerPrivileges s.callerSlotPrivileges s.mem info).2 = false) :
    ∀ a : UInt64, s'.mem a = s.mem a := by
  intro a
  have hframe := (sysInvokeSignedC_preserves_non_writable ixPtr infosPtr infosLen seedsPtr seedsLen s s' rc hstep).2 a
  apply hframe
  unfold cpiAddrWritable
  rw [List.any_eq_false]
  intro info hmem
  have hInfoMem := cpiActiveInfos_mem hmem
  rw [decodeCpiInvocation_infos_extra] at hInfoMem
  have hPriv := hro info hInfoMem
  have hPrivSlot : (decodeCpiInvocation s.mem ixPtr infosPtr infosLen seedsPtr seedsLen
      s.callerProgramId s.txDataAllocated s.callerSlotPrivileges).callerSlotPrivileges =
      s.callerSlotPrivileges := by
    unfold decodeCpiInvocation
    rfl
  unfold cpiAccountWritable cpiWriteWindowOf
  rw [cpiMetaAllowsWrite_decode_extra]
  have hMawFalse : cpiMetaAllowsWrite s.mem
      (decodeCpiInvocation s.mem ixPtr infosPtr infosLen seedsPtr seedsLen
        s.callerProgramId s.txDataAllocated s.callerSlotPrivileges) info = false := by
    unfold cpiMetaAllowsWrite
    rw [hPrivSlot, hPriv]
    rfl
  rw [hMawFalse]
  simp

/-- **THEOREM (`sysInvokeSignedC_callee_readonly_meta_preserved`)**:
    Even when the caller holds `info.isWritable = true`, if EVERY `SolAccountMeta` passed to the
    callee has `isWritable = false` (or `metasLen = 0` / `metasPtr = 0`), then `s'.mem = s.mem`
    for ALL `cpiHandler`s (including adversarial callees)! -/
theorem sysInvokeSignedC_callee_readonly_meta_preserved
    (ixPtr infosPtr infosLen seedsPtr seedsLen : UInt64) (s s' : SvmState) (rc : UInt64)
    (hstep : sysInvokeSignedC ixPtr infosPtr infosLen seedsPtr seedsLen s = .ok rc s')
    (hroMeta :
      let inv := decodeCpiInvocation s.mem ixPtr infosPtr infosLen seedsPtr seedsLen
        s.callerProgramId s.txDataAllocated s.callerSlotPrivileges
      ∀ m ∈ decodeCpiMetas s.mem inv.metasPtr inv.metasLen.toNat, m.isWritable = false) :
    ∀ a : UInt64, s'.mem a = s.mem a := by
  intro a
  have hframe := (sysInvokeSignedC_preserves_non_writable ixPtr infosPtr infosLen seedsPtr seedsLen s s' rc hstep).2 a
  apply hframe
  unfold cpiAddrWritable
  rw [List.any_eq_false]
  intro info _
  have hAllF : (decodeCpiMetas s.mem
      (decodeCpiInvocation s.mem ixPtr infosPtr infosLen seedsPtr seedsLen
        s.callerProgramId s.txDataAllocated s.callerSlotPrivileges
        s.slot s.epochStartTimestamp s.epoch s.leaderScheduleEpoch
        s.unixTimestamp s.rent s.callerSlotOrigDataLens).metasPtr
      (decodeCpiInvocation s.mem ixPtr infosPtr infosLen seedsPtr seedsLen
        s.callerProgramId s.txDataAllocated s.callerSlotPrivileges
        s.slot s.epochStartTimestamp s.epoch s.leaderScheduleEpoch
        s.unixTimestamp s.rent s.callerSlotOrigDataLens).metasLen.toNat).any
      (fun m => m.isWritable && memEq32 s.mem info.keyPtr m.pubkeyPtr) = false := by
    rw [decodeCpiInvocation_metasPtr_extra, decodeCpiInvocation_metasLen_extra, List.any_eq_false]
    intro m hm
    simp [hroMeta m hm]
  simp [cpiAccountWritable, cpiWriteWindowOf, cpiMetaAllowsWrite, hAllF]

/-- **THEOREM (`sysInvokeSignedC_preserves_caller_meta` — Universal Caller Frame/Metadata Isolation, A3/C10)**:
    For ANY `s : SvmState` (quantified over ALL possible `s.cpiHandler` callees — even adversarial
    unknown programs!), `sysInvokeSignedC` NEVER mutates `stackSp`, `slot`, `epochStartTimestamp`,
    `epoch`, `leaderScheduleEpoch`, `unixTimestamp`, `rent`, `callerProgramId`, or `cpiHandler`! -/
theorem sysInvokeSignedC_preserves_caller_meta
    (ixPtr infosPtr infosLen seedsPtr seedsLen : UInt64) (s s' : SvmState) (rc : UInt64)
    (hstep : sysInvokeSignedC ixPtr infosPtr infosLen seedsPtr seedsLen s = .ok rc s') :
    s'.stackSp = s.stackSp ∧
    s'.slot = s.slot ∧
    s'.epochStartTimestamp = s.epochStartTimestamp ∧
    s'.epoch = s.epoch ∧
    s'.leaderScheduleEpoch = s.leaderScheduleEpoch ∧
    s'.unixTimestamp = s.unixTimestamp ∧
    s'.rent = s.rent ∧
    s'.callerProgramId = s.callerProgramId ∧
    s'.cpiHandler = s.cpiHandler := by
  unfold sysInvokeSignedC at hstep
  split at hstep
  · cases hstep
  · dsimp only at hstep
    split at hstep
    · cases hstep
    · split at hstep
      · cases hstep
      · split at hstep
        · cases hstep
        · split at hstep
          · cases hstep
          · split at hstep
            · cases hstep
            · split at hstep
              · cases hstep
              · cases hstep
                exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **THEOREM (`sysInvokeSignedC_preserves_foreign_account_data` — Universal Agave Ownership Isolation, A3/C10)**:
    For ANY `s : SvmState` (quantified over ALL possible `s.cpiHandler` callees!), any memory address
    `a` that is NOT in the 8-byte `lamports` slot of a writable account, and NOT inside any
    callee-owned writable account (`memEq32 s.mem info.ownerPtr inv.progKeyPtr = true`), is
    GUARANTEED byte-for-byte unchanged (`s'.mem a = s.mem a`) after `sysInvokeSignedC`!
    In particular, an SPL Token or System Program CPI can NEVER mutate a caller-program-owned
    state account's `data`, `data_len`, or `owner` — even if accidentally passed writable! -/
theorem sysInvokeSignedC_preserves_foreign_account_data
    (ixPtr infosPtr infosLen seedsPtr seedsLen : UInt64) (s s' : SvmState) (rc : UInt64)
    (hstep : sysInvokeSignedC ixPtr infosPtr infosLen seedsPtr seedsLen s = .ok rc s')
    (a : UInt64)
    (hForeign :
      let inv := decodeCpiInvocation s.mem ixPtr infosPtr infosLen seedsPtr seedsLen
        s.callerProgramId s.txDataAllocated s.callerSlotPrivileges
      ∀ info ∈ inv.infos,
        cpiMetaAllowsWrite s.mem inv info = true →
        ¬ (a - info.lamportsPtr < 8) ∧
        ((memEq32 s.mem info.ownerPtr inv.progKeyPtr = false ∧
          cpiModeOf s inv = .direct) ∨
         (info.dataLen ≤ info.dataLen + MAX_PERMITTED_DATA_INCREASE ∧
          ¬ (a - info.ownerPtr < 32) ∧
          ¬ (a - (info.infoPtr + 16) < 8) ∧
          ¬ (a - (info.lamportsPtr + 8) < 8) ∧
          ¬ (a - info.dataPtr < info.dataLen + MAX_PERMITTED_DATA_INCREASE)))) :
    s'.mem a = s.mem a := by
  have hframe := (sysInvokeSignedC_preserves_non_writable ixPtr infosPtr infosLen seedsPtr seedsLen s s' rc hstep).2 a
  apply hframe
  unfold cpiAddrWritable
  rw [List.any_eq_false]
  intro info hmem
  unfold cpiAccountWritable cpiWriteWindowOf
  rw [cpiMetaAllowsWrite_decode_extra]
  cases hmaw : cpiMetaAllowsWrite s.mem _ info with
  | false => simp
  | true =>
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, CpiWriteWindow.contains]
    have hInfoMem := cpiActiveInfos_mem hmem
    rw [decodeCpiInvocation_infos_extra] at hInfoMem
    have ⟨hNoLamp, hOwnOrOut⟩ := hForeign info hInfoMem hmaw
    have hLampF : decide (a - info.lamportsPtr < 8) = false := decide_eq_false hNoLamp
    simp only [hLampF, Bool.and_false, Bool.false_or]
    rcases hOwnOrOut with ⟨hNotOwn, hMode⟩ | ⟨hNoWrap, hNoOwn, hNoLen1, hNoLen2, hNoData⟩
    · rw [decodeCpiInvocation_progKeyPtr_extra, cpiModeOf_decode_extra]
      simp [hNotOwn, hMode,
        show (CpiWritebackMode.direct == CpiWritebackMode.committed) = false from rfl]
    · rw [decodeCpiInvocation_progKeyPtr_extra, cpiModeOf_decode_extra]
      by_cases hOwn : memEq32 s.mem info.ownerPtr
          (decodeCpiInvocation s.mem ixPtr infosPtr infosLen seedsPtr seedsLen
            s.callerProgramId s.txDataAllocated s.callerSlotPrivileges).progKeyPtr = true
      · simp only [hOwn, ↓reduceIte, Bool.or_true]
        have hMaxLe : cpiWritebackDataLen info.dataLen
          (memReadU64 (s.cpiHandler s.mem
            (decodeCpiInvocation s.mem ixPtr infosPtr infosLen seedsPtr seedsLen
              s.callerProgramId s.txDataAllocated s.callerSlotPrivileges
              s.slot s.epochStartTimestamp s.epoch s.leaderScheduleEpoch
              s.unixTimestamp s.rent s.callerSlotOrigDataLens)).2 (info.infoPtr + 16))
          ≤ info.dataLen + MAX_PERMITTED_DATA_INCREASE := cpiWritebackDataLen_le hNoWrap
        have hDataF : ¬ (a - info.dataPtr < _) := fun hlt => hNoData (UInt64.lt_of_lt_of_le hlt hMaxLe)
        simp [decide_eq_false hNoOwn, decide_eq_false hNoLen1, decide_eq_false hNoLen2,
              decide_eq_false hDataF]
      · have hOwnF := Bool.eq_false_iff.mpr hOwn
        have hMaxLe :
            (if cpiModeOf s (decodeCpiInvocation s.mem ixPtr infosPtr infosLen seedsPtr seedsLen
                s.callerProgramId s.txDataAllocated s.callerSlotPrivileges) == CpiWritebackMode.committed then
              cpiWritebackDataLen info.dataLen
                (memReadU64 (s.cpiHandler s.mem
                  (decodeCpiInvocation s.mem ixPtr infosPtr infosLen seedsPtr seedsLen
                    s.callerProgramId s.txDataAllocated s.callerSlotPrivileges
                    s.slot s.epochStartTimestamp s.epoch s.leaderScheduleEpoch
                    s.unixTimestamp s.rent s.callerSlotOrigDataLens)).2 (info.infoPtr + 16))
            else 0) ≤ info.dataLen + MAX_PERMITTED_DATA_INCREASE := by
          split
          · exact cpiWritebackDataLen_le hNoWrap
          · exact UInt64.zero_le
        have hDataF : ¬ (a - info.dataPtr < _) :=
          fun hlt => hNoData (UInt64.lt_of_lt_of_le hlt hMaxLe)
        simp [hOwnF, decide_eq_false hNoOwn, decide_eq_false hNoLen1,
          decide_eq_false hNoLen2, decide_eq_false hDataF]

/-- Policy predicate on `SvmState.cpiReturnDataHandler`: whenever a CPI callee sets non-empty
    return data, its `returnDataProgramId` equals the invoked callee program ID
    `memReadBytes mem inv.progKeyPtr 32` (direct callee `sol_set_return_data` semantics). -/
def CpiReturnDataFromCallee
    (hRet : (UInt64 → UInt8) → CpiInvocation → Option (List UInt8 × List UInt8)) : Prop :=
  ∀ mem inv pid rdata, hRet mem inv = some (pid, rdata) →
    rdata = [] ∨ pid = memReadBytes mem inv.progKeyPtr 32

/-- **THEOREM (`sysInvokeSignedC_returnData_spec` — Agave CPI Return-Data Clearing & Attribution)**:
    When `sysInvokeSignedC` succeeds with `rc = 0`, `s'.cpiReturnDataHandler = s.cpiReturnDataHandler`,
    pre-CPI `s.returnData` / `s.returnDataProgramId` are cleared, and `s'.returnData` /
    `s'.returnDataProgramId` come strictly from `s.cpiReturnDataHandler s.mem inv`:
    - `none` (or empty payload `[]`) yields `s'.returnData = [] ∧ s'.returnDataProgramId = []`;
    - `some (pid, rdata)` with `rdata ≠ []` yields `s'.returnData = rdata ∧ s'.returnDataProgramId = pid`. -/
theorem sysInvokeSignedC_returnData_spec
    (ixPtr infosPtr infosLen seedsPtr seedsLen : UInt64) (s s' : SvmState)
    (hstep : sysInvokeSignedC ixPtr infosPtr infosLen seedsPtr seedsLen s = .ok 0 s') :
    let inv := decodeCpiInvocation s.mem ixPtr infosPtr infosLen seedsPtr seedsLen
      s.callerProgramId s.txDataAllocated s.callerSlotPrivileges
      s.slot s.epochStartTimestamp s.epoch s.leaderScheduleEpoch s.unixTimestamp s.rent
      s.callerSlotOrigDataLens
    s'.cpiReturnDataHandler = s.cpiReturnDataHandler ∧
    (s.cpiReturnDataHandler s.mem inv = none →
      s'.returnData = [] ∧ s'.returnDataProgramId = []) ∧
    (∀ pid rdata, s.cpiReturnDataHandler s.mem inv = some (pid, rdata) →
      (rdata = [] → s'.returnData = [] ∧ s'.returnDataProgramId = []) ∧
      (rdata ≠ [] → s'.returnData = rdata ∧ s'.returnDataProgramId = pid)) := by
  unfold sysInvokeSignedC at hstep
  split at hstep
  · cases hstep
  · dsimp only at hstep
    split at hstep
    · cases hstep
    · split at hstep
      · cases hstep
      · split at hstep
        · cases hstep
        · split at hstep
          · cases hstep
          · split at hstep
            · cases hstep
            · split at hstep
              · cases hstep
              · cases hstep
                refine ⟨rfl, ?_, ?_⟩
                · intro hNone
                  simp [hNone]
                · intro pid rdata hSome
                  simp only [hSome, List.isEmpty_iff]
                  by_cases hEmp : rdata = []
                  · simp [hEmp]
                  · simp [hEmp]

/-- **THEOREM (`sysInvokeSignedC_clears_stale_returnData`)**:
    If `s.cpiReturnDataHandler s.mem inv = none` (in particular under the default
    `fun _ _ => none`), any pre-CPI return data in `s` is cleared on CPI commit:
    `s'.returnData = [] ∧ s'.returnDataProgramId = []`. -/
theorem sysInvokeSignedC_clears_stale_returnData
    (ixPtr infosPtr infosLen seedsPtr seedsLen : UInt64) (s s' : SvmState)
    (hstep : sysInvokeSignedC ixPtr infosPtr infosLen seedsPtr seedsLen s = .ok 0 s')
    (hNone : s.cpiReturnDataHandler s.mem
      (decodeCpiInvocation s.mem ixPtr infosPtr infosLen seedsPtr seedsLen
        s.callerProgramId s.txDataAllocated s.callerSlotPrivileges
        s.slot s.epochStartTimestamp s.epoch s.leaderScheduleEpoch s.unixTimestamp s.rent
        s.callerSlotOrigDataLens) = none) :
    s'.returnData = [] ∧ s'.returnDataProgramId = [] :=
  (sysInvokeSignedC_returnData_spec ixPtr infosPtr infosLen seedsPtr seedsLen s s' hstep).2.1 hNone

/-- **THEOREM (`sysInvokeSignedC_returnData_from_callee`)**:
    Under `CpiReturnDataFromCallee s.cpiReturnDataHandler`, after `sysInvokeSignedC ... s = .ok 0 s'`,
    either the return data is empty (`s'.returnData = []`) OR `s'.returnDataProgramId` is
    the exact 32-byte callee program ID at `inv.progKeyPtr`! -/
theorem sysInvokeSignedC_returnData_from_callee
    (ixPtr infosPtr infosLen seedsPtr seedsLen : UInt64) (s s' : SvmState)
    (hPol : CpiReturnDataFromCallee s.cpiReturnDataHandler)
    (hstep : sysInvokeSignedC ixPtr infosPtr infosLen seedsPtr seedsLen s = .ok 0 s') :
    let inv := decodeCpiInvocation s.mem ixPtr infosPtr infosLen seedsPtr seedsLen
      s.callerProgramId s.txDataAllocated s.callerSlotPrivileges
      s.slot s.epochStartTimestamp s.epoch s.leaderScheduleEpoch s.unixTimestamp s.rent
      s.callerSlotOrigDataLens
    s'.returnData = [] ∨ s'.returnDataProgramId = memReadBytes s.mem inv.progKeyPtr 32 := by
  have hSpec := sysInvokeSignedC_returnData_spec ixPtr infosPtr infosLen seedsPtr seedsLen s s' hstep
  dsimp only
  cases hCall : s.cpiReturnDataHandler s.mem
      (decodeCpiInvocation s.mem ixPtr infosPtr infosLen seedsPtr seedsLen
        s.callerProgramId s.txDataAllocated s.callerSlotPrivileges
        s.slot s.epochStartTimestamp s.epoch s.leaderScheduleEpoch s.unixTimestamp s.rent
        s.callerSlotOrigDataLens) with
  | none =>
    exact Or.inl (hSpec.2.1 hCall).1
  | some p =>
    rcases p with ⟨pid, rdata⟩
    have hPair := hSpec.2.2 pid rdata hCall
    by_cases hEmp : rdata = []
    · exact Or.inl (hPair.1 hEmp).1
    · rcases hPol _ _ pid rdata hCall with rfl | hPid
      · exact absurd rfl hEmp
      · exact Or.inr ((hPair.2 hEmp).2.trans hPid)

/-- **THEOREM (`sysInvokeSignedC_cpiTrace_spec` — Ghost CPI Trace Logging)**:
    For ANY `s : SvmState` (quantified over ALL possible `s.cpiHandler` callees):
    - On `rc = 0` commit, `s'.cpiTrace = s.cpiTrace ++ [inv]` where `inv` is the decoded `CpiInvocation`.
    - On `rc ≠ 0` (null/bounds errors, failed `cpiPrivilegesValid`, nonzero `cpiHandler` return,
      or `MAX_TX_DATA_ALLOC` overflow), `s'.cpiTrace = s.cpiTrace`. -/
theorem sysInvokeSignedC_cpiTrace_spec
    (ixPtr infosPtr infosLen seedsPtr seedsLen : UInt64) (s s' : SvmState) (rc : UInt64)
    (hstep : sysInvokeSignedC ixPtr infosPtr infosLen seedsPtr seedsLen s = .ok rc s') :
    let inv := decodeCpiInvocation s.mem ixPtr infosPtr infosLen seedsPtr seedsLen
      s.callerProgramId s.txDataAllocated s.callerSlotPrivileges
      s.slot s.epochStartTimestamp s.epoch s.leaderScheduleEpoch s.unixTimestamp s.rent
      s.callerSlotOrigDataLens
    (rc = 0 → s'.cpiTrace = s.cpiTrace ++ [inv]) ∧
    (rc ≠ 0 → s'.cpiTrace = s.cpiTrace) := by
  unfold sysInvokeSignedC at hstep
  split at hstep
  · cases hstep
  · dsimp only at hstep
    split at hstep
    · cases hstep
    · split at hstep
      · cases hstep
      · split at hstep
        · cases hstep
        · split at hstep
          · cases hstep
          · split at hstep
            · cases hstep
            · split at hstep
              · cases hstep
              · cases hstep
                exact ⟨fun _ => rfl, fun h => absurd rfl h⟩

private def readLeU64Byte (v : UInt64) (off : UInt64) : UInt8 :=
  (v >>> (off * 8)).toUInt8

private def readTokProgByte (off : UInt64) : UInt8 :=
  if off < 8 then readLeU64Byte 0x93a165d7e1f6dd06 off
  else if off < 16 then readLeU64Byte 0xac79ebce46e1cbd9 (off - 8)
  else if off < 24 then readLeU64Byte 0x91375b5fed85b41c (off - 16)
  else if off < 32 then readLeU64Byte 0xa900ff7e85f58c3a (off - 24)
  else 0

private def readTok2022ProgByte (off : UInt64) : UInt8 :=
  if off < 8 then readLeU64Byte 0xde8f75eee1f6dd06 off
  else if off < 16 then readLeU64Byte 0xdacd6ce4bc5d4218 (off - 8)
  else if off < 24 then readLeU64Byte 0x270db9834dfc1ab6 (off - 16)
  else if off < 32 then readLeU64Byte 0xfc8ba1d828f9bdfe (off - 24)
  else 0

private def readMetaByte (keyPtr : UInt64) (w sig : UInt8) (off : UInt64) : UInt8 :=
  if off < 8 then readLeU64Byte keyPtr off
  else if off == 8 then w
  else if off == 9 then sig
  else 0

private def readInfoByte (acc len : UInt64) (sig w : UInt8) (off : UInt64) : UInt8 :=
  if off < 8 then readLeU64Byte (acc + 8) off
  else if off < 16 then readLeU64Byte (acc + 72) (off - 8)
  else if off < 24 then readLeU64Byte len (off - 16)
  else if off < 32 then readLeU64Byte (acc + 88) (off - 24)
  else if off < 40 then readLeU64Byte (acc + 40) (off - 32)
  else if off == 48 then sig
  else if off == 49 then w
  else if off == 1 then sig
  else if off == 2 then w
  else 0

/-- Helper constructing a parameterized SPL Token v1 `TransferChecked` CPI test state
    with O(1) page-dispatched raw memory and explicit `SolAccountMeta` table at `0x200000200`. -/
def mkSplV1TransferTestState (srcOwnOk : Bool) (srcLen : UInt64) (dstMint : UInt64)
    (srcSt dstSt : UInt8) (authKey : UInt64) (delOpt : UInt32) (delKey delAmt : UInt64)
    (metasPtr : UInt64 := 0x200000200) (dstKey : UInt64 := 3) (isNative : UInt32 := 0)
    (useTok2022 : Bool := false) : SvmState :=
  let progByte (off : UInt64) : UInt8 :=
    if useTok2022 then readTok2022ProgByte off else readTokProgByte off
  let mem : UInt64 → UInt8 := fun a =>
    let page := a >>> 8
    let off  := a &&& 0xFF
    if page == 0x2000000 then
      if off < 32 then progByte off
      else if off >= 64 && off < 72 then readLeU64Byte 0x200000000 (off - 64)
      else if off >= 72 && off < 80 then readLeU64Byte metasPtr (off - 72)
      else if off >= 80 && off < 88 then readLeU64Byte 4 (off - 80)
      else if off >= 88 && off < 96 then readLeU64Byte 0x200000080 (off - 88)
      else if off >= 96 && off < 104 then readLeU64Byte 10 (off - 96)
      else if off == 128 then 12
      else if off >= 129 && off < 137 then readLeU64Byte 300 (off - 129)
      else if off == 137 then 6
      else 0
    else if page == 0x2000001 then
      if off < 56 then readInfoByte 0x400000100 srcLen 0 1 off
      else if off < 112 then readInfoByte 0x400000300 82 0 0 (off - 56)
      else if off < 168 then readInfoByte 0x400000500 165 0 1 (off - 112)
      else if off < 224 then readInfoByte 0x400000700 0 1 0 (off - 168)
      else 0
    else if page == 0x2000002 then
      if off < 16 then readMetaByte 0x400000108 1 0 off
      else if off < 32 then readMetaByte 0x400000308 0 0 (off - 16)
      else if off < 48 then readMetaByte 0x400000508 1 0 (off - 32)
      else if off < 64 then readMetaByte 0x400000708 0 1 (off - 48)
      else 0
    else if page == 0x4000001 then
      if off == 1 then 0
      else if off == 2 then 1
      else if off >= 8 && off < 16 then readLeU64Byte 1 (off - 8)
      else if off >= 40 && off < 72 then if srcOwnOk then progByte (off - 40) else 0
      else if off >= 72 && off < 80 then readLeU64Byte 5000 (off - 72)
      else if off >= 80 && off < 88 then readLeU64Byte srcLen (off - 80)
      else if off >= 88 && off < 96 then readLeU64Byte 2 (off - 88)
      else if off >= 120 && off < 128 then readLeU64Byte 4 (off - 120)
      else if off >= 152 && off < 160 then readLeU64Byte 1000 (off - 152)
      else if off >= 160 && off < 164 then readLeU64Byte delOpt.toUInt64 (off - 160)
      else if off >= 164 && off < 172 then readLeU64Byte delKey (off - 164)
      else if off == 196 then srcSt
      else if off >= 197 && off < 201 then readLeU64Byte isNative.toUInt64 (off - 197)
      else if off >= 209 && off < 217 then readLeU64Byte delAmt (off - 209)
      else 0
    else if page == 0x4000003 then
      if off == 1 then 0
      else if off == 2 then 0
      else if off >= 8 && off < 16 then readLeU64Byte 2 (off - 8)
      else if off >= 40 && off < 72 then progByte (off - 40)
      else if off >= 80 && off < 88 then readLeU64Byte 82 (off - 80)
      else if off == 132 then 6
      else if off == 133 then 1
      else 0
    else if page == 0x4000005 then
      if off == 1 then 0
      else if off == 2 then 1
      else if off >= 8 && off < 16 then readLeU64Byte dstKey (off - 8)
      else if off >= 40 && off < 72 then progByte (off - 40)
      else if off >= 72 && off < 80 then readLeU64Byte 2000 (off - 72)
      else if off >= 80 && off < 88 then readLeU64Byte 165 (off - 80)
      else if off >= 88 && off < 96 then readLeU64Byte dstMint (off - 88)
      else if off >= 152 && off < 160 then readLeU64Byte 50 (off - 152)
      else if off == 196 then dstSt
      else if off >= 197 && off < 201 then readLeU64Byte isNative.toUInt64 (off - 197)
      else 0
    else if page == 0x4000007 then
      if off == 1 then 1
      else if off == 2 then 0
      else if off >= 8 && off < 16 then readLeU64Byte authKey (off - 8)
      else 0
    else 0
  { SvmState.empty with mem := mem }

/-- **THEOREM (`sysInvokeSignedC_spl_transfer_mutates_balances`)**:
    Closes Issue #4 directly under realistic SPL Token v1 validation: an SPL Token v1
    `TransferChecked` CPI of `300` tokens from `src` (balance `1000`) to `dst` (balance `50`)
    with valid `TOKEN_PROGRAM_ID` owners, exact sizes (`165` / `82`), initialized states (`1`),
    matching mint pubkeys, and owner signer `auth` genuinely mutates `src.data[64..72]` to `700`
    and `dst.data[64..72]` to `350` while preserving read-only `mint`! -/
theorem sysInvokeSignedC_spl_transfer_mutates_balances :
    (match sysInvokeSignedC 0x200000040 0x200000100 4 0 0
        (mkSplV1TransferTestState true 165 2 1 1 4 0 0 0) with
    | .ok 0 s' =>
      (s'.readU64 (0x400000100 + 88 + 64) == 700) &&
      (s'.readU64 (0x400000500 + 88 + 64) == 350) &&
      (s'.readU8 (0x400000300 + 88 + 44) == 6)
    | _ => false) = true := rfl

def splV1TransferRejected (st : SvmState) : Bool :=
  match sysInvokeSignedC 0x200000040 0x200000100 4 0 0 st with | .err 1 _ => true | _ => false

theorem sysInvokeSignedC_spl_v1_rejects_wrong_owner :
    splV1TransferRejected (mkSplV1TransferTestState false 165 2 1 1 4 0 0 0) = true := rfl

theorem sysInvokeSignedC_spl_v1_rejects_bad_size :
    splV1TransferRejected (mkSplV1TransferTestState true 170 2 1 1 4 0 0 0) = true := rfl

theorem sysInvokeSignedC_spl_v1_rejects_mint_mismatch :
    splV1TransferRejected (mkSplV1TransferTestState true 165 9 1 1 4 0 0 0) = true := rfl

theorem sysInvokeSignedC_spl_v1_rejects_frozen :
    splV1TransferRejected (mkSplV1TransferTestState true 165 2 2 1 4 0 0 0) = true := rfl

theorem sysInvokeSignedC_spl_v1_rejects_uninitialized :
    splV1TransferRejected (mkSplV1TransferTestState true 165 2 1 0 4 0 0 0) = true := rfl

theorem sysInvokeSignedC_spl_v1_rejects_unauthorized :
    splV1TransferRejected (mkSplV1TransferTestState true 165 2 1 1 9 0 0 0) = true := rfl

theorem sysInvokeSignedC_spl_v1_rejects_low_delegate :
    splV1TransferRejected (mkSplV1TransferTestState true 165 2 1 1 9 1 9 200) = true := rfl

theorem sysInvokeSignedC_spl_v1_valid_delegate_succeeds :
    (match sysInvokeSignedC 0x200000040 0x200000100 4 0 0 (mkSplV1TransferTestState true 165 2 1 1 9 1 9 300) with
      | .ok 0 s' =>
        s'.readU64 (0x400000100 + 88 + 64) == 700 &&
        s'.readU64 (0x400000500 + 88 + 64) == 350 &&
        s'.readU64 (0x400000100 + 88 + 121) == 0 &&
        s'.readU32 (0x400000100 + 88 + 72) == 0 &&
        s'.readU64 (0x400000100 + 88 + 76) == 9
      | _ => false) = true := rfl

/-- Null `metasPtr == 0` with `metasLen > 0` is strictly rejected (`rc = 1`), closing the
    `metasPtr == 0` privilege-check bypass! -/
theorem sysInvokeSignedC_rejects_null_metasPtr :
    splV1TransferRejected (mkSplV1TransferTestState true 165 2 1 1 4 0 0 0 (metasPtr := 0)) = true := rfl

/-- `splToken2022ProgramId` is strictly rejected by the SPL Token v1 default CPI handler (`rc = 1`). -/
theorem sysInvokeSignedC_spl_v1_rejects_token2022 :
    splV1TransferRejected (mkSplV1TransferTestState true 165 2 1 1 4 0 0 0 (useTok2022 := true)) = true := rfl

/-- Delegate self-transfer (`src.key == dst.key`) succeeds WITHOUT decrementing `delegated_amount`
    or clearing `delegateOption`, matching real `spl-token`! -/
theorem sysInvokeSignedC_spl_v1_delegate_self_transfer_preserves_allowance :
    (match sysInvokeSignedC 0x200000040 0x200000100 4 0 0
        (mkSplV1TransferTestState true 165 2 1 1 9 1 9 300 (dstKey := 1)) with
      | .ok 0 s' =>
        s'.readU64 (0x400000100 + 88 + 64) == 1000 &&
        s'.readU64 (0x400000100 + 88 + 121) == 300 &&
        s'.readU32 (0x400000100 + 88 + 72) == 1 &&
        s'.readU64 (0x400000100 + 88 + 76) == 9
      | _ => false) = true := rfl

/-- Native wSOL (`is_native = 1`) transfer moves BOTH token `amount` AND account `lamports`! -/
theorem sysInvokeSignedC_spl_v1_native_wsol_transfer_moves_lamports :
    (match sysInvokeSignedC 0x200000040 0x200000100 4 0 0
        (mkSplV1TransferTestState true 165 2 1 1 4 0 0 0 (isNative := 1)) with
      | .ok 0 s' =>
        s'.readU64 (0x400000100 + 88 + 64) == 700 &&
        s'.readU64 (0x400000500 + 88 + 64) == 350 &&
        s'.readU64 (0x400000100 + 72) == 4700 &&
        s'.readU64 (0x400000500 + 72) == 2300
      | _ => false) = true := rfl

/-- Native wSOL (`is_native = 1`) `Burn` is strictly rejected (`TokenError::NativeNotSupported`)! -/
theorem sysInvokeSignedC_spl_v1_native_wsol_burn_rejected :
    let mem : UInt64 → UInt8 := fun a =>
      let page := a >>> 8
      let off  := a &&& 0xFF
      if page == 0x2000000 then
        if off < 32 then readTokProgByte off
        else if off >= 64 && off < 72 then readLeU64Byte 0x200000000 (off - 64)
        else if off >= 72 && off < 80 then readLeU64Byte 0x200000200 (off - 72)
        else if off >= 80 && off < 88 then readLeU64Byte 3 (off - 80)
        else if off >= 88 && off < 96 then readLeU64Byte 0x200000080 (off - 88)
        else if off >= 96 && off < 104 then readLeU64Byte 9 (off - 96)
        else if off == 128 then 8
        else if off >= 129 && off < 137 then readLeU64Byte 100 (off - 129)
        else 0
      else if page == 0x2000001 then
        if off < 56 then readInfoByte 0x400000100 165 0 1 off
        else if off < 112 then readInfoByte 0x400000300 82 0 1 (off - 56)
        else if off < 168 then readInfoByte 0x400000700 0 1 0 (off - 112)
        else 0
      else if page == 0x2000002 then
        if off < 16 then readMetaByte 0x400000108 1 0 off
        else if off < 32 then readMetaByte 0x400000308 1 0 (off - 16)
        else if off < 48 then readMetaByte 0x400000708 0 1 (off - 32)
        else 0
      else if page == 0x4000001 then
        if off == 1 then 0
        else if off == 2 then 1
        else if off >= 8 && off < 16 then readLeU64Byte 1 (off - 8)
        else if off >= 40 && off < 72 then readTokProgByte (off - 40)
        else if off >= 88 && off < 96 then readLeU64Byte 2 (off - 88)
        else if off >= 120 && off < 128 then readLeU64Byte 4 (off - 120)
        else if off >= 152 && off < 160 then readLeU64Byte 1000 (off - 152)
        else if off == 196 then 1
        else if off >= 197 && off < 201 then readLeU64Byte 1 (off - 197) -- is_native = 1!
        else 0
      else if page == 0x4000003 then
        if off == 1 then 0
        else if off == 2 then 0
        else if off >= 8 && off < 16 then readLeU64Byte 2 (off - 8)
        else if off >= 40 && off < 72 then readTokProgByte (off - 40)
        else if off >= 124 && off < 132 then readLeU64Byte 1000 (off - 124)
        else if off == 133 then 1
        else 0
      else if page == 0x4000007 then
        if off == 1 then 1
        else if off == 2 then 0
        else if off >= 8 && off < 16 then readLeU64Byte 4 (off - 8)
        else 0
      else 0
    (match sysInvokeSignedC 0x200000040 0x200000100 3 0 0 { SvmState.empty with mem := mem } with
      | .err 1 _ => true | _ => false) = true := rfl

private def readNativeMintByte (off : UInt64) : UInt8 :=
  if off < 8 then readLeU64Byte SPL_NATIVE_MINT_W0 off
  else if off < 16 then readLeU64Byte SPL_NATIVE_MINT_W1 (off - 8)
  else if off < 24 then readLeU64Byte SPL_NATIVE_MINT_W2 (off - 16)
  else if off < 32 then readLeU64Byte SPL_NATIVE_MINT_W3 (off - 24)
  else 0

private def mkSplV1InitAccount3State (useNativeMint : Bool) (accLam : UInt64)
    (dirtyTail : Bool := false) (nativeMintInitialized : Bool := false)
    (ownerKey : UInt64 := 77) (rent : RentSysvar := {}) : SvmState :=
  let mem : UInt64 → UInt8 := fun a =>
    let page := a >>> 8
    let off  := a &&& 0xFF
    if page == 0x2000000 then
      if off < 32 then readTokProgByte off
      else if off >= 64 && off < 72 then readLeU64Byte 0x200000000 (off - 64)
      else if off >= 72 && off < 80 then readLeU64Byte 0x200000200 (off - 72)
      else if off >= 80 && off < 88 then readLeU64Byte 2 (off - 80)
      else if off >= 88 && off < 96 then readLeU64Byte 0x200000080 (off - 88)
      else if off >= 96 && off < 104 then readLeU64Byte 33 (off - 96)
      else if off == 128 then 18
      else if off >= 129 && off < 137 then readLeU64Byte ownerKey (off - 129)
      else 0
    else if page == 0x2000001 then
      if off < 56 then readInfoByte 0x400000100 165 0 1 off
      else if off < 112 then
        let mintLen := if !useNativeMint || nativeMintInitialized then 82 else 0
        readInfoByte 0x400000300 mintLen 0 0 (off - 56)
      else 0
    else if page == 0x2000002 then
      if off < 16 then readMetaByte 0x400000108 1 0 off
      else if off < 32 then readMetaByte 0x400000308 0 0 (off - 16)
      else 0
    else if page == 0x4000001 then
      if off == 1 then 0
      else if off == 2 then 1
      else if off >= 8 && off < 16 then readLeU64Byte 1 (off - 8)
      else if off >= 40 && off < 72 then readTokProgByte (off - 40)
      else if off >= 72 && off < 80 then readLeU64Byte accLam (off - 72)
      else if off >= 80 && off < 88 then readLeU64Byte 165 (off - 80)
      -- Clean zero-initialized account by default, optionally fill +72..165 with 0xAB (state@108=0)
      else if off == 196 then 0
      else if dirtyTail && off >= 160 && off < 253 then 0xAB
      else 0
    else if page == 0x4000003 then
      if off == 1 then 0
      else if off == 2 then 0
      else if off >= 8 && off < 40 then
        if useNativeMint then readNativeMintByte (off - 8) else readLeU64Byte 2 (off - 8)
      else if !useNativeMint || nativeMintInitialized then
        if off >= 40 && off < 72 then readTokProgByte (off - 40)
        else if off == 133 then 1
        else 0
      else 0
    else 0
  { SvmState.empty with mem := mem, rent := rent }

/-- `InitializeAccount3` on a dirty 165-byte buffer zeroes ALL remaining bytes `+72..165`
    (`delegate_option`, `delegate`, `is_native`, `delegated_amount`, `close_authority`) before
    setting `state := 1` at `+108`! -/
theorem sysInvokeSignedC_spl_v1_initAccount3_zeroes_dirty_tail :
    (match sysInvokeSignedC 0x200000040 0x200000100 2 0 0
        (mkSplV1InitAccount3State false 1 (dirtyTail := true)) with
      | .ok 0 s' =>
        s'.readU64 (0x400000100 + 88) == 2 &&
        s'.readU64 (0x400000100 + 88 + 32) == 77 &&
        s'.readU64 (0x400000100 + 88 + 64) == 0 &&
        s'.readU32 (0x400000100 + 88 + 72) == 0 &&
        s'.readU64 (0x400000100 + 88 + 76) == 0 &&
        s'.readU8  (0x400000100 + 88 + 108) == 1 &&
        s'.readU32 (0x400000100 + 88 + 109) == 0 &&
        s'.readU64 (0x400000100 + 88 + 121) == 0 &&
        s'.readU32 (0x400000100 + 88 + 129) == 0 &&
        s'.readU8  (0x400000100 + 88 + 164) == 0
      | _ => false) = true := rfl

/-- Issue #111 regression 1 (clean fixture, uninitialized non-SPL mint skipped for `NATIVE_MINT`):
    `InitializeAccount3` with the native wSOL mint rejects accounts whose lamports are below
    `rentExemptMinBalance` (`2_039_279 < 2_039_280`). -/
theorem sysInvokeSignedC_spl_v1_initAccount3_native_below_reserve_fails :
    (match sysInvokeSignedC 0x200000040 0x200000100 2 0 0
        (mkSplV1InitAccount3State true 2039279) with
      | .err 1 _ => true | _ => false) = true := rfl

/-- Issue #111 regression 2 (clean zero-initialized fixture + uninitialized `NATIVE_MINT` account):
    `InitializeAccount3` with the native wSOL mint and `5_000_000` lamports succeeds even when
    the native mint account has 0 bytes / non-SPL owner, setting `amount = 2_960_720`,
    `state = 1`, `is_native = Some(2_039_280)`, and keeping `+72..108` and `+121..165` zeroed. -/
theorem sysInvokeSignedC_spl_v1_initAccount3_native_surplus_ok :
    (match sysInvokeSignedC 0x200000040 0x200000100 2 0 0
        (mkSplV1InitAccount3State true 5000000) with
      | .ok 0 s' =>
        s'.readU64 (0x400000100 + 88 + 64) == 2960720 &&
        s'.readU8  (0x400000100 + 88 + 108) == 1 &&
        s'.readU32 (0x400000100 + 88 + 109) == 1 &&
        s'.readU64 (0x400000100 + 88 + 113) == 2039280 &&
        memAllZero s'.mem (0x400000100 + 88 + 72) 36 &&
        memAllZero s'.mem (0x400000100 + 88 + 121) 44
      | _ => false) = true := rfl

/-- Dedicated native dirty-buffer sanitization test: `InitializeAccount3` with `NATIVE_MINT` on a
    dirty buffer (`+72..165 = 0xAB`) zeroes `+72..108` and `+121..165` while writing
    `is_native = Some(2_039_280)` and `state = 1`. -/
theorem sysInvokeSignedC_spl_v1_initAccount3_native_zeroes_dirty_tail :
    (match sysInvokeSignedC 0x200000040 0x200000100 2 0 0
        (mkSplV1InitAccount3State true 5000000 (dirtyTail := true)) with
      | .ok 0 s' =>
        s'.readU64 (0x400000100 + 88 + 64) == 2960720 &&
        s'.readU8  (0x400000100 + 88 + 108) == 1 &&
        s'.readU32 (0x400000100 + 88 + 109) == 1 &&
        s'.readU64 (0x400000100 + 88 + 113) == 2039280 &&
        memAllZero s'.mem (0x400000100 + 88 + 72) 36 &&
        memAllZero s'.mem (0x400000100 + 88 + 121) 44
      | _ => false) = true := rfl

/-- Custom `RentSysvar` (`lamportsPerByteYear = 6960`, `exemptionThresholdBits = 1.0`) `rfl`
    unit test: computes `reserve = 2_039_280` (NOT `4_078_560`) and works end-to-end in
    `InitializeAccount3` on `NATIVE_MINT` (succeeding at `5_000_000`, failing at `2_039_279`). -/
theorem rentExemptMinBalance_custom_threshold_one_rfl :
    let customRent : RentSysvar :=
      { lamportsPerByteYear := 6960, exemptionThresholdBits := 0x3ff0000000000000 }
    rentExemptMinBalance customRent 165 = 2039280 ∧
    (match sysInvokeSignedC 0x200000040 0x200000100 2 0 0
        (mkSplV1InitAccount3State true 5000000 (rent := customRent)) with
      | .ok 0 s' =>
        s'.readU64 (0x400000100 + 88 + 64) == 2960720 &&
        s'.readU32 (0x400000100 + 88 + 109) == 1 &&
        s'.readU64 (0x400000100 + 88 + 113) == 2039280
      | _ => false) = true ∧
    (match sysInvokeSignedC 0x200000040 0x200000100 2 0 0
        (mkSplV1InitAccount3State true 2039279 (rent := customRent)) with
      | .err 1 _ => true | _ => false) = true :=
  ⟨rfl, rfl, rfl⟩

/-- Issue #111 regression 3: `InitializeAccount3` with the native wSOL mint and exact
    rent-exempt reserve (`2_039_280` lamports) succeeds with `amount = 0` and
    `is_native = Some(2_039_280)`. -/
theorem sysInvokeSignedC_spl_v1_initAccount3_native_exact_reserve_ok :
    (match sysInvokeSignedC 0x200000040 0x200000100 2 0 0
        (mkSplV1InitAccount3State true 2039280) with
      | .ok 0 s' =>
        s'.readU64 (0x400000100 + 88 + 64) == 0 &&
        s'.readU8  (0x400000100 + 88 + 108) == 1 &&
        s'.readU32 (0x400000100 + 88 + 109) == 1 &&
        s'.readU64 (0x400000100 + 88 + 113) == 2039280
      | _ => false) = true := rfl

/-- Issue #111 regression 4 (end-to-end wSOL deposit repro): initialize a native wSOL vault
    with `InitializeAccount3` at rent reserve `2_039_280`, then run SPL `Transfer` (op 3) from
    a real native wSOL source (`is_native = Some(2_039_280)`) into the vault and verify both
    `amount` and `lamports` update on both accounts. -/
theorem sysInvokeSignedC_spl_v1_initAccount3_native_then_transfer_ok :
    (match sysInvokeSignedC 0x200000040 0x200000100 2 0 0
        (mkSplV1InitAccount3State true 2039280) with
      | .ok 0 s1 =>
        let mem2 : UInt64 → UInt8 := fun a =>
          let page := a >>> 8
          let off  := a &&& 0xFF
          if page == 0x2000000 then
            if off < 32 then readTokProgByte off
            else if off >= 64 && off < 72 then readLeU64Byte 0x200000000 (off - 64)
            else if off >= 72 && off < 80 then readLeU64Byte 0x200000200 (off - 72)
            else if off >= 80 && off < 88 then readLeU64Byte 3 (off - 80)
            else if off >= 88 && off < 96 then readLeU64Byte 0x200000080 (off - 88)
            else if off >= 96 && off < 104 then readLeU64Byte 9 (off - 96)
            else if off == 128 then 3
            else if off >= 129 && off < 137 then readLeU64Byte 1500000 (off - 129)
            else 0
          else if page == 0x2000001 then
            if off < 56 then readInfoByte 0x400000500 165 0 1 off
            else if off < 112 then readInfoByte 0x400000100 165 0 1 (off - 56)
            else if off < 168 then readInfoByte 0x400000700 0 1 0 (off - 112)
            else 0
          else if page == 0x2000002 then
            if off < 16 then readMetaByte 0x400000508 1 0 off
            else if off < 32 then readMetaByte 0x400000108 1 0 (off - 16)
            else if off < 48 then readMetaByte 0x400000708 0 1 (off - 32)
            else 0
          else if page == 0x4000005 then
            if off == 1 then 0
            else if off == 2 then 1
            else if off >= 8 && off < 16 then readLeU64Byte 5 (off - 8)
            else if off >= 40 && off < 72 then readTokProgByte (off - 40)
            else if off >= 72 && off < 80 then readLeU64Byte 10000000 (off - 72)
            else if off >= 80 && off < 88 then readLeU64Byte 165 (off - 80)
            else if off >= 88 && off < 120 then readNativeMintByte (off - 88)
            else if off >= 120 && off < 128 then readLeU64Byte 9 (off - 120)
            else if off >= 152 && off < 160 then readLeU64Byte 7960720 (off - 152)
            else if off == 196 then 1
            else if off >= 197 && off < 201 then readLeU64Byte 1 (off - 197)
            else if off >= 201 && off < 209 then readLeU64Byte 2039280 (off - 201)
            else 0
          else if page == 0x4000007 then
            if off == 1 then 1
            else if off == 2 then 0
            else if off >= 8 && off < 16 then readLeU64Byte 9 (off - 8)
            else 0
          else s1.mem a
        match sysInvokeSignedC 0x200000040 0x200000100 3 0 0 { s1 with mem := mem2 } with
        | .ok 0 s2 =>
          s2.readU64 (0x400000500 + 88 + 64) == 6460720 &&
          s2.readU64 (0x400000500 + 72) == 8500000 &&
          s2.readU64 (0x400000100 + 88 + 64) == 1500000 &&
          s2.readU64 (0x400000100 + 72) == 3539280 &&
          s2.readU32 (0x400000100 + 88 + 109) == 1 &&
          s2.readU64 (0x400000100 + 88 + 113) == 2039280
        | _ => false
      | _ => false) = true := rfl

/-- An adversarial callee CANNOT mutate an account passed read-only in `SolAccountMeta`
    (`meta.isWritable = 0`), EVEN when the caller holds `info.isWritable = 1`! -/
theorem sysInvokeSignedC_callee_readonly_meta_blocks_adversarial_write :
    let mem : UInt64 → UInt8 := fun a =>
      let page := a >>> 8
      let off  := a &&& 0xFF
      if page == 0x2000000 then
        if off >= 64 && off < 72 then readLeU64Byte 0x200000000 (off - 64)
        else if off >= 72 && off < 80 then readLeU64Byte 0x200000200 (off - 72)
        else if off >= 80 && off < 88 then readLeU64Byte 1 (off - 80)
        else 0
      else if page == 0x2000001 then
        if off < 56 then readInfoByte 0x400000100 8 0 1 off else 0 -- caller info.isWritable = 1
      else if page == 0x2000002 then
        if off < 16 then readMetaByte 0x400000108 0 0 off else 0   -- callee meta.isWritable = 0!
      else if page == 0x4000001 then
        if off == 1 then 0
        else if off == 2 then 1
        else if off >= 8 && off < 16 then readLeU64Byte 1 (off - 8) else 0
      else 0
    let advHandler : (UInt64 → UInt8) → CpiInvocation → UInt64 × (UInt64 → UInt8) :=
      fun m _ => (0, memWriteU64 m (0x400000100 + 88) 0xDEADBEEF)
    (match sysInvokeSignedC 0x200000040 0x200000100 1 0 0
        { SvmState.empty with mem := mem, cpiHandler := advHandler } with
      | .ok 0 s' => s'.readU64 (0x400000100 + 88) == 0
      | _ => false) = true := rfl

/-- **Concrete Adversarial Ownership Test (A3/C10)**:
    Even when an account is passed writable in BOTH caller `SolAccountInfo` (`isWritable = 1`)
    AND callee `SolAccountMeta` (`isWritable = 1`), if `account.owner ≠ callee_program_id`, an
    adversarial `cpiHandler` CANNOT modify its `data`, CANNOT change its `owner`, and CANNOT
    debit its `lamports`! -/
theorem sysInvokeSignedC_foreign_owner_blocks_adversarial_write :
    let mem : UInt64 → UInt8 := fun a =>
      let page := a >>> 8
      let off  := a &&& 0xFF
      if page == 0x2000000 then
        if off < 32 then readTokProgByte off
        else if off >= 64 && off < 72 then readLeU64Byte 0x200000000 (off - 64)
        else if off >= 72 && off < 80 then readLeU64Byte 0x200000200 (off - 72)
        else if off >= 80 && off < 88 then readLeU64Byte 1 (off - 80)
        else 0
      else if page == 0x2000001 then
        if off < 56 then readInfoByte 0x400000100 16 0 1 off else 0
      else if page == 0x2000002 then
        if off < 16 then readMetaByte 0x400000108 1 0 off else 0
      else if page == 0x4000001 then
        if off == 1 then 0
        else if off == 2 then 1
        else if off >= 8 && off < 16 then readLeU64Byte 1 (off - 8)
        else if off >= 40 && off < 48 then readLeU64Byte 0x5555555555555555 (off - 40)
        else if off >= 72 && off < 80 then readLeU64Byte 1000 (off - 72)
        else if off >= 88 && off < 96 then readLeU64Byte 0xCAFEBABE (off - 88)
        else 0
      else 0
    let advHandler : (UInt64 → UInt8) → CpiInvocation → UInt64 × (UInt64 → UInt8) :=
      fun m _ =>
        let m1 := memWriteU64 m (0x400000100 + 88) 0xDEADBEEF
        let m2 := memWriteU64 m1 (0x400000100 + 40) 0
        let m3 := memWriteU64 m2 (0x400000100 + 72) 500
        (0, m3)
    (match sysInvokeSignedC 0x200000040 0x200000100 1 0 0
        { SvmState.empty with mem := mem, cpiHandler := advHandler } with
      | .ok 0 s' =>
        s'.readU64 (0x400000100 + 88) == 0xCAFEBABE &&
        s'.readU64 (0x400000100 + 40) == 0x5555555555555555 &&
        s'.readU64 (0x400000100 + 72) == 1000
      | _ => false) = true := rfl

/-- **THEOREM (`sysInvokeSignedC_spl_v1_security_checks`)**:
    Combined verification of all 8 real SPL Token v1 checks at the raw `SvmState.mem` byte level
    under `defaultCpiHandler`: wrong owner, spoofed/Token-2022 size (`170 ≠ 165`), mint mismatch,
    frozen (`state = 2`), uninitialized (`state = 0`), unauthorized signer, insufficient delegate
    allowance, and valid delegate transfer with allowance decrement & 4-byte `COption::None` clear. -/
theorem sysInvokeSignedC_spl_v1_security_checks :
    splV1TransferRejected (mkSplV1TransferTestState false 165 2 1 1 4 0 0 0) = true ∧
    splV1TransferRejected (mkSplV1TransferTestState true  170 2 1 1 4 0 0 0) = true ∧
    splV1TransferRejected (mkSplV1TransferTestState true  165 9 1 1 4 0 0 0) = true ∧
    splV1TransferRejected (mkSplV1TransferTestState true  165 2 2 1 4 0 0 0) = true ∧
    splV1TransferRejected (mkSplV1TransferTestState true  165 2 1 0 4 0 0 0) = true ∧
    splV1TransferRejected (mkSplV1TransferTestState true  165 2 1 1 9 0 0 0) = true ∧
    splV1TransferRejected (mkSplV1TransferTestState true  165 2 1 1 9 1 9 200) = true ∧
    (match sysInvokeSignedC 0x200000040 0x200000100 4 0 0 (mkSplV1TransferTestState true 165 2 1 1 9 1 9 300) with
      | .ok 0 s' =>
        s'.readU64 (0x400000100 + 88 + 64) == 700 &&
        s'.readU64 (0x400000500 + 88 + 64) == 350 &&
        s'.readU64 (0x400000100 + 88 + 121) == 0 &&
        s'.readU32 (0x400000100 + 88 + 72) == 0 &&
        s'.readU64 (0x400000100 + 88 + 76) == 9
      | _ => false) = true :=
  ⟨sysInvokeSignedC_spl_v1_rejects_wrong_owner,
   sysInvokeSignedC_spl_v1_rejects_bad_size,
   sysInvokeSignedC_spl_v1_rejects_mint_mismatch,
   sysInvokeSignedC_spl_v1_rejects_frozen,
   sysInvokeSignedC_spl_v1_rejects_uninitialized,
   sysInvokeSignedC_spl_v1_rejects_unauthorized,
   sysInvokeSignedC_spl_v1_rejects_low_delegate,
   sysInvokeSignedC_spl_v1_valid_delegate_succeeds⟩

set_option maxRecDepth 20000 in
/-- **THEOREM (`sysInvokeSignedC_system_allocate_and_assign`)**:
    Under `defaultCpiHandler`, a signed System-owned `SystemProgram::Allocate` updates `data_len`
    at BOTH `SolAccountInfo+16` and `AccountView+80` (zeroing newly allocated bytes and debiting
    `txDataAllocated`), and `SystemProgram::Assign` updates the 32-byte `owner` at `acc+40`! -/
theorem sysInvokeSignedC_system_allocate_and_assign :
    let sysKeyPtr : UInt64 := 0x200000000 -- 32 zero bytes = System Program
    let ixPtr     : UInt64 := 0x200000040
    let dataPtr   : UInt64 := 0x200000080
    let metasPtr  : UInt64 := 0x2000000C0
    let infosPtr  : UInt64 := 0x200000100
    let pdaAcc    : UInt64 := 0x400000200
    -- Write dirty byte at pdaAcc.data[0] to confirm Allocate zeroes it
    let s0 := (SvmState.empty.writeU8 (pdaAcc + 88) 0xAB).writeU8 (pdaAcc + 1) 1
    let s0 := s0.writeU8 (pdaAcc + 2) 1
    -- Write SolAccountInfo for pdaAcc (dataLen = 0, signer = 1, writable = 1, owner = System)
    let s1 := ((((((s0.writeU64 infosPtr (pdaAcc + 8)).writeU64 (infosPtr + 8) (pdaAcc + 72)).writeU64
      (infosPtr + 16) 0).writeU64 (infosPtr + 24) (pdaAcc + 88)).writeU64 (infosPtr + 32) (pdaAcc + 40)).writeU8
      (infosPtr + 48) 1).writeU8 (infosPtr + 49) 1
    -- Write SolAccountMeta: [pubkey = pdaAcc+8, isWritable = 1, isSigner = 1]
    let s1m := ((s1.writeU64 metasPtr (pdaAcc + 8)).writeU8 (metasPtr + 8) 1).writeU8 (metasPtr + 9) 1
    -- Allocate(space = 8): ixData = [8u32, 8u64] (12 bytes)
    let sAlloc := ((((((s1m.writeU64 ixPtr sysKeyPtr).writeU64 (ixPtr + 8) metasPtr).writeU64 (ixPtr + 16) 1).writeU64
      (ixPtr + 24) dataPtr).writeU64 (ixPtr + 32) 12).writeU32 dataPtr 8).writeU64 (dataPtr + 4) 8
    (match sysInvokeSignedC ixPtr infosPtr 1 0 0 sAlloc with
    | .ok 0 sAfterAlloc =>
      -- Assign(newOwner = 0x1122334455667788 at word 0): ixData = [1u32, newOwner32] (36 bytes)
      let sAssign := (((sAfterAlloc.writeU64 (ixPtr + 32) 36).writeU32 dataPtr 1).writeU64
        (dataPtr + 4) 0x1122334455667788)
      match sysInvokeSignedC ixPtr infosPtr 1 0 0 sAssign with
      | .ok 0 sFinal =>
        (sAfterAlloc.readU64 (infosPtr + 16) == 8) &&
        (sAfterAlloc.readU64 (pdaAcc + 80) == 8) &&
        (sAfterAlloc.readU8 (pdaAcc + 88) == 0) &&
        (sAfterAlloc.txDataAllocated == 8) &&
        (sFinal.readU64 (pdaAcc + 40) == 0x1122334455667788)
      | _ => false
    | _ => false) = true := by
  decide +kernel

private def mkSysTransferPrecondState (fromDataLen fromOwnerW0 : UInt64) (fromSig : UInt8) : SvmState :=
  let mem : UInt64 → UInt8 := fun a =>
    let page := a >>> 8
    let off  := a &&& 0xFF
    if page == 0x2000000 then
      if off >= 64 && off < 72 then readLeU64Byte 0x200000000 (off - 64)
      else if off >= 72 && off < 80 then readLeU64Byte 0x2000000C0 (off - 72)
      else if off >= 80 && off < 88 then readLeU64Byte 2 (off - 80)
      else if off >= 88 && off < 96 then readLeU64Byte 0x200000080 (off - 88)
      else if off >= 96 && off < 104 then readLeU64Byte 12 (off - 96)
      else if off >= 128 && off < 132 then readLeU64Byte 2 (off - 128)
      else if off >= 132 && off < 140 then readLeU64Byte 1000 (off - 132)
      else if off >= 192 && off < 208 then readMetaByte 0x400000108 1 fromSig (off - 192)
      else if off >= 208 && off < 224 then readMetaByte 0x400000308 1 0 (off - 208)
      else 0
    else if page == 0x2000001 then
      if off < 56 then readInfoByte 0x400000100 fromDataLen fromSig 1 off
      else if off < 112 then readInfoByte 0x400000300 0 0 1 (off - 56)
      else 0
    else if page == 0x4000001 then
      if off == 1 then fromSig
      else if off == 2 then 1
      else if off >= 8 && off < 16 then readLeU64Byte 1 (off - 8)
      else if off >= 40 && off < 48 then readLeU64Byte fromOwnerW0 (off - 40)
      else if off >= 72 && off < 80 then readLeU64Byte 5000 (off - 72)
      else 0
    else if page == 0x4000003 then
      if off == 1 then 0
      else if off == 2 then 1
      else if off >= 8 && off < 16 then readLeU64Byte 2 (off - 8)
      else if off >= 72 && off < 80 then readLeU64Byte 100 (off - 72)
      else 0
    else 0
  { SvmState.empty with mem := mem }

private theorem sysTransfer_rejects_nonempty :
    (match sysInvokeSignedC 0x200000040 0x200000100 2 0 0 (mkSysTransferPrecondState 1 0 1) with
      | .err 1 _ => true | _ => false) = true := rfl

private theorem sysTransfer_rejects_foreign_owner :
    (match sysInvokeSignedC 0x200000040 0x200000100 2 0 0 (mkSysTransferPrecondState 0 1 1) with
      | .err 1 _ => true | _ => false) = true := rfl

private theorem sysTransfer_rejects_unsigned :
    (match sysInvokeSignedC 0x200000040 0x200000100 2 0 0 (mkSysTransferPrecondState 0 0 0) with
      | .err 1 _ => true | _ => false) = true := rfl

private theorem sysTransfer_accepts_valid :
    (match sysInvokeSignedC 0x200000040 0x200000100 2 0 0 (mkSysTransferPrecondState 0 0 1) with
      | .ok 0 s' => s'.readU64 (0x400000100 + 72) == 4000 && s'.readU64 (0x400000300 + 72) == 1100
      | _ => false) = true := rfl

/-- **THEOREM (`sysInvokeSignedC_system_transfer_agave_preconditions`)** (Issue #9):
    Under `defaultCpiHandler`, `SystemProgram::Transfer` rejects:
    1. Payer with non-empty data (`dataLen = 1`, Agave `InvalidArgument`),
    2. Payer owned by a non-System program (Agave `ExternalAccountLamportSpend`),
    3. Unsigned payer (`isSigner = 0`, Agave `MissingRequiredSignature`),
    and accepts a valid System-owned, empty-data, writable signer payer! -/
theorem sysInvokeSignedC_system_transfer_agave_preconditions :
    (match sysInvokeSignedC 0x200000040 0x200000100 2 0 0 (mkSysTransferPrecondState 1 0 1) with
      | .err 1 _ => true | _ => false) = true ∧
    (match sysInvokeSignedC 0x200000040 0x200000100 2 0 0 (mkSysTransferPrecondState 0 1 1) with
      | .err 1 _ => true | _ => false) = true ∧
    (match sysInvokeSignedC 0x200000040 0x200000100 2 0 0 (mkSysTransferPrecondState 0 0 0) with
      | .err 1 _ => true | _ => false) = true ∧
    (match sysInvokeSignedC 0x200000040 0x200000100 2 0 0 (mkSysTransferPrecondState 0 0 1) with
      | .ok 0 s' => s'.readU64 (0x400000100 + 72) == 4000 && s'.readU64 (0x400000300 + 72) == 1100
      | _ => false) = true :=
  ⟨sysTransfer_rejects_nonempty, sysTransfer_rejects_foreign_owner,
   sysTransfer_rejects_unsigned, sysTransfer_accepts_valid⟩

/-- **THEOREM (`sysInvokeSignedC_system_allocate_agave_preconditions`)** (Issue #9):
    Under `defaultCpiHandler`, `SystemProgram::Allocate` rejects:
    1. Non-signer (`isSigner = 0`, Agave `MissingRequiredSignature`),
    2. Non-System owner (`owner != SystemProgram`, Agave `AccountAlreadyInUse`),
    3. Exceeding Agave's 20 MiB per-transaction allocation budget (`MAX_TX_DATA_ALLOC`). -/
theorem sysInvokeSignedC_system_allocate_agave_preconditions :
    let sysKeyPtr : UInt64 := 0x200000000
    let ixPtr     : UInt64 := 0x200000040
    let dataPtr   : UInt64 := 0x200000080
    let metasPtr  : UInt64 := 0x2000000C0
    let infosPtr  : UInt64 := 0x200000100
    let acc       : UInt64 := 0x400000200
    let mkAlloc (ownerW0 : UInt64) (sig : UInt8) (prevAlloc : UInt64) : SvmState :=
      let mem : UInt64 → UInt8 := fun a =>
        let page := a >>> 8
        let off  := a &&& 0xFF
        if page == 0x2000000 then
          if off >= 64 && off < 72 then readLeU64Byte sysKeyPtr (off - 64)
          else if off >= 72 && off < 80 then readLeU64Byte metasPtr (off - 72)
          else if off >= 80 && off < 88 then readLeU64Byte 1 (off - 80)
          else if off >= 88 && off < 96 then readLeU64Byte dataPtr (off - 88)
          else if off >= 96 && off < 104 then readLeU64Byte 12 (off - 96)
          else if off >= 128 && off < 132 then readLeU64Byte 8 (off - 128)
          else if off >= 132 && off < 140 then readLeU64Byte 8 (off - 132)
          else if off >= 192 && off < 208 then readMetaByte (acc + 8) 1 sig (off - 192)
          else 0
        else if page == 0x2000001 then
          if off < 56 then readInfoByte acc 0 sig 1 off else 0
        else if page == 0x4000002 then
          if off == 1 then sig
          else if off == 2 then 1
          else if off >= 40 && off < 48 then readLeU64Byte ownerW0 (off - 40)
          else 0
        else 0
      { SvmState.empty with mem := mem, txDataAllocated := prevAlloc }
    (match sysInvokeSignedC ixPtr infosPtr 1 0 0 (mkAlloc 0 0 0) with
      | .err 1 _ => true | _ => false) = true ∧
    (match sysInvokeSignedC ixPtr infosPtr 1 0 0 (mkAlloc 7 1 0) with
      | .err 1 _ => true | _ => false) = true ∧
    (match sysInvokeSignedC ixPtr infosPtr 1 0 0 (mkAlloc 0 1 (MAX_TX_DATA_ALLOC - 4)) with
      | .err 1 _ => true | _ => false) = true := by
  exact ⟨rfl, rfl, rfl⟩

set_option maxRecDepth 20000 in
/-- **THEOREM (`sysInvokeSignedC_system_assign_agave_preconditions_and_noop`)** (Issue #9):
    Under `defaultCpiHandler`, `SystemProgram::Assign`:
    1. Rejects non-signer, non-System owner, and non-zero account data when changing owner, AND
    2. Accepts a no-op `Assign` to the account's current owner even when read-only, unsigned,
       non-System-owned, and holding non-zero data (matching Agave's exact `if to.get_owner() == owner` fast path)! -/
theorem sysInvokeSignedC_system_assign_agave_preconditions_and_noop :
    let sysKeyPtr : UInt64 := 0x200000000
    let ixPtr     : UInt64 := 0x200000040
    let dataPtr   : UInt64 := 0x200000080
    let metasPtr  : UInt64 := 0x2000000C0
    let infosPtr  : UInt64 := 0x200000100
    let acc       : UInt64 := 0x400000200
    let mkAssign (curOwner newOwner : UInt64) (dLen : UInt64) (dByte : UInt8) (sig wr : UInt8) : SvmState :=
      let s0 := ((SvmState.empty.writeU64 (acc + 40) curOwner).writeU8 (acc + 88) dByte).writeU8 (acc + 1) sig
      let s0 := s0.writeU8 (acc + 2) wr
      let s1 := ((((((s0.writeU64 infosPtr (acc + 8)).writeU64 (infosPtr + 8) (acc + 72)).writeU64
        (infosPtr + 16) dLen).writeU64 (infosPtr + 24) (acc + 88)).writeU64
        (infosPtr + 32) (acc + 40)).writeU8 (infosPtr + 48) sig).writeU8 (infosPtr + 49) wr
      let s1m := ((s1.writeU64 metasPtr (acc + 8)).writeU8 (metasPtr + 8) wr).writeU8 (metasPtr + 9) sig
      ((((((s1m.writeU64 ixPtr sysKeyPtr).writeU64 (ixPtr + 8) metasPtr).writeU64 (ixPtr + 16) 1).writeU64
        (ixPtr + 24) dataPtr).writeU64 (ixPtr + 32) 36).writeU32 dataPtr 1).writeU64 (dataPtr + 4) newOwner
    (match sysInvokeSignedC ixPtr infosPtr 1 0 0 (mkAssign 0 99 4 0 0 1) with
      | .err 1 _ => true | _ => false) = true ∧
    (match sysInvokeSignedC ixPtr infosPtr 1 0 0 (mkAssign 42 99 4 0 1 1) with
      | .err 1 _ => true | _ => false) = true ∧
    (match sysInvokeSignedC ixPtr infosPtr 1 0 0 (mkAssign 0 99 4 0xFF 1 1) with
      | .err 1 _ => true | _ => false) = true ∧
    (match sysInvokeSignedC ixPtr infosPtr 1 0 0 (mkAssign 42 42 4 0xFF 0 0) with
      | .ok 0 s' => s'.readU64 (acc + 40) == 42 && s'.readU8 (acc + 88) == 0xFF
      | _ => false) = true := by
  exact ⟨rfl, rfl, rfl, rfl⟩

set_option maxRecDepth 20000 in
/-- **THEOREM (`sysInvokeSignedC_pda_seeds_and_privilege_escalation`)** (Issue #9):
    Verifies full Agave CPI privilege checking via `SolAccountMeta` + `SolSignerSeedsC`
    including Agave-exact Ed25519 off-curve rejection:
    1. Escalating a read-only or non-signer `SolAccountInfo` in `SolAccountMeta` without valid PDA
       signer seeds is unconditionally rejected (`rc = 1`).
    2. Supplying wrong `callerProgramId` with the same seeds is rejected (`rc = 1`).
    3. Supplying matching SHA-256 seeds whose digest lies ON the Ed25519 curve (`[0x01]`) is
       rejected (`rc = 1`, matching Agave `PubkeyError::InvalidSeeds`).
    4. Supplying valid OFF-CURVE SHA-256 PDA signer seeds (`[0x02]`) matching `s.callerProgramId`
       authorizes `Allocate` on an account with `info.isSigner = false` (`rc = 0`, `dataLen = 8`). -/
theorem sysInvokeSignedC_pda_seeds_and_privilege_escalation :
    let sysKeyPtr  : UInt64 := 0x200000000
    let ixPtr      : UInt64 := 0x200000040
    let metasPtr   : UInt64 := 0x200000080
    let dataPtr    : UInt64 := 0x2000000C0
    let infosPtr   : UInt64 := 0x200000100
    let seedBuf    : UInt64 := 0x200000180
    let seedsArr   : UInt64 := 0x2000001A0
    let signersArr : UInt64 := 0x2000001C0
    let pdaAcc     : UInt64 := 0x400000200
    let progId : List UInt8 := 0x55 :: List.replicate 31 0
    let wrongProgId : List UInt8 := 0x66 :: List.replicate 31 0
    -- Exact 1-block SHA256([0x01] ++ progId ++ "ProgramDerivedAddress") — ON the Ed25519 curve!
    let onCurveDigest : List UInt8 :=
      [111, 126, 64, 227, 53, 181, 200, 31, 164, 95, 17, 190, 212, 13, 154, 135,
       82, 15, 245, 200, 89, 166, 217, 105, 157, 244, 148, 161, 61, 138, 49, 194]
    -- Exact 1-block SHA256([0x02] ++ progId ++ "ProgramDerivedAddress") — OFF the Ed25519 curve!
    let expectedPda : List UInt8 :=
      [0, 150, 206, 30, 34, 187, 90, 153, 103, 101, 13, 117, 114, 66, 39, 158,
       115, 229, 239, 148, 6, 227, 190, 150, 63, 236, 182, 203, 116, 251, 92, 39]
    let base (caller : List UInt8) (infoW : UInt8) (seedByte : UInt8) (pdaBytes : List UInt8) : SvmState :=
      let s0 :=
        { (SvmState.empty.writeBytes (pdaAcc + 8) pdaBytes).writeU8 (pdaAcc + 1) 0 with
            callerProgramId := caller }
      let s0 := { s0.writeU8 (pdaAcc + 2) infoW with callerProgramId := caller }
      -- SolAccountInfo: isSigner = 0, isWritable = infoW
      let s1 := ((((((s0.writeU64 infosPtr (pdaAcc + 8)).writeU64 (infosPtr + 8) (pdaAcc + 72)).writeU64
        (infosPtr + 16) 0).writeU64 (infosPtr + 24) (pdaAcc + 88)).writeU64
        (infosPtr + 32) (pdaAcc + 40)).writeU8 (infosPtr + 48) 0).writeU8 (infosPtr + 49) infoW
      -- SolAccountMeta: [pubkey = pdaAcc+8, isWritable = 1, isSigner = 1]
      let s2 := ((s1.writeU64 metasPtr (pdaAcc + 8)).writeU8 (metasPtr + 8) 1).writeU8 (metasPtr + 9) 1
      -- SolInstruction: [sysKeyPtr, metasPtr, 1, dataPtr, 12], Allocate(8)
      let s3 := ((((((s2.writeU64 ixPtr sysKeyPtr).writeU64 (ixPtr + 8) metasPtr).writeU64
        (ixPtr + 16) 1).writeU64 (ixPtr + 24) dataPtr).writeU64 (ixPtr + 32) 12).writeU32
        dataPtr 8).writeU64 (dataPtr + 4) 8
      -- SolSignerSeedsC: 1 signer group with 1 seed [seedByte] (len 1)
      ((((s3.writeU8 seedBuf seedByte).writeU64 seedsArr seedBuf).writeU64
        (seedsArr + 8) 1).writeU64 signersArr seedsArr).writeU64 (signersArr + 8) 1
    (match sysInvokeSignedC ixPtr infosPtr 1 0 0 (base progId 1 0x02 expectedPda) with
      | .err 1 _ => true | _ => false) = true ∧
    (match sysInvokeSignedC ixPtr infosPtr 1 signersArr 1 (base progId 0 0x02 expectedPda) with
      | .err 1 _ => true | _ => false) = true ∧
    (match sysInvokeSignedC ixPtr infosPtr 1 signersArr 1 (base wrongProgId 1 0x02 expectedPda) with
      | .err 1 _ => true | _ => false) = true ∧
    (match sysInvokeSignedC ixPtr infosPtr 1 signersArr 1 (base progId 1 0x01 onCurveDigest) with
      | .err 1 _ => true | _ => false) = true ∧
    (match sysInvokeSignedC ixPtr infosPtr 1 signersArr 1 (base progId 1 0x02 expectedPda) with
      | .ok 0 s' => s'.readU64 (infosPtr + 16) == 8 && s'.readU64 (pdaAcc + 80) == 8 && s'.txDataAllocated == 8
      | _ => false) = true := by
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- Unit check: `sysInvokeSignedC` clears pre-existing return data when `cpiReturnDataHandler`
    returns `none` (default), and sets `(returnData, returnDataProgramId)` when provided. -/
theorem test_sysInvokeSignedC_returnData_clearing_and_setting :
    let ixPtr : UInt64 := 0x200000040
    let progPtr : UInt64 := 0x200000000
    let calleeId : List UInt8 := List.replicate 32 0x77
    let staleId : List UInt8 := List.replicate 32 0x11
    let sMem := (SvmState.empty.writeBytes progPtr calleeId).writeU64 ixPtr progPtr
    let sWithStale : SvmState :=
      { sMem with
        returnData := [9, 8, 7],
        returnDataProgramId := staleId,
        cpiHandler := fun mem _ => (0, mem) }
    let sWithCalleeRet : SvmState :=
      { sWithStale with
        cpiReturnDataHandler := fun mem inv => some (memReadBytes mem inv.progKeyPtr 32, [1, 2, 3]) }
    (match sysInvokeSignedC ixPtr 0 0 0 0 sWithStale with
      | .ok 0 s' => s'.returnData == [] && s'.returnDataProgramId == []
      | _ => false) = true ∧
    (match sysInvokeSignedC ixPtr 0 0 0 0 sWithCalleeRet with
      | .ok 0 s' => s'.returnData == [1, 2, 3] && s'.returnDataProgramId == calleeId
      | _ => false) = true := by
  exact ⟨rfl, rfl⟩

/-! ### Ergonomic `SolanaM` Wrappers -/

@[inline] def loadU8  (ptr : Ptr) (off : UInt64 := 0) : SolanaM UInt8  := rawLoadU8  (ptr + off)
@[inline] def loadU16 (ptr : Ptr) (off : UInt64 := 0) : SolanaM UInt16 := rawLoadU16 (ptr + off)
@[inline] def loadU32 (ptr : Ptr) (off : UInt64 := 0) : SolanaM UInt32 := rawLoadU32 (ptr + off)
@[inline] def loadU64 (ptr : Ptr) (off : UInt64 := 0) : SolanaM UInt64 := rawLoadU64 (ptr + off)

@[inline] def storeU8  (ptr : Ptr) (off : UInt64) (v : UInt8)  : SolanaM Unit := rawStoreU8  (ptr + off) v
@[inline] def storeU16 (ptr : Ptr) (off : UInt64) (v : UInt16) : SolanaM Unit := rawStoreU16 (ptr + off) v
@[inline] def storeU32 (ptr : Ptr) (off : UInt64) (v : UInt32) : SolanaM Unit := rawStoreU32 (ptr + off) v
@[inline] def storeU64 (ptr : Ptr) (off : UInt64) (v : UInt64) : SolanaM Unit := rawStoreU64 (ptr + off) v

@[inline] def stackAlloc (size : UInt64) : SolanaM Ptr := rawStackAlloc size
@[inline] def log (msg : String) : SolanaM Unit := sysLog msg
@[inline] def log64 (a b c d e : UInt64) : SolanaM Unit := sysLog64 a b c d e
@[inline] def logComputeUnits : SolanaM Unit := sysLogComputeUnits
@[inline] def memcpy (dst src len : UInt64) : SolanaM Unit := sysMemcpy dst src len
@[inline] def memset (dst val len : UInt64) : SolanaM Unit := sysMemset dst val len
@[inline] def sha256 (valsPtr valsLen resultPtr : UInt64) : SolanaM UInt64 := sysSha256 valsPtr valsLen resultPtr
@[inline] def keccak256 (valsPtr valsLen resultPtr : UInt64) : SolanaM UInt64 := sysKeccak256 valsPtr valsLen resultPtr
@[inline] def blake3 (valsPtr valsLen resultPtr : UInt64) : SolanaM UInt64 := sysBlake3 valsPtr valsLen resultPtr
@[inline] def secp256k1Recover (hashPtr recoveryId sigPtr resultPtr : UInt64) : SolanaM UInt64 :=
  sysSecp256k1Recover hashPtr recoveryId sigPtr resultPtr
@[inline] def getClock (outPtr : UInt64) : SolanaM UInt64 := sysGetClock outPtr
@[inline] def getRent (outPtr : Ptr) : SolanaM UInt64 := sysGetRent outPtr
@[inline] def setReturnData (bytesPtr len : UInt64) : SolanaM Unit := sysSetReturnData bytesPtr len
@[inline] def getReturnData (dataOutPtr len programIdOutPtr : UInt64) : SolanaM UInt64 :=
  sysGetReturnData dataOutPtr len programIdOutPtr
@[inline] def createProgramAddress (seedsPtr seedsLen programIdPtr addressPtr : UInt64) : SolanaM UInt64 :=
  sysCreateProgramAddress seedsPtr seedsLen programIdPtr addressPtr
@[inline] def tryFindProgramAddress (seedsPtr seedsLen programIdPtr addressPtr bumpPtr : UInt64) : SolanaM UInt64 :=
  sysTryFindProgramAddress seedsPtr seedsLen programIdPtr addressPtr bumpPtr

end LeanSVM
