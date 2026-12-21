import LeanSVM.Verify.DslPubkeyQuery
import LeanSVM.Verify.QueryDecode
import LeanSVM.Verify.Hygiene

/-!
# LeanSVM.Verify.DslIxOpt

Deliverable for `lean-svm#128` Item `#28` — Optional Trailing Instruction Fields:
1. **Declarative `Query` combinators** (directly usable inside `VerifiedHandler`,
   `VerifiedHandler2`, `VerifiedHandlerN`, `VerifiedCpiHandler2`, etc.):
   - `ixOptU64 off default` (works for ANY instruction length `≥ 0`, returns `default` when
     `ix.len < off + 8`)
   - `ixOptPubkey off default` (returns `default` when `ix.len < off + 32`)
   - `ixOptU8 off default` (exact trailing/interior `u8` read for `8 ≤ ix.len`, e.g. 9B vs ≥17B
     Deposit/Withdraw & Matchers, returning `default` when `ix.len < off + 1` or `ix.len < 8`)
   - `ixOptU32 off default` (exact `u32` read for `8 ≤ ix.len`, returning `default` when short)
   All with unconditional `bounded`, exact `eval` equivalence, and `SvmState` frame lemmas.
2. **General `IxReader` combinator** (`IxReader.optU8`, `IxReader.optU16`, `IxReader.optU32`,
   `IxReader.optU64`, `IxReader.optPubkey`, `IxReader.require`, `Monad IxReader`) working for
   arbitrary `ix.size ≥ 0` (including `< 8` bytes) with `IxSliceMatches.of_slotBundle` and exact
   `eval` / `run` equivalence & frame preservation.
-/
set_option autoImplicit false

namespace LeanSVM.Verify.DslIxOpt

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.DslPubkeyQuery
open LeanSVM.Verify.TxForward

/-! ### 1. Bit-Extraction Lemmas for 8-Byte Word Windows -/

private theorem u32_byte_extract (b0 b1 b2 b3 : UInt8) :
    let w : UInt32 := b0.toUInt32 ||| (b1.toUInt32 <<< 8) |||
      (b2.toUInt32 <<< 16) ||| (b3.toUInt32 <<< 24)
    w.toUInt8 = b0 ∧ (w >>> 8).toUInt8 = b1 ∧
      (w >>> 16).toUInt8 = b2 ∧ (w >>> 24).toUInt8 = b3 := by
  have h0 : ∀ a : UInt8, a.toUInt32.toUInt8 = a := by decide
  have h1 : ∀ a : UInt8, (a.toUInt32 <<< 8).toUInt8 = 0 := by decide
  have h2 : ∀ a : UInt8, (a.toUInt32 <<< 16).toUInt8 = 0 := by decide
  have h3 : ∀ a : UInt8, (a.toUInt32 <<< 24).toUInt8 = 0 := by decide
  have k0 : ∀ a : UInt8, (a.toUInt32 >>> 8).toUInt8 = 0 := by decide
  have k1 : ∀ a : UInt8, ((a.toUInt32 <<< 8) >>> 8).toUInt8 = a := by decide
  have k2 : ∀ a : UInt8, ((a.toUInt32 <<< 16) >>> 8).toUInt8 = 0 := by decide
  have k3 : ∀ a : UInt8, ((a.toUInt32 <<< 24) >>> 8).toUInt8 = 0 := by decide
  have m0 : ∀ a : UInt8, (a.toUInt32 >>> 16).toUInt8 = 0 := by decide
  have m1 : ∀ a : UInt8, ((a.toUInt32 <<< 8) >>> 16).toUInt8 = 0 := by decide
  have m2 : ∀ a : UInt8, ((a.toUInt32 <<< 16) >>> 16).toUInt8 = a := by decide
  have m3 : ∀ a : UInt8, ((a.toUInt32 <<< 24) >>> 16).toUInt8 = 0 := by decide
  have n0 : ∀ a : UInt8, (a.toUInt32 >>> 24).toUInt8 = 0 := by decide
  have n1 : ∀ a : UInt8, ((a.toUInt32 <<< 8) >>> 24).toUInt8 = 0 := by decide
  have n2 : ∀ a : UInt8, ((a.toUInt32 <<< 16) >>> 24).toUInt8 = 0 := by decide
  have n3 : ∀ a : UInt8, ((a.toUInt32 <<< 24) >>> 24).toUInt8 = a := by decide
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [UInt32.toUInt8_or, h0, h1, h2, h3]
  · simp [UInt32.shiftRight_or, UInt32.toUInt8_or, k0, k1, k2, k3]
  · simp [UInt32.shiftRight_or, UInt32.toUInt8_or, m0, m1, m2, m3]
  · simp [UInt32.shiftRight_or, UInt32.toUInt8_or, n0, n1, n2, n3]

private theorem u64_lo_hi_shift (lo hi : UInt32) :
    ((lo.toUInt64 ||| (hi.toUInt64 <<< 32)) >>> 32).toUInt32 = hi := by
  apply UInt32.toNat_inj.mp
  have hl := lo.toNat_lt
  have hh := hi.toNat_lt
  simp only [UInt64.toNat_toUInt32, UInt64.toNat_shiftRight, UInt64.toNat_or,
    UInt64.toNat_shiftLeft, UInt32.toNat_toUInt64]
  have hs : (32 : UInt64).toNat % 64 = 32 := rfl
  have he : hi.toNat <<< 32 % 2 ^ 64 = hi.toNat <<< 32 := by
    rw [Nat.shiftLeft_eq]
    omega
  rw [hs, he, Nat.shiftRight_or_distrib]
  have ha : lo.toNat >>> 32 = 0 := by
    rw [Nat.shiftRight_eq_div_pow]
    omega
  rw [ha, Nat.zero_or, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
  omega

private theorem u64_shr_toUInt8_eq_u32_shr (w : UInt64) (s : UInt32) (hs : s.toNat ≤ 24) :
    (w >>> s.toUInt64).toUInt8 = (w.toUInt32 >>> s).toUInt8 := by
  have hs64 : s.toUInt64.toNat % 64 = s.toNat := by
    rw [UInt32.toNat_toUInt64, Nat.mod_eq_of_lt (by omega)]
  have hs32 : s.toNat % 32 = s.toNat := Nat.mod_eq_of_lt (by omega)
  apply UInt8.toNat_inj.mp
  simp only [UInt64.toNat_toUInt8, UInt32.toNat_toUInt8, UInt64.toNat_shiftRight,
    UInt32.toNat_shiftRight, UInt64.toNat_toUInt32, hs64, hs32, Nat.shiftRight_eq_div_pow]
  have hPow : 2 ^ s.toNat * 2 ^ 8 ∣ 2 ^ 32 := by
    rw [← Nat.pow_add]
    exact Nat.pow_dvd_pow 2 (by omega)
  have hPowPos : 0 < 2 ^ s.toNat := Nat.pow_pos (by decide)
  have h1 : (w.toNat % 2 ^ 32) / 2 ^ s.toNat % 2 ^ 8 = (w.toNat / 2 ^ s.toNat) % 2 ^ 8 := by
    rcases hPow with ⟨q, hq⟩
    have hDiv : w.toNat = 2 ^ 32 * (w.toNat / 2 ^ 32) + w.toNat % 2 ^ 32 :=
      (Nat.div_add_mod w.toNat (2 ^ 32)).symm
    have hSplit : w.toNat / 2 ^ s.toNat =
        2 ^ 8 * (q * (w.toNat / 2 ^ 32)) + (w.toNat % 2 ^ 32) / 2 ^ s.toNat := by
      have hMul : 2 ^ 32 * (w.toNat / 2 ^ 32) = 2 ^ s.toNat * (2 ^ 8 * (q * (w.toNat / 2 ^ 32))) := by
        rw [hq, Nat.mul_assoc, Nat.mul_assoc]
      calc
        w.toNat / 2 ^ s.toNat
          = (2 ^ 32 * (w.toNat / 2 ^ 32) + w.toNat % 2 ^ 32) / 2 ^ s.toNat :=
            congrArg (· / 2 ^ s.toNat) hDiv
        _ = (2 ^ s.toNat * (2 ^ 8 * (q * (w.toNat / 2 ^ 32))) + w.toNat % 2 ^ 32) / 2 ^ s.toNat := by
            rw [hMul]
        _ = 2 ^ 8 * (q * (w.toNat / 2 ^ 32)) + w.toNat % 2 ^ 32 / 2 ^ s.toNat :=
            Nat.mul_add_div hPowPos _ _
    rw [hSplit, Nat.mul_add_mod]
  exact h1.symm

private theorem u64_shr_ge32_toUInt8 (w : UInt64) (s : UInt32) (hs : s.toNat ≤ 24) :
    (w >>> (32 + s.toUInt64)).toUInt8 = ((w >>> 32).toUInt32 >>> s).toUInt8 := by
  have hAdd : (32 + s.toUInt64 : UInt64).toNat % 64 = 32 + s.toNat := by
    rw [UInt64.toNat_add, show (32 : UInt64).toNat = 32 from rfl, UInt32.toNat_toUInt64,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  have hShr : w >>> (32 + s.toUInt64) = (w >>> 32) >>> s.toUInt64 := by
    apply UInt64.toNat_inj.mp
    have hs64 : s.toUInt64.toNat % 64 = s.toNat := by
      rw [UInt32.toNat_toUInt64, Nat.mod_eq_of_lt (by omega)]
    have h32 : (32 : UInt64).toNat % 64 = 32 := rfl
    simp only [UInt64.toNat_shiftRight, hAdd, hs64, h32, Nat.shiftRight_eq_div_pow,
      Nat.div_div_eq_div_mul, ← Nat.pow_add]
  rw [hShr]
  exact u64_shr_toUInt8_eq_u32_shr (w >>> 32) s hs

/-- Extracting byte `k < 8` from `byteArrayReadU64 ba base` yields `byteArrayRead ba (base + k)`. -/
theorem byteArrayReadU64_extractByte (ba : ByteArray) (base : Nat) (k : UInt64) (hk : k.toNat < 8) :
    (byteArrayReadU64 ba base >>> (k * 8)).toUInt8 = byteArrayRead ba (base + k.toNat) := by
  have hLo := (byteArrayReadU32_eq_u64_toUInt32 ba base).symm
  have hHi : (byteArrayReadU64 ba base >>> 32).toUInt32 = byteArrayReadU32 ba (base + 4) :=
    u64_lo_hi_shift _ _
  have hLoB := u32_byte_extract (byteArrayRead ba base) (byteArrayRead ba (base + 1))
    (byteArrayRead ba (base + 2)) (byteArrayRead ba (base + 3))
  have hHiB := u32_byte_extract (byteArrayRead ba (base + 4)) (byteArrayRead ba (base + 5))
    (byteArrayRead ba (base + 6)) (byteArrayRead ba (base + 7))
  have hCase : k.toNat = 0 ∨ k.toNat = 1 ∨ k.toNat = 2 ∨ k.toNat = 3 ∨
      k.toNat = 4 ∨ k.toNat = 5 ∨ k.toNat = 6 ∨ k.toNat = 7 := by omega
  rcases hCase with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7
  · have hkEq : k = 0 := UInt64.toNat_inj.mp h0
    subst hkEq
    have hS := u64_shr_toUInt8_eq_u32_shr (byteArrayReadU64 ba base) 0 (by decide)
    rw [show (0 : UInt64) * 8 = (0 : UInt32).toUInt64 from rfl, hS, hLo]
    simpa [byteArrayReadU32] using hLoB.1
  · have hkEq : k = 1 := UInt64.toNat_inj.mp h1
    subst hkEq
    have hS := u64_shr_toUInt8_eq_u32_shr (byteArrayReadU64 ba base) 8 (by decide)
    rw [show (1 : UInt64) * 8 = (8 : UInt32).toUInt64 from rfl, hS, hLo]
    simpa [byteArrayReadU32] using hLoB.2.1
  · have hkEq : k = 2 := UInt64.toNat_inj.mp h2
    subst hkEq
    have hS := u64_shr_toUInt8_eq_u32_shr (byteArrayReadU64 ba base) 16 (by decide)
    rw [show (2 : UInt64) * 8 = (16 : UInt32).toUInt64 from rfl, hS, hLo]
    simpa [byteArrayReadU32] using hLoB.2.2.1
  · have hkEq : k = 3 := UInt64.toNat_inj.mp h3
    subst hkEq
    have hS := u64_shr_toUInt8_eq_u32_shr (byteArrayReadU64 ba base) 24 (by decide)
    rw [show (3 : UInt64) * 8 = (24 : UInt32).toUInt64 from rfl, hS, hLo]
    simpa [byteArrayReadU32] using hLoB.2.2.2
  · have hkEq : k = 4 := UInt64.toNat_inj.mp h4
    subst hkEq
    have hS := u64_shr_ge32_toUInt8 (byteArrayReadU64 ba base) 0 (by decide)
    rw [show (4 : UInt64) * 8 = 32 + (0 : UInt32).toUInt64 from rfl, hS, hHi]
    simpa [byteArrayReadU32] using hHiB.1
  · have hkEq : k = 5 := UInt64.toNat_inj.mp h5
    subst hkEq
    have hS := u64_shr_ge32_toUInt8 (byteArrayReadU64 ba base) 8 (by decide)
    rw [show (5 : UInt64) * 8 = 32 + (8 : UInt32).toUInt64 from rfl, hS, hHi]
    simpa [byteArrayReadU32, Nat.add_assoc] using hHiB.2.1
  · have hkEq : k = 6 := UInt64.toNat_inj.mp h6
    subst hkEq
    have hS := u64_shr_ge32_toUInt8 (byteArrayReadU64 ba base) 16 (by decide)
    rw [show (6 : UInt64) * 8 = 32 + (16 : UInt32).toUInt64 from rfl, hS, hHi]
    simpa [byteArrayReadU32, Nat.add_assoc] using hHiB.2.2.1
  · have hkEq : k = 7 := UInt64.toNat_inj.mp h7
    subst hkEq
    have hS := u64_shr_ge32_toUInt8 (byteArrayReadU64 ba base) 24 (by decide)
    rw [show (7 : UInt64) * 8 = 32 + (24 : UInt32).toUInt64 from rfl, hS, hHi]
    simpa [byteArrayReadU32, Nat.add_assoc] using hHiB.2.2.2

/-- Extracting the top byte (`>>> 56`) of `byteArrayReadU64 ba base` yields `byteArrayRead ba (base + 7)`. -/
theorem byteArrayReadU64_byte7 (ba : ByteArray) (base : Nat) :
    (byteArrayReadU64 ba base >>> 56).toUInt8 = byteArrayRead ba (base + 7) :=
  byteArrayReadU64_extractByte ba base 7 (by decide)

/-! ### 2. Declarative `Query` Optional Trailing Instruction-Field Combinators -/

section QueryIxOpt
variable {ι : Type} {l : Nat}

/-- Optional trailing `UInt64` instruction field at offset `off` with explicit `default` when
    `ix.len < off + 8` (works for ANY minimum length `l`, e.g. 9B vs ≥17B Deposit/Withdraw!). -/
@[inline] def ixOptU64 (off default : UInt64) : Query ι l UInt64 :=
  Query.ixLen >>= fun len =>
    Query.branch (off <= off + 8 && off + 8 <= len)
      (Query.argAt off)
      (Pure.pure default)

/-- `ixOptU64` is unconditionally bounded for every instruction buffer length. -/
theorem ixOptU64_bounded (off default : UInt64) (x : Query.Inputs ι) :
    (ixOptU64 (l := l) off default).bounded x := by
  refine ⟨trivial, fun len hLen => ?_⟩
  simp only [Query.ixLen, Except.ok.injEq] at hLen
  subst hLen
  dsimp only [Query.branch]
  split
  · rename_i hCond
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hCond
    have hNoWrap : (off + 8).toNat = off.toNat + 8 := by
      have hLe := UInt64.le_iff_toNat_le.mp hCond.1
      have hMax : off.toNat < 2 ^ 64 := off.toNat_lt
      rw [UInt64.toNat_add, show (8 : UInt64).toNat = 8 from rfl] at hLe ⊢
      by_cases hW : off.toNat + 8 < 2 ^ 64
      · exact Nat.mod_eq_of_lt hW
      · have hMod : (off.toNat + 8) % 2 ^ 64 = off.toNat + 8 - 2 ^ 64 := by
          rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
        omega
    have hSz := UInt64.le_iff_toNat_le.mp hCond.2
    rw [hNoWrap, UInt64.toNat_ofNat'] at hSz
    exact Nat.le_trans hSz (Nat.mod_le _ _)
  · trivial

/-- Exact pure semantics of `ixOptU64`: returns `byteArrayReadU64 x.ix off.toNat` iff
    `off.toNat + 8 ≤ x.ix.size`, otherwise `default`. -/
theorem ixOptU64_eval (off default : UInt64) (x : Query.Inputs ι)
    (hSmall : x.ix.size < 2 ^ 64) (hNoWrap : off.toNat + 8 < 2 ^ 64) :
    (ixOptU64 (l := l) off default).eval x =
      .ok (if off.toNat + 8 ≤ x.ix.size then byteArrayReadU64 x.ix off.toNat else default) := by
  have hAdd : (off + 8).toNat = off.toNat + 8 := by
    rw [UInt64.toNat_add, show (8 : UInt64).toNat = 8 from rfl, Nat.mod_eq_of_lt hNoWrap]
  have hNoOv : decide (off ≤ off + 8) = true := by
    rw [decide_eq_true_eq, UInt64.le_iff_toNat_le, hAdd]
    omega
  have hLenNat : (UInt64.ofNat x.ix.size).toNat = x.ix.size := by
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hSmall]
  have hCmp : decide (off + 8 ≤ UInt64.ofNat x.ix.size) = decide (off.toNat + 8 ≤ x.ix.size) := by
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq, UInt64.le_iff_toNat_le, hAdd, hLenNat]
  dsimp only [ixOptU64, Bind.bind, Query.bind, Query.branch, Query.ixLen, Query.argAt,
    Pure.pure, Query.pure, Except.bind]
  rw [hNoOv, Bool.true_and, hCmp]
  by_cases h : off.toNat + 8 ≤ x.ix.size
  · simp [h]
  · simp [h]

/-- Exact `run` equivalence and `SvmState` frame preservation for `ixOptU64`. -/
theorem ixOptU64_run_eq {x : Query.Inputs ι} {p : Query.Cursor ι} {s : SvmState}
    (dec : Query.Decodes l x p s) (off default : UInt64)
    (hSmall : x.ix.size < 2 ^ 64) (hNoWrap : off.toNat + 8 < 2 ^ 64) :
    (ixOptU64 (l := l) off default).run p s =
      .ok (if off.toNat + 8 ≤ x.ix.size then byteArrayReadU64 x.ix off.toNat else default) s := by
  rw [(ixOptU64 (l := l) off default).valid dec (ixOptU64_bounded off default x),
    ixOptU64_eval off default x hSmall hNoWrap]
  rfl

/-- Optional trailing `Pubkey` (32 bytes) instruction field at offset `off` with explicit `default`
    when `ix.len < off + 32`. -/
@[inline] def ixOptPubkey (off : UInt64) (default : Pubkey) : Query ι l Pubkey :=
  Query.ixLen >>= fun len =>
    Query.branch (off <= off + 32 && off + 32 <= len)
      (argPubkeyAt off)
      (Pure.pure default)

theorem ixOptPubkey_bounded (off : UInt64) (default : Pubkey) (x : Query.Inputs ι) :
    (ixOptPubkey (l := l) off default).bounded x := by
  refine ⟨trivial, fun len hLen => ?_⟩
  simp only [Query.ixLen, Except.ok.injEq] at hLen
  subst hLen
  dsimp only [Query.branch]
  split
  · rename_i hCond
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hCond
    have hMax : off.toNat < 2 ^ 64 := off.toNat_lt
    have hNoWrap : off.toNat + 32 < 2 ^ 64 := by
      have hLe := UInt64.le_iff_toNat_le.mp hCond.1
      rw [UInt64.toNat_add, show (32 : UInt64).toNat = 32 from rfl] at hLe
      by_cases hW : off.toNat + 32 < 2 ^ 64
      · exact hW
      · have hMod : (off.toNat + 32) % 2 ^ 64 = off.toNat + 32 - 2 ^ 64 := by
          rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
        omega
    have hAdd : (off + 32).toNat = off.toNat + 32 := by
      rw [UInt64.toNat_add, show (32 : UInt64).toNat = 32 from rfl, Nat.mod_eq_of_lt hNoWrap]
    have hSz := UInt64.le_iff_toNat_le.mp hCond.2
    rw [hAdd, UInt64.toNat_ofNat'] at hSz
    exact ⟨Nat.le_trans hSz (Nat.mod_le _ _), hNoWrap⟩
  · trivial

theorem ixOptPubkey_eval (off : UInt64) (default : Pubkey) (x : Query.Inputs ι)
    (hSmall : x.ix.size < 2 ^ 64) (hNoWrap : off.toNat + 32 < 2 ^ 64) :
    (ixOptPubkey (l := l) off default).eval x =
      .ok (if off.toNat + 32 ≤ x.ix.size then byteArrayReadPubkey x.ix off.toNat else default) := by
  have hAdd : (off + 32).toNat = off.toNat + 32 := by
    rw [UInt64.toNat_add, show (32 : UInt64).toNat = 32 from rfl, Nat.mod_eq_of_lt hNoWrap]
  have hNoOv : decide (off ≤ off + 32) = true := by
    rw [decide_eq_true_eq, UInt64.le_iff_toNat_le, hAdd]
    omega
  have hLenNat : (UInt64.ofNat x.ix.size).toNat = x.ix.size := by
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hSmall]
  have hCmp : decide (off + 32 ≤ UInt64.ofNat x.ix.size) = decide (off.toNat + 32 ≤ x.ix.size) := by
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq, UInt64.le_iff_toNat_le, hAdd, hLenNat]
  dsimp only [ixOptPubkey, Bind.bind, Query.bind, Query.branch, Query.ixLen, argPubkeyAt,
    Pure.pure, Query.pure, Except.bind]
  rw [hNoOv, Bool.true_and, hCmp]
  by_cases h : off.toNat + 32 ≤ x.ix.size
  · simp [h]
  · simp [h]

/-- Optional trailing `UInt8` instruction field at offset `off` with explicit `default` when
    `ix.len < off + 1` (or `ix.len < 8`), directly composable inside any `Query ι l` handler
    (e.g., 9B vs 10B vs ≥17B Deposit/Withdraw & Matchers). -/
@[inline] def ixOptU8 (off : UInt64) (default : UInt8) : Query ι l UInt8 :=
  Query.ixLen >>= fun len =>
    Query.branch (8 <= len && off < len)
      (Query.branch (off < 7)
        (Query.argAt 0 >>= fun w => Pure.pure (w >>> (off * 8)).toUInt8)
        (Query.argAt (off - 7) >>= fun w => Pure.pure (w >>> 56).toUInt8))
      (Pure.pure default)

/-- `ixOptU8` is unconditionally bounded for every instruction buffer length. -/
theorem ixOptU8_bounded (off : UInt64) (default : UInt8) (x : Query.Inputs ι) :
    (ixOptU8 (l := l) off default).bounded x := by
  refine ⟨trivial, fun len hLen => ?_⟩
  simp only [Query.ixLen, Except.ok.injEq] at hLen
  subst hLen
  dsimp only [Query.branch]
  split
  · rename_i hCond
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hCond
    have h8 : 8 ≤ x.ix.size := by
      have h' := UInt64.le_iff_toNat_le.mp hCond.1
      rw [UInt64.toNat_ofNat'] at h'
      exact Nat.le_trans h' (Nat.mod_le _ _)
    have hOffLt : off.toNat < x.ix.size := by
      have h' := UInt64.lt_iff_toNat_lt.mp hCond.2
      rw [UInt64.toNat_ofNat'] at h'
      exact Nat.lt_of_lt_of_le h' (Nat.mod_le _ _)
    split
    · exact ⟨by
        change (0 : UInt64).toNat + 8 ≤ x.ix.size
        simpa using h8, fun _ _ => trivial⟩
    · rename_i hGe7
      have h7 : (7 : UInt64) ≤ off := by
        have hN : ¬ off < 7 := fun hLt => hGe7 (decide_eq_true hLt)
        rw [UInt64.le_iff_toNat_le]
        rw [UInt64.lt_iff_toNat_lt] at hN
        omega
      have hSub : (off - 7).toNat = off.toNat - 7 := UInt64.toNat_sub_of_le off 7 h7
      have h7n : 7 ≤ off.toNat := UInt64.le_iff_toNat_le.mp h7
      exact ⟨by
        change (off - 7).toNat + 8 ≤ x.ix.size
        rw [hSub]
        omega, fun _ _ => trivial⟩
  · trivial

/-- Exact pure semantics of `ixOptU8` for any instruction buffer with `8 ≤ x.ix.size < 2 ^ 64`:
    returns `byteArrayRead x.ix off.toNat` iff `off.toNat + 1 ≤ x.ix.size`, else `default`. -/
theorem ixOptU8_eval (off : UInt64) (default : UInt8) (x : Query.Inputs ι)
    (hGe8 : 8 ≤ x.ix.size) (hSmall : x.ix.size < 2 ^ 64) :
    (ixOptU8 (l := l) off default).eval x =
      .ok (if off.toNat + 1 ≤ x.ix.size then byteArrayRead x.ix off.toNat else default) := by
  have hLenNat : (UInt64.ofNat x.ix.size).toNat = x.ix.size := by
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hSmall]
  have h8b : decide ((8 : UInt64) ≤ UInt64.ofNat x.ix.size) = true := by
    rw [decide_eq_true_eq, UInt64.le_iff_toNat_le, hLenNat]
    exact hGe8
  have hCmp : decide (off < UInt64.ofNat x.ix.size) = decide (off.toNat + 1 ≤ x.ix.size) := by
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq, UInt64.lt_iff_toNat_lt, hLenNat]
    omega
  dsimp only [ixOptU8, Bind.bind, Query.bind, Query.branch, Query.ixLen, Query.argAt,
    Pure.pure, Query.pure, Except.bind]
  rw [h8b, Bool.true_and, hCmp]
  by_cases hIn : off.toNat + 1 ≤ x.ix.size
  · simp only [hIn, decide_true, ↓reduceIte]
    split
    · rename_i hLt7
      have hk : off.toNat < 8 := by
        have := UInt64.lt_iff_toNat_lt.mp (decide_eq_true_eq.mp hLt7)
        have h7 : (7 : UInt64).toNat = 7 := rfl
        omega
      exact congrArg (Except.ok (ε := UInt64))
        (by simpa using byteArrayReadU64_extractByte x.ix 0 off hk)
    · rename_i hGe7
      have h7 : (7 : UInt64) ≤ off := by
        have hN : ¬ off < 7 := fun hLt => hGe7 (decide_eq_true hLt)
        rw [UInt64.le_iff_toNat_le]
        rw [UInt64.lt_iff_toNat_lt] at hN
        omega
      have hSub : (off - 7).toNat = off.toNat - 7 := UInt64.toNat_sub_of_le off 7 h7
      have h7n : 7 ≤ off.toNat := UInt64.le_iff_toNat_le.mp h7
      rw [hSub, byteArrayReadU64_byte7, Nat.sub_add_cancel h7n]
  · simp [hIn]

/-- Exact `run` equivalence and `SvmState` frame preservation for `ixOptU8`. -/
theorem ixOptU8_run_eq {x : Query.Inputs ι} {p : Query.Cursor ι} {s : SvmState}
    (dec : Query.Decodes l x p s) (off : UInt64) (default : UInt8)
    (hGe8 : 8 ≤ x.ix.size) (hSmall : x.ix.size < 2 ^ 64) :
    (ixOptU8 (l := l) off default).run p s =
      .ok (if off.toNat + 1 ≤ x.ix.size then byteArrayRead x.ix off.toNat else default) s := by
  rw [(ixOptU8 (l := l) off default).valid dec (ixOptU8_bounded off default x),
    ixOptU8_eval off default x hGe8 hSmall]
  rfl

end QueryIxOpt

/-! ### 3. General `IxReader` Combinator (Works for ALL `ix.size ≥ 0`, Incl. `< 8` Bytes) -/

/-- Agreement between a serialized `ByteSlice` in `SvmState` and a pure `ByteArray`. -/
structure IxSliceMatches (s : SvmState) (slice : ByteSlice) (ix : ByteArray) : Prop where
  lenEq  : slice.len = UInt64.ofNat ix.size
  sizeLt : ix.size < 2 ^ 64
  span   : SpanValid slice.ptr slice.len
  byteEq : ∀ k, k < ix.size → byteArrayRead ix k = s.mem (slice.ptr + UInt64.ofNat k)

/-- Every `TxSlotBundle` satisfies `IxSliceMatches` for its serialized instruction slice. -/
theorem IxSliceMatches.of_slotBundle {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} {k : Nat}
    (b : TxSlotBundle c ms sg ix pid k) :
    IxSliceMatches b.sPre b.ixSlice ix := by
  refine ⟨rfl, b.ixSlice_len_toNat ▸ b.ixSlice.len.toNat_lt, b.ixSpanValid, fun j hj => ?_⟩
  exact (TxBuilderAuto.readIxByte b j hj).symm

/-- `IxSliceMatches` is preserved across any stack-only `MemStackOr` execution. -/
theorem IxSliceMatches.of_memStackOr {s t : SvmState} {slice : ByteSlice} {ix : ByteArray}
    (hm : IxSliceMatches s slice ix) (frame : MemStackOr s t (fun _ => False)) :
    IxSliceMatches t slice ix := by
  refine ⟨hm.lenEq, hm.sizeLt, hm.span, fun k hk => ?_⟩
  have hLenNat : slice.len.toNat = ix.size := by
    rw [hm.lenEq, UInt64.toNat_ofNat', Nat.mod_eq_of_lt hm.sizeLt]
  have hFit : (UInt64.ofNat k).toNat + 1 ≤ slice.len.toNat := by
    rw [hLenNat, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (Nat.lt_trans hk hm.sizeLt)]
    omega
  have hEq := frame.readU8_outside hm.span hFit id
  exact (hm.byteEq k hk).trans hEq.symm

/-- Declarative instruction-slice reader with pure `ByteArray` `eval` and compiled `SolanaM` `run`
    (works for ALL `ix.size ≥ 0`, including `< 8` bytes). -/
structure IxReader (α : Type) where
  run   : ByteSlice → SolanaM α
  eval  : ByteArray → Except UInt64 α
  valid : ∀ {s slice ix}, IxSliceMatches s slice ix → run slice s = Query.result s (eval ix)

namespace IxReader

@[inline] def pure {α : Type} (a : α) : IxReader α :=
  ⟨fun _ => Pure.pure a, fun _ => .ok a, fun _ => rfl⟩

@[inline] def bind {α β : Type} (r : IxReader α) (f : α → IxReader β) : IxReader β :=
  ⟨fun sl => r.run sl >>= fun a => (f a).run sl,
   fun ix => r.eval ix >>= fun a => (f a).eval ix, by
    intro s sl ix hm
    simp only [Bind.bind, SolanaM.bind, r.valid hm]
    cases r.eval ix with
    | error e => rfl
    | ok a => exact (f a).valid hm⟩

instance : Monad IxReader where
  pure := IxReader.pure
  bind := IxReader.bind

/-- State-frame preservation: every `IxReader` leaves `SvmState` untouched on both `ok` and `err`. -/
theorem run_frame {α : Type} (r : IxReader α) {s slice ix} (hm : IxSliceMatches s slice ix) :
    (∀ a s', r.run slice s = .ok a s' → s' = s ∧ r.eval ix = .ok a) ∧
    (∀ e s', r.run slice s = .err e s' → s' = s ∧ r.eval ix = .error e) := by
  rw [r.valid hm]
  cases r.eval ix with
  | ok v =>
    constructor
    · intro a s' h
      cases h
      exact ⟨rfl, rfl⟩
    · intro e s' h
      cases h
  | error e =>
    constructor
    · intro a s' h
      cases h
    · intro e' s' h
      cases h
      exact ⟨rfl, rfl⟩

@[inline] def ixLen : IxReader UInt64 :=
  ⟨fun sl => Pure.pure sl.len, fun ix => .ok (UInt64.ofNat ix.size), fun hm => by
    simp only [Pure.pure, SolanaM.pure, Query.result, hm.lenEq]⟩

@[inline] def require (b : Bool) (err : UInt64) : IxReader Unit :=
  ⟨fun _ => SolanaM.require b err, fun _ => if b then .ok () else .error err, fun _ => by
    cases b
    all_goals rfl⟩

private theorem slice_loadU8 {s : SvmState} {sl : ByteSlice} {ix : ByteArray}
    (hm : IxSliceMatches s sl ix) {off : UInt64} (hFit : off.toNat + 1 ≤ ix.size) :
    loadU8 sl.ptr off s = .ok (byteArrayRead ix off.toNat) s := by
  have hLenNat : (UInt64.ofNat ix.size).toNat = ix.size := by
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hm.sizeLt]
  have hMem : ∀ k, k < (UInt64.ofNat ix.size).toNat →
      byteArrayRead ix k = s.mem (sl.ptr + UInt64.ofNat k) := fun k hk =>
    hm.byteEq k (hLenNat ▸ hk)
  erw [(fwd_loadU8 sl.ptr off s).run]
  exact congrArg (fun v => SvmStep.ok v s) (rb_u8_of_mem hMem (by
    rw [hLenNat]
    exact hFit)).symm

private theorem slice_loadU32 {s : SvmState} {sl : ByteSlice} {ix : ByteArray}
    (hm : IxSliceMatches s sl ix) {off : UInt64} (hFit : off.toNat + 4 ≤ ix.size) :
    loadU32 sl.ptr off s = .ok (byteArrayReadU32 ix off.toNat) s := by
  have hLenNat : (UInt64.ofNat ix.size).toNat = ix.size := by
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hm.sizeLt]
  have hMem : ∀ k, k < (UInt64.ofNat ix.size).toNat →
      byteArrayRead ix k = s.mem (sl.ptr + UInt64.ofNat k) := fun k hk =>
    hm.byteEq k (hLenNat ▸ hk)
  have hSpan : SpanValid sl.ptr (UInt64.ofNat ix.size) := hm.lenEq ▸ hm.span
  erw [(fwd_loadU32 sl.ptr off s).run]
  exact congrArg (fun v => SvmStep.ok v s) (rb_u32_of_mem hMem hSpan (by
    rw [hLenNat]
    exact hFit)).symm

private theorem slice_loadU64 {s : SvmState} {sl : ByteSlice} {ix : ByteArray}
    (hm : IxSliceMatches s sl ix) {off : UInt64} (hFit : off.toNat + 8 ≤ ix.size) :
    loadU64 sl.ptr off s = .ok (byteArrayReadU64 ix off.toNat) s := by
  have hLenNat : (UInt64.ofNat ix.size).toNat = ix.size := by
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hm.sizeLt]
  have hMem : ∀ k, k < (UInt64.ofNat ix.size).toNat →
      byteArrayRead ix k = s.mem (sl.ptr + UInt64.ofNat k) := fun k hk =>
    hm.byteEq k (hLenNat ▸ hk)
  have hSpan : SpanValid sl.ptr (UInt64.ofNat ix.size) := hm.lenEq ▸ hm.span
  erw [(fwd_loadU64 sl.ptr off s).run]
  exact congrArg (fun v => SvmStep.ok v s) (rb_u64_of_mem hMem hSpan (by
    rw [hLenNat]
    exact hFit)).symm

/-- Optional trailing `UInt8` at offset `off` with explicit `default` (works for ANY `ix.size ≥ 0`). -/
@[inline] def optU8 (off : UInt64) (default : UInt8) : IxReader UInt8 :=
  ⟨fun sl => if off < sl.len then loadU8 sl.ptr off else Pure.pure default,
   fun ix => .ok (if off.toNat + 1 ≤ ix.size then byteArrayRead ix off.toNat else default), by
    intro s sl ix hm
    have hLenNat : sl.len.toNat = ix.size := by
      rw [hm.lenEq, UInt64.toNat_ofNat', Nat.mod_eq_of_lt hm.sizeLt]
    by_cases h : off.toNat + 1 ≤ ix.size
    · have hLt : off < sl.len := by
        rw [UInt64.lt_iff_toNat_lt, hLenNat]
        omega
      simp only [hLt, h, ↓reduceIte, Query.result]
      exact slice_loadU8 hm h
    · have hNot : ¬ off < sl.len := by
        rw [UInt64.lt_iff_toNat_lt, hLenNat]
        omega
      simp only [hNot, h, ↓reduceIte, Pure.pure, SolanaM.pure, Query.result]⟩

/-- Optional trailing `UInt32` at offset `off` with explicit `default` (works for ANY `ix.size ≥ 0`). -/
@[inline] def optU32 (off : UInt64) (default : UInt32) : IxReader UInt32 :=
  ⟨fun sl => if off <= off + 4 && off + 4 <= sl.len then loadU32 sl.ptr off else Pure.pure default,
   fun ix => .ok (if off.toNat + 4 ≤ ix.size then byteArrayReadU32 ix off.toNat else default), by
    intro s sl ix hm
    have hLenNat : sl.len.toNat = ix.size := by
      rw [hm.lenEq, UInt64.toNat_ofNat', Nat.mod_eq_of_lt hm.sizeLt]
    by_cases h : off.toNat + 4 ≤ ix.size
    · have hNW : off.toNat + 4 < 2 ^ 64 := Nat.lt_of_le_of_lt h hm.sizeLt
      have hAdd : (off + 4).toNat = off.toNat + 4 := by
        rw [UInt64.toNat_add, show (4 : UInt64).toNat = 4 from rfl, Nat.mod_eq_of_lt hNW]
      have hC : (off <= off + 4 && off + 4 <= sl.len) = true := by
        simp only [Bool.and_eq_true, decide_eq_true_eq, UInt64.le_iff_toNat_le, hAdd, hLenNat]
        omega
      simp only [hC, h, ↓reduceIte, Query.result]
      exact slice_loadU32 hm h
    · have hNot : (off <= off + 4 && off + 4 <= sl.len) = false := by
        cases hB : (off <= off + 4 && off + 4 <= sl.len) with
        | false => rfl
        | true =>
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hB
          have hMax : off.toNat < 2 ^ 64 := off.toNat_lt
          have hNW : off.toNat + 4 < 2 ^ 64 := by
            have hLe := UInt64.le_iff_toNat_le.mp hB.1
            rw [UInt64.toNat_add, show (4 : UInt64).toNat = 4 from rfl] at hLe
            by_cases hW : off.toNat + 4 < 2 ^ 64
            · exact hW
            · have hMod : (off.toNat + 4) % 2 ^ 64 = off.toNat + 4 - 2 ^ 64 := by
                rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
              omega
          have hAdd : (off + 4).toNat = off.toNat + 4 := by
            rw [UInt64.toNat_add, show (4 : UInt64).toNat = 4 from rfl, Nat.mod_eq_of_lt hNW]
          have hLe2 := UInt64.le_iff_toNat_le.mp hB.2
          rw [hAdd, hLenNat] at hLe2
          exact absurd hLe2 h
      simp only [hNot, Bool.false_eq_true, h, ↓reduceIte, Pure.pure, SolanaM.pure, Query.result]⟩

/-- Optional trailing `UInt64` at offset `off` with explicit `default` (works for ANY `ix.size ≥ 0`). -/
@[inline] def optU64 (off default : UInt64) : IxReader UInt64 :=
  ⟨fun sl => if off <= off + 8 && off + 8 <= sl.len then loadU64 sl.ptr off else Pure.pure default,
   fun ix => .ok (if off.toNat + 8 ≤ ix.size then byteArrayReadU64 ix off.toNat else default), by
    intro s sl ix hm
    have hLenNat : sl.len.toNat = ix.size := by
      rw [hm.lenEq, UInt64.toNat_ofNat', Nat.mod_eq_of_lt hm.sizeLt]
    by_cases h : off.toNat + 8 ≤ ix.size
    · have hNW : off.toNat + 8 < 2 ^ 64 := Nat.lt_of_le_of_lt h hm.sizeLt
      have hAdd : (off + 8).toNat = off.toNat + 8 := by
        rw [UInt64.toNat_add, show (8 : UInt64).toNat = 8 from rfl, Nat.mod_eq_of_lt hNW]
      have hC : (off <= off + 8 && off + 8 <= sl.len) = true := by
        simp only [Bool.and_eq_true, decide_eq_true_eq, UInt64.le_iff_toNat_le, hAdd, hLenNat]
        omega
      simp only [hC, h, ↓reduceIte, Query.result]
      exact slice_loadU64 hm h
    · have hNot : (off <= off + 8 && off + 8 <= sl.len) = false := by
        cases hB : (off <= off + 8 && off + 8 <= sl.len) with
        | false => rfl
        | true =>
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hB
          have hMax : off.toNat < 2 ^ 64 := off.toNat_lt
          have hNW : off.toNat + 8 < 2 ^ 64 := by
            have hLe := UInt64.le_iff_toNat_le.mp hB.1
            rw [UInt64.toNat_add, show (8 : UInt64).toNat = 8 from rfl] at hLe
            by_cases hW : off.toNat + 8 < 2 ^ 64
            · exact hW
            · have hMod : (off.toNat + 8) % 2 ^ 64 = off.toNat + 8 - 2 ^ 64 := by
                rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
              omega
          have hAdd : (off + 8).toNat = off.toNat + 8 := by
            rw [UInt64.toNat_add, show (8 : UInt64).toNat = 8 from rfl, Nat.mod_eq_of_lt hNW]
          have hLe2 := UInt64.le_iff_toNat_le.mp hB.2
          rw [hAdd, hLenNat] at hLe2
          exact absurd hLe2 h
      simp only [hNot, Bool.false_eq_true, h, ↓reduceIte, Pure.pure, SolanaM.pure, Query.result]⟩

end IxReader

end LeanSVM.Verify.DslIxOpt

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.DslIxOpt."
