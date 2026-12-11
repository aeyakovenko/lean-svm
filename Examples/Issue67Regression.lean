/-
  Examples.Issue67Regression
  Regression suite for lean-svm#67: SPL Token `pack_coption_key` on
  `COption::None` writes ONLY the 4-byte tag `[0, 0, 0, 0]` and leaves the
  following 32-byte key slot unmodified.

  Covers BOTH:
  1. Concrete end-to-end `sysInvokeSignedC` regressions with 32 distinct
     non-zero bytes in every key slot for:
     - `SetAuthority(MintTokens, None)` (`+0..+4` zeroed, `+4..+36` preserved)
     - `SetAuthority(FreezeAccount, None)` (`+46..+50` zeroed, `+50..+82` preserved)
     - `SetAuthority(CloseAccount, None)` (`+129..+133` zeroed, `+133..+165` preserved)
     - `SetAuthority(AccountOwner, Some newOwner)` (delegate tag `+72..+76` = 0,
       delegate key `+76..+108` preserved, `delegated_amount` `+121..+129` = 0,
       and on native accounts close-auth tag `+129..+133` = 0 with key
       `+133..+165` preserved)
     - `TransferChecked` & `Burn` delegate exhaustion (`newDel == 0`:
       `+72..+76` = 0, `+76..+108` preserved, `+121..+129` = 0)
  2. Universal `∀ mem inv tgt auth` theorems for `defaultCpiHandler`'s
     `SetAuthority` branches proving byte-for-byte key preservation for ALL
     memory states!
-/
import LeanSVM
import LeanSVM.Verify

open LeanSVM
open LeanSVM.Verify

namespace Examples.Issue67Regression

/-- Little-endian byte `off` of `v`. -/
def leB (v off : UInt64) : UInt8 := (v >>> (off * 8)).toUInt8

/-- Distinct non-zero 32-byte key pattern: byte `i` equals `seed + i`. -/
def keyPat (seed : UInt8) (i : UInt64) : UInt8 := seed + i.toUInt8

/-- Byte `off` of the SPL Token v1 program id. -/
def tokB (off : UInt64) : UInt8 :=
  if off < 8 then leB 0x93a165d7e1f6dd06 off
  else if off < 16 then leB 0xac79ebce46e1cbd9 (off - 8)
  else if off < 24 then leB 0x91375b5fed85b41c (off - 16)
  else if off < 32 then leB 0xa900ff7e85f58c3a (off - 24)
  else 0

/-- Byte `off` of a 56-byte `SolAccountInfo` whose account base is `acc`. -/
def infoB (acc len : UInt64) (sig w : UInt8) (off : UInt64) : UInt8 :=
  if off < 8 then leB (acc + 8) off
  else if off < 16 then leB (acc + 72) (off - 8)
  else if off < 24 then leB len (off - 16)
  else if off < 32 then leB (acc + 88) (off - 24)
  else if off < 40 then leB (acc + 40) (off - 32)
  else if off == 48 then sig
  else if off == 49 then w
  else 0

/-- Byte `off` of a 16-byte `SolAccountMeta`. -/
def metaB (keyPtr : UInt64) (w sig : UInt8) (off : UInt64) : UInt8 :=
  if off < 8 then leB keyPtr off
  else if off == 8 then w
  else if off == 9 then sig
  else 0

/-- Data base of the target account in concrete `SetAuthority` tests. -/
def tgtData : UInt64 := 0x400000100 + 88

/-- Check that all 32 bytes at `base` match `keyPat seed`. -/
def hasKeyPat (s : SvmState) (base : UInt64) (seed : UInt8) : Bool :=
  (List.range 32).all fun i => s.mem (base + UInt64.ofNat i) == keyPat seed (UInt64.ofNat i)

/-- Check that 4 bytes at `base` are all `0`. -/
def tagAllZero (s : SvmState) (base : UInt64) : Bool :=
  s.mem base == 0 && s.mem (base + 1) == 0 && s.mem (base + 2) == 0 && s.mem (base + 3) == 0

/-- Parameterized `SetAuthority` CPI test state with 32 distinct bytes per pubkey. -/
def mkSetAuthPatState (mint : Bool) (authType newOpt : UInt8)
    (tgtLen dataLen : UInt64) (authSeed : UInt8)
    (mintOpt : UInt32 := 0) (mintSeed : UInt8 := 0)
    (freezeOpt : UInt32 := 0) (freezeSeed : UInt8 := 0)
    (ownerSeed : UInt8 := 0) (delOpt : UInt32 := 0) (delSeed : UInt8 := 0)
    (delAmt : UInt64 := 0) (isNative closeOpt : UInt32 := 0)
    (closeSeed : UInt8 := 0) (newAuthSeed : UInt8 := 0) : SvmState :=
  let mem : UInt64 → UInt8 := fun a =>
    let page := a >>> 8
    let off := a &&& 0xFF
    if page == 0x2000000 then
      if off < 32 then tokB off
      else if off >= 64 && off < 72 then leB 0x200000000 (off - 64)
      else if off >= 72 && off < 80 then leB 0x200000200 (off - 72)
      else if off >= 80 && off < 88 then leB 2 (off - 80)
      else if off >= 88 && off < 96 then leB 0x200000080 (off - 88)
      else if off >= 96 && off < 104 then leB dataLen (off - 96)
      else if off == 128 then 6
      else if off == 129 then authType
      else if off == 130 then newOpt
      else if off >= 131 && off < 163 then keyPat newAuthSeed (off - 131)
      else 0
    else if page == 0x2000001 then
      if off < 56 then infoB 0x400000100 tgtLen 0 1 off
      else if off < 112 then infoB 0x400000300 0 1 0 (off - 56)
      else 0
    else if page == 0x2000002 then
      if off < 16 then metaB 0x400000108 1 0 off
      else if off < 32 then metaB 0x400000308 0 1 (off - 16)
      else 0
    else if page == 0x4000001 then
      if off == 2 then 1
      else if off >= 8 && off < 16 then leB 1 (off - 8)
      else if off >= 40 && off < 72 then tokB (off - 40)
      else if off >= 72 && off < 80 then leB 5000 (off - 72)
      else if off >= 80 && off < 88 then leB tgtLen (off - 80)
      else if off >= 88 then
        let d := off - 88
        if mint then
          if d < 4 then leB mintOpt.toUInt64 d
          else if d >= 4 && d < 36 then keyPat mintSeed (d - 4)
          else if d == 45 then 1
          else if d >= 46 && d < 50 then leB freezeOpt.toUInt64 (d - 46)
          else if d >= 50 && d < 82 then keyPat freezeSeed (d - 50)
          else 0
        else
          if d >= 32 && d < 64 then keyPat ownerSeed (d - 32)
          else if d >= 72 && d < 76 then leB delOpt.toUInt64 (d - 72)
          else if d >= 76 && d < 108 then keyPat delSeed (d - 76)
          else if d == 108 then 1
          else if d >= 109 && d < 113 then leB isNative.toUInt64 (d - 109)
          else if d >= 121 && d < 129 then leB delAmt (d - 121)
          else if d >= 129 && d < 133 then leB closeOpt.toUInt64 (d - 129)
          else if d >= 133 && d < 165 then keyPat closeSeed (d - 133)
          else 0
      else 0
    else if page == 0x4000003 then
      if off == 1 then 1
      else if off >= 8 && off < 40 then keyPat authSeed (off - 8)
      else if off >= 72 && off < 80 then leB 1000 (off - 72)
      else 0
    else 0
  { SvmState.empty with mem := mem }

/-- Run the two-account `SetAuthority` CPI at the fixed test addresses. -/
def runSetAuth (s : SvmState) : SvmStep UInt64 :=
  sysInvokeSignedC 0x200000040 0x200000100 2 0 0 s

/-! ### 1. Concrete 32-byte non-uniform key preservation tests -/

/-- `SetAuthority(MintTokens, None)` writes `[0, 0, 0, 0]` to `[0..4)` and
    preserves ALL 32 bytes `[4..36)` of the old mint authority key. -/
theorem setAuthority_mintTokens_none_preserves_32B_key :
    (match runSetAuth (mkSetAuthPatState true 0 0 82 3 0x20 (mintOpt := 1) (mintSeed := 0x20)) with
     | .ok 0 s' => tagAllZero s' tgtData && hasKeyPat s' (tgtData + 4) 0x20
     | _ => false) = true := rfl

/-- `SetAuthority(FreezeAccount, None)` writes `[0, 0, 0, 0]` to `[46..50)` and
    preserves ALL 32 bytes `[50..82)` of the old freeze authority key. -/
theorem setAuthority_freezeAccount_none_preserves_32B_key :
    (match runSetAuth (mkSetAuthPatState true 1 0 82 3 0x40 (freezeOpt := 1) (freezeSeed := 0x40)) with
     | .ok 0 s' => tagAllZero s' (tgtData + 46) && hasKeyPat s' (tgtData + 50) 0x40
     | _ => false) = true := rfl

/-- `SetAuthority(CloseAccount, None)` writes `[0, 0, 0, 0]` to `[129..133)` and
    preserves ALL 32 bytes `[133..165)` of the old close authority key. -/
theorem setAuthority_closeAccount_none_preserves_32B_key :
    (match runSetAuth (mkSetAuthPatState false 3 0 165 3 0x80 (ownerSeed := 0xA0)
        (closeOpt := 1) (closeSeed := 0x80)) with
     | .ok 0 s' => tagAllZero s' (tgtData + 129) && hasKeyPat s' (tgtData + 133) 0x80
     | _ => false) = true := rfl

/-- `SetAuthority(AccountOwner, Some newOwner)` on a native account:
    - rotates owner `[32..64)` to `newOwner`,
    - clears delegate tag `[72..76)` to `0` while preserving all 32 bytes `[76..108)`,
    - zeroes `delegated_amount` `[121..129)`,
    - clears native `close_authority` tag `[129..133)` to `0` while preserving all 32 bytes `[133..165)`. -/
theorem setAuthority_accountOwner_native_preserves_delegate_and_close_keys :
    (match runSetAuth (mkSetAuthPatState false 2 1 165 35 0xA0
        (ownerSeed := 0xA0) (delOpt := 1) (delSeed := 0x60) (delAmt := 300)
        (isNative := 1) (closeOpt := 1) (closeSeed := 0x80) (newAuthSeed := 0xC0)) with
     | .ok 0 s' =>
       hasKeyPat s' (tgtData + 32) 0xC0 &&
       tagAllZero s' (tgtData + 72) &&
       hasKeyPat s' (tgtData + 76) 0x60 &&
       s'.readU64 (tgtData + 121) == 0 &&
       tagAllZero s' (tgtData + 129) &&
       hasKeyPat s' (tgtData + 133) 0x80
     | _ => false) = true := rfl

/-- Concrete `TransferChecked` (op 12) delegate exhaustion (`newDel == 0`) clears
    the 4-byte tag `[72..76)` to `0` while preserving all 32 bytes `[76..108)` of
    the delegate key. -/
theorem transferChecked_delegate_exhaust_preserves_32B_key :
    let mem : UInt64 → UInt8 := fun a =>
      let page := a >>> 8
      let off := a &&& 0xFF
      if page == 0x2000000 then
        if off < 32 then tokB off
        else if off >= 64 && off < 72 then leB 0x200000000 (off - 64)
        else if off >= 72 && off < 80 then leB 0x200000200 (off - 72)
        else if off >= 80 && off < 88 then leB 4 (off - 80)
        else if off >= 88 && off < 96 then leB 0x200000080 (off - 88)
        else if off >= 96 && off < 104 then leB 10 (off - 96)
        else if off == 128 then 12
        else if off >= 129 && off < 137 then leB 300 (off - 129)
        else if off == 137 then 6
        else 0
      else if page == 0x2000001 then
        if off < 56 then infoB 0x400000100 165 0 1 off
        else if off < 112 then infoB 0x400000300 82 0 0 (off - 56)
        else if off < 168 then infoB 0x400000500 165 0 1 (off - 112)
        else if off < 224 then infoB 0x400000700 0 1 0 (off - 168)
        else 0
      else if page == 0x2000002 then
        if off < 16 then metaB 0x400000108 1 0 off
        else if off < 32 then metaB 0x400000308 0 0 (off - 16)
        else if off < 48 then metaB 0x400000508 1 0 (off - 32)
        else if off < 64 then metaB 0x400000708 0 1 (off - 48)
        else 0
      else if page == 0x4000001 then
        if off == 2 then 1
        else if off >= 8 && off < 16 then leB 1 (off - 8)
        else if off >= 40 && off < 72 then tokB (off - 40)
        else if off >= 72 && off < 80 then leB 5000 (off - 72)
        else if off >= 80 && off < 88 then leB 165 (off - 80)
        else if off >= 88 && off < 120 then keyPat 0x10 (off - 88)
        else if off >= 120 && off < 152 then keyPat 0xA0 (off - 120)
        else if off >= 152 && off < 160 then leB 1000 (off - 152)
        else if off >= 160 && off < 164 then leB 1 (off - 160)
        else if off >= 164 && off < 196 then keyPat 0x60 (off - 164)
        else if off == 196 then 1
        else if off >= 209 && off < 217 then leB 300 (off - 209)
        else 0
      else if page == 0x4000003 then
        if off >= 8 && off < 40 then keyPat 0x10 (off - 8)
        else if off >= 40 && off < 72 then tokB (off - 40)
        else if off >= 80 && off < 88 then leB 82 (off - 80)
        else if off == 132 then 6
        else if off == 133 then 1
        else 0
      else if page == 0x4000005 then
        if off == 2 then 1
        else if off >= 8 && off < 16 then leB 3 (off - 8)
        else if off >= 40 && off < 72 then tokB (off - 40)
        else if off >= 72 && off < 80 then leB 2000 (off - 72)
        else if off >= 80 && off < 88 then leB 165 (off - 80)
        else if off >= 88 && off < 120 then keyPat 0x10 (off - 88)
        else if off >= 152 && off < 160 then leB 50 (off - 152)
        else if off == 196 then 1
        else 0
      else if page == 0x4000007 then
        if off == 1 then 1
        else if off >= 8 && off < 40 then keyPat 0x60 (off - 8)
        else 0
      else 0
    (match sysInvokeSignedC 0x200000040 0x200000100 4 0 0 { SvmState.empty with mem := mem } with
     | .ok 0 s' =>
       s'.readU64 (0x400000100 + 88 + 64) == 700 &&
       s'.readU64 (0x400000100 + 88 + 121) == 0 &&
       tagAllZero s' (0x400000100 + 88 + 72) &&
       hasKeyPat s' (0x400000100 + 88 + 76) 0x60
     | _ => false) = true := rfl

/-- Concrete `Burn` (op 8) delegate exhaustion (`newDel == 0`) clears the 4-byte
    tag `[72..76)` to `0` while preserving all 32 bytes `[76..108)` of the
    delegate key. -/
theorem burn_delegate_exhaust_preserves_32B_key :
    let mem : UInt64 → UInt8 := fun a =>
      let page := a >>> 8
      let off := a &&& 0xFF
      if page == 0x2000000 then
        if off < 32 then tokB off
        else if off >= 64 && off < 72 then leB 0x200000000 (off - 64)
        else if off >= 72 && off < 80 then leB 0x200000200 (off - 72)
        else if off >= 80 && off < 88 then leB 3 (off - 80)
        else if off >= 88 && off < 96 then leB 0x200000080 (off - 88)
        else if off >= 96 && off < 104 then leB 9 (off - 96)
        else if off == 128 then 8
        else if off >= 129 && off < 137 then leB 300 (off - 129)
        else 0
      else if page == 0x2000001 then
        if off < 56 then infoB 0x400000100 165 0 1 off
        else if off < 112 then infoB 0x400000300 82 0 1 (off - 56)
        else if off < 168 then infoB 0x400000700 0 1 0 (off - 112)
        else 0
      else if page == 0x2000002 then
        if off < 16 then metaB 0x400000108 1 0 off
        else if off < 32 then metaB 0x400000308 1 0 (off - 16)
        else if off < 48 then metaB 0x400000708 0 1 (off - 32)
        else 0
      else if page == 0x4000001 then
        if off == 2 then 1
        else if off >= 8 && off < 16 then leB 1 (off - 8)
        else if off >= 40 && off < 72 then tokB (off - 40)
        else if off >= 72 && off < 80 then leB 5000 (off - 72)
        else if off >= 80 && off < 88 then leB 165 (off - 80)
        else if off >= 88 && off < 120 then keyPat 0x10 (off - 88)
        else if off >= 120 && off < 152 then keyPat 0xA0 (off - 120)
        else if off >= 152 && off < 160 then leB 1000 (off - 152)
        else if off >= 160 && off < 164 then leB 1 (off - 160)
        else if off >= 164 && off < 196 then keyPat 0x60 (off - 164)
        else if off == 196 then 1
        else if off >= 209 && off < 217 then leB 300 (off - 209)
        else 0
      else if page == 0x4000003 then
        if off == 2 then 1
        else if off >= 8 && off < 40 then keyPat 0x10 (off - 8)
        else if off >= 40 && off < 72 then tokB (off - 40)
        else if off >= 80 && off < 88 then leB 82 (off - 80)
        else if off >= 124 && off < 132 then leB 1000 (off - 124)
        else if off == 133 then 1
        else 0
      else if page == 0x4000007 then
        if off == 1 then 1
        else if off >= 8 && off < 40 then keyPat 0x60 (off - 8)
        else 0
      else 0
    (match sysInvokeSignedC 0x200000040 0x200000100 3 0 0 { SvmState.empty with mem := mem } with
     | .ok 0 s' =>
       s'.readU64 (0x400000100 + 88 + 64) == 700 &&
       s'.readU64 (0x400000100 + 88 + 121) == 0 &&
       tagAllZero s' (0x400000100 + 88 + 72) &&
       hasKeyPat s' (0x400000100 + 88 + 76) 0x60
     | _ => false) = true := rfl

/-! ### 2. Universal `∀ mem` proofs for `defaultCpiHandler`'s `SetAuthority` -/

private theorem isSplTokenV1_flags {mem : UInt64 → UInt8} {inv : CpiInvocation}
    (hProg : isSplTokenV1Inv mem inv) :
    ((memReadU64 mem inv.progKeyPtr ||| memReadU64 mem (inv.progKeyPtr + 8) |||
      memReadU64 mem (inv.progKeyPtr + 16) ||| memReadU64 mem (inv.progKeyPtr + 24)) == 0) = false ∧
    (memReadU64 mem inv.progKeyPtr == 0x93a165d7e1f6dd06 &&
     memReadU64 mem (inv.progKeyPtr + 8) == 0xac79ebce46e1cbd9 &&
     memReadU64 mem (inv.progKeyPtr + 16) == 0x91375b5fed85b41c &&
     memReadU64 mem (inv.progKeyPtr + 24) == 0xa900ff7e85f58c3a) = true := by
  rcases hProg with ⟨hw0, hw1, hw2, hw3⟩
  rw [hw0, hw1, hw2, hw3]
  exact ⟨by decide, by decide⟩

/-- Universal `SetAuthority(MintTokens, None)` spec: for ALL memories `mem`,
    the 4-byte tag `[tgt.dataPtr, tgt.dataPtr + 4)` becomes `0` and ALL other
    bytes (including `[tgt.dataPtr + 4, tgt.dataPtr + 36)`) are byte-for-byte
    identical to `mem`. -/
theorem defaultCpiHandler_setAuthority_mintTokens_none_ok
    (mem mem' : UInt64 → UInt8) (inv : CpiInvocation)
    (tgt auth : CpiAccountInfo) (rest : List CpiAccountInfo)
    (hProg : isSplTokenV1Inv mem inv)
    (hLen : inv.dataLen = 3)
    (hOp : mem inv.dataPtr = 6)
    (hAuthType : mem (inv.dataPtr + 1) = 0)
    (hNewOpt : mem (inv.dataPtr + 2) = 0)
    (hInfos : inv.infos = tgt :: auth :: rest)
    (hNW : tgt.dataPtr.toNat + 36 ≤ 2 ^ 64)
    (hOk : defaultCpiHandler mem inv = (0, mem')) :
    (∀ x, inSpanNat tgt.dataPtr 4 x → mem' x = 0) ∧
    (∀ x, ¬ inSpanNat tgt.dataPtr 4 x → mem' x = mem x) ∧
    (∀ i : Nat, i < 32 →
      mem' (tgt.dataPtr + 4 + UInt64.ofNat i) = mem (tgt.dataPtr + 4 + UInt64.ofNat i)) := by
  have ⟨hNotSys, hIsTok⟩ := isSplTokenV1_flags hProg
  have h3_1 : ¬ ((3 : UInt64) < 1) := by decide
  have h3_3 : ¬ ((3 : UInt64) < 3) := by decide
  unfold defaultCpiHandler at hOk
  simp only [hNotSys, hIsTok, hOp, hInfos, hAuthType, hNewOpt, hLen, h3_1, h3_3,
    Bool.false_eq_true, Bool.and_true, Bool.true_or, Bool.false_or, Bool.not_true,
    show ((6 : UInt8) == 3) = false by decide,
    show ((6 : UInt8) == 12) = false by decide,
    show ((6 : UInt8) == 7) = false by decide,
    show ((6 : UInt8) == 8) = false by decide,
    show ((6 : UInt8) == 6) = true by decide,
    show ((0 : UInt8) == 0) = true by decide,
    show ((0 : UInt8) == 1) = false by decide,
    show (3 == (3 : UInt64)) = true by decide,
    show (0 : UInt8).toUInt32 = 0 by decide,
    ↓reduceIte] at hOk
  split at hOk
  · cases hOk
  · split at hOk
    · cases hOk
    · injection hOk with _ hm
      subst hm
      have h0 : tgt.dataPtr + 0 = tgt.dataPtr := by simp
      rw [h0]
      have hTagNW : tgt.dataPtr.toNat + 4 ≤ 2 ^ 64 := by omega
      refine ⟨fun x hx => memWriteU32_zero_inside mem tgt.dataPtr x hTagNW hx,
        fun x hx => memWriteU32_outside mem tgt.dataPtr x 0 hTagNW hx, fun i hi => ?_⟩
      apply memWriteU32_outside mem tgt.dataPtr _ 0 hTagNW
      intro hin
      unfold inSpanNat at hin
      have h4 : (4 : UInt64).toNat = 4 := rfl
      have h4NW : (tgt.dataPtr + 4).toNat = tgt.dataPtr.toNat + 4 := by
        rw [u64_add_toNat_noWrap (by omega), h4]
      have hi64 : (tgt.dataPtr + 4 + UInt64.ofNat i).toNat = tgt.dataPtr.toNat + 4 + i := by
        rw [u64_add_ofNat_toNat_noWrap (by omega), h4NW]
      omega

/-- Universal `SetAuthority(FreezeAccount, None)` spec: for ALL memories `mem`,
    the 4-byte tag `[tgt.dataPtr + 46, tgt.dataPtr + 50)` becomes `0` and ALL
    other bytes (including `[tgt.dataPtr + 50, tgt.dataPtr + 82)`) are preserved. -/
theorem defaultCpiHandler_setAuthority_freezeAccount_none_ok
    (mem mem' : UInt64 → UInt8) (inv : CpiInvocation)
    (tgt auth : CpiAccountInfo) (rest : List CpiAccountInfo)
    (hProg : isSplTokenV1Inv mem inv)
    (hLen : inv.dataLen = 3)
    (hOp : mem inv.dataPtr = 6)
    (hAuthType : mem (inv.dataPtr + 1) = 1)
    (hNewOpt : mem (inv.dataPtr + 2) = 0)
    (hInfos : inv.infos = tgt :: auth :: rest)
    (hNW : tgt.dataPtr.toNat + 82 ≤ 2 ^ 64)
    (hOk : defaultCpiHandler mem inv = (0, mem')) :
    (∀ x, inSpanNat (tgt.dataPtr + 46) 4 x → mem' x = 0) ∧
    (∀ x, ¬ inSpanNat (tgt.dataPtr + 46) 4 x → mem' x = mem x) ∧
    (∀ i : Nat, i < 32 →
      mem' (tgt.dataPtr + 50 + UInt64.ofNat i) = mem (tgt.dataPtr + 50 + UInt64.ofNat i)) := by
  have ⟨hNotSys, hIsTok⟩ := isSplTokenV1_flags hProg
  have h3_1 : ¬ ((3 : UInt64) < 1) := by decide
  have h3_3 : ¬ ((3 : UInt64) < 3) := by decide
  unfold defaultCpiHandler at hOk
  simp only [hNotSys, hIsTok, hOp, hInfos, hAuthType, hNewOpt, hLen, h3_1, h3_3,
    Bool.false_eq_true, Bool.and_true, Bool.true_or, Bool.false_or, Bool.not_true,
    show ((6 : UInt8) == 3) = false by decide,
    show ((6 : UInt8) == 12) = false by decide,
    show ((6 : UInt8) == 7) = false by decide,
    show ((6 : UInt8) == 8) = false by decide,
    show ((6 : UInt8) == 6) = true by decide,
    show ((1 : UInt8) == 0) = false by decide,
    show ((1 : UInt8) == 1) = true by decide,
    show ((0 : UInt8) == 0) = true by decide,
    show ((0 : UInt8) == 1) = false by decide,
    show (3 == (3 : UInt64)) = true by decide,
    show (0 : UInt8).toUInt32 = 0 by decide,
    ↓reduceIte] at hOk
  split at hOk
  · cases hOk
  · split at hOk
    · cases hOk
    · injection hOk with _ hm
      subst hm
      have h46 : (46 : UInt64).toNat = 46 := rfl
      have h50 : (50 : UInt64).toNat = 50 := rfl
      have h46NW : (tgt.dataPtr + 46).toNat = tgt.dataPtr.toNat + 46 := by
        rw [u64_add_toNat_noWrap (by omega), h46]
      have h50NW : (tgt.dataPtr + 50).toNat = tgt.dataPtr.toNat + 50 := by
        rw [u64_add_toNat_noWrap (by omega), h50]
      have hTagNW : (tgt.dataPtr + 46).toNat + 4 ≤ 2 ^ 64 := by omega
      refine ⟨fun x hx => memWriteU32_zero_inside mem (tgt.dataPtr + 46) x hTagNW hx,
        fun x hx => memWriteU32_outside mem (tgt.dataPtr + 46) x 0 hTagNW hx, fun i hi => ?_⟩
      apply memWriteU32_outside mem (tgt.dataPtr + 46) _ 0 hTagNW
      intro hin
      unfold inSpanNat at hin
      have hi64 : (tgt.dataPtr + 50 + UInt64.ofNat i).toNat = tgt.dataPtr.toNat + 50 + i := by
        rw [u64_add_ofNat_toNat_noWrap (by omega), h50NW]
      omega

private theorem closeAccount_none_post (mem : UInt64 → UInt8) (tgt : CpiAccountInfo)
    (hNW : tgt.dataPtr.toNat + 165 ≤ 2 ^ 64) :
    let m' := memWriteU32 mem (tgt.dataPtr + 129) 0
    (∀ x, inSpanNat (tgt.dataPtr + 129) 4 x → m' x = 0) ∧
    (∀ x, ¬ inSpanNat (tgt.dataPtr + 129) 4 x → m' x = mem x) ∧
    (∀ i : Nat, i < 32 →
      m' (tgt.dataPtr + 133 + UInt64.ofNat i) = mem (tgt.dataPtr + 133 + UInt64.ofNat i)) := by
  have h129 : (129 : UInt64).toNat = 129 := rfl
  have h133 : (133 : UInt64).toNat = 133 := rfl
  have h129NW : (tgt.dataPtr + 129).toNat = tgt.dataPtr.toNat + 129 := by
    rw [u64_add_toNat_noWrap (by omega), h129]
  have h133NW : (tgt.dataPtr + 133).toNat = tgt.dataPtr.toNat + 133 := by
    rw [u64_add_toNat_noWrap (by omega), h133]
  have hTagNW : (tgt.dataPtr + 129).toNat + 4 ≤ 2 ^ 64 := by omega
  refine ⟨fun x hx => memWriteU32_zero_inside mem (tgt.dataPtr + 129) x hTagNW hx,
    fun x hx => memWriteU32_outside mem (tgt.dataPtr + 129) x 0 hTagNW hx, fun i hi => ?_⟩
  apply memWriteU32_outside mem (tgt.dataPtr + 129) _ 0 hTagNW
  intro hin
  unfold inSpanNat at hin
  have hi64 : (tgt.dataPtr + 133 + UInt64.ofNat i).toNat = tgt.dataPtr.toNat + 133 + i := by
    rw [u64_add_ofNat_toNat_noWrap (by omega), h133NW]
  omega

/-- Universal `SetAuthority(CloseAccount, None)` spec: for ALL memories `mem`,
    the 4-byte tag `[tgt.dataPtr + 129, tgt.dataPtr + 133)` becomes `0` and ALL
    other bytes (including `[tgt.dataPtr + 133, tgt.dataPtr + 165)`) are preserved. -/
theorem defaultCpiHandler_setAuthority_closeAccount_none_ok
    (mem mem' : UInt64 → UInt8) (inv : CpiInvocation)
    (tgt auth : CpiAccountInfo) (rest : List CpiAccountInfo)
    (hProg : isSplTokenV1Inv mem inv)
    (hLen : inv.dataLen = 3)
    (hOp : mem inv.dataPtr = 6)
    (hAuthType : mem (inv.dataPtr + 1) = 3)
    (hNewOpt : mem (inv.dataPtr + 2) = 0)
    (hInfos : inv.infos = tgt :: auth :: rest)
    (hNW : tgt.dataPtr.toNat + 165 ≤ 2 ^ 64)
    (hOk : defaultCpiHandler mem inv = (0, mem')) :
    (∀ x, inSpanNat (tgt.dataPtr + 129) 4 x → mem' x = 0) ∧
    (∀ x, ¬ inSpanNat (tgt.dataPtr + 129) 4 x → mem' x = mem x) ∧
    (∀ i : Nat, i < 32 →
      mem' (tgt.dataPtr + 133 + UInt64.ofNat i) = mem (tgt.dataPtr + 133 + UInt64.ofNat i)) := by
  have ⟨hNotSys, hIsTok⟩ := isSplTokenV1_flags hProg
  have h3_1 : ¬ ((3 : UInt64) < 1) := by decide
  have h3_3 : ¬ ((3 : UInt64) < 3) := by decide
  unfold defaultCpiHandler at hOk
  simp only [hNotSys, hIsTok, hOp, hInfos, hAuthType, hNewOpt, hLen, h3_1, h3_3,
    Bool.false_eq_true, Bool.and_true, Bool.true_or, Bool.false_or, Bool.not_true,
    show ((6 : UInt8) == 3) = false by decide,
    show ((6 : UInt8) == 12) = false by decide,
    show ((6 : UInt8) == 7) = false by decide,
    show ((6 : UInt8) == 8) = false by decide,
    show ((6 : UInt8) == 6) = true by decide,
    show ((3 : UInt8) == 0) = false by decide,
    show ((3 : UInt8) == 1) = false by decide,
    show ((3 : UInt8) == 2) = false by decide,
    show ((3 : UInt8) == 3) = true by decide,
    show ((0 : UInt8) == 0) = true by decide,
    show ((0 : UInt8) == 1) = false by decide,
    show (3 == (3 : UInt64)) = true by decide,
    show (0 : UInt8).toUInt32 = 0 by decide,
    ↓reduceIte] at hOk
  split at hOk
  · cases hOk
  · by_cases hClose : (memReadU32 mem (tgt.dataPtr + 129) == 1) = true
    · simp only [hClose, ↓reduceIte] at hOk
      split at hOk
      · cases hOk
      · injection hOk with _ hm
        subst hm
        exact closeAccount_none_post mem tgt hNW
    · simp only [hClose, Bool.false_eq_true, ↓reduceIte] at hOk
      split at hOk
      · cases hOk
      · injection hOk with _ hm
        subst hm
        exact closeAccount_none_post mem tgt hNW

/-- Universal `SetAuthority(AccountOwner, Some newOwner)` spec: for ALL memories `mem`,
    - delegate tag `[tgt.dataPtr + 72, tgt.dataPtr + 76)` becomes `0`,
    - ALL 32 old delegate key bytes `[tgt.dataPtr + 76, tgt.dataPtr + 108)` are preserved,
    - `delegated_amount` at `tgt.dataPtr + 121` becomes `0`,
    - when `is_native != 0`, `close_authority` tag `[tgt.dataPtr + 129, tgt.dataPtr + 133)`
      becomes `0`,
    - ALL 32 old `close_authority` key bytes `[tgt.dataPtr + 133, tgt.dataPtr + 165)` are
      preserved (both native and non-native). -/
theorem defaultCpiHandler_setAuthority_accountOwner_ok
    (mem mem' : UInt64 → UInt8) (inv : CpiInvocation)
    (tgt auth : CpiAccountInfo) (rest : List CpiAccountInfo)
    (hProg : isSplTokenV1Inv mem inv)
    (hLen : inv.dataLen = 35)
    (hOp : mem inv.dataPtr = 6)
    (hAuthType : mem (inv.dataPtr + 1) = 2)
    (hNewOpt : mem (inv.dataPtr + 2) = 1)
    (hInfos : inv.infos = tgt :: auth :: rest)
    (hNW : tgt.dataPtr.toNat + 165 ≤ 2 ^ 64)
    (hOk : defaultCpiHandler mem inv = (0, mem')) :
    (∀ x, inSpanNat (tgt.dataPtr + 72) 4 x → mem' x = 0) ∧
    (∀ i : Nat, i < 32 →
      mem' (tgt.dataPtr + 76 + UInt64.ofNat i) = mem (tgt.dataPtr + 76 + UInt64.ofNat i)) ∧
    memReadU64 mem' (tgt.dataPtr + 121) = 0 ∧
    (memReadU32 mem (tgt.dataPtr + 109) ≠ 0 →
      ∀ x, inSpanNat (tgt.dataPtr + 129) 4 x → mem' x = 0) ∧
    (∀ i : Nat, i < 32 →
      mem' (tgt.dataPtr + 133 + UInt64.ofNat i) = mem (tgt.dataPtr + 133 + UInt64.ofNat i)) := by
  have ⟨hNotSys, hIsTok⟩ := isSplTokenV1_flags hProg
  have h35_1 : ¬ ((35 : UInt64) < 1) := by decide
  have h35_3 : ¬ ((35 : UInt64) < 3) := by decide
  unfold defaultCpiHandler at hOk
  simp only [hNotSys, hIsTok, hOp, hInfos, hAuthType, hNewOpt, hLen, h35_1, h35_3,
    Bool.false_eq_true, Bool.false_and, Bool.and_true, Bool.false_or, Bool.or_false,
    Bool.or_true, Bool.not_true,
    show ((6 : UInt8) == 3) = false by decide,
    show ((6 : UInt8) == 12) = false by decide,
    show ((6 : UInt8) == 7) = false by decide,
    show ((6 : UInt8) == 8) = false by decide,
    show ((6 : UInt8) == 6) = true by decide,
    show ((2 : UInt8) == 0) = false by decide,
    show ((2 : UInt8) == 1) = false by decide,
    show ((2 : UInt8) == 2) = true by decide,
    show ((1 : UInt8) == 0) = false by decide,
    show ((1 : UInt8) == 1) = true by decide,
    show ((1 : UInt8) != 1) = false by decide,
    show (35 == (35 : UInt64)) = true by decide,
    ↓reduceIte] at hOk
  split at hOk
  · cases hOk
  · split at hOk
    · cases hOk
    · injection hOk with _ hm
      subst hm
      have h32 : (32 : UInt64).toNat = 32 := rfl
      have h72 : (72 : UInt64).toNat = 72 := rfl
      have h76 : (76 : UInt64).toNat = 76 := rfl
      have h121 : (121 : UInt64).toNat = 121 := rfl
      have h129 : (129 : UInt64).toNat = 129 := rfl
      have h133 : (133 : UInt64).toNat = 133 := rfl
      have h32NW : (tgt.dataPtr + 32).toNat = tgt.dataPtr.toNat + 32 := by
        rw [u64_add_toNat_noWrap (by omega), h32]
      have h72NW : (tgt.dataPtr + 72).toNat = tgt.dataPtr.toNat + 72 := by
        rw [u64_add_toNat_noWrap (by omega), h72]
      have h76NW : (tgt.dataPtr + 76).toNat = tgt.dataPtr.toNat + 76 := by
        rw [u64_add_toNat_noWrap (by omega), h76]
      have h121NW : (tgt.dataPtr + 121).toNat = tgt.dataPtr.toNat + 121 := by
        rw [u64_add_toNat_noWrap (by omega), h121]
      have h129NW : (tgt.dataPtr + 129).toNat = tgt.dataPtr.toNat + 129 := by
        rw [u64_add_toNat_noWrap (by omega), h129]
      have h133NW : (tgt.dataPtr + 133).toNat = tgt.dataPtr.toNat + 133 := by
        rw [u64_add_toNat_noWrap (by omega), h133]
      let m1 := memCopyBytes mem (tgt.dataPtr + 32) (inv.dataPtr + 3) 32
      let m2 := memWriteU32 m1 (tgt.dataPtr + 72) 0
      let m3 := memWriteU64 m2 (tgt.dataPtr + 121) 0
      let m4 := if memReadU32 mem (tgt.dataPtr + 109) != 0 then
        memWriteU32 m3 (tgt.dataPtr + 129) 0 else m3
      have hm4_at_72 : ∀ x, inSpanNat (tgt.dataPtr + 72) 4 x → m4 x = 0 := by
        intro x hx
        have hlt121 : ¬ inSpan (tgt.dataPtr + 121) 8 x := by
          intro hin
          unfold inSpan at hin
          unfold inSpanNat at hx
          have h8 : (8 : UInt64).toNat = 8 := rfl
          rw [h8] at hin
          omega
        have hlt129 : ¬ inSpanNat (tgt.dataPtr + 129) 4 x := by
          intro hin
          unfold inSpanNat at hin hx
          omega
        have hm3x : m3 x = 0 := by
          dsimp only [m3]
          rw [memWriteU64_outside m2 (tgt.dataPtr + 121) x 0 (by omega) hlt121]
          exact memWriteU32_zero_inside m1 (tgt.dataPtr + 72) x (by omega) hx
        dsimp only [m4]
        split
        · rw [memWriteU32_outside m3 (tgt.dataPtr + 129) x 0 (by omega) hlt129]
          exact hm3x
        · exact hm3x
      have hm4_at_121 : memReadU64 m4 (tgt.dataPtr + 121) = 0 := by
        have hm3_121 : memReadU64 m3 (tgt.dataPtr + 121) = 0 :=
          memReadU64_writeU64_same m2 (tgt.dataPtr + 121) 0
        dsimp only [m4]
        split
        · rw [← hm3_121]
          apply readU64_eq_of_memEqRange (s1 := { SvmState.empty with mem := _ })
            (s2 := { SvmState.empty with mem := m3 }) (by omega)
          intro x hx
          apply memWriteU32_outside m3 (tgt.dataPtr + 129) x 0 (by omega)
          intro hin
          unfold inSpan at hx
          unfold inSpanNat at hin
          have h8 : (8 : UInt64).toNat = 8 := rfl
          rw [h8] at hx
          omega
        · exact hm3_121
      refine ⟨hm4_at_72, fun i hi => ?_, hm4_at_121, fun hNat x hx => ?_, fun i hi => ?_⟩
      · have hi64 : (tgt.dataPtr + 76 + UInt64.ofNat i).toNat = tgt.dataPtr.toNat + 76 + i := by
          rw [u64_add_ofNat_toNat_noWrap (by omega), h76NW]
        have hout129 : ¬ inSpanNat (tgt.dataPtr + 129) 4 (tgt.dataPtr + 76 + UInt64.ofNat i) := by
          intro hin
          unfold inSpanNat at hin
          omega
        have hout121 : ¬ inSpan (tgt.dataPtr + 121) 8 (tgt.dataPtr + 76 + UInt64.ofNat i) := by
          intro hin
          unfold inSpan at hin
          have h8 : (8 : UInt64).toNat = 8 := rfl
          rw [h8] at hin
          omega
        have hout72 : ¬ inSpanNat (tgt.dataPtr + 72) 4 (tgt.dataPtr + 76 + UInt64.ofNat i) := by
          intro hin
          unfold inSpanNat at hin
          omega
        have hout32 : ¬ inSpanNat (tgt.dataPtr + 32) 32 (tgt.dataPtr + 76 + UInt64.ofNat i) := by
          intro hin
          unfold inSpanNat at hin
          omega
        have hm3eq : m3 (tgt.dataPtr + 76 + UInt64.ofNat i) =
            mem (tgt.dataPtr + 76 + UInt64.ofNat i) := by
          dsimp only [m3, m2, m1]
          rw [memWriteU64_outside _ _ _ 0 (by omega) hout121,
            memWriteU32_outside _ _ _ 0 (by omega) hout72,
            memCopyBytes_outside _ _ _ _ 32 (by omega) hout32]
        split
        · rw [memWriteU32_outside _ _ _ 0 (by omega) hout129]
          exact hm3eq
        · exact hm3eq
      · have hNatT : (memReadU32 mem (tgt.dataPtr + 109) != 0) = true := bne_iff_ne.mpr hNat
        rw [ite_eq_left hNatT]
        exact memWriteU32_zero_inside m3 (tgt.dataPtr + 129) x (by omega) hx
      · have hi64 : (tgt.dataPtr + 133 + UInt64.ofNat i).toNat = tgt.dataPtr.toNat + 133 + i := by
          rw [u64_add_ofNat_toNat_noWrap (by omega), h133NW]
        have hout129 : ¬ inSpanNat (tgt.dataPtr + 129) 4 (tgt.dataPtr + 133 + UInt64.ofNat i) := by
          intro hin
          unfold inSpanNat at hin
          omega
        have hout121 : ¬ inSpan (tgt.dataPtr + 121) 8 (tgt.dataPtr + 133 + UInt64.ofNat i) := by
          intro hin
          unfold inSpan at hin
          have h8 : (8 : UInt64).toNat = 8 := rfl
          rw [h8] at hin
          omega
        have hout72 : ¬ inSpanNat (tgt.dataPtr + 72) 4 (tgt.dataPtr + 133 + UInt64.ofNat i) := by
          intro hin
          unfold inSpanNat at hin
          omega
        have hout32 : ¬ inSpanNat (tgt.dataPtr + 32) 32 (tgt.dataPtr + 133 + UInt64.ofNat i) := by
          intro hin
          unfold inSpanNat at hin
          omega
        have hm3eq : m3 (tgt.dataPtr + 133 + UInt64.ofNat i) =
            mem (tgt.dataPtr + 133 + UInt64.ofNat i) := by
          dsimp only [m3, m2, m1]
          rw [memWriteU64_outside _ _ _ 0 (by omega) hout121,
            memWriteU32_outside _ _ _ 0 (by omega) hout72,
            memCopyBytes_outside _ _ _ _ 32 (by omega) hout32]
        split
        · rw [memWriteU32_outside _ _ _ 0 (by omega) hout129]
          exact hm3eq
        · exact hm3eq

run_cmd Lean.Elab.Command.liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Examples.Issue67Regression."

end Examples.Issue67Regression
