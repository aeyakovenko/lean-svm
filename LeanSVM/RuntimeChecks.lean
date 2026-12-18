/-
  LeanSVM.RuntimeChecks
  Kernel-`rfl` / `decide +kernel` unit tests and SPL/System CPI test-state helpers
  separated from `LeanSVM.Runtime` so downstream proofs do not wait on kernel checks.
-/
import LeanSVM.Runtime

namespace LeanSVM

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

end LeanSVM
