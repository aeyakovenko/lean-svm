import LeanSVM

open LeanSVM

namespace Examples.HelperWalkReplay

/-- Shape A helper (`entry -> fn_0_`): single `@[noinline]` helper that walks all accounts
    in a `remaining - 1` loop (inlining the dup/non-dup stride) and returns `ix_data_len`. -/
@[noinline] def walkLoopHelper (cursor : Ptr) (rem : UInt64) : SolanaM Ptr := do
  if h : rem = 0 then
    return cursor
  else
    let dup ← rawLoadU8 cursor
    let next ←
      if dup == ABI.nonDupMarker then
        let dlen ← rawLoadU64 (cursor + ABI.accDataLenOffset)
        pure (cursor + ((dlen + ABI.accStrideRoundAdd) &&& ABI.align8Mask))
      else
        pure (cursor + 8)
    walkLoopHelper next (rem - 1)
termination_by rem.toNat
decreasing_by
  have h1 : (1 : UInt64).toNat = 1 := rfl
  have hpos : 0 < rem.toNat := by
    have hne : rem.toNat ≠ 0 := fun hz => h (UInt64.toNat_inj.mp (by
      rw [hz]
      rfl))
    omega
  change (rem - 1).toNat < rem.toNat
  rw [UInt64.toNat_sub_of_le, h1]
  · omega
  · exact UInt64.le_iff_toNat_le.mpr (by
      rw [h1]
      omega)

/-- True 1-helper Shape A (`entry -> fn_0_`, depth 1): entry calls `walkLoopHelper` directly,
    receiving the post-walk `atEnd` cursor and reading `ix_data_len`. -/
def shapeADirectEntrypoint (input : Ptr) : SolanaM Unit := do
  let n ← Input.numAccounts input
  let after ← walkLoopHelper (Input.firstAccount input) n
  let ixLen ← rawLoadU64 after
  SolanaM.require (ixLen < 1024) Err.invalidInstructionData

@[noinline] def shapeAWalkHelper (input : Ptr) : SolanaM UInt64 := do
  let n ← Input.numAccounts input
  let after ← walkLoopHelper (Input.firstAccount input) n
  rawLoadU64 after

def shapeAEntrypoint (input : Ptr) : SolanaM Unit := do
  let ixLen ← shapeAWalkHelper input
  SolanaM.require (ixLen < 1024) Err.invalidInstructionData

/-- Shape B step helper (`fn_2_`): advances one serialized account slot (`+8` dup or
    `+ ((dlen + 10343) & -8)` non-dup). -/
@[noinline] def skipOneStep (cursor : Ptr) : SolanaM Ptr := do
  let dup ← rawLoadU8 cursor
  if dup == ABI.nonDupMarker then
    let dlen ← rawLoadU64 (cursor + ABI.accDataLenOffset)
    return cursor + ((dlen + ABI.accStrideRoundAdd) &&& ABI.align8Mask)
  else
    return cursor + 8

/-- Shape B loop helper (`fn_1_`): loops over `rem` accounts calling `skipOneStep` per account. -/
@[noinline] def skipAccountsStepLoop (cursor : Ptr) (rem : UInt64) : SolanaM Ptr := do
  if h : rem = 0 then
    return cursor
  else
    let next ← skipOneStep cursor
    skipAccountsStepLoop next (rem - 1)
termination_by rem.toNat
decreasing_by
  have h1 : (1 : UInt64).toNat = 1 := rfl
  have hpos : 0 < rem.toNat := by
    have hne : rem.toNat ≠ 0 := fun hz => h (UInt64.toNat_inj.mp (by
      rw [hz]
      rfl))
    omega
  change (rem - 1).toNat < rem.toNat
  rw [UInt64.toNat_sub_of_le, h1]
  · omega
  · exact UInt64.le_iff_toNat_le.mpr (by
      rw [h1]
      omega)

def shapeBEntrypoint (input : Ptr) : SolanaM Unit := do
  let n ← Input.numAccounts input
  let after ← skipAccountsStepLoop (Input.firstAccount input) n
  let ixLen ← rawLoadU64 after
  SolanaM.require (ixLen < 1024) Err.invalidInstructionData

/-- Shape B + post-walk syscalls (`sol_get_clock_sysvar` + `sol_log_64_`). -/
def shapeBClockEntrypoint (input : Ptr) : SolanaM Unit := do
  let n ← Input.numAccounts input
  let after ← skipAccountsStepLoop (Input.firstAccount input) n
  let ixLen ← rawLoadU64 after
  let slot ← getClockSlot
  log64 n ixLen slot 0 0

/-- Real `parseIxOnly` + `ix.len >= 80` + post-walk `ix.ptr` loads (`EvilMatcher` modes 0-6 shape):
    exercises `WalkKind.atEndIx` + `SpillVal.accIxLen` refinement for `[atEnd + 32..80]` reads. -/
def parseIxReadEntrypoint (input : Ptr) : SolanaM Unit := do
  let (n, ctx, ix, _) ← Input.parseIxOnly input
  SolanaM.require (n >= 1 && ix.len >= 80) Err.invalidInstructionData
  let d := AccountView.dataPtr ctx
  let reqSeq ← loadU64 ix.ptr 24
  let mode ← loadU8 ix.ptr 32
  let maxQty ← loadU64 ix.ptr 48
  let markP ← loadU64 ix.ptr 64
  let qty := if mode == 0 then maxQty + 1 else maxQty
  storeU64 d 0 reqSeq
  storeU64 d 8 markP
  storeU64 d 16 qty

/-- Full `EvilMatcher` mode-7 shape: `parseIxOnly` + `n >= 2` + `ix.len >= 80` + straight-line
    `AccountView.nextCursor ctx` + spill-disjoint write to `extraAcc` (`.accWalkOff (.fixed 1 80) 88`),
    scrubbing walk values (`accClean := false`) while preserving `inputPtr 0 0` for subsequent stores. -/
def parseIxNextAccWriteEntrypoint (input : Ptr) : SolanaM Unit := do
  let (n, ctx, ix, _) ← Input.parseIxOnly input
  SolanaM.require (n >= 1 && ix.len >= 80) Err.invalidInstructionData
  let d := AccountView.dataPtr ctx
  let attackMode ← loadU8 d 48
  let reqSeq ← loadU64 ix.ptr 24
  let maxQty ← loadU64 ix.ptr 48
  let markP ← loadU64 ix.ptr 64
  if attackMode == 7 then
    SolanaM.require (n >= 2) Err.notEnoughAccountKeys
    let extraAcc ← AccountView.nextCursor ctx
    storeU8 (AccountView.dataPtr extraAcc) 0 0xFF
    storeU32 d 0 0x5445524D
    storeU64 d 8 reqSeq
    storeU64 d 16 markP
    storeU64 d 24 maxQty
  else
    storeU32 d 0 0x5445524D
    storeU64 d 8 reqSeq
    storeU64 d 16 markP
    storeU64 d 24 maxQty

/-- Countdown zero-fill helper (`Matcher` `fn_10_` shape): exercises `.sum` affine loop invariant. -/
@[noinline] def zeroWordsHelper (base off rem : UInt64) : SolanaM Unit := do
  if h : rem = 0 then
    pure ()
  else
    storeU64 (base + off) 0 0
    zeroWordsHelper base (off + 8) (rem - 1)
termination_by rem.toNat
decreasing_by
  have h1 : (1 : UInt64).toNat = 1 := rfl
  have hpos : 0 < rem.toNat := by
    have hne : rem.toNat ≠ 0 := fun hz => h (UInt64.toNat_inj.mp (by
      rw [hz]
      rfl))
    omega
  change (rem - 1).toNat < rem.toNat
  rw [UInt64.toNat_sub_of_le, h1]
  · omega
  · exact UInt64.le_iff_toNat_le.mpr (by
      rw [h1]
      omega)

/-- Variable-length instruction-data copy loop (`Matcher` `fn_11_` shape): exercises `.ixBound` + `.ixSpan`. -/
@[noinline] def copyIxWordsHelper (dst src idx count : UInt64) : SolanaM Unit := do
  if h : idx >= count then
    pure ()
  else
    let off := idx <<< 3
    let v ← loadU64 (src + off) 0
    SolanaM.require (v > 0) Err.invalidInstructionData
    storeU64 (dst + off) 0 v
    copyIxWordsHelper dst src (idx + 1) count
termination_by (count - idx).toNat
decreasing_by
  have hLt : idx.toNat < count.toNat := by
    have hNot : ¬ (count.toNat ≤ idx.toNat) := fun hle => h (UInt64.le_iff_toNat_le.mpr hle)
    omega
  have h1 : (1 : UInt64).toNat = 1 := rfl
  have hInc : (idx + 1).toNat = idx.toNat + 1 := by
    have hC := count.toNat_lt
    rw [UInt64.toNat_add, h1, Nat.mod_eq_of_lt (by omega)]
  change (count - (idx + 1)).toNat < (count - idx).toNat
  rw [UInt64.toNat_sub_of_le, UInt64.toNat_sub_of_le]
  · omega
  · exact UInt64.le_iff_toNat_le.mpr (by omega)
  · exact UInt64.le_iff_toNat_le.mpr (by omega)

/-- `Except`-returning helper (`Matcher` `fn_5_`/`fn_6_` shape): writes ok-slot on `0` and err-slot on `1`. -/
@[noinline] def checkedScaleHelper (x y : UInt64) : SolanaM UInt64 := do
  SolanaM.require (y > 0) Err.invalidInstructionData
  return x + y

/-- Full `Percolator.Matcher` shape regression: combines `Input.parseIxOnly` + `progId` load +
    `AccountView.nextCursor` + `ixBound` variable-length loop + `.sum` countdown zero-fill +
    conditional `Except` out-buffer writes. -/
def matcherShapeEntrypoint (input : Ptr) : SolanaM Unit := do
  let (n, acc0, ix, progId) ← Input.parseIxOnly input
  SolanaM.require (n >= 2 && ix.len >= 64) Err.invalidInstructionData
  let acc1 ← AccountView.nextCursor acc0
  let pid0 ← loadU64 progId 0
  let countByte ← loadU8 ix.ptr 33
  let count := countByte.toUInt64
  SolanaM.require (count <= 8) Err.invalidInstructionData
  let need : UInt64 := (count <<< 3) + 48
  SolanaM.require (ix.len >= need) Err.invalidInstructionData
  let d0 := AccountView.dataPtr acc0
  zeroWordsHelper (d0 + 32) 0 4
  copyIxWordsHelper d0 (ix.ptr + 48) 0 count
  let scaled ← checkedScaleHelper pid0 count
  storeU64 (AccountView.dataPtr acc1) 0 scaled

/-- Heterogeneous input-region `Pubkey.eq` helper (`LimitMatcher`/`GovernanceModule` shape):
    called with distinct input-region pointer classes (`ownerPtr` vs `progId`, `keyPtr` vs `ix.ptr`,
    and non-dup `acc1` `dataPtr` vs `ix.ptr`), joining call sites into `WalkKind.accRead`. -/
@[noinline] def pubkeyEqHelper (a b : Ptr) : SolanaM Bool := do
  let a0 ← loadU64 a 0
  let b0 ← loadU64 b 0
  if a0 != b0 then return false
  let a1 ← loadU64 a 8
  let b1 ← loadU64 b 8
  if a1 != b1 then return false
  let a2 ← loadU64 a 16
  let b2 ← loadU64 b 16
  if a2 != b2 then return false
  let a3 ← loadU64 a 24
  let b3 ← loadU64 b 24
  return a3 == b3

def pubkeyEqShapeEntrypoint (input : Ptr) : SolanaM Unit := do
  let (n, acc0, ix, progId) ← Input.parseIxOnly input
  SolanaM.require (n >= 2 && ix.len >= 64) Err.invalidInstructionData
  let acc1 ← AccountView.nextCursor acc0
  let dup1 ← loadU8 acc1 0
  SolanaM.require (dup1 == 0xFF) Err.invalidAccountData
  let len1 ← loadU64 acc1 80
  SolanaM.require (len1 >= 8) Err.invalidAccountData
  let w1 ← loadU64 (AccountView.dataPtr acc1) 0
  let sameOwner ← pubkeyEqHelper (AccountView.ownerPtr acc0) progId
  SolanaM.require sameOwner Err.illegalOwner
  let _ ← pubkeyEqHelper (AccountView.dataPtr acc1) (ix.ptr + 32)
  let zeroCount : UInt64 := if w1 == 0 then 2 else 4
  zeroWordsHelper (AccountView.dataPtr acc0 + 16) 0 zeroCount
  let sameIx ← pubkeyEqHelper (AccountView.keyPtr acc1) (ix.ptr + 0)
  SolanaM.require sameIx Err.invalidAccountData

/-- Dynamic non-dup account-data offset shape (`LimitMatcher` `fn_10_` shape):
    exercises `fixedDataLen`, `fixedDataLen - 2` / affine `≤ dataLen` -> `fixedDataBound` -> `accRead`,
    and `accWalkOff + range` dynamic offset loads + `pubkeyEqHelper`. -/
def dynamicAccOffsetShapeEntrypoint (input : Ptr) : SolanaM Unit := do
  let (n, acc0, ix, _progId) ← Input.parseIxOnly input
  SolanaM.require (n >= 2 && ix.len >= 32) Err.invalidInstructionData
  let acc1 ← AccountView.nextCursor acc0
  let dup1 ← loadU8 acc1 0
  SolanaM.require (dup1 == 0xFF) Err.invalidAccountData
  let dlen ← loadU64 acc1 80
  SolanaM.require (dlen >= 6) Err.invalidAccountData
  let base := AccountView.dataPtr acc1
  let numItems ← loadU16 base 0
  let curIdx ← loadU16 (base + (dlen - 2)) 0
  SolanaM.require (curIdx < numItems) Err.invalidAccountData
  let idxOff := (curIdx.toUInt64 <<< 1) + 2
  SolanaM.require (idxOff + 2 <= dlen) Err.invalidAccountData
  let itemOff16 ← loadU16 (base + idxOff) 0
  let itemOff := itemOff16.toUInt64
  SolanaM.require (itemOff + 2 <= dlen) Err.invalidAccountData
  let itemPtr := base + itemOff
  let count16 ← loadU16 itemPtr 0
  let count := count16.toUInt64
  SolanaM.require (count >= 1 && count <= 8) Err.invalidAccountData
  let stride := count * 33
  SolanaM.require (itemOff + 37 + stride <= dlen) Err.invalidAccountData
  let ok ← pubkeyEqHelper (itemPtr + 2 + stride) (ix.ptr + 0)
  SolanaM.require ok Err.invalidAccountData
  let tag ← loadU8 (itemPtr + (stride + 36)) 0
  SolanaM.require (tag == 23) Err.invalidAccountData

/-- Multi-callsite distinct-offset `sret` (`callerBox false`) helper. -/
@[noinline] def writeWordsHelper (dst : Ptr) (v : UInt64) : SolanaM Unit := do
  storeU64 dst 0 v
  storeU64 dst 8 v
  storeU64 dst 16 v
  storeU64 dst 24 v

/-- Exercises multi-callsite distinct-offset stack out-buffers (`callerBox false`)
    and mixed `stackPtr`/`accRead` reads (`callerBox true`). -/
def callerBoxShapeEntrypoint (input : Ptr) : SolanaM Unit := do
  let (n, acc0, ix, _progId) ← Input.parseIxOnly input
  SolanaM.require (n >= 2 && ix.len >= 32) Err.invalidInstructionData
  let acc1 ← AccountView.nextCursor acc0
  let dup1 ← loadU8 acc1 0
  SolanaM.require (dup1 == 0xFF) Err.invalidAccountData
  let buf1 ← stackAlloc 32
  let buf2 ← stackAlloc 32
  writeWordsHelper buf1 0x0404040404040404
  writeWordsHelper buf2 0x0303030303030303
  let ok1 ← pubkeyEqHelper buf1 (ix.ptr + 0)
  SolanaM.require ok1 101
  let ok2 ← pubkeyEqHelper (AccountView.keyPtr acc1) (ix.ptr + 0)
  SolanaM.require ok2 102
  let ok3 ← pubkeyEqHelper buf2 (AccountView.keyPtr acc0)
  SolanaM.require ok3 103

/-- Non-inlined account validator writing a summary word to a distinct stack `callerBox`
    (`belowAcc = true`), checking `nonDup` (exporting `nonDupParamsEq0 = [0]`), and calling
    `pubkeyEqHelper` (`entryClean = false`, `preservesAccClean = true`). -/
@[noinline] def checkRecCleanHelper (acc : AccountView) (progId outBuf : Ptr)
    (magic : UInt32) : SolanaM Unit := do
  let dup ← loadU8 acc 0
  SolanaM.require (dup == 0xFF) 200
  let okOwner ← pubkeyEqHelper (AccountView.ownerPtr acc) progId
  SolanaM.require okOwner 201
  let dlen ← loadU64 acc 80
  SolanaM.require (dlen >= 8) 202
  let m ← loadU32 (AccountView.dataPtr acc) 0
  SolanaM.require (m == magic) 203
  storeU32 outBuf 0 m

/-- Non-inlined reader requiring a pre-validated `.nonDup` account (no internal dup check). -/
@[noinline] def readNonDupMagicHelper (acc : AccountView) (magic : UInt32) : SolanaM Unit := do
  let m ← loadU32 (AccountView.dataPtr acc) 0
  SolanaM.require (m == magic) 204

/-- Exercises `nonDupParamsEq0` return-0 postcondition (`acc1` validated by `checkRecCleanHelper`
    then read without re-checking `dup` via `.nonDup` call matching), stack `callerBox`
    (`belowAcc = true`) at distinct stack offsets preserving `accClean`, and decoupled
    `preservesAccClean` (`pubkeyEqHelper` before and after a dirty account write). -/
def cleanPresShapeEntrypoint (input : Ptr) : SolanaM Unit := do
  let (n, acc0, ix, progId) ← Input.parseIxOnly input
  SolanaM.require (n >= 2 && ix.len >= 32) Err.invalidInstructionData
  let acc1 ← AccountView.nextCursor acc0
  let buf1 ← stackAlloc 8
  let buf2 ← stackAlloc 8
  checkRecCleanHelper acc0 progId buf1 0x4C525647
  checkRecCleanHelper acc1 progId buf2 0x4C525647
  readNonDupMagicHelper acc1 0x4C525647
  storeU32 (AccountView.dataPtr acc0) 4 0x12345678
  let okAfter ← pubkeyEqHelper (AccountView.keyPtr acc1) (ix.ptr + 0)
  SolanaM.require okAfter 205

/-- Two-account helper taking one unvalidated account (`someAcc false`) and one pre-validated
    account (`someAcc true`): delegates `accA` dup-validation to `checkRecCleanHelper` via
    `callSomeAccBind?` + `nonDupParamsEq0`, then compares both accounts' tag words. -/
@[noinline] def checkPairSomeAccHelper (accA accB : AccountView) (progId outBuf : Ptr)
    (magic : UInt32) : SolanaM Unit := do
  checkRecCleanHelper accA progId outBuf magic
  let tagA ← loadU32 (AccountView.dataPtr accA) 4
  let tagB ← loadU32 (AccountView.dataPtr accB) 4
  SolanaM.require (tagA == tagB) 206

/-- Exercises index-free multi-account `WalkKind.someAcc`: `checkPairSomeAccHelper` is called
    with two distinct `.fixed` index pairs `(1, 0)` and `(2, 1)`, delegates `accA` validation
    to `checkRecCleanHelper` (`.inBounds`) via `callSomeAccBind?`, refines `accA` from
    `someAcc false` to `someAcc true` via `nonDupParamsEq0`, and exports `nonDupParamsEq0`
    so the caller reads `acc2` directly without re-checking its dup byte. -/
def multiAccShapeEntrypoint (input : Ptr) : SolanaM Unit := do
  let (n, acc0, ix, progId) ← Input.parseIxOnly input
  let _ ← skipAccountsStepLoop acc0 n
  SolanaM.require (n >= 3 && ix.len >= 32) Err.invalidInstructionData
  let acc1 ← skipOneStep acc0
  let acc2 ← skipOneStep acc1
  let buf0 ← stackAlloc 8
  let buf1 ← stackAlloc 8
  let buf2 ← stackAlloc 8
  checkRecCleanHelper acc0 progId buf0 0x4C525647
  checkPairSomeAccHelper acc1 acc0 progId buf1 0x4C525647
  checkPairSomeAccHelper acc2 acc1 progId buf2 0x4C525647
  readNonDupMagicHelper acc2 0x4C525647

/-- Non-inlined reader taking a `callerBox true` struct buffer (`[0, 16)` clean, trailing caller
    stack bytes unwritten) and returning `SolanaM Unit` (sret `callerBox` write on `ret != 0`). -/
@[noinline] def checkSretPairHelper (pairBuf : Ptr) (wantA wantB : UInt64) : SolanaM Unit := do
  let a ← loadU64 pairBuf 0
  SolanaM.require (a == wantA) 207
  let b ← loadU64 pairBuf 8
  SolanaM.require (b == wantB) 208

/-- Sub-handler calling `checkRecCleanHelper` and `checkSretPairHelper` on caller-allocated
    buffers (no helper `stackAlloc`, preserving `Mono` replay while exercising distinct caller
    depths and `callerBox` `sret` write tracking on both `ret == 0` and `ret != 0`). -/
@[noinline] def sretSubHandler (input out1 out2 pairA : Ptr) :
    SolanaM Unit := do
  let (n, acc0, ix, progId) ← Input.parseIxOnly input
  SolanaM.require (n >= 2 && ix.len >= 32) Err.invalidInstructionData
  let acc1 ← AccountView.nextCursor acc0
  checkRecCleanHelper acc0 progId out1 0x4C525647
  checkRecCleanHelper acc1 progId out2 0x4C525647
  let m1 ← loadU32 out1 0
  let m2 ← loadU32 out2 0
  storeU64 pairA 0 m1.toUInt64
  storeU64 pairA 8 m2.toUInt64
  checkSretPairHelper pairA 0x4C525647 0x4C525647

/-- Exercises kernel-proved `callerBox` `sret` write tracking (`calleeBoxWritesEq0`/`Ne0`)
    and `cleanWrittenLen` prefix sizing across multi-callsite distinct-offset stack buffers. -/
def callerBoxSretShapeEntrypoint (input : Ptr) : SolanaM Unit := do
  let (n, acc0, ix, progId) ← Input.parseIxOnly input
  SolanaM.require (n >= 2 && ix.len >= 32) Err.invalidInstructionData
  let out0 ← stackAlloc 8
  let out1 ← stackAlloc 8
  let out2 ← stackAlloc 8
  let pairA ← stackAlloc 16
  let _uninitPadA ← stackAlloc 16
  let pairB ← stackAlloc 16
  let _uninitPadB ← stackAlloc 24
  checkRecCleanHelper acc0 progId out0 0x4C525647
  let m0 ← loadU32 out0 0
  storeU64 pairB 0 m0.toUInt64
  storeU64 pairB 8 0x4C525647
  checkSretPairHelper pairB 0x4C525647 0x4C525647
  sretSubHandler input out1 out2 pairA

/-- Non-inlined helper called AFTER `sol_get_clock_sysvar` and non-header account data writes,
    verifying `accClean` (`IsWalkHeaderByte`) survives both so `acc` is refined to `nonDup`
    and its owner/lamports/magic loads pass `--check-spill`. -/
@[noinline] def postClockNonDupHelper (acc progId : Ptr) (wantMagic : UInt32) : SolanaM Unit := do
  let dup ← loadU8 acc 0
  SolanaM.require (dup == 255) 200
  let ownerOk ← pubkeyEqHelper (acc + 40) progId
  SolanaM.require ownerOk 201
  let lam ← loadU64 acc 72
  SolanaM.require (lam >= 1) 202
  let magic ← loadU32 acc 88
  SolanaM.require (magic == wantMagic) 203

/-- Exercises kernel-proved `IsWalkHeaderByte` preservation across non-header account-data
    stores (both `inputPtr` and an independent `acc1` `.accWalkOff`) and stack-writing
    `sol_get_clock_sysvar`. -/
def cleanHeaderSyscallShapeEntrypoint (input : Ptr) : SolanaM Unit := do
  let (n, acc0, ix, progId) ← Input.parseIxOnly input
  SolanaM.require (n >= 2 && ix.len >= 32) Err.invalidInstructionData
  let acc1 ← AccountView.nextCursor acc0
  let dup0 ← loadU8 acc0 0
  SolanaM.require (dup0 == 255) 200
  let dup1 ← loadU8 acc1 0
  SolanaM.require (dup1 == 255) 200
  storeU8 input 100 1
  storeU8 acc1 93 2
  let clockBuf ← stackAlloc 40
  let rc ← getClock clockBuf
  SolanaM.require (rc == 0) 204
  postClockNonDupHelper acc0 progId 0x4C525647
  postClockNonDupHelper acc1 progId 0x4C525647

/-- Non-inlined leaf helper reading header fields and magic out of an account pointer
    forwarded from a `callerBox` tuple struct (`GovernanceModule` `fn_14_` shape). -/
@[noinline] def checkBoxedAccHelper (acc : AccountView) (progId : Ptr)
    (wantMagic : UInt32) : SolanaM Unit := do
  let ownerOk ← pubkeyEqHelper (acc + 40) progId
  SolanaM.require ownerOk 201
  let dlen ← loadU64 acc 80
  SolanaM.require (dlen >= 8) 202
  let magic ← loadU32 acc 88
  SolanaM.require (magic == wantMagic) 203

/-- Non-inlined helper receiving a `callerBox` buffer of account pointers across distinct caller
    stack offsets, loading both account pointers out of `boxSlots` and passing them to
    `checkBoxedAccHelper` (`GovernanceModule` `fn_23_` -> `fn_14_` shape). -/
@[noinline] def validateBoxedPairHelper (boxPtr : Ptr) (progId : Ptr)
    (wantMagic : UInt32) : SolanaM Unit := do
  let a ← loadU64 boxPtr 0
  let b ← loadU64 boxPtr 8
  checkBoxedAccHelper a progId wantMagic
  checkBoxedAccHelper b progId wantMagic

/-- Exercises `callerBox` pointer-slot tracking across distinct caller stack offsets
    (`GovernanceModule` `fn_20_`/`fn_24_` -> `fn_23_` -> `fn_14_` shape). -/
def callerBoxSlotsShapeEntrypoint (input : Ptr) : SolanaM Unit := do
  let (n, acc0, ix, progId) ← Input.parseIxOnly input
  let _ ← skipAccountsStepLoop acc0 n
  SolanaM.require (n >= 3 && ix.len >= 32) Err.invalidInstructionData
  let acc1 ← skipOneStep acc0
  let acc2 ← skipOneStep acc1
  let dup0 ← loadU8 acc0 0
  SolanaM.require (dup0 == 255) 200
  let dup1 ← loadU8 acc1 0
  SolanaM.require (dup1 == 255) 200
  let dup2 ← loadU8 acc2 0
  SolanaM.require (dup2 == 255) 200
  let box1 ← stackAlloc 16
  storeU64 box1 0 acc0
  storeU64 box1 8 acc1
  validateBoxedPairHelper box1 progId 0x4C525647
  let box2 ← stackAlloc 24
  storeU64 box2 0 acc1
  storeU64 box2 8 acc2
  validateBoxedPairHelper box2 progId 0x4C525647

/-- `--check-spill` must refuse this: the second store to word 0 overwrites half of the account pointer there, so
    the pointer that the helper loads back is not known to point into the input. -/
def callerBoxOverwrittenEntrypoint (input : Ptr) : SolanaM Unit := do
  let (n, acc0, ix, progId) ← Input.parseIxOnly input
  let _ ← skipAccountsStepLoop acc0 n
  SolanaM.require (n >= 2 && ix.len >= 32) Err.invalidInstructionData
  let acc1 ← skipOneStep acc0
  let dup0 ← loadU8 acc0 0
  SolanaM.require (dup0 == 255) 200
  let dup1 ← loadU8 acc1 0
  SolanaM.require (dup1 == 255) 200
  let box ← stackAlloc 16
  storeU64 box 0 acc0
  storeU64 box 8 acc1
  storeU32 box 4 2
  validateBoxedPairHelper box progId 0x4C525647

/-- Non-inlined 32-byte data-write helper (`LeanSVM.pubkeyCopy` shape), invoked across
    caller stack buffers, `acc0` non-header `inputPtr` offsets, and `accWalkOff` body offsets. -/
@[noinline] def copyPubkeyHelper (dst src : Ptr) : SolanaM Unit := do
  let w0 ← loadU64 src 0
  storeU64 dst 0 w0
  let w1 ← loadU64 src 8
  storeU64 dst 8 w1
  let w2 ← loadU64 src 16
  storeU64 dst 16 w2
  let w3 ← loadU64 src 24
  storeU64 dst 24 w3

/-- Exercises `SpillCertSynth.outer` 2-phase un-latching and kernel-proved `BoxZone.hdrSafe`
    on `callerBox` across `stackPtr`, `inputPtr`, and `accWalkOff` BEFORE a late `skipOneStep`. -/
def dataWriteHelperWalkShapeEntrypoint (input : Ptr) : SolanaM Unit := do
  let (n, acc0, ix, progId) ← Input.parseIxOnly input
  let _ ← skipAccountsStepLoop acc0 n
  SolanaM.require (n >= 3 && ix.len >= 32) Err.invalidInstructionData
  let acc1 ← skipOneStep acc0
  let dup0 ← loadU8 acc0 0
  SolanaM.require (dup0 == 255) 200
  let dup1 ← loadU8 acc1 0
  SolanaM.require (dup1 == 255) 200
  let tmp ← stackAlloc 32
  copyPubkeyHelper tmp progId
  copyPubkeyHelper (input + 104) tmp
  copyPubkeyHelper (acc1 + 96) (input + 104)
  let copiedOk ← pubkeyEqHelper (acc1 + 96) progId
  SolanaM.require copiedOk 205
  let acc2 ← skipOneStep acc1
  postClockNonDupHelper acc1 progId 0x4C525647
  postClockNonDupHelper acc2 progId 0x4C525647

/-- Non-inlined `zeroWords` loop (`RewardModule.fn_13_` shape) writing `[dst + i * 8] = 0`
    solely on an `.accWalkOff` non-dup account body pointer before a late `skipOneStep`. -/
@[noinline] def zeroWordsLoopHelper (dst : Ptr) (i count : UInt64) : SolanaM Unit :=
  if h : i < count then do
    storeU64 (dst + i * 8) 0 0
    zeroWordsLoopHelper dst (i + 1) count
  else
    pure ()
termination_by count.toNat - i.toNat
decreasing_by
  have hlt : i.toNat < count.toNat := UInt64.lt_iff_toNat_lt.mp h
  have hstep : (i + 1).toNat = i.toNat + 1 := by
    rw [UInt64.toNat_add, UInt64.toNat_one, Nat.mod_eq_of_lt]
    have hc : count.toNat < 2 ^ 64 := count.toBitVec.isLt
    omega
  omega

/-- Exercises `promoteHdrSafeBodyEntry` on `.accWalkOff` non-dup body pointers (`RewardModule`
    `fn_13_` `zeroWords` -> late `skipOneStep` shape) with non-zero pre-existing data zeroed. -/
def zeroWordsWalkShapeEntrypoint (input : Ptr) : SolanaM Unit := do
  let (n, acc0, ix, progId) ← Input.parseIxOnly input
  let _ ← skipAccountsStepLoop acc0 n
  SolanaM.require (n >= 3 && ix.len >= 32) Err.invalidInstructionData
  let acc1 ← skipOneStep acc0
  let dup1 ← loadU8 acc1 0
  SolanaM.require (dup1 == 255) 200
  storeU64 (acc1 + 96) 0 0xDEADBEEF
  storeU64 (acc1 + 104) 0 0xCAFEBABE
  storeU64 (acc1 + 112) 0 0x12345678
  storeU64 (acc1 + 120) 0 0x87654321
  zeroWordsLoopHelper (acc1 + 96) 0 4
  let z0 ← loadU64 (acc1 + 96) 0
  let z1 ← loadU64 (acc1 + 104) 0
  let z2 ← loadU64 (acc1 + 112) 0
  let z3 ← loadU64 (acc1 + 120) 0
  SolanaM.require (z0 == 0 && z1 == 0 && z2 == 0 && z3 == 0) 207
  let acc2 ← skipOneStep acc1
  postClockNonDupHelper acc1 progId 0x4C525647
  postClockNonDupHelper acc2 progId 0x4C525647

end Examples.HelperWalkReplay
