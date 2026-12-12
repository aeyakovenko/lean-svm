/-
  Examples.Issue59Regression
  PDD regression and adversarial verification suite for lean-svm#59
  (Agave baseline-diff nested-CPI owner-authorized writeback):

  1. **Repro A (`P -> Q -> System Program Transfer`)**: Linked callee `Q` moves lamports between
     two System-owned accounts via nested `sysInvokeSignedC`, so `P` succeeds (`rc = 0`) and
     observes both the debit on `from` and credit on `to` (previously dropped in `.direct` mode).
  2. **Repro B (`P -> Q -> SPL Token Transfer`)**: Linked callee `Q` executes nested SPL Token v1
     `Transfer` (op 3) on SPL-owned token accounts, so `P` succeeds (`rc = 0`) and observes
     updated token balances in `src.data` and `dst.data` (previously dropped in `.direct` mode).
  3. **Adversarial Direct Non-Owner Mutation by `Q` Rejected**: Direct data, lamport-debit, or
     owner mutation of a foreign account by linked `Q` is rejected and preserves `P`'s memory.
  4. **Adversarial Launder Attempt (Direct Corruption + Dummy Nested CPI) Rejected**: Direct
     corruption followed by a 0-lamport/dummy nested CPI is caught by pre-CPI `cpiDirectDiffValid`,
     fails the nested CPI, and `P`'s outer CPI rejects & preserves memory (even if `Q` ignores `rc`).
  5. **Unlinked Callee Isolation (`R != Q` stays `.direct`)**: Even with `Q` linked, calling an
     unlinked callee `R` keeps `cpiModeOf s inv = .direct` and blocks foreign handler writes.
  6. **Aliased Lamport Conservation (`cpiCommittedWritebackOk`)**: Minting lamports on `Q`-owned
     or aliased accounts or changing non-zero-data foreign owner is rejected
     (`cpiCommittedWritebackOk` / `cpiLamportsSumDedup`).
-/
import LeanSVM
import LeanSVM.Verify.CalleeLink

open LeanSVM LeanSVM.Verify

namespace Examples.Issue59Regression

/-! ### Flat Page-Dispatched Memory & Syscall Guard Helpers -/

private def readLeU64Byte (v off : UInt64) : UInt8 :=
  (v >>> (off * 8)).toUInt8

private def readPubkeyByte (pk : Pubkey) (off : UInt64) : UInt8 :=
  if off < 8 then readLeU64Byte pk.w0 off
  else if off < 16 then readLeU64Byte pk.w1 (off - 8)
  else if off < 24 then readLeU64Byte pk.w2 (off - 16)
  else if off < 32 then readLeU64Byte pk.w3 (off - 24)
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
  else 0

private def readAccSlotHdr (key owner : Pubkey) (lam dlen : UInt64)
    (sig wr exe : UInt8) (off : UInt64) : UInt8 :=
  if off == 0 then ABI.nonDupMarker
  else if off == 1 then sig
  else if off == 2 then wr
  else if off == 3 then exe
  else if off >= 8 && off < 40 then readPubkeyByte key (off - 8)
  else if off >= 40 && off < 72 then readPubkeyByte owner (off - 40)
  else if off >= 72 && off < 80 then readLeU64Byte lam (off - 72)
  else if off >= 80 && off < 88 then readLeU64Byte dlen (off - 80)
  else 0

private def readInstructionPage (progKey : Pubkey)
    (metasPtr numMetas dataPtr dataLen ixArg : UInt64) (off : UInt64) : UInt8 :=
  if off < 32 then readPubkeyByte progKey off
  else if off >= 64 && off < 72 then readLeU64Byte 0x200000000 (off - 64)
  else if off >= 72 && off < 80 then readLeU64Byte metasPtr (off - 72)
  else if off >= 80 && off < 88 then readLeU64Byte numMetas (off - 80)
  else if off >= 88 && off < 96 then readLeU64Byte dataPtr (off - 88)
  else if off >= 96 && off < 104 then readLeU64Byte dataLen (off - 96)
  else if off >= 128 && off < 136 then readLeU64Byte ixArg (off - 128)
  else 0

private def readSplTokData (mint owner : Pubkey) (amount : UInt64) (dOff : UInt64) : UInt8 :=
  if dOff < 32 then readPubkeyByte mint dOff
  else if dOff < 64 then readPubkeyByte owner (dOff - 32)
  else if dOff < 72 then readLeU64Byte amount (dOff - 64)
  else if dOff == 108 then 1
  else 0

def pProgId : Pubkey := ⟨0x5050505050505050, 0, 0, 3⟩
def qProgId : Pubkey := ⟨0x5151515151515151, 0, 0, 1⟩
def rProgId : Pubkey := ⟨0x5252525252525252, 0, 0, 2⟩

def accKey1 : Pubkey := ⟨1, 0, 0, 0⟩
def accKey2 : Pubkey := ⟨2, 0, 0, 0⟩
def accKey3 : Pubkey := ⟨3, 0, 0, 0⟩
def accKey4 : Pubkey := ⟨4, 0, 0, 0⟩
def mintKey : Pubkey := ⟨0xAA, 0, 0, 0⟩

def ixPtr    : UInt64 := 0x200000040
def infosPtr : UInt64 := 0x200000100
def metasPtr : UInt64 := 0x200000200

def acc0Ptr  : UInt64 := 0x400000100
def acc1Ptr  : UInt64 := 0x400000300
def acc2Ptr  : UInt64 := 0x400000500
def acc3Ptr  : UInt64 := 0x400000700

private def checkStepOk0 (step : SvmStep UInt64) (p : SvmState → Bool) : Bool :=
  match step with
  | .ok 0 s' => p s'
  | _ => false

private theorem match_ok0_elim (step : SvmStep UInt64) (p : SvmState → Bool)
    (h : checkStepOk0 step p = true) :
    ∃ s', step = .ok 0 s' ∧ p s' = true := by
  unfold checkStepOk0 at h
  cases step with
  | err _ _ => cases h
  | ok rc s' =>
    by_cases hrc : rc = 0
    · subst hrc
      exact ⟨s', rfl, h⟩
    · have hFalse : (match SvmStep.ok rc s' with | .ok 0 s => p s | _ => false) = false := by
        split
        · rename_i heq
          cases heq
          exact absurd rfl hrc
        · rfl
      rw [hFalse] at h
      cases h

private theorem sysInvokeSignedC_rejects_dirty_baseline
    (ixPtr infosPtr infosLen seedsPtr seedsLen : UInt64)
    (s : SvmState) (base : UInt64 → UInt8)
    (hBad : (ixPtr == 0 || (infosLen != 0 && infosPtr == 0) || infosLen > 255) = false)
    (hPriv : cpiPrivilegesValid s.mem
      (decodeCpiInvocation s.mem ixPtr infosPtr infosLen seedsPtr seedsLen
        s.callerProgramId s.txDataAllocated s.callerSlotPrivileges) = true)
    (hBase : s.cpiBaselineMem = some base)
    (hDirty : cpiDirectDiffValid base s.mem s.callerProgramId s.cpiBaselineSlots = false) :
    sysInvokeSignedC ixPtr infosPtr infosLen seedsPtr seedsLen s = .err 1 s := by
  unfold sysInvokeSignedC
  simp only [hBad, Bool.false_eq_true, ↓reduceIte]
  rw [hPriv]
  simp only [Bool.not_true, Bool.false_or]
  split
  · rfl
  · simp only [hBase, Option.isSome_some, Option.getD_some, hDirty, Bool.not_false,
      Bool.true_and, ↓reduceIte]

private theorem committed_writeback_rejection_preserves_caller
    (s : SvmState) (ixPtr infosPtr infosLen seedsPtr seedsLen : UInt64)
    (hCheck :
      (let inv := decodeCpiInvocation s.mem ixPtr infosPtr infosLen seedsPtr seedsLen
         s.callerProgramId s.txDataAllocated s.callerSlotPrivileges
       !(ixPtr == 0 || (infosLen != 0 && infosPtr == 0) || infosLen > 255) &&
       cpiPrivilegesValid s.mem inv &&
       s.cpiBaselineMem.isNone &&
       ((s.cpiHandler s.mem inv).1 == 0) &&
       (cpiModeOf s inv == .committed) &&
       !cpiCommittedWritebackOk s.mem (s.cpiHandler s.mem inv).2 inv) = true) :
    sysInvokeSignedC ixPtr infosPtr infosLen seedsPtr seedsLen s = .err 1 s := by
  simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hCheck
  rcases hCheck with ⟨⟨⟨⟨⟨hBad, hPriv⟩, hNoBase⟩, hRc0⟩, hMode⟩, hComF⟩
  unfold sysInvokeSignedC
  simp only [hBad, Bool.false_eq_true, ↓reduceIte]
  rw [hPriv]
  simp only [Bool.not_true, Bool.false_or]
  split
  · rfl
  · cases hB : s.cpiBaselineMem with
    | some _ => simp [hB] at hNoBase
    | none =>
      simp only [Option.isSome_none, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      have h1 : (s.cpiHandler s.mem (decodeCpiInvocation s.mem ixPtr infosPtr infosLen seedsPtr seedsLen
          s.callerProgramId s.txDataAllocated s.callerSlotPrivileges)).1 = 0 := hRc0
      have h2 : cpiCommittedWritebackOk s.mem (s.cpiHandler s.mem (decodeCpiInvocation s.mem ixPtr
          infosPtr infosLen seedsPtr seedsLen s.callerProgramId s.txDataAllocated s.callerSlotPrivileges)).2
          (decodeCpiInvocation s.mem ixPtr infosPtr infosLen seedsPtr seedsLen
            s.callerProgramId s.txDataAllocated s.callerSlotPrivileges) = false := hComF
      rw [h1, h2, hMode]
      rfl

/-! ### Case 1: Repro A (`P -> Q -> System Program Transfer`) -/

def qSysTransferEntry : SolanaM UInt64 := do
  let (sysProg, fromAcc, toAcc, ix, _progId) ← Input.parseStrict3 ACC_MEM_LO
  let amt ← loadU64 ix.ptr 0
  CPI.systemTransfer sysProg fromAcc toAcc amt
  return 0

def mkSysTransferCallerState (progKey : Pubkey := qProgId) (amt : UInt64 := 1200) : SvmState :=
  let mem : UInt64 → UInt8 := fun a =>
    let page := a >>> 8
    let off  := a &&& 0xFF
    if page == 0x2000000 then
      readInstructionPage progKey metasPtr 3 0x200000080 8 amt off
    else if page == 0x2000001 then
      if off < 56 then readInfoByte acc0Ptr 0 0 0 off
      else if off < 112 then readInfoByte acc1Ptr 0 1 1 (off - 56)
      else if off < 168 then readInfoByte acc2Ptr 0 0 1 (off - 112)
      else 0
    else if page == 0x2000002 then
      if off < 16 then readMetaByte (acc0Ptr + 8) 0 0 off
      else if off < 32 then readMetaByte (acc1Ptr + 8) 1 1 (off - 16)
      else if off < 48 then readMetaByte (acc2Ptr + 8) 1 0 (off - 32)
      else 0
    else if page == 0x4000001 then
      readAccSlotHdr systemProgId systemProgId 1 0 0 0 1 off
    else if page == 0x4000003 then
      readAccSlotHdr accKey1 systemProgId 5000 0 1 1 0 off
    else if page == 0x4000005 then
      readAccSlotHdr accKey2 systemProgId 1000 0 0 1 0 off
    else 0
  { SvmState.empty with mem := mem, callerProgramId := pubkeyToBytes pProgId }

theorem reproA_mode_committed :
    let sP := withCalleeLinkedCpi (mkSysTransferCallerState) qProgId qSysTransferEntry
    let inv := decodeCpiInvocation sP.mem ixPtr infosPtr 3 0 0
      sP.callerProgramId sP.txDataAllocated sP.callerSlotPrivileges
    cpiModeOf sP inv = .committed := rfl

theorem reproA_direct_blocks_debit :
    let sDirect := mkSysTransferCallerState
    let inv := decodeCpiInvocation sDirect.mem ixPtr infosPtr 3 0 0
      sDirect.callerProgramId sDirect.txDataAllocated sDirect.callerSlotPrivileges
    let proposed := memWriteU64 (memWriteU64 sDirect.mem (acc1Ptr + 72) 3800) (acc2Ptr + 72) 2200
    cpiAddrWritable sDirect.mem proposed inv (acc1Ptr + 72) .direct = false := rfl

private def reproA_pred (s' : SvmState) : Bool :=
  (s'.readU64 (acc1Ptr + 40) == 0) &&
  (s'.readU64 (acc2Ptr + 40) == 0) &&
  (s'.readU64 (acc1Ptr + 72) == 3800) &&
  (s'.readU64 (acc2Ptr + 72) == 2200)

private theorem reproA_exec_bool :
    checkStepOk0
      (sysInvokeSignedC ixPtr infosPtr 3 0 0
        (withCalleeLinkedCpi (mkSysTransferCallerState) qProgId qSysTransferEntry))
      reproA_pred = true := by
  decide +kernel

theorem reproA_linked_callee_system_transfer_succeeds :
    let sP := withCalleeLinkedCpi (mkSysTransferCallerState) qProgId qSysTransferEntry
    ∃ s', sysInvokeSignedC ixPtr infosPtr 3 0 0 sP = .ok 0 s' ∧
      s'.readU64 (acc1Ptr + 40) = 0 ∧
      s'.readU64 (acc2Ptr + 40) = 0 ∧
      s'.readU64 (acc1Ptr + 72) = 3800 ∧
      s'.readU64 (acc2Ptr + 72) = 2200 := by
  intro sP
  obtain ⟨s', hOk, hVals⟩ :=
    match_ok0_elim (sysInvokeSignedC ixPtr infosPtr 3 0 0 sP) reproA_pred reproA_exec_bool
  simp only [reproA_pred, Bool.and_eq_true, beq_iff_eq] at hVals
  rcases hVals with ⟨⟨⟨hO1, hO2⟩, hL1⟩, hL2⟩
  exact ⟨s', hOk, hO1, hO2, hL1, hL2⟩

/-! ### Case 2: Repro B (`P -> Q -> SPL Token Transfer`, op 3) -/

private def writeSplCpiFrame (tokProg srcTok dstTok authAcc : AccountView) (amt buf : UInt64) :
    SolanaM Unit :=
  fun s =>
    let m := s.mem
    let frame : UInt64 → UInt8 := fun a =>
      if buf.toNat ≤ a.toNat && a.toNat < buf.toNat + 272 then
        let o := a - buf
        if o < 8 then readLeU64Byte (AccountView.keyPtr tokProg) o
        else if o < 16 then readLeU64Byte (buf + 40) (o - 8)
        else if o < 24 then readLeU64Byte 3 (o - 16)
        else if o < 32 then readLeU64Byte (buf + 256) (o - 24)
        else if o < 40 then readLeU64Byte 9 (o - 32)
        else if o < 56 then readMetaByte (AccountView.keyPtr srcTok) 1 0 (o - 40)
        else if o < 72 then readMetaByte (AccountView.keyPtr dstTok) 1 0 (o - 56)
        else if o < 88 then readMetaByte (AccountView.keyPtr authAcc) 0 1 (o - 72)
        else if o < 144 then
          readInfoByte srcTok (memReadU64 m (srcTok + 80)) (m (srcTok + 1)) (m (srcTok + 2)) (o - 88)
        else if o < 200 then
          readInfoByte dstTok (memReadU64 m (dstTok + 80)) (m (dstTok + 1)) (m (dstTok + 2)) (o - 144)
        else if o < 256 then
          readInfoByte authAcc (memReadU64 m (authAcc + 80)) (m (authAcc + 1)) (m (authAcc + 2))
            (o - 200)
        else if o == 256 then 3
        else if o < 265 then readLeU64Byte amt (o - 257)
        else 0
      else m a
    .ok () { s with mem := frame }

def qSplTransferEntry : SolanaM UInt64 := do
  let (tokProg, srcTok, dstTok, authAcc, ix, _progId) ← Input.parseStrict4 ACC_MEM_LO
  let amt ← loadU64 ix.ptr 0
  let buf ← stackAlloc 272
  writeSplCpiFrame tokProg srcTok dstTok authAcc amt buf
  let rc ← sysInvokeSignedC buf (buf + 88) 3 0 0
  SolanaM.require (rc == 0) rc
  return 0

def mkSplTransferCallerState (progKey : Pubkey := qProgId) (amt : UInt64 := 300) : SvmState :=
  let mem : UInt64 → UInt8 := fun a =>
    let page := a >>> 8
    let off  := a &&& 0xFF
    if page == 0x2000000 then
      readInstructionPage progKey metasPtr 4 0x200000080 8 amt off
    else if page == 0x2000001 then
      if off < 56 then readInfoByte acc0Ptr 0 0 0 off
      else if off < 112 then readInfoByte acc1Ptr 165 0 1 (off - 56)
      else if off < 168 then readInfoByte acc2Ptr 165 0 1 (off - 112)
      else if off < 224 then readInfoByte acc3Ptr 0 1 0 (off - 168)
      else 0
    else if page == 0x2000002 then
      if off < 16 then readMetaByte (acc0Ptr + 8) 0 0 off
      else if off < 32 then readMetaByte (acc1Ptr + 8) 1 0 (off - 16)
      else if off < 48 then readMetaByte (acc2Ptr + 8) 1 0 (off - 32)
      else if off < 64 then readMetaByte (acc3Ptr + 8) 0 1 (off - 48)
      else 0
    else if page == 0x4000001 then
      readAccSlotHdr splTokenProgId systemProgId 1 0 0 0 1 off
    else if page == 0x4000003 then
      if off < 88 then readAccSlotHdr accKey1 splTokenProgId 2000 165 0 1 0 off
      else readSplTokData mintKey accKey4 1000 (off - 88)
    else if page == 0x4000005 then
      if off < 88 then readAccSlotHdr accKey2 splTokenProgId 2000 165 0 1 0 off
      else readSplTokData mintKey accKey3 50 (off - 88)
    else if page == 0x4000007 then
      readAccSlotHdr accKey4 systemProgId 1000 0 1 0 0 off
    else 0
  { SvmState.empty with mem := mem, callerProgramId := pubkeyToBytes pProgId }

theorem reproB_mode_committed :
    let sP := withCalleeLinkedCpi (mkSplTransferCallerState) qProgId qSplTransferEntry
    let inv := decodeCpiInvocation sP.mem ixPtr infosPtr 4 0 0
      sP.callerProgramId sP.txDataAllocated sP.callerSlotPrivileges
    cpiModeOf sP inv = .committed := rfl

theorem reproB_direct_blocks_spl_data :
    let sDirect := mkSplTransferCallerState
    let inv := decodeCpiInvocation sDirect.mem ixPtr infosPtr 4 0 0
      sDirect.callerProgramId sDirect.txDataAllocated sDirect.callerSlotPrivileges
    let proposed := memWriteU64 (memWriteU64 sDirect.mem (acc1Ptr + 88 + 64) 700)
      (acc2Ptr + 88 + 64) 350
    cpiAddrWritable sDirect.mem proposed inv (acc1Ptr + 88 + 64) .direct = false ∧
    cpiAddrWritable sDirect.mem proposed inv (acc2Ptr + 88 + 64) .direct = false :=
  ⟨rfl, rfl⟩

private def reproB_pred (s' : SvmState) : Bool :=
  (s'.readU64 (acc1Ptr + 88 + 64) == 700) &&
  (s'.readU64 (acc2Ptr + 88 + 64) == 350) &&
  (s'.readU64 (acc1Ptr + 72) == 2000) &&
  (s'.readU64 (acc2Ptr + 72) == 2000)

private theorem reproB_exec_bool :
    checkStepOk0
      (sysInvokeSignedC ixPtr infosPtr 4 0 0
        (withCalleeLinkedCpi (mkSplTransferCallerState) qProgId qSplTransferEntry))
      reproB_pred = true := by
  decide +kernel

theorem reproB_linked_callee_spl_transfer_succeeds :
    let sP := withCalleeLinkedCpi (mkSplTransferCallerState) qProgId qSplTransferEntry
    ∃ s', sysInvokeSignedC ixPtr infosPtr 4 0 0 sP = .ok 0 s' ∧
      s'.readU64 (acc1Ptr + 88 + 64) = 700 ∧
      s'.readU64 (acc2Ptr + 88 + 64) = 350 ∧
      s'.readU64 (acc1Ptr + 72) = 2000 ∧
      s'.readU64 (acc2Ptr + 72) = 2000 := by
  intro sP
  obtain ⟨s', hOk, hVals⟩ :=
    match_ok0_elim (sysInvokeSignedC ixPtr infosPtr 4 0 0 sP) reproB_pred reproB_exec_bool
  simp only [reproB_pred, Bool.and_eq_true, beq_iff_eq] at hVals
  rcases hVals with ⟨⟨⟨hA1, hA2⟩, hL1⟩, hL2⟩
  exact ⟨s', hOk, hA1, hA2, hL1, hL2⟩

/-! ### Case 3: Adversarial Direct Non-Owner Mutation by `Q` Rejected -/

def qDirectDataCorruptEntry : SolanaM UInt64 := do
  let (_tokProg, srcTok, _dstTok, _authAcc, _ix, _progId) ← Input.parseStrict4 ACC_MEM_LO
  AccountView.writeDataU64 srcTok 64 9999
  return 0

def qDirectDebitEntry : SolanaM UInt64 := do
  let (_sysProg, fromAcc, toAcc, _ix, _progId) ← Input.parseStrict3 ACC_MEM_LO
  AccountView.setLamports fromAcc 4000
  AccountView.setLamports toAcc 2000
  return 0

def qDirectOwnerCorruptEntry : SolanaM UInt64 := do
  let (_sysProg, fromAcc, _toAcc, _ix, _progId) ← Input.parseStrict3 ACC_MEM_LO
  storeU64 (AccountView.ownerPtr fromAcc) 0 0xDEADBEEF
  return 0

theorem adv_direct_non_owner_data_corrupt_rejected :
    let sP := withCalleeLinkedCpi (mkSplTransferCallerState) qProgId qDirectDataCorruptEntry
    sysInvokeSignedC ixPtr infosPtr 4 0 0 sP = .err 1 sP := by
  apply calleeLinked_syscall_rejection_preserves_caller
  apply beq_iff_eq.mp
  decide +kernel

theorem adv_direct_non_owner_debit_rejected :
    let sP := withCalleeLinkedCpi (mkSysTransferCallerState) qProgId qDirectDebitEntry
    sysInvokeSignedC ixPtr infosPtr 3 0 0 sP = .err 1 sP := by
  apply calleeLinked_syscall_rejection_preserves_caller
  apply beq_iff_eq.mp
  decide +kernel

theorem adv_direct_non_owner_owner_corrupt_rejected :
    let sP := withCalleeLinkedCpi (mkSysTransferCallerState) qProgId qDirectOwnerCorruptEntry
    sysInvokeSignedC ixPtr infosPtr 3 0 0 sP = .err 1 sP := by
  apply calleeLinked_syscall_rejection_preserves_caller
  apply beq_iff_eq.mp
  decide +kernel

/-! ### Case 4: Adversarial Launder Attempt (Direct Corruption + Dummy Nested CPI) Rejected -/

private def writeDummySysFrame (sysProg fromAcc toAcc : AccountView) (buf : UInt64) :
    SolanaM Unit :=
  fun s =>
    let m := s.mem
    let frame : UInt64 → UInt8 := fun a =>
      if buf.toNat ≤ a.toNat && a.toNat < buf.toNat + 200 then
        let o := a - buf
        if o < 8 then readLeU64Byte (AccountView.keyPtr sysProg) o
        else if o < 16 then readLeU64Byte (buf + 40) (o - 8)
        else if o < 24 then readLeU64Byte 2 (o - 16)
        else if o < 32 then readLeU64Byte (buf + 184) (o - 24)
        else if o < 40 then readLeU64Byte 12 (o - 32)
        else if o < 56 then readMetaByte (AccountView.keyPtr fromAcc) 1 1 (o - 40)
        else if o < 72 then readMetaByte (AccountView.keyPtr toAcc) 1 0 (o - 56)
        else if o < 128 then
          readInfoByte fromAcc (memReadU64 m (fromAcc + 80)) (m (fromAcc + 1)) (m (fromAcc + 2))
            (o - 72)
        else if o < 184 then
          readInfoByte toAcc (memReadU64 m (toAcc + 80)) (m (toAcc + 1)) (m (toAcc + 2)) (o - 128)
        else if o == 184 then 2
        else 0
      else m a
    .ok () { s with mem := frame }

def qLaunderDebitViaRequireEntry : SolanaM UInt64 := do
  let (sysProg, fromAcc, toAcc, _ix, _progId) ← Input.parseStrict3 ACC_MEM_LO
  AccountView.setLamports fromAcc 4000
  AccountView.setLamports toAcc 2000
  let buf ← stackAlloc 200
  writeDummySysFrame sysProg fromAcc toAcc buf
  let rc ← sysInvokeSignedC buf (buf + 72) 2 0 0
  SolanaM.require (rc == 0) rc
  return 0

def qLaunderDebitIgnoreRcEntry : SolanaM UInt64 := do
  let (sysProg, fromAcc, toAcc, _ix, _progId) ← Input.parseStrict3 ACC_MEM_LO
  AccountView.setLamports fromAcc 4000
  AccountView.setLamports toAcc 2000
  let buf ← stackAlloc 200
  writeDummySysFrame sysProg fromAcc toAcc buf
  let _ ← sysInvokeSignedC buf (buf + 72) 2 0 0
  return 0

def qLaunderDataIgnoreRcEntry : SolanaM UInt64 := do
  let (tokProg, srcTok, _dstTok, _authAcc, _ix, _progId) ← Input.parseStrict4 ACC_MEM_LO
  AccountView.writeDataU64 srcTok 64 9999
  let buf ← stackAlloc 40
  CPI.writeInstruction buf (AccountView.keyPtr tokProg) 0 0 0 0
  let _ ← sysInvokeSignedC buf 0 0 0 0
  return 0

theorem adv_launder_nested_cpi_catches_direct_debit :
    let sP := withCalleeLinkedCpi (mkSysTransferCallerState) qProgId qLaunderDebitViaRequireEntry
    sysInvokeSignedC ixPtr infosPtr 3 0 0 sP = .err 1 sP := by
  apply calleeLinked_syscall_rejection_preserves_caller
  apply beq_iff_eq.mp
  decide +kernel

theorem adv_launder_ignore_rc_still_rejected :
    let sP := withCalleeLinkedCpi (mkSysTransferCallerState) qProgId qLaunderDebitIgnoreRcEntry
    sysInvokeSignedC ixPtr infosPtr 3 0 0 sP = .err 1 sP := by
  apply calleeLinked_syscall_rejection_preserves_caller
  apply beq_iff_eq.mp
  decide +kernel

theorem adv_launder_data_corrupt_ignore_rc_rejected :
    let sP := withCalleeLinkedCpi (mkSplTransferCallerState) qProgId qLaunderDataIgnoreRcEntry
    sysInvokeSignedC ixPtr infosPtr 4 0 0 sP = .err 1 sP := by
  apply calleeLinked_syscall_rejection_preserves_caller
  apply beq_iff_eq.mp
  decide +kernel

theorem adv_launder_nested_cpi_guard_fires_on_dirty_state :
    let sBase := mkSysTransferCallerState
    let inv := decodeCpiInvocation sBase.mem ixPtr infosPtr 3 0 0
      sBase.callerProgramId sBase.txDataAllocated sBase.callerSlotPrivileges
    let baseMem := marshalCpiCalleeMem qProgId sBase.mem inv
    let slots := cpiBaselineSlotsOf (cpiCalleeAccSpecs sBase.mem inv)
    let dirtyMem := memWriteU64 baseMem ((ACC_MEM_LO + 8 + 10336) + 72) 4000
    let buf := STACK_MEM_HI - 40
    let preMem := memWriteU64 dirtyMem buf (ACC_MEM_LO + 8 + 8)
    let dirtyPre : SvmState := {
      mem := preMem
      stackSp := buf
      callerProgramId := pubkeyToBytes qProgId
      cpiBaselineMem := some baseMem
      cpiBaselineSlots := slots }
    sysInvokeSignedC buf 0 0 0 0 dirtyPre = .err 1 dirtyPre := by
  apply sysInvokeSignedC_rejects_dirty_baseline
  · decide
  · decide
  · rfl
  · decide +kernel

/-! ### Case 5: Unlinked Callee Isolation (`R != Q` stays `.direct`) -/

def advBypassHandler : (UInt64 → UInt8) → CpiInvocation → UInt64 × (UInt64 → UInt8) :=
  fun m _ =>
    let m1 := memWriteU64 m (acc1Ptr + 88) 0xDEADBEEF
    let m2 := memWriteU64 m1 (acc1Ptr + 40) 0x12345678
    let m3 := memWriteU64 m2 (acc1Ptr + 72) 100
    (0, m3)

def mkUnlinkedRState : SvmState :=
  let mem : UInt64 → UInt8 := fun a =>
    let page := a >>> 8
    let off  := a &&& 0xFF
    if page == 0x2000000 then
      readInstructionPage rProgId metasPtr 1 0x200000080 0 0 off
    else if page == 0x2000001 then
      if off < 56 then readInfoByte acc1Ptr 8 0 1 off else 0
    else if page == 0x2000002 then
      if off < 16 then readMetaByte (acc1Ptr + 8) 1 0 off else 0
    else if page == 0x4000003 then
      if off < 88 then readAccSlotHdr accKey1 systemProgId 5000 8 0 1 0 off
      else if off >= 88 && off < 96 then readLeU64Byte 0xCAFEBABE (off - 88)
      else 0
    else 0
  let base : SvmState := { SvmState.empty with mem := mem, cpiHandler := advBypassHandler }
  withCalleeLinkedCpi base qProgId qSysTransferEntry

theorem unlinked_callee_R_stays_direct_mode :
    let sP := mkUnlinkedRState
    let inv := decodeCpiInvocation sP.mem ixPtr infosPtr 1 0 0
      sP.callerProgramId sP.txDataAllocated sP.callerSlotPrivileges
    cpiModeOf sP inv = .direct := rfl

theorem unlinked_callee_R_blocks_foreign_writes :
    let sP := mkUnlinkedRState
    (match sysInvokeSignedC ixPtr infosPtr 1 0 0 sP with
    | .ok 0 s' =>
      s'.readU64 (acc1Ptr + 88) == 0xCAFEBABE &&
      s'.readU64 (acc1Ptr + 40) == 0 &&
      s'.readU64 (acc1Ptr + 72) == 5000
    | _ => false) = true := rfl

/-! ### Case 6: Aliased Lamport Conservation (`cpiCommittedWritebackOk`) -/

def qMintOwnedLamportsEntry : SolanaM UInt64 := do
  let (qAcc, _qAlias, _ix, _progId) ← Input.parse2 ACC_MEM_LO
  AccountView.setLamports qAcc 6000
  return 0

def mkAliasedQOwnedState : SvmState :=
  let mem : UInt64 → UInt8 := fun a =>
    let page := a >>> 8
    let off  := a &&& 0xFF
    if page == 0x2000000 then
      readInstructionPage qProgId metasPtr 2 0x200000080 0 0 off
    else if page == 0x2000001 then
      if off < 56 then readInfoByte acc1Ptr 0 0 1 off
      else if off < 112 then readInfoByte acc1Ptr 0 0 1 (off - 56)
      else 0
    else if page == 0x2000002 then
      if off < 16 then readMetaByte (acc1Ptr + 8) 1 0 off
      else if off < 32 then readMetaByte (acc1Ptr + 8) 1 0 (off - 16)
      else 0
    else if page == 0x4000003 then
      readAccSlotHdr accKey1 qProgId 5000 0 0 1 0 off
    else 0
  { SvmState.empty with mem := mem, callerProgramId := pubkeyToBytes pProgId }

theorem aliased_lamports_dedup_sum_accurate :
    let sP := mkAliasedQOwnedState
    let inv := decodeCpiInvocation sP.mem ixPtr infosPtr 2 0 0
      sP.callerProgramId sP.txDataAllocated sP.callerSlotPrivileges
    cpiLamportsSumDedup sP.mem sP.mem inv sP.mem inv.infos = 5000 := rfl

theorem aliased_lamport_mint_rejected_by_committed_writeback :
    let sP := withCalleeLinkedCpi mkAliasedQOwnedState qProgId qMintOwnedLamportsEntry
    let inv := decodeCpiInvocation sP.mem ixPtr infosPtr 2 0 0
      sP.callerProgramId sP.txDataAllocated sP.callerSlotPrivileges
    let proposed := memWriteU64 sP.mem (acc1Ptr + 72) 6000
    cpiCommittedWritebackOk sP.mem proposed inv = false ∧
    sysInvokeSignedC ixPtr infosPtr 2 0 0 sP = .err 1 sP := by
  refine ⟨?_, ?_⟩
  · apply beq_iff_eq.mp
    decide +kernel
  · apply committed_writeback_rejection_preserves_caller
    decide +kernel

theorem committed_non_zero_foreign_owner_change_rejected :
    let sBase := mkSplTransferCallerState
    let inv := decodeCpiInvocation sBase.mem ixPtr infosPtr 4 0 0
      sBase.callerProgramId sBase.txDataAllocated sBase.callerSlotPrivileges
    let badOwnerMem := memWriteU64 sBase.mem (acc1Ptr + 40) 0x9999
    cpiCommittedWritebackOk sBase.mem badOwnerMem inv = false := rfl

end Examples.Issue59Regression
