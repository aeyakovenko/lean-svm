import LeanSVM.Verify.DslCreateRecordCore
import LeanSVM.Verify.CpiPolicyNested
import LeanSVM.Verify.SplTokenSpecs
import LeanSVM.Verify.CallLinked
import LeanSVM.Verify.Hygiene

/-!
# LeanSVM.Verify.DslCreateRecordCpi

What a successful `cpiExecAllocate` and `cpiExecAssign` did, for any signer group pointer, any
`space`, and any CPI handler satisfying `CpiPolicyNested` (`defaultCpiHandler` does). No CPI
postcondition is assumed: everything follows from `.ok` plus the account layout.
-/
set_option autoImplicit false

namespace LeanSVM.Verify.DslCreateRecord

open LeanSVM LeanSVM.Verify LeanSVM.Verify.SplTokenSpecs LeanSVM.Verify.SvmPeel

/-- An account header lies in the account region and does not wrap. -/
structure HeaderOk (a : AccountView) : Prop where
  lo : ACC_MEM_LO.toNat ≤ a.toNat
  noWrap : a.toNat + 88 < 2 ^ 64

/-- The caller-info record `writeAccountInfo` writes for `acc` at `infoPtr`. -/
def callerInfo (s : SvmState) (infoPtr : Ptr) (acc : AccountView) : CpiAccountInfo :=
  { infoPtr := infoPtr
    keyPtr := AccountView.keyPtr acc
    lamportsPtr := acc + ABI.accLamportsOffset
    dataLen := s.readU64 (acc + ABI.accDataLenOffset)
    dataPtr := AccountView.dataPtr acc
    ownerPtr := AccountView.ownerPtr acc
    isSigner := s.mem (acc + ABI.accIsSignerOffset) != 0
    isWritable := s.mem (acc + ABI.accIsWritableOffset) != 0 }

/-- Shared tail of the two executors: one meta, one info, the instruction header, the syscall. -/
def groupTail (sysProg pdaAcc : AccountView) (b dataLen : UInt64) (signersPtr : Ptr) :
    SolanaM Unit := do
  CPI.writeMeta (b + 40) pdaAcc 1 1
  CPI.writeAccountInfo (b + 56) pdaAcc
  CPI.writeInstruction b (AccountView.keyPtr sysProg) (b + 40) 1 (b + 112) dataLen
  let rc ← sysInvokeSignedC b (b + 56) 1 signersPtr 1
  SolanaM.require (rc == 0) rc

/-- The decoded invocation of `groupTail` in the state `u` just before the syscall. -/
def groupInv (u : SvmState) (b signersPtr : Ptr) : CpiInvocation :=
  decodeCpiInvocation u.mem b (b + 56) 1 signersPtr 1
    u.callerProgramId u.txDataAllocated u.callerSlotPrivileges u.slot
    u.epochStartTimestamp u.epoch u.leaderScheduleEpoch u.unixTimestamp
    u.rent u.callerSlots

/-- What the shared tail establishes: `u` is the state at the syscall, `prop` the handler's memory. -/
structure GroupCall (s0 sD s1 u : SvmState) (prop : Ptr → UInt8) (sysProg pdaAcc : AccountView)
    (b dataLen signersPtr : UInt64) : Prop where
  data : ∀ x, inSpanNat (b + 112) dataLen.toNat x → u.mem x = sD.mem x
  above : ∀ x, STACK_MEM_HI.toNat ≤ x.toNat → u.mem x = s0.mem x
  privileges : u.callerSlotPrivileges = s0.callerSlotPrivileges
  program : isSystemProgInv u.mem (groupInv u b signersPtr)
  progKey : (groupInv u b signersPtr).progKeyPtr = AccountView.keyPtr sysProg
  valid : cpiPrivilegesValid u.mem (groupInv u b signersPtr) = true
  dataPtr : (groupInv u b signersPtr).dataPtr = b + 112
  dataLen : (groupInv u b signersPtr).dataLen = dataLen
  infos : (groupInv u b signersPtr).infos = [callerInfo s0 (b + 56) pdaAcc]
  resolved : resolveDefaultCpiInfos u.mem (groupInv u b signersPtr) =
    some [callerInfo s0 (b + 56) pdaAcc]
  ok : s0.cpiHandler u.mem (groupInv u b signersPtr) = (0, prop)
  noRecord : cpiNoProgramRecord u.mem (groupInv u b signersPtr).callerSlots (AccountView.keyPtr pdaAcc)
  plain : s0.readU8 (pdaAcc + ABI.accIsExecutableOffset) = 0
  slots : s1.callerSlots = s0.callerSlots
  commit : ∀ a, s1.mem a =
    if cpiAddrWritable u.mem prop (groupInv u b signersPtr) a (cpiModeOf u (groupInv u b signersPtr))
    then prop a else u.mem a

private theorem GroupCall.accs {s0 sD s1 u : SvmState} {prop : Ptr → UInt8}
    {sysProg pdaAcc : AccountView} {b dataLen signersPtr : UInt64}
    (C : GroupCall s0 sD s1 u prop sysProg pdaAcc b dataLen signersPtr) :
    ∀ x, ACC_MEM_LO.toNat ≤ x.toNat → u.mem x = s0.mem x := fun x hx =>
  C.above x (Nat.le_trans (by decide) hx)

private theorem stack_above {s s' : SvmState} {p : Ptr} {n : Nat}
    (hHi : p.toNat + n ≤ STACK_MEM_HI.toNat) (hOut : ∀ x : UInt64, ¬ inSpanNat p n x → s'.mem x = s.mem x) :
    ∀ x : UInt64, STACK_MEM_HI.toNat ≤ x.toNat → s'.mem x = s.mem x := fun x hx =>
  hOut x fun h => by
    unfold inSpanNat at h
    omega

private theorem groupTail_ok {sysProg pdaAcc : AccountView}
    {b dataLen : UInt64} {signersPtr : Ptr} {s0 sD s1 : SvmState}
    (hDH : sD.cpiHandler = s0.cpiHandler)
    (hDC : sD.callerProgramId = s0.callerProgramId)
    (hDPriv : sD.callerSlotPrivileges = s0.callerSlotPrivileges)
    (hDSlots : sD.callerSlots = s0.callerSlots) (hOwn : OwnRecord s0 pdaAcc)
    (hDSp : sD.stackSp = b) (hBPos : 0 < b.toNat)
    (hBufHi : b.toNat + 112 + dataLen.toNat ≤ STACK_MEM_HI.toNat)
    (hSys : HeaderOk sysProg) (hSysId : accKey s0 sysProg = systemProgId) (hAcc : HeaderOk pdaAcc)
    (hDAbv : ∀ x : UInt64, STACK_MEM_HI.toNat ≤ x.toNat → sD.mem x = s0.mem x)
    (hOk : groupTail sysProg pdaAcc b dataLen signersPtr sD = .ok () s1) :
    s1.stackSp = b ∧ s1.cpiHandler = s0.cpiHandler ∧ s1.callerProgramId = s0.callerProgramId ∧
    ∃ (u : SvmState) (prop : Ptr → UInt8),
      GroupCall s0 sD s1 u prop sysProg pdaAcc b dataLen signersPtr := by
  obtain ⟨hSysLo, hSysNW⟩ := hSys
  obtain ⟨hAccLo, hAccNW⟩ := hAcc
  unfold groupTail at hOk
  obtain ⟨_, sM, hM, hOk⟩ := (bind_ok_iff ..).mp hOk
  obtain ⟨_, sI, hI, hOk⟩ := (bind_ok_iff ..).mp hOk
  obtain ⟨_, u, hIx, hOk⟩ := (bind_ok_iff ..).mp hOk
  obtain ⟨rc, s1', hRun, hReq⟩ := (bind_ok_iff ..).mp hOk
  obtain ⟨hRc, hEq⟩ := require_ok_elim hReq
  subst hEq
  obtain rfl : rc = 0 := beq_iff_eq.mp hRc
  have hStackLt : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
  have hStackLt64 : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
  have h40 := ptr_add (b := b) 40 40 (by omega)
  have h56 := ptr_add (b := b) 56 56 (by omega)
  have h112 := ptr_add (b := b) 112 112 (by omega)
  obtain ⟨mSp, mH, mC, -, mKey, -, -, mF⟩ := writeMeta_ok_spec _ _ _ _ _ _ (by omega) hM
  obtain ⟨iSp, iH, iC, -, i0, i8, i16, i24, i32, i48, i49, iF⟩ :=
    writeAccountInfo_ok_spec _ _ _ _ (by omega) hI
  obtain ⟨xSp, xH, xC, -, x0, x8, x16, x24, x32, xF⟩ :=
    writeInstruction_ok_spec _ _ _ _ _ _ _ _ (by omega) hIx
  have hAbvM : ∀ x, STACK_MEM_HI.toNat ≤ x.toNat → sM.mem x = s0.mem x := fun x hx =>
    (mF x fun h => by
      unfold inSpanNat at h
      omega).trans (hDAbv x hx)
  have hAbv : ∀ x, STACK_MEM_HI.toNat ≤ x.toNat → u.mem x = s0.mem x := fun x hx =>
    (xF x fun h => by
      unfold inSpanNat at h
      omega).trans ((iF x fun h => by
        unfold inSpanNat at h
        omega).trans (hAbvM x hx))
  have hPlain : s0.readU8 (pdaAcc + ABI.accIsExecutableOffset) = 0 := by
    have three : (pdaAcc + ABI.accIsExecutableOffset).toNat = pdaAcc.toNat + 3 :=
      u64_add_ofNat_toNat_noWrap (k := 3) (by omega)
    have zero := (writeMeta_ok hM).1.resolve_left (by decide)
    change s0.mem _ = 0
    rw [← hDAbv _ (by omega)]
    exact zero
  have hNoRecord : cpiNoProgramRecord u.mem s0.callerSlots (AccountView.keyPtr pdaAcc) :=
    hOwn.noProgramRecord hPlain
      (keyBytes_of_above hAccLo hAccNW fun x hx => hAbv x (by omega))
  have hSlots : u.callerSlots = s0.callerSlots :=
    (writeInstruction_callerSlots hIx).trans ((writeAccountInfo_callerSlots hI).trans
      ((writeMeta_callerSlots hM).trans hDSlots))
  have hRec : cpiNoProgramRecord u.mem (groupInv u b signersPtr).callerSlots (AccountView.keyPtr pdaAcc) := by
    change cpiNoProgramRecord u.mem u.callerSlots _
    rw [hSlots]
    exact hNoRecord
  have hAfter : s1.callerSlots = s0.callerSlots :=
    (CallLinked.lens_of_step (call := ⟨b, b + 56, 1, signersPtr, 1⟩) hRun).trans hSlots
  have hRS := accHeader_eq_of_above hAccLo hAccNW (fun x hx => hAbvM x (by omega))
  have hInfo0 := decodeOneInfo_eq (sPrep := u) (sInfo := sI) (s0 := s0) (ptr := b + 56) (acc := pdaAcc)
    (by omega)
    (fun x hx => xF x fun h => by
      unfold inSpanNat at hx h
      omega)
    i0 i8 (i16.trans hRS.1) i24 i32 (i48.trans hRS.2.1) (i49.trans hRS.2.2)
  have hData : ∀ x, inSpanNat (b + 112) dataLen.toNat x → u.mem x = sD.mem x := fun x hx =>
    (xF x fun h => by
      unfold inSpanNat at hx h
      omega).trans ((iF x fun h => by
        unfold inSpanNat at hx h
        omega).trans (mF x fun h => by
          unfold inSpanNat at hx h
          omega))
  obtain ⟨_, _, hValid, prop, hCall, hSp1, hHand1, hCaller1, _, hMem1, _, _⟩ :=
    sysInvokeSignedC_ok0_elim b (b + 56) 1 signersPtr 1 u s1 hRun
  have hUH : u.cpiHandler = s0.cpiHandler := xH.trans (iH.trans (mH.trans hDH))
  have hUC : u.callerProgramId = s0.callerProgramId := xC.trans (iC.trans (mC.trans hDC))
  have hUPriv : u.callerSlotPrivileges = s0.callerSlotPrivileges := by
    rw [writeInstruction_callerSlotPrivileges hIx, writeAccountInfo_callerSlotPrivileges hI,
      writeMeta_callerSlotPrivileges hM, hDPriv]
  have hProg : (groupInv u b signersPtr).progKeyPtr = AccountView.keyPtr sysProg := x0
  have hMPtr : (groupInv u b signersPtr).metasPtr = b + 40 := x8
  have hMLen : (groupInv u b signersPtr).metasLen = 1 := x16
  have hInfos : (groupInv u b signersPtr).infos = [callerInfo s0 (b + 56) pdaAcc] := by
    change decodeCpiInfos u.mem (b + 56) 1 = _
    unfold decodeCpiInfos
    rw [hInfo0]
    rfl
  have hMNe : (groupInv u b signersPtr).metasPtr ≠ 0 := by
    rw [hMPtr]
    intro h0
    have h1 := congrArg UInt64.toNat h0
    have h2 : (0 : UInt64).toNat = 0 := rfl
    omega
  have hMeta : memReadU64 u.mem (groupInv u b signersPtr).metasPtr = AccountView.keyPtr pdaAcc := by
    rw [hMPtr, memReadU64_eq_readU64]
    refine (readU64_eq_of_memEqRange (s1 := u) (s2 := sM) (by omega) fun x hx => ?_).trans mKey
    unfold inSpan at hx
    have h8 : (8 : UInt64).toNat = 8 := rfl
    exact (xF x fun h => by
      unfold inSpanNat at h
      omega).trans (iF x fun h => by
        unfold inSpanNat at h
        omega)
  have hRes := resolveDefaultCpiInfos_metas1 u.mem (groupInv u b signersPtr)
    (callerInfo s0 (b + 56) pdaAcc) [] hInfos hMLen hMNe (by
      rw [hMeta]
      exact memEq32_self u.mem (AccountView.keyPtr pdaAcc)) (by
      rw [hMeta]
      exact hRec)
  have hProgSys : isSystemProgInv u.mem (groupInv u b signersPtr) := by
    rw [isSystemProgInv_iff_readPubkey u, hProg]
    exact (key_eq_abv sysProg hSysLo hSysNW fun x hx => hAbv x (by omega)).trans hSysId
  have hDef : s0.cpiHandler u.mem (groupInv u b signersPtr) = (0, prop) := by
    change u.cpiHandler u.mem (groupInv u b signersPtr) = (0, prop) at hCall
    rwa [hUH] at hCall
  exact ⟨hSp1.trans (xSp.trans (iSp.trans (mSp.trans hDSp))), hHand1.trans hUH, hCaller1.trans hUC,
    u, prop, hData, hAbv, hUPriv, hProgSys, hProg, hValid, x24, x32, hInfos, hRes, hDef, hRec, hPlain, hAfter, hMem1⟩

/-- Everything a call site needs from a successful `cpiExecAllocate`. -/
structure AllocatePost (s0 s1 : SvmState) (pdaAcc : AccountView) (space : UInt64) : Prop where
  stack : s1.stackSp = s0.stackSp - 128
  handler : s1.cpiHandler = s0.cpiHandler
  caller : s1.callerProgramId = s0.callerProgramId
  wasEmpty : s0.readU64 (pdaAcc + ABI.accDataLenOffset) = 0
  plain : s0.readU8 (pdaAcc + ABI.accIsExecutableOffset) = 0
  slots : s1.callerSlots = s0.callerSlots
  wasSystem : accOwner s0 pdaAcc = systemProgId
  writable : accCallerWritable s0 pdaAcc = true
  spaceLe : space ≤ MAX_PERMITTED_DATA_INCREASE
  length : s1.readU64 (pdaAcc + ABI.accDataLenOffset) = space
  zeroed : ∀ x, inSpanNat (AccountView.dataPtr pdaAcc) space.toNat x → s1.mem x = 0
  frame : ∀ x : Ptr, STACK_MEM_HI.toNat ≤ x.toNat → ¬ inSpan (pdaAcc + ABI.accDataLenOffset) 8 x →
    ¬ inSpanNat (AccountView.dataPtr pdaAcc) space.toNat x → s1.mem x = s0.mem x

private theorem allocate_proposal {mem prop : Ptr → UInt8} {inv : CpiInvocation} {info : CpiAccountInfo}
    {space : UInt64} (hProg : isSystemProgInv mem inv) (hLen : inv.dataLen = 12)
    (hOp : memReadU32 mem inv.dataPtr = 8) (hSpace : memReadU64 mem (inv.dataPtr + 4) = space)
    (hRes : resolveDefaultCpiInfos mem inv = some [info])
    (hOk : defaultCpiHandler mem inv = (0, prop)) :
    space ≤ MAX_PERMITTED_DATA_INCREASE ∧ prop = memZeroBytes (memWriteU64 (memWriteU64 mem (info.infoPtr + 16) space)
      (info.lamportsPtr + 8) space) info.dataPtr space.toNat := by
  have hSys : ((memReadU64 mem inv.progKeyPtr ||| memReadU64 mem (inv.progKeyPtr + 8) |||
      memReadU64 mem (inv.progKeyPtr + 16) ||| memReadU64 mem (inv.progKeyPtr + 24)) == 0) = true := hProg
  unfold defaultCpiHandler at hOk
  simp only [hSys, hLen, hOp, hRes, hSpace, Bool.false_eq_true, ↓reduceIte,
    show ¬ ((12 : UInt64) < 4) by decide, show ¬ ((12 : UInt64) < 12) by decide,
    show ((8 : UInt32) == 2) = false by decide, show ((8 : UInt32) == 8) = true by decide] at hOk
  split at hOk
  · cases hOk
  · rename_i hGuard
    simp only [Bool.or_eq_true, not_or, decide_eq_true_eq] at hGuard
    cases hOk
    exact ⟨UInt64.not_lt.mp hGuard.1.1.2, rfl⟩

/-- A successful `cpiExecAllocate` set the data length, zeroed exactly `space` bytes, and changed
    no other byte above the stack. It requires a CPI handler that satisfies `CpiPolicyNested`, 128 bytes
    of stack room, the account layout, that any program recorded under `pdaAcc`'s key is `pdaAcc`, that slot `sysProg` holds the System program, and that the slot's
    reserved growth room does not wrap the address space. It says nothing about the signer seeds. -/
theorem cpiExecAllocate_ok {progId : Pubkey} {hCpi : VerifyCpiHandler}
    (hPol : CpiPolicyNested progId hCpi) {sysProg pdaAcc : AccountView} {space : UInt64}
    {signersPtr : Ptr} {s0 s1 : SvmState} (hHand : s0.cpiHandler = hCpi)
    (hSpLo : 128 < s0.stackSp.toNat) (hSpHi : s0.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hSys : HeaderOk sysProg) (hSysId : accKey s0 sysProg = systemProgId) (hAcc : HeaderOk pdaAcc)
    (hOwn : OwnRecord s0 pdaAcc)
    (hAccNW : pdaAcc.toNat + 88 + MAX_PERMITTED_DATA_INCREASE.toNat < 2 ^ 64)
    (hOk : cpiExecAllocate sysProg pdaAcc space signersPtr s0 = .ok () s1) :
    AllocatePost s0 s1 pdaAcc space := by
  have hDef : cpiExecAllocate sysProg pdaAcc space signersPtr =
      (do
        let buf ← stackAlloc 128
        storeU32 (buf + 112) 0 8
        storeU64 (buf + 112) 4 space
        groupTail sysProg pdaAcc buf 12 signersPtr) := rfl
  rw [hDef] at hOk
  obtain ⟨b, sA, hAlloc, hOk⟩ := (bind_ok_iff ..).mp hOk
  have h128 : (128 : UInt64).toNat = 128 := rfl
  have h12 : (12 : UInt64).toNat = 12 := rfl
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have h4 : (4 : UInt64).toNat = 4 := rfl
  have hStackLt : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
  have hStackLt64 : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
  obtain ⟨hBufEq, hBufHi, hsA⟩ := SplTokenSpecs.stackAlloc_ok (n := 128) (by decide) (by omega) hAlloc
  obtain ⟨_, sD0, hD0, hOk⟩ := (bind_ok_iff ..).mp hOk
  obtain ⟨_, sD1, hD1, hTail⟩ := (bind_ok_iff ..).mp hOk
  have hsD0 := storeU32_ok_elim hD0
  have hsD1 := storeU64_ok_elim hD1
  have h112 := ptr_add (b := b) 112 112 (by omega)
  have h116 : (b + 112 + 4).toNat = b.toNat + 116 := by
    rw [ptr_add 4 4 (by omega), h112]
  have h56 := ptr_add (b := b) 56 56 (by omega)
  have h72 : (b + 56 + 16).toNat = b.toNat + 72 := by
    rw [ptr_add 16 16 (by omega), h56]
  have hWD : ∀ x, ¬ inSpanNat (b + 112) 12 x → sD1.mem x = s0.mem x := fun x hx => by
    unfold inSpanNat at hx
    rw [hsD1, hsD0, hsA, u64_add_0,
      mem_writeU64_outside_span _ _ x _ (by omega) (fun h => by
        unfold inSpan at h
        omega),
      mem_writeU32_outside _ _ x _ (by omega) (fun h => by
        unfold inSpan at h
        omega)]
  have hDSt : sD1.cpiHandler = s0.cpiHandler ∧ sD1.callerProgramId = s0.callerProgramId ∧
      sD1.callerSlotPrivileges = s0.callerSlotPrivileges ∧ sD1.stackSp = b ∧
      sD1.callerSlots = s0.callerSlots := by
    rw [hsD1, hsD0, hsA]
    exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨hSp1, hH1, hC1, u, prop, C⟩ := groupTail_ok hDSt.1 hDSt.2.1 hDSt.2.2.1 hDSt.2.2.2.2 hOwn hDSt.2.2.2.1
    (by omega) (by omega) hSys hSysId hAcc (stack_above (by omega) hWD) hTail
  obtain ⟨hSysLo, hSysNW⟩ := hSys
  obtain ⟨hAccLo, hAcc88⟩ := hAcc
  have hOp : memReadU32 u.mem (groupInv u b signersPtr).dataPtr = 8 := by
    rw [C.dataPtr]
    change u.readU32 _ = 8
    rw [readU32_eq_of_memEqRange (s1 := u) (s2 := sD0) (by omega) (fun x hx => by
        unfold inSpan at hx
        rw [C.data x ⟨by omega, by omega⟩, hsD1,
          mem_writeU64_outside_span _ _ x _ (by omega) (fun h => by
            unfold inSpan at h
            omega)]),
      hsD0, u64_add_0, readU32_writeU32_same]
  have hSpace : memReadU64 u.mem ((groupInv u b signersPtr).dataPtr + 4) = space := by
    rw [C.dataPtr, memReadU64_eq_readU64,
      readU64_eq_of_memEqRange (s1 := u) (s2 := sD1) (by omega) (fun x hx => C.data x (by
        unfold inSpan at hx
        exact ⟨by omega, by omega⟩)),
      hsD1, SvmState.readU64_writeU64_same]
  have hLam8 : pdaAcc + ABI.accLamportsOffset + 8 = pdaAcc + ABI.accDataLenOffset := by
    rw [u64_add_assoc]
    rfl
  have hAccD := dataPtr_toNat_of_lt (a := pdaAcc) (by omega)
  have h80 := ptr_add (b := pdaAcc) ABI.accDataLenOffset 80 (by omega)
  have hDef : defaultCpiHandler u.mem (groupInv u b signersPtr) = (0, prop) := by
    have hCall := C.ok
    rw [hHand] at hCall
    exact (hPol.1 _ _ (Or.inl ⟨C.program, by simp [hOp, modelledSystemOps]⟩)).symm.trans hCall
  obtain ⟨hSpLe, hProp⟩ := allocate_proposal C.program C.dataLen hOp hSpace C.resolved hDef
  have hSpN := UInt64.le_iff_toNat_le.mp hSpLe
  obtain ⟨hS0, hW0, hLen0, hOwn0, _, _, hZero, hFr⟩ :=
    defaultCpiHandler_systemAllocate_frame_ok u.mem prop _ _ [] C.program
      (by
        rw [C.dataLen]
        decide) hOp C.resolved
      (by
        dsimp only [callerInfo]
        omega)
      (by
        dsimp only [callerInfo]
        rw [hLam8]
        omega)
      (by
        dsimp only [callerInfo]
        rw [hSpace]
        omega) hDef
  rw [hSpace] at hZero hFr
  dsimp only [callerInfo] at hProp hLen0 hOwn0 hZero hFr
  rw [hLam8] at hProp hFr
  have hInfo16 : memReadU64 prop (b + 56 + 16) = space := by
    rw [hProp]
    exact (memReadU64_eq_of_span (by omega) fun x hx => by
      unfold inSpan at hx
      exact (memZeroBytes_outside _ _ x _ (by omega) (fun h => by
        unfold inSpanNat at h
        omega)).trans (memWriteU64_outside _ _ x _ (by omega) (fun h => by
          unfold inSpan at h
          omega))).trans (memReadU64_writeU64_same u.mem (b + 56 + 16) space)
  have hDL : memReadU64 prop (pdaAcc + ABI.accDataLenOffset) = space := by
    rw [hProp]
    exact (memReadU64_eq_of_span (by omega) fun x hx => by
      unfold inSpan at hx
      exact memZeroBytes_outside _ _ x _ (by omega) (fun h => by
        unfold inSpanNat at h
        omega)).trans (memReadU64_writeU64_same _ (pdaAcc + ABI.accDataLenOffset) space)
  have hOwnSys : memEq32 u.mem (AccountView.ownerPtr pdaAcc)
      (groupInv u b signersPtr).progKeyPtr = true := by
    rw [memEq32_iff_readPubkey u, C.progKey]
    exact ((memIsZero32_iff_readPubkey u _).mp hOwn0).trans
      ((key_eq_abv sysProg hSysLo hSysNW C.accs).trans hSysId).symm
  have hMetaW := cpiMetaAllowsWrite_of_calleeWritable u.mem _ 0 _ hW0
  have hActive := mem_cpiActiveInfos_of_writable_head u.mem _ _ [] C.infos C.valid hMetaW C.noRecord
  have hWr : (cpiCallerPrivileges s0.callerSlotPrivileges u.mem
      (callerInfo s0 (b + 56) pdaAcc)).2 = true := by
    have h := writable_nz_of_cpi hW0
    change (cpiCallerPrivileges u.callerSlotPrivileges u.mem _).2 = true at h
    rwa [C.privileges] at h
  refine ⟨hSp1.trans hBufEq, hH1, hC1, hLen0, C.plain, C.slots,
    (owner_eq_abv pdaAcc hAccLo hAcc88 C.accs).symm.trans ((memIsZero32_iff_readPubkey u _).mp hOwn0),
    accCallerWritable_of_cpi rfl hAccLo (by omega) C.accs hWr, hSpLe, ?_, ?_, ?_⟩
  · refine (readU64_eq_of_memEqRange (s1 := s1) (s2 := { SvmState.empty with mem := prop })
      (by omega) fun x hx => ?_).trans hDL
    rw [C.commit x]
    unfold inSpan at hx
    have hIn : x - (pdaAcc + ABI.accLamportsOffset + 8) < 8 := by
      rw [hLam8]
      refine UInt64.lt_iff_toNat_lt.mpr ?_
      rw [u64_sub_toNat_noWrap (by omega)]
      omega
    have hNW : (pdaAcc + ABI.accLamportsOffset).toNat + 16 ≤ 2 ^ 64 := by
      have h72 : (ABI.accLamportsOffset : UInt64).toNat = 72 := rfl
      rw [u64_add_toNat_noWrap (by omega), h72]
      omega
    have hOrig : memReadU64 u.mem (pdaAcc + ABI.accLamportsOffset + 8) =
        s0.readU64 (pdaAcc + ABI.accDataLenOffset) := by
      rw [hLam8, memReadU64_eq_readU64]
      have h80 : (ABI.accDataLenOffset : UInt64).toNat = 80 := rfl
      have hAt : (pdaAcc + ABI.accDataLenOffset).toNat = pdaAcc.toNat + 80 := by
        rw [u64_add_toNat_noWrap (by omega), h80]
      refine readU64_eq_of_memEqRange (s1 := u) (s2 := s0) (by omega) fun y hy => C.accs y ?_
      unfold inSpan at hy
      omega
    exact cpiCommit_dataLen_byte u.mem prop (groupInv u b signersPtr) (callerInfo s0 (b + 56) pdaAcc) x _ hActive
      hMetaW (.inl hOwnSys) hNW hOrig (by dsimp only [callerInfo]; rw [hLam8]; exact hDL.trans hInfo16.symm) hIn
  · intro x hx
    rw [C.commit x]
    have hIn : x - AccountView.dataPtr pdaAcc < space := by
      unfold inSpanNat at hx
      refine UInt64.lt_iff_toNat_lt.mpr ?_
      rw [u64_sub_toNat_noWrap (by omega)]
      omega
    rw [cpiAddrWritable_mono_mode _ _ _ _ _ (cpiAddrWritable_of_owned_alloc_data u.mem prop _ _ space x
      hActive hMetaW hOwnSys hLen0 hInfo16 hSpLe hIn)]
    exact hZero x hx
  · intro x hx hNotLen hNotData
    rw [C.commit x]
    split
    · refine (hFr x ?_).trans (C.above x hx)
      rintro (h | h | h)
      · unfold inSpan at h
        omega
      · exact hNotLen h
      · exact hNotData h
    · exact C.above x hx

/-- Everything a call site needs from a successful `cpiExecAssign`. -/
structure AssignPost (s0 s1 : SvmState) (pdaAcc : AccountView) (newOwner : Ptr) : Prop where
  stack : s1.stackSp = s0.stackSp - 152
  handler : s1.cpiHandler = s0.cpiHandler
  caller : s1.callerProgramId = s0.callerProgramId
  owner : accOwner s1 pdaAcc = readPubkey s0 newOwner
  slots : s1.callerSlots = s0.callerSlots
  frame : ∀ x : Ptr, STACK_MEM_HI.toNat ≤ x.toNat → ¬ inSpanNat (AccountView.ownerPtr pdaAcc) 32 x →
    s1.mem x = s0.mem x

private theorem assign_proposal {mem prop : Ptr → UInt8} {inv : CpiInvocation} {info : CpiAccountInfo}
    (hProg : isSystemProgInv mem inv) (hLen : inv.dataLen = 36)
    (hOp : memReadU32 mem inv.dataPtr = 1)
    (hRes : resolveDefaultCpiInfos mem inv = some [info])
    (hOk : defaultCpiHandler mem inv = (0, prop)) :
    prop = if memEq32 mem info.ownerPtr (inv.dataPtr + 4) then mem
      else memCopyBytes mem info.ownerPtr (inv.dataPtr + 4) 32 := by
  have hSys : ((memReadU64 mem inv.progKeyPtr ||| memReadU64 mem (inv.progKeyPtr + 8) |||
      memReadU64 mem (inv.progKeyPtr + 16) ||| memReadU64 mem (inv.progKeyPtr + 24)) == 0) = true := hProg
  unfold defaultCpiHandler at hOk
  simp only [hSys, hLen, hOp, hRes, Bool.false_eq_true, ↓reduceIte,
    show ¬ ((36 : UInt64) < 4) by decide, show ¬ ((36 : UInt64) < 36) by decide,
    show ((1 : UInt32) == 2) = false by decide, show ((1 : UInt32) == 8) = false by decide,
    show ((1 : UInt32) == 1) = true by decide] at hOk
  split at hOk
  · rename_i hSame
    cases hOk
    simp [hSame]
  · rename_i hSame
    split at hOk
    · cases hOk
    · cases hOk
      simp [hSame]

/-- A successful `cpiExecAssign` set the owner to the 32 bytes at `newOwner` and changed no other
    byte above the stack. This includes the runtime's no-op case, where the owner already matched.
    It asks that any program recorded under `pdaAcc`'s key is `pdaAcc`, which holds in every transaction. -/
theorem cpiExecAssign_ok {progId : Pubkey} {hCpi : VerifyCpiHandler}
    (hPol : CpiPolicyNested progId hCpi) {sysProg pdaAcc : AccountView} {newOwner : Ptr}
    {signersPtr : Ptr} {s0 s1 : SvmState} (hHand : s0.cpiHandler = hCpi)
    (hSpLo : 152 < s0.stackSp.toNat) (hSpHi : s0.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hSys : HeaderOk sysProg) (hSysId : accKey s0 sysProg = systemProgId) (hAcc : HeaderOk pdaAcc)
    (hOwn : OwnRecord s0 pdaAcc)
    (hNewLo : ACC_MEM_LO.toNat ≤ newOwner.toNat) (hNewNW : newOwner.toNat + 32 < 2 ^ 64)
    (hOk : cpiExecAssign sysProg pdaAcc newOwner signersPtr s0 = .ok () s1) :
    AssignPost s0 s1 pdaAcc newOwner := by
  have hDef : cpiExecAssign sysProg pdaAcc newOwner signersPtr =
      (do
        let buf ← stackAlloc 152
        storeU32 (buf + 112) 0 1
        pubkeyCopy (buf + 112 + 4) newOwner
        groupTail sysProg pdaAcc buf 36 signersPtr) := rfl
  rw [hDef] at hOk
  obtain ⟨b, sA, hAlloc, hOk⟩ := (bind_ok_iff ..).mp hOk
  have h152 : (152 : UInt64).toNat = 152 := rfl
  have h36 : (36 : UInt64).toNat = 36 := rfl
  have h32 : (32 : UInt64).toNat = 32 := rfl
  have h4 : (4 : UInt64).toNat = 4 := rfl
  have hStackLt : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
  have hStackLt64 : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
  obtain ⟨hBufEq, hBufHi, hsA⟩ := SplTokenSpecs.stackAlloc_ok (n := 152) (by decide) (by omega) hAlloc
  obtain ⟨_, sD0, hD0, hOk⟩ := (bind_ok_iff ..).mp hOk
  obtain ⟨_, sD1, hD1, hTail⟩ := (bind_ok_iff ..).mp hOk
  have hsD0 := storeU32_ok_elim hD0
  have h112 := ptr_add (b := b) 112 112 (by omega)
  have h116 : (b + 112 + 4).toNat = b.toNat + 116 := by
    rw [ptr_add 4 4 (by omega), h112]
  have hsD1 := (pubkeyCopy_ok_iff (b + 112 + 4) newOwner sD0 sD1
    (Or.inl (by omega)) (by omega) (by omega)).mp hD1
  have hD0Abv : ∀ x, ¬ inSpanNat (b + 112) 4 x → sD0.mem x = s0.mem x := fun x hx => by
    unfold inSpanNat at hx
    rw [hsD0, hsA, u64_add_0, mem_writeU32_outside _ _ x _ (by omega) (fun h => by
      unfold inSpan at h
      omega)]
  have hWD : ∀ x, ¬ inSpanNat (b + 112) 36 x → sD1.mem x = s0.mem x := fun x hx => by
    unfold inSpanNat at hx
    rw [hsD1, mem_writePubkey_outside_span _ _ x _ (by omega) (fun h => by
      unfold inSpan at h
      omega)]
    exact hD0Abv x (fun h => by
      unfold inSpanNat at h
      omega)
  have hDSt : sD1.cpiHandler = s0.cpiHandler ∧ sD1.callerProgramId = s0.callerProgramId ∧
      sD1.callerSlotPrivileges = s0.callerSlotPrivileges ∧ sD1.stackSp = b ∧
      sD1.callerSlots = s0.callerSlots := by
    rw [hsD1, hsD0, hsA]
    exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨hSp1, hH1, hC1, u, prop, C⟩ := groupTail_ok hDSt.1 hDSt.2.1 hDSt.2.2.1 hDSt.2.2.2.2 hOwn hDSt.2.2.2.1
    (by omega) (by omega) hSys hSysId hAcc (stack_above (by omega) hWD) hTail
  obtain ⟨hSysLo, hSysNW⟩ := hSys
  obtain ⟨hAccLo, hAcc88⟩ := hAcc
  have hOwnN := ownerPtr_toNat_of_lt (a := pdaAcc) (by omega)
  have hOp : memReadU32 u.mem (groupInv u b signersPtr).dataPtr = 1 := by
    rw [C.dataPtr]
    change u.readU32 _ = 1
    rw [readU32_eq_of_memEqRange (s1 := u) (s2 := sD0) (by omega) (fun x hx => by
        unfold inSpan at hx
        rw [C.data x ⟨by omega, by omega⟩, hsD1,
          mem_writePubkey_outside_span _ _ x _ (by omega) (fun h => by
            unfold inSpan at h
            omega)]),
      hsD0, u64_add_0, readU32_writeU32_same]
  have hNew : readPubkey u (b + 112 + 4) = readPubkey s0 newOwner := by
    rw [readPubkey_eq_of_memEqRange (s1 := u) (s2 := sD1) (by omega) (fun x hx => C.data x (by
        unfold inSpan at hx
        exact ⟨by omega, by omega⟩)),
      hsD1, readPubkey_writePubkey_same _ _ _ (by omega)]
    exact readPubkey_eq_of_memEqRange (by omega) (fun x hx => hD0Abv x (fun h => by
      unfold inSpan at hx
      unfold inSpanNat at h
      omega))
  have hOwnU : readPubkey u (AccountView.ownerPtr pdaAcc) = accOwner s0 pdaAcc :=
    owner_eq_abv pdaAcc hAccLo hAcc88 C.accs
  have hDef : defaultCpiHandler u.mem (groupInv u b signersPtr) = (0, prop) := by
    have hCall := C.ok
    rw [hHand] at hCall
    exact (hPol.1 _ _ (Or.inl ⟨C.program, by simp [hOp, modelledSystemOps]⟩)).symm.trans hCall
  have hProp := assign_proposal C.program C.dataLen hOp C.resolved hDef
  dsimp only [callerInfo] at hProp
  rw [C.dataPtr] at hProp
  cases hSame : memEq32 u.mem (AccountView.ownerPtr pdaAcc) (b + 112 + 4) with
  | true =>
    have hPropU : prop = u.mem := by simpa only [hSame, ↓reduceIte] using hProp
    have hMem : ∀ x, STACK_MEM_HI.toNat ≤ x.toNat → s1.mem x = s0.mem x := fun x hx => by
      rw [C.commit x, hPropU, ite_self]
      exact C.above x hx
    refine ⟨hSp1.trans hBufEq, hH1, hC1, ?_, C.slots, fun x hx _ => hMem x hx⟩
    refine (owner_eq_abv pdaAcc hAccLo hAcc88 fun x hx => hMem x (by omega)).trans ?_
    rw [← hOwnU, ← hNew]
    exact (memEq32_iff_readPubkey u _ _).mp hSame
  | false =>
    have hPropC : prop = memCopyBytes u.mem (AccountView.ownerPtr pdaAcc) (b + 112 + 4) 32 := by
      simpa only [hSame, Bool.false_eq_true, ↓reduceIte] using hProp
    rcases defaultCpiHandler_systemAssign_exact_ok u.mem prop _ _ [] C.program
        (by
          rw [C.dataLen]
          decide) hOp C.resolved hDef with ⟨hSame', _⟩ | ⟨_, hW0, hOwn0, _, hFr⟩
    · rw [C.dataPtr] at hSame'
      exact absurd (hSame'.symm.trans hSame) (by decide)
    have hOwnSys : memEq32 u.mem (AccountView.ownerPtr pdaAcc)
        (groupInv u b signersPtr).progKeyPtr = true := by
      rw [memEq32_iff_readPubkey u, C.progKey]
      exact ((memIsZero32_iff_readPubkey u _).mp hOwn0).trans
        ((key_eq_abv sysProg hSysLo hSysNW C.accs).trans hSysId).symm
    have hMetaW := cpiMetaAllowsWrite_of_calleeWritable u.mem _ 0 _ hW0
    have hActive := mem_cpiActiveInfos_of_writable_head u.mem _ _ [] C.infos C.valid hMetaW C.noRecord
    refine ⟨hSp1.trans hBufEq, hH1, hC1, ?_, C.slots, fun x hx hNot => ?_⟩
    · refine (readPubkey_eq_of_32bytes (s1 := s1) (s2 := u) (by omega) (by omega)
        fun i hi => ?_).trans hNew
      have hAi := u64_add_ofNat_toNat_noWrap (a := AccountView.ownerPtr pdaAcc) (k := i) (by omega)
      have hMod : (UInt64.ofNat i).toNat = i := by
        rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
      have hDiff : AccountView.ownerPtr pdaAcc + UInt64.ofNat i - AccountView.ownerPtr pdaAcc =
          UInt64.ofNat i := by
        apply UInt64.toNat_inj.mp
        rw [u64_sub_toNat_noWrap (by omega), hAi, hMod]
        omega
      have hIn : AccountView.ownerPtr pdaAcc + UInt64.ofNat i - AccountView.ownerPtr pdaAcc < 32 := by
        rw [hDiff]
        refine UInt64.lt_iff_toNat_lt.mpr ?_
        omega
      rw [C.commit _, cpiAddrWritable_mono_mode _ _ _ _ _ (cpiAddrWritable_of_owned_owner u.mem prop _ _ _
        hActive hMetaW hOwnSys hIn), hPropC]
      unfold memCopyBytes
      rw [hDiff]
      simp only [hMod, hi, ↓reduceIte]
    · rw [C.commit x]
      split
      · exact (hFr (by
          dsimp only [callerInfo]
          omega) x hNot).trans (C.above x hx)
      · exact C.above x hx

end LeanSVM.Verify.DslCreateRecord

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.DslCreateRecord."
