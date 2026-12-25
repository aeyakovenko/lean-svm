import LeanSVM.Compiler.StrictElfDischargeCallee
import LeanSVM.Svm.ChainWitnessTest
import LeanSVM.Verify.Hygiene

/-!
# LeanSVM.Svm.ChainTest (`lean-svm#172`)

CPI-callee entry witnesses. Every witness is a CPI that names the callee and passes the
runtime's privilege check.

* `signerGate` is a three-instruction hand-assembled ELF that returns `0` exactly when its first
  account is a signer. It isolates privilege inheritance: the same caller, holding the signer
  privilege, is accepted when its `AccountMeta` passes it on and rejected when it does not.
* `witness_readInput_chainRefinesWithCallee` obtains both entries of the input-reading ELF of
  `ChainWitnessTest` from one `FullCursorReplayCertificate`, with an accepted CPI (no accounts)
  and a rejected CPI (one account).
-/

set_option autoImplicit false

namespace LeanSVM.Svm.ChainTest

open LeanSVM LeanSVM.SBPF LeanSVM.SBPF.RawDecoder LeanSVM.SBPF.AssembleBridge
open LeanSVM.Compiler LeanSVM.Compiler.ProgramMachine LeanSVM.Compiler.ProgramRefinement
open LeanSVM.Compiler.LowerObservation LeanSVM.Compiler.EntrypointSemantics
open LeanSVM.Compiler.ExecutionContract LeanSVM.Compiler.StrictElfDischargeCursor
open LeanSVM.Compiler.StrictElfDischargeCallee LeanSVM.Compiler.RuntimeHostSafety
open LeanSVM.Compiler.HostSafeCert LeanSVM.Verify LeanSVM.Svm LeanSVM.Svm.ChainWitnessTest
open LeanSVM.SBPF.AssembleSound LeanSVM.Compiler.LowerSemantics

/-! ## 1. Signer-gate test ELF -/

/-- Source program: succeed iff the first account's `is_signer` byte (`input + 9`) is `1`. -/
def signerGate (input : Ptr) : SolanaM Unit := fun s =>
  if s.readU8 (input + 9) = 1 then .ok () s
  else .err ((s.readU8 (input + 9)).toUInt64 ^^^ 1) s

/-- `ldxb r0, [r1+9]`, `xor64 r0, 1`, `exit`. -/
def signerGateInsns : Array Insn :=
  #[.ldx .b1 .r0 .r1 9, .alu64Imm .xor .r0 1, .exit]

private def signerGateEmit : ByteArray × AssembledText :=
  match emitElf signerGateInsns ByteArray.empty with
  | .ok pair => pair
  | .error _ => (ByteArray.empty, ⟨ByteArray.empty, 0⟩)

def signerGateElf : ByteArray := signerGateEmit.1
def signerGateAsm : AssembledText := signerGateEmit.2

private theorem signerGate_elfValid :
    verifyCertifiedElfBytes signerGateElf signerGateAsm.bytes ByteArray.empty = .ok () := by
  have h : (verifyCertifiedElfBytes signerGateElf signerGateAsm.bytes ByteArray.empty).isOk =
      true := by decide +kernel
  cases hr : verifyCertifiedElfBytes signerGateElf signerGateAsm.bytes ByteArray.empty with
  | ok u => cases u
            rfl
  | error _ => exact Bool.noConfusion (hr ▸ h)

private theorem signerGate_machine {s : SvmState} {x : Input}
    (hPtr : x.ptr = ACC_MEM_LO) (hMem : x.initMem = s.mem)
    (hMir : RodataMirror x.initMem x.rodataBase ByteArray.empty) :
    ∃ z : Output, MachineHalts signerGateInsns ByteArray.empty x z ∧
      z.retCode = (s.readU8 (ACC_MEM_LO + 9)).toUInt64 ^^^ 1 ∧
      AccMemEq (machineSvmState z) s := by
  let sN := machineRun signerGateInsns ByteArray.empty 3 (initState x)
  refine ⟨{ retCode := sN.regs .r0, finalMem := sN.mem, finalHost := sN.host },
    ⟨initState x, sN, ⟨rfl, hMir⟩, ⟨3, rfl⟩, rfl, rfl, rfl, rfl⟩, ?_, fun addr _ => ?_⟩
  · have h : sN.regs .r0 = (x.initMem (x.ptr + 9)).toUInt64 ^^^ 1 := rfl
    change sN.regs .r0 = _
    rw [h, hPtr, hMem]
    rfl
  · exact congrFun hMem addr

/-- **Closed CPI-callee `ChainRefines` theorem** for the signer-gate ELF. -/
theorem signerGate_calleeChainRefines (cpiTcb : VerifyCpiHandler → Prop) :
    CalleeChainRefines signerGateElf signerGateAsm.bytes ByteArray.empty 0 cpiTcb signerGate := by
  refine CalleeChainRefines.of_assembledMachine (insns := signerGateInsns)
    (roSz := ByteArray.empty.size) signerGate_elfValid rfl
    (by decide) (by decide) (by decide) (by decide) (fun s x post hExec hDisp => ?_)
    (fun s x errCode post hExec hDisp => ?_)
  all_goals
    obtain ⟨_, _, _, _, _, _, _, _, hRic, _, hRo, hMir, _⟩ := hExec
    obtain ⟨z, hz, hRc, hAcc⟩ := signerGate_machine (s := s) hRic.ptrEq hRic.inputRep.1
      (hRo ▸ hMir)
    unfold signerGate at hDisp
    split at hDisp
  · rename_i hSig
    cases hDisp
    exact ⟨z, hz, by rw [hRc, hSig]
                     rfl, hAcc⟩
  · cases hDisp
  · cases hDisp
  · cases hDisp
    exact ⟨z, hz, hRc, hAcc⟩

/-! ## 2. Concrete CPIs -/

private def witCalleeId : Pubkey := ⟨7, 0, 0, 0⟩

/-- Caller memory: a nonzero account key byte at `ACC_MEM_LO + 16`, a
    `SolAccountMeta` at `ACC_MEM_LO + 256` naming that key with `is_signer = pass`, and the
    callee's program id at `ACC_MEM_LO + 512`. -/
private def witMem (pass : Bool) : UInt64 → UInt8 := fun a =>
  if a = ACC_MEM_LO + 16 then 9
  else if a = ACC_MEM_LO + 256 then 16
  else if a = ACC_MEM_LO + 256 + 4 then 4
  else if a = ACC_MEM_LO + 256 + 9 then (if pass then 1 else 0)
  else if a = ACC_MEM_LO + 512 then 7 else 0

/-- CPI passing `n` accounts from a caller that holds the account's signer privilege. The account
    info's pointers follow the geometry of a serialized slot at `ACC_MEM_LO + 8`: key `+8`,
    owner `+40`, lamports `+72`, data `+88`. -/
private def witInv (n : UInt64) : CpiInvocation :=
  { progKeyPtr := ACC_MEM_LO + 512, metasPtr := ACC_MEM_LO + 256, metasLen := n,
    dataPtr := 0, dataLen := 0,
    infos := [{ infoPtr := ACC_MEM_LO + 72, keyPtr := ACC_MEM_LO + 16,
                lamportsPtr := ACC_MEM_LO + 80, dataLen := 0, dataPtr := ACC_MEM_LO + 96,
                ownerPtr := ACC_MEM_LO + 48, isSigner := false, isWritable := false }],
    seedsPtr := 0, seedsLen := 0,
    callerSlotPrivileges := pinCpiCallerSlots fun p =>
      if p == ACC_MEM_LO + 80 then some (true, false) else none }

/-- The runtime would start this CPI: it names the callee, escalates no privilege and passes
    pinned account pointers. -/
private def WitLegal (pass : Bool) (n : UInt64) : Prop :=
  isProgInvBool witCalleeId (witMem pass) (witInv n) = true ∧
  cpiPrivilegesValid (witMem pass) (witInv n) = true ∧
  cpiAccountInfosValid (witMem pass) (witInv n) = true

/-- The meta selects the account info, so the pointer check in `WitLegal` is not vacuous. -/
example : ∀ p : Bool, (cpiActiveInfos (witMem p) (witInv 1)).length = 1 ∧
    memReadU64 (witMem p) (ACC_MEM_LO + 256) = ACC_MEM_LO + 16 := by decide +kernel

private theorem wit_run (pass : Bool) (n : UInt64)
    (hB : cpiCalleeMarshalBoundsBool (witMem pass) (witInv n) = true) :
    ∃ (cs s : SvmState) (x : Input),
      marshalCpiCalleeStateWith witCalleeId (witMem pass) (witInv n) defaultCpiHandler [] =
        some cs ∧
      s = serializeCalleeWithRodata 0 ByteArray.empty cs ∧
      CalleeChainExecSpec ByteArray.empty 0 (fun h => h = defaultCpiHandler) s x ∧
      (∀ a, ACC_MEM_LO.toNat ≤ a.toNat →
        s.mem a = marshalCpiCalleeMem witCalleeId (witMem pass) (witInv n) a) := by
  obtain ⟨cs, hMar, hMem⟩ : ∃ cs,
      marshalCpiCalleeStateWith witCalleeId (witMem pass) (witInv n) defaultCpiHandler [] =
        some cs ∧
      cs.mem = marshalCpiCalleeMem witCalleeId (witMem pass) (witInv n) := by
    unfold marshalCpiCalleeStateWith
    simp only [hB, ↓reduceIte]
    exact ⟨_, rfl, rfl⟩
  let s := serializeCalleeWithRodata 0 ByteArray.empty cs
  have hExec : CalleeChainExecSpec ByteArray.empty 0 (fun h => h = defaultCpiHandler) s
      (Input.ofSvmState ACC_MEM_LO s s.stackSp 0 (fun _ => False)) :=
    CalleeChainExecSpec.of_marshal (cpiTcb := fun h => h = defaultCpiHandler) hMar
      (show (0 : UInt64).toNat + ByteArray.empty.size ≤ ACC_MEM_LO.toNat by decide)
      rfl (fun _ => False) (fun _ h => h.elim)
  refine ⟨cs, s, _, hMar, rfl, hExec, fun a ha => ?_⟩
  change overlayRodata 0 ByteArray.empty cs.mem a = _
  rw [overlayRodata_above_accLo 0 ByteArray.empty cs.mem (by decide) ha, hMem]

/-! ## 3. Signer gate: accept and reject by the privilege the caller passes on -/

/-- **Accept witness**: the meta passes the caller's signer privilege on, so `r0 = 0`, and the
    machine's final state drives the caller's writeback exactly as the source state does. -/
theorem signerGate_cpi_accept :
    ∃ (cs s : SvmState) (x : Input) (z : Output),
      WitLegal true 1 ∧
      marshalCpiCalleeStateWith witCalleeId (witMem true) (witInv 1) defaultCpiHandler [] =
        some cs ∧
      s = serializeCalleeWithRodata 0 ByteArray.empty cs ∧
      CalleeChainExecSpec ByteArray.empty 0 (fun h => h = defaultCpiHandler) s x ∧
      signerGate ACC_MEM_LO s = .ok () s ∧
      RawMachineHalts signerGateAsm.bytes ByteArray.empty x z ∧ z.retCode = 0 ∧
      commitCpiCalleeWritable (witMem true) (witInv 1) (machineSvmState z) =
        commitCpiCalleeWritable (witMem true) (witInv 1) s := by
  obtain ⟨cs, s, x, hMar, hSer, hExec, hMem⟩ := wit_run true 1 (by decide +kernel)
  have hByte : s.readU8 (ACC_MEM_LO + 9) = 1 := by
    change s.mem (ACC_MEM_LO + 9) = 1
    rw [hMem _ (by decide)]
    decide +kernel
  have hRun : signerGate ACC_MEM_LO s = .ok () s := by
    unfold signerGate
    rw [hByte]
    rfl
  obtain ⟨z, hHalt, hRc, hCommit⟩ :=
    ((signerGate_calleeChainRefines _).okRefines s x s hExec hRun).commit_eq hMar
  exact ⟨cs, s, x, z, ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩, hMar, hSer, hExec, hRun, hHalt, hRc,
    hCommit⟩

/-- **Reject witness**: the caller holds the signer privilege but the meta does not pass it on,
    so the callee sees a non-signer and returns error `1`. -/
theorem signerGate_cpi_reject :
    ∃ (cs s : SvmState) (x : Input),
      WitLegal false 1 ∧
      marshalCpiCalleeStateWith witCalleeId (witMem false) (witInv 1) defaultCpiHandler [] =
        some cs ∧
      s = serializeCalleeWithRodata 0 ByteArray.empty cs ∧
      CalleeChainExecSpec ByteArray.empty 0 (fun h => h = defaultCpiHandler) s x ∧
      signerGate ACC_MEM_LO s = .err 1 s ∧
      RawOutcome signerGateAsm.bytes ByteArray.empty x 1 s := by
  obtain ⟨cs, s, x, hMar, hSer, hExec, hMem⟩ := wit_run false 1 (by decide +kernel)
  have hByte : s.readU8 (ACC_MEM_LO + 9) = 0 := by
    change s.mem (ACC_MEM_LO + 9) = 0
    rw [hMem _ (by decide)]
    decide +kernel
  have hRun : signerGate ACC_MEM_LO s = .err 1 s := by
    unfold signerGate
    rw [hByte]
    rfl
  exact ⟨cs, s, x, ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩, hMar, hSer, hExec, hRun,
    (signerGate_calleeChainRefines _).errRefines s x 1 s hExec hRun⟩

/-! ## 4. Certificate-discharged: both entries of the input-reading ELF -/

private theorem readInput_errNz {s post : SvmState} {input : Ptr} {code : UInt64}
    (h : readInputEntry input s = .err code post) : code ≠ 0 := by
  dsimp only [readInputEntry, Input.numAccounts, rawStackAlloc, rawLoadU64, SolanaM.fail,
    Bind.bind, Pure.pure, SolanaM.bind, SolanaM.pure] at h
  split at h
  · cases h
  · injection h with hCode _
    rw [← hCode]
    decide

private theorem readInput_topTcb : NamedFrontendTcb readInputFullCursorCert readInputEntry where
  sourceCorrespondence := (readInput_sourceCorr_on _).orRefuses
  monoTrackable := fun _ x _ h hSp => (readInput_cursor_srcObs_of_ptr x h.ptrEq h.inputRep.host_stackSp hSp).track
  srcBumpReady := fun _ x _ h hSp => (readInput_cursor_srcObs_of_ptr x h.ptrEq h.inputRep.host_stackSp hSp).bump
  boundaryAddrs := fun _ x _ h hSp => (readInput_cursor_srcObs_of_ptr x h.ptrEq h.inputRep.host_stackSp hSp).acc
  extraSyscalls := fun _ _ x _ h hSp => (readInput_cursor_srcObs_of_ptr x h.ptrEq h.inputRep.host_stackSp hSp).extra
  errNonZero := fun _ _ _ _ _ _ h => readInput_errNz h

private theorem readInput_calleeTcb :
    CalleeFrontendTcb readInputFullCursorCert readInputEntry where
  sourceCorrespondence := readInput_sourceCorr_on _
  monoTrackable := fun _ x _ h => (readInput_cursor_srcObs_of_ptr x h.1.ptrEq h.1.inputRep.host_stackSp h.2).track
  srcBumpReady := fun _ x _ h => (readInput_cursor_srcObs_of_ptr x h.1.ptrEq h.1.inputRep.host_stackSp h.2).bump
  boundaryAddrs := fun x _ h => (readInput_cursor_srcObs_of_ptr x h.1.ptrEq h.1.inputRep.host_stackSp h.2).acc
  extraSyscalls := fun _ x _ h => (readInput_cursor_srcObs_of_ptr x h.1.ptrEq h.1.inputRep.host_stackSp h.2).extra
  errNonZero := fun _ _ _ _ _ h => readInput_errNz h
  syscallPreservesRodata := fun _ _ _ _ => syscallPreservesRodata_of_checkHostSafePure (by decide)
  hostSafe := fun _ _ _ _ _ => hostSafe_of_checkHostSafePure (by decide)

/-- Zero-premise discharge of BOTH entry paths of the input-reading ELF from the single
    certificate `readInputFullCursorCert`. -/
theorem witness_readInput_chainRefinesWithCallee :
    ChainRefinesWithCallee readInputFullCursorCert.elfBytes
      readInputFullCursorCert.elfReplay.textChunk.bytes
      readInputFullCursorCert.optReplay.optProg.rodata
      (if readInputFullCursorCert.optReplay.optProg.rodata.size > 0 then 8 else 0)
      (fun cpi => cpi = defaultCpiHandler) readInputEntry :=
  toChainRefinesWithCallee_of_tcb readInputFullCursorCert readInputEntry _ (by decide +kernel)
    (fun _ hEq => hEq ▸ defaultCpiHandler_respects_private _) readInput_topTcb readInput_calleeTcb
    fun x s h hs => (readInput_sourceCorr_on
      (fun x s => RuntimeInputContract x s ∧ x.initStackSp = sbpfInitStackSp)).never_refuses
        x s h.inputRep ⟨h, hs⟩

/-- **Accept (no accounts) and reject (one account)** CPIs into the certified ELF. -/
theorem readInput_cpi_accept_and_reject :
    (∃ (cs s post : SvmState) (x : Input),
      WitLegal true 0 ∧
      marshalCpiCalleeStateWith witCalleeId (witMem true) (witInv 0) defaultCpiHandler [] =
        some cs ∧
      s = serializeCalleeWithRodata 0 ByteArray.empty cs ∧
      CalleeChainExecSpec ByteArray.empty 0 (fun h => h = defaultCpiHandler) s x ∧
      readInputEntry ACC_MEM_LO s = .ok () post ∧
      RawOutcome readInputText.bytes ByteArray.empty x 0 post) ∧
    (∃ (cs s post : SvmState) (x : Input),
      WitLegal true 1 ∧
      marshalCpiCalleeStateWith witCalleeId (witMem true) (witInv 1) defaultCpiHandler [] =
        some cs ∧
      s = serializeCalleeWithRodata 0 ByteArray.empty cs ∧
      CalleeChainExecSpec ByteArray.empty 0 (fun h => h = defaultCpiHandler) s x ∧
      readInputEntry ACC_MEM_LO s = .err 1 post ∧
      RawOutcome readInputText.bytes ByteArray.empty x 1 post) := by
  have hNum : ∀ (n : UInt64) (s : SvmState),
      (∀ a, ACC_MEM_LO.toNat ≤ a.toNat →
        s.mem a = marshalCpiCalleeMem witCalleeId (witMem true) (witInv n) a) →
      ∀ v : UInt64, (∀ i : Fin 8, marshalCpiCalleeMem witCalleeId (witMem true) (witInv n)
          (ACC_MEM_LO + UInt64.ofNat i.val) = (v >>> UInt64.ofNat (8 * i.val)).toUInt8) →
      v = 0 ∨ v = 1 → s.readU64 ACC_MEM_LO = v := by
    intro n s hMem v hBytes hv
    have h : ∀ i : Fin 8, s.mem (ACC_MEM_LO + UInt64.ofNat i.val) =
        (v >>> UInt64.ofNat (8 * i.val)).toUInt8 := fun i => by
      have hAbove : ∀ j : Fin 8, ACC_MEM_LO.toNat ≤ (ACC_MEM_LO + UInt64.ofNat j.val).toNat := by
        decide
      rw [hMem _ (hAbove i), hBytes i]
    rw [CompileProofs.svmState_readU64_eq_loadBytes]
    have h0 : s.mem ACC_MEM_LO = (v >>> 0).toUInt8 := h 0
    have h1 : s.mem (ACC_MEM_LO + 1) = (v >>> 8).toUInt8 := h 1
    have h2 : s.mem (ACC_MEM_LO + 2) = (v >>> 16).toUInt8 := h 2
    have h3 : s.mem (ACC_MEM_LO + 3) = (v >>> 24).toUInt8 := h 3
    have h4 : s.mem (ACC_MEM_LO + 4) = (v >>> 32).toUInt8 := h 4
    have h5 : s.mem (ACC_MEM_LO + 5) = (v >>> 40).toUInt8 := h 5
    have h6 : s.mem (ACC_MEM_LO + 6) = (v >>> 48).toUInt8 := h 6
    have h7 : s.mem (ACC_MEM_LO + 7) = (v >>> 56).toUInt8 := h 7
    simp only [LeanSVM.Compiler.Proofs.loadBytes, h0, h1, h2, h3, h4, h5, h6, h7]
    rcases hv with rfl | rfl
    all_goals decide
  constructor
  · obtain ⟨cs, s, x, hMar, hSer, hExec, hMem⟩ := wit_run true 0 (by decide +kernel)
    have hDisp := readInputEntry_ok_of_numZero
      (hNum 0 s hMem 0 (by decide +kernel) (Or.inl rfl))
    exact ⟨cs, s, _, x, ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩, hMar, hSer, hExec, hDisp,
      witness_readInput_chainRefinesWithCallee.callee.okRefines s x _ hExec hDisp⟩
  · obtain ⟨cs, s, x, hMar, hSer, hExec, hMem⟩ := wit_run true 1 (by decide +kernel)
    have hDisp := readInputEntry_err_of_numOne
      (hNum 1 s hMem 1 (by decide +kernel) (Or.inr rfl))
    exact ⟨cs, s, _, x, ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩, hMar, hSer, hExec, hDisp,
      witness_readInput_chainRefinesWithCallee.callee.errRefines s x 1 _ hExec hDisp⟩

end LeanSVM.Svm.ChainTest

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Svm."
