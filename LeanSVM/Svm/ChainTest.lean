import LeanSVM.Compiler.StrictElfDischargeCallee
import LeanSVM.Verify.Hygiene

/-!
# LeanSVM.Svm.ChainTest (`lean-svm#172`)

CPI-callee entry witnesses.

* `signerGate` is a three-instruction ELF that returns `0` exactly when its first account is a
  signer. Its `CalleeChainRefines` theorem is closed (no front-end or host premise), and one CPI
  is accepted and one rejected purely through the signer privilege inherited from the caller.
* `witness_allocOk_chainRefinesWithCallee` obtains both entries from one
  `FullCursorReplayCertificate`.
-/

set_option autoImplicit false

namespace LeanSVM.Svm.ChainTest

open LeanSVM LeanSVM.SBPF LeanSVM.SBPF.RawDecoder LeanSVM.SBPF.AssembleBridge
open LeanSVM.Compiler LeanSVM.Compiler.ProgramMachine LeanSVM.Compiler.ProgramRefinement
open LeanSVM.Compiler.LowerObservation LeanSVM.Compiler.EntrypointSemantics
open LeanSVM.Compiler.ExecutionContract LeanSVM.Compiler.StrictElfDischargeCursor
open LeanSVM.Compiler.StrictElfDischargeCallee LeanSVM.Compiler.RuntimeHostSafety
open LeanSVM.Compiler.HostSafeCert LeanSVM.Verify LeanSVM.Svm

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

/-! ## 2. Accept and reject witnesses: the caller's signer privilege -/

private def witCalleeId : Pubkey := ⟨7, 0, 0, 0⟩

/-- Caller memory: one `SolAccountMeta` at `ACC_MEM_LO + 256` claiming `is_signer`. -/
private def witMem : UInt64 → UInt8 :=
  fun a => if a = ACC_MEM_LO + 256 + 9 then 1 else 0

/-- CPI passing one account. `signed` is whether the CALLER holds its signer privilege. -/
private def witInv (signed : Bool) : CpiInvocation :=
  { progKeyPtr := 0, metasPtr := ACC_MEM_LO + 256, metasLen := 1, dataPtr := 0, dataLen := 0,
    infos := [{ infoPtr := 0, keyPtr := 0, lamportsPtr := 512, dataLen := 0, dataPtr := 1024,
                ownerPtr := 64, isSigner := false, isWritable := false }],
    seedsPtr := 0, seedsLen := 0, callerSlotPrivileges := fun _ => some (signed, false) }

private theorem wit_marshals (signed : Bool) :
    ∃ cs, marshalCpiCalleeStateWith witCalleeId witMem (witInv signed) defaultCpiHandler [] =
      some cs ∧ cs.mem = marshalCpiCalleeMem witCalleeId witMem (witInv signed) := by
  have hB : cpiCalleeMarshalBoundsBool witMem (witInv signed) = true := by
    cases signed
    all_goals decide +kernel
  unfold marshalCpiCalleeStateWith
  simp only [hB, ↓reduceIte]
  exact ⟨_, rfl, rfl⟩

private theorem wit_run (signed : Bool) :
    ∃ (cs s : SvmState) (x : Input),
      marshalCpiCalleeStateWith witCalleeId witMem (witInv signed) defaultCpiHandler [] =
        some cs ∧
      CalleeChainExecSpec ByteArray.empty 0 (fun h => h = defaultCpiHandler) s x ∧
      s.readU8 (ACC_MEM_LO + 9) = (if signed then 1 else 0) := by
  obtain ⟨cs, hMar, hMem⟩ := wit_marshals signed
  let s := serializeCalleeWithRodata 0 ByteArray.empty cs
  have hExec : CalleeChainExecSpec ByteArray.empty 0 (fun h => h = defaultCpiHandler) s
      (Input.ofSvmState ACC_MEM_LO s s.stackSp 0 (fun _ => False)) :=
    CalleeChainExecSpec.of_marshal (cpiTcb := fun h => h = defaultCpiHandler) hMar
      (show (0 : UInt64).toNat + ByteArray.empty.size ≤ ACC_MEM_LO.toNat by decide)
      rfl (fun _ => False) (fun _ h => h.elim)
  refine ⟨cs, s, _, hMar, hExec, ?_⟩
  change overlayRodata 0 ByteArray.empty cs.mem (ACC_MEM_LO + 9) = _
  rw [overlayRodata_above_accLo 0 ByteArray.empty cs.mem (by decide) (by decide), hMem]
  cases signed
  all_goals decide +kernel

/-- **Accept witness**: a caller-signed account reaches the callee as a signer, `r0 = 0`. -/
theorem signerGate_cpi_accept :
    ∃ (cs s : SvmState) (x : Input),
      marshalCpiCalleeStateWith witCalleeId witMem (witInv true) defaultCpiHandler [] = some cs ∧
      CalleeChainExecSpec ByteArray.empty 0 (fun h => h = defaultCpiHandler) s x ∧
      signerGate ACC_MEM_LO s = .ok () s ∧
      RawOutcome signerGateAsm.bytes ByteArray.empty x 0 s := by
  obtain ⟨cs, s, x, hMar, hExec, hByte⟩ := wit_run true
  have hRun : signerGate ACC_MEM_LO s = .ok () s := by
    unfold signerGate
    rw [hByte]
    rfl
  exact ⟨cs, s, x, hMar, hExec, hRun,
    (signerGate_calleeChainRefines _).okRefines s x s hExec hRun⟩

/-- **Reject witness**: the meta claims `is_signer` but the caller does not hold it, so the
    callee sees a non-signer and returns error `1`. -/
theorem signerGate_cpi_reject :
    ∃ (cs s : SvmState) (x : Input),
      marshalCpiCalleeStateWith witCalleeId witMem (witInv false) defaultCpiHandler [] = some cs ∧
      CalleeChainExecSpec ByteArray.empty 0 (fun h => h = defaultCpiHandler) s x ∧
      signerGate ACC_MEM_LO s = .err 1 s ∧
      RawOutcome signerGateAsm.bytes ByteArray.empty x 1 s := by
  obtain ⟨cs, s, x, hMar, hExec, hByte⟩ := wit_run false
  have hRun : signerGate ACC_MEM_LO s = .err 1 s := by
    unfold signerGate
    rw [hByte]
    rfl
  exact ⟨cs, s, x, hMar, hExec, hRun,
    (signerGate_calleeChainRefines _).errRefines s x 1 s hExec hRun⟩

/-! ## 3. Both entries from one `FullCursorReplayCertificate` -/

private theorem allocOk_topTcb : NamedFrontendTcb witnessFullCursorCert allocOkEntry where
  sourceCorrespondence := fun x s hi _ rc post hr => cursorWitness_sourceCorr x s hi rc post hr
  monoTrackable := fun _ x _ _ hSp => (witness_cursor_srcObs x hSp).track
  srcBumpReady := fun _ x _ _ hSp => (witness_cursor_srcObs x hSp).bump
  boundaryAddrs := fun x _ _ hSp => (witness_cursor_srcObs x hSp).acc
  extraSyscalls := fun _ x _ _ hSp => (witness_cursor_srcObs x hSp).extra
  errNonZero := fun _ _ _ _ _ _ hErr => by
    dsimp only [allocOkEntry, rawStackAlloc, Bind.bind, Pure.pure, SolanaM.bind,
      SolanaM.pure] at hErr
    cases hErr

private theorem allocOk_calleeTcb :
    CalleeFrontendTcb witnessFullCursorCert allocOkEntry where
  sourceCorrespondence := fun x s hi _ rc post hr => cursorWitness_sourceCorr x s hi rc post hr
  monoTrackable := fun _ x _ h => (witness_cursor_srcObs x h.2).track
  srcBumpReady := fun _ x _ h => (witness_cursor_srcObs x h.2).bump
  boundaryAddrs := fun x _ h => (witness_cursor_srcObs x h.2).acc
  extraSyscalls := fun _ x _ h => (witness_cursor_srcObs x h.2).extra
  errNonZero := fun _ _ _ _ _ hErr => by
    dsimp only [allocOkEntry, rawStackAlloc, Bind.bind, Pure.pure, SolanaM.bind,
      SolanaM.pure] at hErr
    cases hErr
  syscallPreservesRodata := fun _ _ _ _ => syscallPreservesRodata_of_checkHostSafePure (by decide)
  hostSafe := fun _ _ _ _ _ => hostSafe_of_checkHostSafePure (by decide)

/-- Zero-premise discharge of BOTH entry paths of `allocOkEntry` from the single certificate
    `witnessFullCursorCert`. -/
theorem witness_allocOk_chainRefinesWithCallee :
    ChainRefinesWithCallee witnessFullCursorCert.elfBytes
      witnessFullCursorCert.elfReplay.textChunk.bytes
      witnessFullCursorCert.optReplay.optProg.rodata
      (if witnessFullCursorCert.optReplay.optProg.rodata.size > 0 then 8 else 0)
      (fun cpi => cpi = defaultCpiHandler) allocOkEntry :=
  toChainRefinesWithCallee_of_tcb witnessFullCursorCert allocOkEntry _ (by decide +kernel)
    (fun _ hEq => hEq ▸ defaultCpiHandler_respects_private _) allocOk_topTcb allocOk_calleeTcb

end LeanSVM.Svm.ChainTest

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Svm.ChainTest."
