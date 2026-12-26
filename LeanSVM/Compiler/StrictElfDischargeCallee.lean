/- LeanSVM.Compiler.StrictElfDischargeCallee (`lean-svm#172`): discharges the CPI-callee entry
   `CalleeChainRefines` from the same `FullCursorReplayCertificate` as top-level `ChainRefines`.
   The certificate's static checks are reused unchanged. Its per-input fields are quantified over
   `RuntimeInputContract` (`cpiBaselineNone`), so `CalleeFrontendTcb` restates them over
   `CalleeInputContract`. A callee that reaches a nested CPI cannot satisfy `hostSafe`, because
   `HostMemoryContract.baselineNone` is false under callee entry. -/
import LeanSVM.Compiler.StrictElfDischargeCursor
import LeanSVM.Svm.ChainCallee
import LeanSVM.Verify.Hygiene
set_option autoImplicit false
namespace LeanSVM.Compiler.StrictElfDischargeCallee
open LeanSVM SBPF Verify Compiler LowerObservation LowerSource LowerSemantics EntrypointSemantics
open LowerProofs LowerCertificate LowerScratchObs LowerCursorDisplaced LowerStackAlloc
open ProgramRefinement ProgramMachine ProgramCallRefinement
open CertifiedElf CertifiedEmission CertifiedAdmissibility ExecutionContract
open RuntimeFrameSafety SpillReachability RuntimeHostSafety RuntimeHostHandlers
open LowerSyscallFraming ElfReplay LowerReachSafety LowerReachAlloc LowerReachClock
open LowerReachEndToEnd StrictElfDischarge StrictElfDischargeCursor LeanSVM.Svm

/-- Domain of callee inputs at the sBPF v3 entry stack pointer. -/
abbrev CalleeDomain (x : Input) (s : SvmState) : Prop :=
  CalleeInputContract x s ∧ x.initStackSp = sbpfInitStackSp

theorem calleeDomain_abiObservation {x : Input} {s : SvmState} (h : CalleeDomain x s) :
    CalleeDomain (abiObservationInput x) s :=
  ⟨⟨h.1.inputRep, h.1.ptrEq, h.1.stackGeometry, fun addr hPriv => by
    rcases hPriv with hLo | hOld
    · have hGap : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
      omega
    · exact h.1.observableAccounts addr hOld,
    h.1.cleanReturnData, h.1.supportedHostOps, h.1.callerOrigLensValid⟩, h.2⟩

theorem _root_.LeanSVM.Svm.CalleeInputContract.serializedValid {x : Input} {s : SvmState}
    (h : CalleeInputContract x s) : ∃ specs ixLen, ValidSerializedInput s x.ptr specs ixLen :=
  let ⟨specs, ixLen, hv, _⟩ := h.callerOrigLensValid
  ⟨specs, ixLen, hv⟩

/-- Front-end and host TCB over the callee input domain: the fields of `NamedFrontendTcb` plus
    the certificate's `syscallPreservesRodata` and `hostSafe`. -/
structure CalleeFrontendTcb (c : FullCursorReplayCertificate) (dispatch : Entrypoint) : Prop where
  sourceCorrespondence :
    SourceCorrespondenceOn CalleeDomain dispatch c.lowerReplay.monoProg c.lowerReplay.rodata
  monoTrackable :
    (checkNoAllocOrClockWith c.lowerReplay.regFacts.cert c.lowerReplay.ctx &&
      c.cursorBundle.loads.allowedStackLoadNodes.isEmpty &&
      c.cursorBundle.loads.allowedStackShaNodes.isEmpty) = false →
    ∀ (x : Input) (s : SvmState), CalleeDomain x s → MonoTrackable c.lowerReplay.ctx x
  srcBumpReady : monoProgHasNoStackAlloc c.lowerReplay.monoProg = false →
    ∀ (x : Input) (s : SvmState), CalleeDomain x s →
    ∀ st, MonoStepStar c.lowerReplay.monoProg c.lowerReplay.rodata
      (MonoState.init c.lowerReplay.monoProg x) st → SrcBumpReady c.cursorBundle.clock x st
  boundaryAddrs : ∀ (x : Input) (s : SvmState), CalleeDomain x s →
    ∀ st, MonoStepStar c.lowerReplay.monoProg c.lowerReplay.rodata
      (MonoState.init c.lowerReplay.monoProg x) st →
      BoundaryAddrsInAccountMem c.cursorBundle.loads c.lowerReplay.ctx x st
  extraSyscalls : c.cursorBundle.loads.extraSyscallSyms ≠ [] →
    ∀ (x : Input) (s : SvmState), CalleeDomain x s →
    ∀ st, MonoStepStar c.lowerReplay.monoProg c.lowerReplay.rodata
      (MonoState.init c.lowerReplay.monoProg x) st →
      ExtraSyscallSafe c.cursorBundle.loads (lowerPrivate c.lowerReplay.ctx x) st
  errNonZero : ∀ (x : Input) (s : SvmState) (errCode : UInt64) (post : SvmState),
    CalleeDomain x s → dispatch ACC_MEM_LO s = .err errCode post → errCode ≠ 0
  syscallPreservesRodata : ∀ (x : Input) (s : SvmState), CalleeDomain x s →
    x.rodataBase.toNat + c.optReplay.optProg.rodata.size ≤ STACK_MEM_LO.toNat →
    SyscallPreservesRodata c.optReplay.optProg x
  hostSafe : ∀ (x : Input) (s : SvmState), CalleeDomain x s →
    x.privateRegion =
      cursorSpillPriv c.optReplay.optProg c.cursorBundle.frame c.machineReplay x.initStackSp →
    HostRespectsPrivate
      (cursorSpillPriv c.optReplay.optProg c.cursorBundle.frame c.machineReplay x.initStackSp)
      x.hostState.cpiHandler x.hostState.cpiReturnDataHandler →
    HostSafePriv c.optReplay.optProg c.machineReplay.entryReplay.fc
      (c.machineReplay.helperReplays.map (·.fc))
      (cursorSpillPriv c.optReplay.optProg c.cursorBundle.frame c.machineReplay x.initStackSp) x

/-- A marshaled callee starts with the stack cell at zero: its memory is zero below the accounts, and `.rodata` is
overlaid below the stack. -/
private theorem loadBytes_calleeMem_stackCell (rodataBase : UInt64) (rodata : ByteArray) (calleeId : Pubkey)
    (mem : UInt64 → UInt8) (inv : CpiInvocation)
    (bound : rodataBase.toNat + rodata.size ≤ STACK_MEM_LO.toNat) :
    Proofs.loadBytes (overlayRodata rodataBase rodata (marshalCpiCalleeMem calleeId mem inv)) stackCell .b8 = 0 := by
  refine (ProgramRefinement.loadBytes_eq_of_mem_agree _ (fun _ => 0) _ .b8 fun k hk => ?_).trans rfl
  change k < 8 at hk
  have cell : stackCell.toNat = 8590196728 := by decide
  have lo : STACK_MEM_LO.toNat = 8589934592 := by decide
  have acc : ACC_MEM_LO.toNat = 17179869184 := by decide
  have at_ : (stackCell + UInt64.ofNat k).toNat = 8590196728 + k := by
    rw [UInt64.toNat_add, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (a := k) (by omega), cell,
      Nat.mod_eq_of_lt (by omega)]
  have stackTop : rodataBase.toNat + rodata.size ≤ 8590196728 := by omega
  rw [overlayRodata, ite_eq_right (by omega), marshalCpiCalleeMem]
  exact ite_eq_left (by omega)
/-- **CPI-callee entry** of a certified ELF, from the same `FullCursorReplayCertificate` that
    discharges the top-level `ChainRefines`. -/
theorem toCalleeChainRefines_of_tcb (c : FullCursorReplayCertificate)
    (dispatch : Entrypoint) (cpiTcb : VerifyCpiHandler → Prop)
    (hAsm : c.checkAsmBridge = true)
    (hCpiPriv : ∀ cpi, cpiTcb cpi →
      HostRespectsPrivate
        (cursorSpillPriv c.optReplay.optProg c.cursorBundle.frame c.machineReplay sbpfInitStackSp)
        cpi (fun _ _ => none))
    (hTcb : CalleeFrontendTcb c dispatch) :
    CalleeChainRefines c.elfBytes c.elfReplay.textChunk.bytes c.optReplay.optProg.rodata
      (if c.optReplay.optProg.rodata.size > 0 then 8 else 0) cpiTcb dispatch := by
  simp only [FullCursorReplayCertificate.checkAsmBridge, Bool.and_eq_true, decide_eq_true_eq] at hAsm
  let priv := cursorSpillPriv c.optReplay.optProg c.cursorBundle.frame c.machineReplay sbpfInitStackSp
  let roBase : UInt64 := if c.optReplay.optProg.rodata.size > 0 then 8 else 0
  have mkRun : ∀ (s : SvmState) (x : Input) (rc : UInt64) (post : SvmState),
      CalleeChainExecSpec c.optReplay.optProg.rodata roBase cpiTcb s x →
      SolanaM.runEntry (dispatch x.ptr) s = (rc, post) →
      ∃ z : Output, MachineHalts c.machineReplay.whole c.optReplay.optProg.rodata x z ∧
        z.retCode = rc ∧ AccMemEq (machineSvmState z) post := by
    intro s x rc post hExec hRun
    obtain ⟨pid, mem, inv, inner, linked, cs, hMar, hsEq, hRic, hSp, hRo, hMir, hCpi⟩ := hExec
    let x' : Input := { x with privateRegion := priv }
    have hRic' : CalleeInputContract x' s := hRic.with_privateRegion priv c.cursorSpillPriv_below_acc
    have hHostEq : x.hostState = s.toMeta := hRic.inputRep.2.2
    have hCpiEq : x'.hostState.cpiHandler = inner := by
      change x.hostState.cpiHandler = inner
      rw [hHostEq, hsEq]
      exact (marshalCpiCalleeStateWith_elim hMar).2.2.2.2.2
    have hRetEq : x'.hostState.cpiReturnDataHandler = fun _ _ => none := by
      change x.hostState.cpiReturnDataHandler = fun _ _ => none
      rw [hHostEq, hsEq]
      exact (marshalCpiCalleeStateWith_linked hMar).2
    have hIn' : CursorRuntimeInput c x' :=
      { spEq := hSp
        privEq := by
          change priv = cursorSpillPriv c.optReplay.optProg c.cursorBundle.frame c.machineReplay
            x.initStackSp
          rw [hSp]
        rodata := hRo ▸ hMir
        roBound := hRo ▸ hAsm.2
        cpiPriv := by
          rw [hCpiEq, hRetEq]
          change HostRespectsPrivate (cursorSpillPriv c.optReplay.optProg c.cursorBundle.frame
            c.machineReplay x.initStackSp) inner (fun _ _ => none)
          rw [hSp]
          exact hCpiPriv inner hCpi }
    have hDom : CalleeDomain x' s := ⟨hRic', hSp⟩
    have hAbi := calleeDomain_abiObservation hDom
    have ha := runtimeAdmissibility_of_layout c.hFrameLayout c.hCertFrames c.hSpillProgFrame
      c.hSpillEntryParams c.hSpillEntryEnv
      hRic'.serializedValid
      hRic'.ptrEq hRic'.inputRep.1 hIn'.spEq hIn'.privEq hIn'.rodata
      (fun _ => by
        rw [show x'.initMem = s.mem from hRic'.inputRep.1, hsEq]
        change Proofs.loadBytes (overlayRodata roBase c.optReplay.optProg.rodata cs.mem) stackCell .b8 = 0
        rw [(marshalCpiCalleeStateWith_elim hMar).2.1]
        exact loadBytes_calleeMem_stackCell _ _ _ _ _ (hRo ▸ hIn'.roBound))
      hIn'.roBound hIn'.cpiPriv
      (hTcb.syscallPreservesRodata x' s hDom hIn'.roBound)
      (hTcb.hostSafe x' s hDom hIn'.privEq hIn'.cpiPriv)
    have hObs := cursorObligationsCert_of_frontend c (x := abiObservationInput x') hAbi.1.inputRep.host_stackSp hAbi.2
      (fun h => hTcb.monoTrackable h _ s hAbi) (fun h => hTcb.srcBumpReady h _ s hAbi)
      (fun _ => hTcb.boundaryAddrs _ s hAbi) (fun _ h => hTcb.extraSyscalls h _ s hAbi)
    obtain ⟨z, hHalts, hRc, _, hMem, _, _⟩ := c.machineHalts_of_admissible ha hObs
      (hTcb.sourceCorrespondence _ s hAbi.1.inputRep hAbi rc post hRun)
    obtain ⟨s0, sN, hInp, hFuel, hOut⟩ := hHalts
    exact ⟨z, ⟨s0, sN, hInp, hFuel, hOut⟩, hRc, fun addr hLo => hMem addr hLo⟩
  exact CalleeChainRefines.of_assembledMachine
    (asm := { bytes := c.elfReplay.textChunk.bytes, insnCount := c.elfReplay.textChunk.endPc })
    c.hReadback (ElfReplay.assemble_of_replay c.elfReplay)
    hAsm.1.1.1.1 hAsm.1.1.1.2 hAsm.1.1.2 hAsm.1.2
    (fun s x post hExec hDisp => by
      have ⟨_, _, _, _, _, _, _, _, hRic, _, _, _, _⟩ := hExec
      have hRun : SolanaM.runEntry (dispatch x.ptr) s = (0, post) := by
        unfold SolanaM.runEntry
        rw [hRic.ptrEq, hDisp]
      exact mkRun s x 0 post hExec hRun)
    (fun s x errCode post hExec hDisp => by
      have ⟨_, _, _, _, _, _, _, _, hRic, hSp, _, _, _⟩ := hExec
      have hNz : errCode ≠ 0 := hTcb.errNonZero x s errCode post ⟨hRic, hSp⟩ hDisp
      have hBeq : (errCode == 0) = false := beq_false_of_ne hNz
      have hRun : SolanaM.runEntry (dispatch x.ptr) s = (errCode, post) := by
        unfold SolanaM.runEntry
        rw [hRic.ptrEq, hDisp]
        simp only [hBeq, Bool.false_eq_true, ↓reduceIte]
      exact mkRun s x errCode post hExec hRun)

/-- Top-level and CPI-callee entries from one `FullCursorReplayCertificate`. -/
theorem toChainRefinesWithCallee_of_tcb (c : FullCursorReplayCertificate)
    (dispatch : Entrypoint) (cpiTcb : VerifyCpiHandler → Prop)
    (hAsm : c.checkAsmBridge = true)
    (hCpiPriv : ∀ cpi, cpiTcb cpi →
      HostRespectsPrivate
        (cursorSpillPriv c.optReplay.optProg c.cursorBundle.frame c.machineReplay sbpfInitStackSp)
        cpi (fun _ _ => none))
    (hTop : NamedFrontendTcb c dispatch) (hCallee : CalleeFrontendTcb c dispatch)
    (never : ∀ (x : Input) (s : SvmState), RuntimeInputContract x s → x.initStackSp = sbpfInitStackSp →
      ¬ SourceRefuses c.lowerReplay.monoProg c.lowerReplay.rodata x) :
    ChainRefinesWithCallee c.elfBytes c.elfReplay.textChunk.bytes c.optReplay.optProg.rodata
      (if c.optReplay.optProg.rodata.size > 0 then 8 else 0) cpiTcb dispatch :=
  ⟨c.toChainRefines_of_tcb dispatch cpiTcb hAsm hCpiPriv hTop never,
    toCalleeChainRefines_of_tcb c dispatch cpiTcb hAsm hCpiPriv hCallee⟩

end LeanSVM.Compiler.StrictElfDischargeCallee
open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Compiler.StrictElfDischargeCallee."
