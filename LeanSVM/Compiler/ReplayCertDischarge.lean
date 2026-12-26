/- LeanSVM.Compiler.ReplayCertDischarge (`#110` H2a):
   Direct-ABI `FullReplayCertificate.toChainRefines` bridge (matching
   `FullCursorReplayCertificate.toChainRefines`) plus universal `SyscallPreservesRodata`
   and `HostSafePriv` discharge lemmas for pure-log, clock/rent stack-buffer, and
   empty-`.rodata` programs with active backend spills (`spillCount ≥ 1`). -/
import LeanSVM.Compiler.StrictElfDischargeCursor

set_option autoImplicit false

namespace LeanSVM.Compiler.ReplayCertDischarge

export LeanSVM.Compiler.SpillReachability (rodataMirror_rent_above_stack)
export LeanSVM.Compiler.HostSafePrimitives (emptyRodata_preservesRodata hasOnlySyscallsIn
  syscall_sym_mem_of_hasOnlySyscallsIn rodataMirror_pureSyscall
  syscallPreservesRodata_of_pureSyscalls hostSafePriv_of_pureLogSyscalls inFrameSpill_toNat_bounds
  reach_saved_bounds bufferSeparated_activeAndSaved_of_frameSlot
  syscallArgsSafe_clock_of_frameSlot syscallArgsSafe_rent_of_frameSlot)

open LeanSVM SBPF Verify Compiler LowerObservation LowerSource LowerSemantics EntrypointSemantics
open LowerProofs LowerCertificate LowerScratchObs LowerABIEndToEnd LowerCursorDisplaced
open LowerStackAlloc ProgramRefinement ProgramMachine ProgramEndToEnd ProgramBlockRefinement
open ProgramCallRefinement CertifiedElf CertifiedEmission CertifiedAdmissibility
open CertificateSHA256 CertificateSHA256Chunks ExecutionContract RuntimeFrameSafety
open SpillReachability RuntimeHostSafety RuntimeHostHandlers LowerSyscallFraming
open LowerProgramReplay LowerFactsReplay OptimizeReplay MachineReplay ElfReplay
open LowerReachSafety LowerReachAlloc LowerReachClock LowerReachEndToEnd
open StrictElfDischarge StrictElfDischargeCursor

/-! ## 1. Direct-ABI `FullReplayCertificate` → `LeanSVM.Svm.ChainRefines` Closure -/

private theorem machineHalts_with_privateRegion {insns : Array Insn} {rodata : ByteArray}
    {x : Input} {z : Output} {priv : Ptr → Prop}
    (h : MachineHalts insns rodata { x with privateRegion := priv } z) :
    MachineHalts insns rodata x z := by
  rcases h with ⟨s0, sN, hIn, hRun, hOut⟩
  exact ⟨s0, sN, hIn, hRun, hOut⟩

/-- Every per-frame spill-private address of a valid direct-ABI `FullReplayCertificate`
    lies strictly below `ACC_MEM_LO`. -/
theorem FullReplayCertificate.directSpillPriv_below_acc (c : FullReplayCertificate) :
    ∀ addr : UInt64,
      directSpillPriv c.optReplay.optProg c.frameCert c.machineReplay sbpfInitStackSp addr →
      addr.toNat < ACC_MEM_LO.toNat := by
  have hL := c.hFrameLayout
  simp only [checkFrameLayout, Bool.and_eq_true, decide_eq_true_eq] at hL
  have hB := sbpfInitStackSp_frame_bounds hL.1.1.2 hL.1.1.1
  intro addr hP
  exact Nat.lt_trans (frameSpillPrivate_subset_backendPrivate hL.1.1.2 c.hCertFrames hB.1 hB.2 hP).2
    (by decide)

/-- Core refinement step for direct-ABI `FullReplayCertificate`: produces the halting symbolic
    sBPF machine execution with exact return code, host state, account-memory agreement,
    trap-freedom, and determinism. -/
theorem FullReplayCertificate.machineHalts_of_runEntry {P : Input → SvmState → Prop}
    (hImpl : ∀ x s, P x s → RuntimeInputContract x s)
    (hAbi : ∀ x s, P x s → P (abiObservationInput x) s)
    (c : FullReplayCertificate) (dispatch : Entrypoint)
    (hSource : SourceCorrespondenceOn P dispatch c.lowerReplay.monoProg c.lowerReplay.rodata)
    {x : Input} {s post : SvmState} {rc : UInt64}
    (hP : P x s) (hSp : x.initStackSp = sbpfInitStackSp)
    (hPriv : x.privateRegion = directSpillPriv c.optReplay.optProg c.frameCert c.machineReplay
      x.initStackSp)
    (hRodata : RodataMirror x.initMem x.rodataBase c.optReplay.optProg.rodata)
    (hRoBound : x.rodataBase.toNat + c.optReplay.optProg.rodata.size ≤ STACK_MEM_LO.toNat)
    (hCpiPriv : HostRespectsPrivate (directSpillPriv c.optReplay.optProg c.frameCert
      c.machineReplay x.initStackSp) x.hostState.cpiHandler x.hostState.cpiReturnDataHandler)
    (hLower : CertifiedEndToEnd.LowerEvidence.RefinementConditions
      c.toLowerEvidence c.lowerReplay.target (abiObservationInput x))
    (hr : SolanaM.runEntry (dispatch x.ptr) s = (rc, post)) :
    ∃ z, MachineHalts c.machineReplay.whole c.optReplay.optProg.rodata x z ∧
      z.retCode = rc ∧ z.finalHost = post.toMeta ∧
      (∀ addr, ACC_MEM_LO.toNat ≤ addr.toNat → z.finalMem addr = post.mem addr) ∧
      (∀ n, (machineRun c.machineReplay.whole c.optReplay.optProg.rodata n (initState x)).status ≠
        .trapped) ∧
      (∀ other, MachineHalts c.machineReplay.whole c.optReplay.optProg.rodata x other →
        other = z) := by
  have hContract := hImpl x s hP
  have ha := c.toRuntimeAdmissibility hContract hSp hPriv hRodata hRoBound hCpiPriv
  let xa := abiObservationInput x
  have hContractAbi := runtimeInputContract_abiObservation hContract
  obtain ⟨y, hy, hrep⟩ := hSource xa s hContractAbi.inputRep (hAbi x s hP) rc post hr
  obtain ⟨priv, hl, hprivate⟩ : ∃ priv : Input → Ptr → Prop,
      LowerScratchObs.LowerRefinesOutsideAt priv c.lowerReplay.monoProg c.lowerReplay.rodata
        c.lowerReplay.target xa ∧ (∀ addr, priv xa addr → xa.privateRegion addr) := by
    rcases hLower with hlegacy | ⟨_, priv, hscratch, haccess, hprivate⟩
    · exact ⟨LowerScratchObs.EmptyPrivate,
        LowerScratchObs.lowerRefines_weaken
          (LowerEndToEnd.validateLowerProgram_sound _ _ _ _ hlegacy) _ xa, fun _ h => False.elim h⟩
    · exact ⟨priv, c.lowerReplay.direct_sound_checked priv xa hscratch haccess, hprivate⟩
  have hsep : ∀ addr, ¬ xa.privateRegion addr →
      ¬ LowerScratchObs.CombinedPrivate priv (fun _ => x.privateRegion) xa addr := fun _ hv hp =>
    hp.elim (fun h => hv (hprivate _ h)) (fun h => hv (Or.inr h))
  obtain ⟨z, hz, hobs, _, _⟩ := LowerScratchObs.compose_validated_lower_and_machine_obs
    (visible := fun _ addr => ¬ xa.privateRegion addr) hsep hl
    (c.hOptLink ▸ c.optReplay.validate) (c.hMachLink ▸ c.machineReplay.validateMachineProgram)
    (machineAdmissible_of_runtime ha) hy
  have hInsns : c.machineReplay.whole = certifiedInsns c.optReplay.optProg
      c.machineReplay.entryReplay.fc (c.machineReplay.helperReplays.map (·.fc)) :=
    c.hMachLink ▸ c.machineReplay.hWhole
  have hz' : MachineHalts c.machineReplay.whole c.optReplay.optProg.rodata x z := by rwa [hInsns]
  have hout := hrep.transport ⟨hobs.1, hobs.2.1, fun addr hv => hobs.2.2 addr (hsep addr hv)⟩
  exact ⟨z, hz', hout.1, hout.2.1,
    fun addr had => hout.mem_eq addr (abiObservationInput_account_visible ha addr had),
    machineHalts_fault_free hz', fun other ho => machineHalts_deterministic _ _ _ _ _ ho hz'⟩

/-- **DIRECT-ABI AUDIT-SURFACE BRIDGE (`FullReplayCertificate.toChainRefines`)**: discharges
    the compiler-validator-free `LeanSVM.Svm.ChainRefines` theorem directly from a closed
    direct-ABI `FullReplayCertificate`, `ElfReplay.assemble_of_replay`, and `assemble_sound`. -/
theorem FullReplayCertificate.toChainRefines (c : FullReplayCertificate)
    (dispatch : Entrypoint) (cpiTcb : VerifyCpiHandler → Prop)
    (hUniq : SBPF.AssembleBridge.uniqueLabels (SBPF.AssembleBridge.labelNames c.machineReplay.whole.toList) = true)
    (hRegs : c.machineReplay.whole.toList.all SBPF.RawDecoder.insnRegsFit4 = true)
    (hCall32 : SBPF.AssembleBridge.callOffsetsFitInt32
      (SBPF.AssembleBridge.collectLabelsFrom c.machineReplay.whole.toList [] 0).1
      c.machineReplay.whole.toList 0 = true)
    (hSys : SBPF.AssembleBridge.noSyscallCollision c.machineReplay.whole = true)
    (hRoBound : (if c.optReplay.optProg.rodata.size > 0 then (8 : UInt64) else 0).toNat +
      c.optReplay.optProg.rodata.size ≤ STACK_MEM_LO.toNat)
    (hCpiPriv : ∀ cpi, cpiTcb cpi →
      HostRespectsPrivate
        (directSpillPriv c.optReplay.optProg c.frameCert c.machineReplay sbpfInitStackSp)
        cpi (fun _ _ => none))
    (hSource : SourceCorrespondenceOn RuntimeInputContract dispatch c.lowerReplay.monoProg
      c.lowerReplay.rodata)
    (hLower : ∀ (x : Input) (s : SvmState),
      RuntimeInputContract x s → x.initStackSp = sbpfInitStackSp →
      CertifiedEndToEnd.LowerEvidence.RefinementConditions
        c.toLowerEvidence c.lowerReplay.target (abiObservationInput x))
    (hErrNz : ∀ (x : Input) (s : SvmState) (errCode : UInt64) (post : SvmState),
      RuntimeInputContract x s → dispatch ACC_MEM_LO s = .err errCode post → errCode ≠ 0) :
    LeanSVM.Svm.ChainRefines c.elfBytes c.elfReplay.textChunk.bytes c.optReplay.optProg.rodata
      (if c.optReplay.optProg.rodata.size > 0 then 8 else 0) cpiTcb dispatch := by
  let priv := directSpillPriv c.optReplay.optProg c.frameCert c.machineReplay sbpfInitStackSp
  let roBase : UInt64 := if c.optReplay.optProg.rodata.size > 0 then 8 else 0
  have mkRun : ∀ (s : SvmState) (x : Input) (rc : UInt64) (post : SvmState),
      LeanSVM.Svm.ChainExecSpec c.optReplay.optProg.rodata roBase cpiTcb s x →
      SolanaM.runEntry (dispatch x.ptr) s = (rc, post) →
      ∃ z : Output, MachineHalts c.machineReplay.whole c.optReplay.optProg.rodata x z ∧
        z.retCode = rc ∧ AccMemEq (machineSvmState z) post := by
    intro s x rc post hExec hRun
    obtain ⟨ch, pId, metas, signers, ix, cpi, hsEq, hRic, hSp, hRo, hMir, hCpi⟩ := hExec
    let x' : Input := { x with privateRegion := priv }
    have hRic' : RuntimeInputContract x' s :=
      hRic.with_privateRegion priv (FullReplayCertificate.directSpillPriv_below_acc c)
    have hHostEq : x.hostState = s.toMeta := hRic.inputRep.2
    have hCpiEq : x'.hostState.cpiHandler = cpi := by
      change x.hostState.cpiHandler = cpi
      rw [hHostEq, hsEq]
      rfl
    have hRetEq : x'.hostState.cpiReturnDataHandler = fun _ _ => none := by
      change x.hostState.cpiReturnDataHandler = fun _ _ => none
      rw [hHostEq, hsEq]
      rfl
    have hPrivEq : x'.privateRegion = directSpillPriv c.optReplay.optProg c.frameCert c.machineReplay
        x'.initStackSp := by
      change priv = directSpillPriv c.optReplay.optProg c.frameCert c.machineReplay x.initStackSp
      rw [hSp]
    have hCpiPriv' : HostRespectsPrivate
        (directSpillPriv c.optReplay.optProg c.frameCert c.machineReplay x'.initStackSp)
        x'.hostState.cpiHandler x'.hostState.cpiReturnDataHandler := by
      rw [hCpiEq, hRetEq]
      change HostRespectsPrivate (directSpillPriv c.optReplay.optProg c.frameCert
        c.machineReplay x.initStackSp) cpi (fun _ _ => none)
      rw [hSp]
      exact hCpiPriv cpi hCpi
    obtain ⟨z, hHalts, hRc, _, hMem, _, _⟩ :=
      FullReplayCertificate.machineHalts_of_runEntry (fun _ _ h => h)
        (fun _ _ h => runtimeInputContract_abiObservation h)
        c dispatch hSource hRic' hSp hPrivEq (hRo ▸ hMir) (hRo ▸ hRoBound) hCpiPriv'
        (hLower x' s hRic' hSp) hRun
    exact ⟨z, machineHalts_with_privateRegion hHalts, hRc, fun addr hLo => hMem addr hLo⟩
  exact LeanSVM.Svm.ChainRefines.of_assembledMachine
    (asm := { bytes := c.elfReplay.textChunk.bytes, insnCount := c.elfReplay.textChunk.endPc })
    c.hReadback (ElfReplay.assemble_of_replay c.elfReplay) hUniq hRegs hCall32 hSys
    (fun s x post hExec hDisp => by
      have ⟨_, _, _, _, _, _, _, hRic, _, _, _, _⟩ := hExec
      have hRun : SolanaM.runEntry (dispatch x.ptr) s = (0, post) := by
        unfold SolanaM.runEntry
        rw [hRic.ptrEq, hDisp]
      exact mkRun s x 0 post hExec hRun)
    (fun s x errCode post hExec hDisp => by
      have ⟨_, _, _, _, _, _, _, hRic, _, _, _, _⟩ := hExec
      have hNz : errCode ≠ 0 := hErrNz x s errCode post hRic hDisp
      have hBeq : (errCode == 0) = false := beq_false_of_ne hNz
      have hRun : SolanaM.runEntry (dispatch x.ptr) s = (errCode, post) := by
        unfold SolanaM.runEntry
        rw [hRic.ptrEq, hDisp]
        simp only [hBeq, Bool.false_eq_true, ↓reduceIte]
      exact mkRun s x errCode post hExec hRun)

end LeanSVM.Compiler.ReplayCertDischarge

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Compiler.ReplayCertDischarge."
