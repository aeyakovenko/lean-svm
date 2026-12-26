/- LeanSVM.Compiler.StrictElfDischargeCursor (`lean-svm#73`, `lean-svm#173`):
   The certificate of one program: the cell replay of the lowering (`LowerProgramReplay`), the optimizer and
   machine replays, the ELF read-back and hash, the frame layout and the spill check, and what they prove together.
   Zero `Lean.Environment`. -/
import LeanSVM.Compiler.CellCalls
import LeanSVM.Compiler.StrictElfDischarge
import LeanSVM.Compiler.LowerProgramReplay
import LeanSVM.Compiler.HostSafeCert
import LeanSVM.Svm.Chain
import LeanSVM.Verify.Hygiene
set_option autoImplicit false
namespace LeanSVM.Compiler.StrictElfDischargeCursor
open LeanSVM SBPF Verify Compiler LowerObservation LowerSource LowerSemantics EntrypointSemantics LowerProofs
open LowerCertificate LowerScratchObs LowerABIEndToEnd LowerStackAlloc
open ProgramRefinement ProgramMachine ProgramEndToEnd ProgramBlockRefinement ProgramCallRefinement
open CertifiedElf CertifiedEmission CertifiedAdmissibility CertificateSHA256 CertificateSHA256Chunks
open ExecutionContract RuntimeFrameSafety SpillReachability RuntimeHostSafety RuntimeHostHandlers
open LowerSyscallFraming LowerProgramReplay LowerFactsReplay OptimizeReplay MachineReplay ElfReplay
open StrictElfDischarge LowerStackCell
open HostSafePrimitives HostSafeCert

/-! ## 1. Per-Frame Privacy -/
/-- Per-frame backend spill-private region induced by `FrameLayoutCert` and `MachineReplay`. -/
abbrev cursorSpillPriv (p : Program) (fcert : FrameLayoutCert) (mr : MachineReplay)
    (initStackSp : UInt64) : Ptr → Prop :=
  frameSpillPrivate p fcert mr.entryReplay.fc (mr.helperReplays.map (·.fc)) initStackSp

/-! ## 2. The certificate -/
/-- Replay certificate of one program. The facts in it are checked as data: no `computeRegFacts` or
    `computeNarrowFacts` equation is required. `cellClean` says that the source run reads no private byte; a program
    without stack buffers has none (`CellClean.of_no_alloc`), for the others `CellCheck.cellClean_of_check` gives it
    from the spill check. -/
structure FullCursorReplayCertificate where
  lowerReplay : LowerProgramReplay
  optReplay : OptProgramReplay
  hOptLink : optReplay.rawProg = lowerReplay.target
  machineReplay : MachineReplay
  hMachLink : machineReplay.prog = optReplay.optProg
  elfBytes : ByteArray
  elfReplay : ElfReplay machineReplay.whole optReplay.optProg.rodata elfBytes
  hReadback : verifyCertifiedElfBytes elfBytes elfReplay.textChunk.bytes optReplay.optProg.rodata = .ok ()
  elfSha256 : ByteArray
  shaTrace : SHA256Trace elfBytes elfSha256
  expectedSize : Nat
  expectedSha256Hex : String
  hSize : elfBytes.size = expectedSize
  hHex : CertificateSHA256.toHex elfSha256 = expectedSha256Hex
  frame : FrameLayoutCert
  hFrameLayout : checkFrameLayout frame optReplay.optProg = true
  hCertFrames : checkCertFrames frame machineReplay.entryReplay.fc
    (machineReplay.helperReplays.map (·.fc)) = true
  spillCert : SpillProgCert
  hSpillProgFrame : checkSpillProgFrame frame machineReplay.entryReplay.fc
    (machineReplay.helperReplays.map (·.fc)) (sbpfInitStackSp.toNat : Int) spillCert optReplay.optProg = true
  entryParam : VReg
  hSpillEntryParams : optReplay.optProg.entry.params = #[entryParam]
  hSpillEntryEnv : spillCert.entry.summary.calleeEntry = { entries := [(entryParam, .inputPtr 0 0)] }
  /-- The host calls keep `.rodata`, or are ones whose pointers the spill check has seen. -/
  sysRodataOk : ∀ (x : Input) (s : SvmState),
    RuntimeInputContract x s → x.initStackSp = sbpfInitStackSp →
    x.rodataBase.toNat + optReplay.optProg.rodata.size ≤ STACK_MEM_LO.toNat →
    SyscallRodataOk spillCert optReplay.optProg x
  hostSafe : ∀ (x : Input) (s : SvmState),
    RuntimeInputContract x s → x.initStackSp = sbpfInitStackSp →
    x.privateRegion = cursorSpillPriv optReplay.optProg frame machineReplay x.initStackSp →
    HostRespectsPrivate (cursorSpillPriv optReplay.optProg frame machineReplay x.initStackSp)
      x.hostState.cpiHandler x.hostState.cpiReturnDataHandler →
    HostSafePriv optReplay.optProg machineReplay.entryReplay.fc (machineReplay.helperReplays.map (·.fc))
      (cursorSpillPriv optReplay.optProg frame machineReplay x.initStackSp) x
  cellClean : ∀ (x : Input) (s : SvmState), (∃ specs ixLen, ValidSerializedInput s x.ptr specs ixLen) →
    x.ptr = ACC_MEM_LO → x.initMem = s.mem → Proofs.loadBytes x.initMem stackCell .b8 = 0 →
    x.initStackSp = sbpfInitStackSp → RodataMirror x.initMem x.rodataBase optReplay.optProg.rodata →
    x.rodataBase.toNat + optReplay.optProg.rodata.size ≤ STACK_MEM_LO.toNat →
    CellInvoke.CellCalls lowerReplay.target x → CellClean lowerReplay.target x

/-- Per-input certificate-specific runtime preconditions for per-frame `frameSpillPrivate` admissibility
    (kept separate from `RuntimeInputContract` so `StrictCursorDischargeSpecOn` never duplicates `P x s`). -/
structure CursorRuntimeInput (c : FullCursorReplayCertificate) (x : Input) : Prop where
  spEq : x.initStackSp = sbpfInitStackSp
  privEq : x.privateRegion = cursorSpillPriv c.optReplay.optProg c.frame c.machineReplay
    x.initStackSp
  rodata : RodataMirror x.initMem x.rodataBase c.optReplay.optProg.rodata
  roBound : x.rodataBase.toNat + c.optReplay.optProg.rodata.size ≤ STACK_MEM_LO.toNat
  cpiPriv : HostRespectsPrivate (cursorSpillPriv c.optReplay.optProg c.frame c.machineReplay
    x.initStackSp) x.hostState.cpiHandler x.hostState.cpiReturnDataHandler
  cellCalls : CellInvoke.CellCalls c.lowerReplay.target x

namespace FullCursorReplayCertificate
def toLowerEvidence (c : FullCursorReplayCertificate) : LowerEvidence :=
  ⟨c.lowerReplay.monoProg, c.lowerReplay.rodata, c.lowerReplay.cert⟩
def toCompileResult (c : FullCursorReplayCertificate) : CertifiedCompileResult :=
  ⟨⟨c.optReplay.optProg.entry.name, c.elfBytes, c.machineReplay.whole, c.elfReplay.textChunk.endPc,
    c.elfReplay.textChunk.bytes.size, c.optReplay.optProg.rodata.size,
    c.machineReplay.entryReplay.fc.alloc.totalStackBytes, c.machineReplay.entryReplay.fc.alloc.spillCount,
    c.machineReplay.helperReplays.length, 0, c.elfBytes.size, "", "", ""⟩,
   c.lowerReplay.target, c.optReplay.optProg, c.optReplay.cert, c.machineReplay.entryReplay.fc,
   c.machineReplay.helperReplays.map (·.fc), c.machineReplay.whole, c.elfBytes, true, true,
   c.optReplay.cert.entryTrace.length, true, some c.toLowerEvidence, true⟩
/-- Exact ELF + SHA-256 `ArtifactBinding` from `FullCursorReplayCertificate`. -/
theorem toArtifactBinding (c : FullCursorReplayCertificate) :
    ArtifactBinding ⟨c.elfBytes, c.expectedSha256Hex, c.elfReplay.textChunk.bytes⟩
      c.machineReplay.whole c.optReplay.optProg.rodata :=
  c.elfReplay.artifactBinding c.hReadback c.shaTrace c.hHex
/-- Compose M10, M11b (`reach_access_disjoint_frameSpills`), and M12 (`reach_host_spillFrame_priv`)
    into `RuntimeAdmissibility` under per-frame `frameSpillPrivate`. -/
theorem toRuntimeAdmissibility (c : FullCursorReplayCertificate) {x : Input} {s : SvmState}
    (hContract : RuntimeInputContract x s) (hIn : CursorRuntimeInput c x) :
    RuntimeAdmissibility c.optReplay.optProg c.machineReplay.entryReplay.fc
      (c.machineReplay.helperReplays.map (·.fc)) x :=
  runtimeAdmissibility_of_frameSpill c.hFrameLayout c.hCertFrames c.hSpillProgFrame
    c.hSpillEntryParams c.hSpillEntryEnv hContract hIn.spEq hIn.privEq hIn.rodata hIn.roBound
    hIn.cpiPriv (c.sysRodataOk x s hContract hIn.spEq hIn.roBound)
    (c.hostSafe x s hContract hIn.spEq hIn.privEq hIn.cpiPriv)
/-- Every per-frame spill-private address of a valid `FullCursorReplayCertificate` lies strictly
    below `ACC_MEM_LO`. -/
theorem cursorSpillPriv_below_acc (c : FullCursorReplayCertificate) :
    ∀ addr : UInt64,
      cursorSpillPriv c.optReplay.optProg c.frame c.machineReplay sbpfInitStackSp addr →
      addr.toNat < ACC_MEM_LO.toNat := by
  have hL := c.hFrameLayout
  simp only [checkFrameLayout, Bool.and_eq_true, decide_eq_true_eq] at hL
  have hB := sbpfInitStackSp_frame_bounds hL.1.1.2 hL.1.1.1
  intro addr hP
  exact Nat.lt_trans (frameSpillPrivate_subset_backendPrivate hL.1.1.2 c.hCertFrames hB.1 hB.2 hP).2
    (by decide)
/-- Computable bundled assembler + `.rodata` bridge check for `toChainRefines_of_tcb`. -/
def checkAsmBridge (c : FullCursorReplayCertificate) : Bool :=
  SBPF.AssembleBridge.uniqueLabels (SBPF.AssembleBridge.labelNames c.machineReplay.whole.toList) &&
  c.machineReplay.whole.toList.all SBPF.RawDecoder.insnRegsFit4 &&
  SBPF.AssembleBridge.callOffsetsFitInt32
    (SBPF.AssembleBridge.collectLabelsFrom c.machineReplay.whole.toList [] 0).1
    c.machineReplay.whole.toList 0 &&
  SBPF.AssembleBridge.noSyscallCollision c.machineReplay.whole &&
  decide ((if c.optReplay.optProg.rodata.size > 0 then (8 : UInt64) else 0).toNat +
    c.optReplay.optProg.rodata.size ≤ STACK_MEM_LO.toNat)
end FullCursorReplayCertificate

/-! ## 3. What the front end owes (`NamedFrontendTcb`) -/
/-- What the certificate does not check about the program: that the extracted source computes `dispatch`, and that
    `dispatch` never fails with the code 0. -/
structure NamedFrontendTcb (c : FullCursorReplayCertificate) (dispatch : Entrypoint) : Prop where
  sourceCorrespondence :
    SourceCorrespondenceOrRefusesOn (fun x s => RuntimeInputContract x s ∧ x.initStackSp = sbpfInitStackSp)
      dispatch c.lowerReplay.monoProg c.lowerReplay.rodata
  errNonZero : ∀ (x : Input) (s : SvmState) (errCode : UInt64) (post : SvmState),
    RuntimeInputContract x s → x.initStackSp = sbpfInitStackSp →
    dispatch ACC_MEM_LO s = .err errCode post → errCode ≠ 0
  /-- What the stack cell asks of the calls to other programs. A program that calls none, or has no `alloc`, leaves
  this out. -/
  cellCalls : ∀ (x : Input) (s : SvmState), RuntimeInputContract x s → x.initStackSp = sbpfInitStackSp →
    HostRespectsPrivate (CellByte true) x.hostState.cpiHandler x.hostState.cpiReturnDataHandler →
    CellInvoke.CellCalls c.lowerReplay.target x := by
      exact fun _ _ _ _ _ => LeanSVM.Compiler.CellInvoke.of_free (by decide +kernel)

theorem FullCursorReplayCertificate.machineHalts_of_lowered (c : FullCursorReplayCertificate)
    {x : Input} {post : SvmState} {rc : UInt64} {priv : Input → Ptr → Prop}
    (ha : RuntimeAdmissibility c.optReplay.optProg c.machineReplay.entryReplay.fc
      (c.machineReplay.helperReplays.map (·.fc)) x)
    (hl : LowerRefinesCursorAt priv c.lowerReplay.monoProg c.lowerReplay.rodata c.lowerReplay.target
      (abiObservationInput x))
    (hsub : ∀ addr, priv (abiObservationInput x) addr → addr.toNat < ACC_MEM_LO.toNat)
    (hRun : ∃ y, MonoHalts c.lowerReplay.monoProg c.lowerReplay.rodata (abiObservationInput x) y ∧
      OutputRep (abiObservationInput x) y rc post) :
    ∃ z, MachineHalts c.machineReplay.whole c.optReplay.optProg.rodata x z ∧
      z.retCode = rc ∧ observeHost z.finalHost = observeHost post.toMeta ∧
      (∀ addr, ACC_MEM_LO.toNat ≤ addr.toNat → z.finalMem addr = post.mem addr) ∧
      (∀ n, (machineRun c.machineReplay.whole c.optReplay.optProg.rodata n (initState x)).status ≠ .trapped) ∧
      (∀ other, MachineHalts c.machineReplay.whole c.optReplay.optProg.rodata x other → other = z) := by
  let xa := abiObservationInput x
  obtain ⟨y, hy, hrep⟩ := hRun
  obtain ⟨z, hz, hobs⟩ := compose_validated_lower_and_machine_cursor_obs (spillPriv := fun _ => x.privateRegion) hl
    (c.hOptLink ▸ c.optReplay.validate) (c.hMachLink ▸ c.machineReplay.validateMachineProgram)
    (machineAdmissible_of_runtime ha) hy
  have hz' : MachineHalts c.machineReplay.whole c.optReplay.optProg.rodata x z := by
    rwa [show c.machineReplay.whole = certifiedInsns c.optReplay.optProg c.machineReplay.entryReplay.fc
      (c.machineReplay.helperReplays.map (·.fc)) from c.hMachLink ▸ c.machineReplay.hWhole]
  have hmem : ∀ addr : UInt64, ACC_MEM_LO.toNat ≤ addr.toNat → z.finalMem addr = post.mem addr := by
    intro addr had
    have hv : ¬ xa.privateRegion addr := abiObservationInput_account_visible ha addr had
    have hsep : ¬ CombinedPrivate priv (fun _ => x.privateRegion) xa addr := fun hp =>
      hp.elim (fun h => absurd (hsub addr h) (by omega)) (fun h => hv (Or.inr h))
    exact (hobs.2.2 addr hsep).symm.trans (hrep.2.2 addr hv)
  exact ⟨z, hz', hobs.1.symm.trans hrep.1, hobs.2.1.symm.trans (congrArg observeHost hrep.2.1), hmem,
    machineHalts_fault_free hz', fun other ho => machineHalts_deterministic _ _ _ _ _ ho hz'⟩

/-- A top-level input of the certificate reads no private byte. -/
theorem FullCursorReplayCertificate.clean_of_contract (c : FullCursorReplayCertificate) {x : Input} {s : SvmState}
    (hContract : RuntimeInputContract x s) (hIn : CursorRuntimeInput c x) :
    CellClean c.lowerReplay.target (abiObservationInput x) :=
  have h := runtimeInputContract_abiObservation hContract
  c.cellClean (abiObservationInput x) s h.serializedValid h.ptrEq h.inputRep.1 h.stackZero hIn.spEq hIn.rodata
    hIn.roBound hIn.cellCalls

/-- Refinement step from `RuntimeAdmissibility` and one source run, independent of which
    input contract produced them (shared by top-level and CPI-callee entry). -/
theorem FullCursorReplayCertificate.machineHalts_of_admissible (c : FullCursorReplayCertificate)
    {x : Input} {post : SvmState} {rc : UInt64}
    (ha : RuntimeAdmissibility c.optReplay.optProg c.machineReplay.entryReplay.fc
      (c.machineReplay.helperReplays.map (·.fc)) x)
    (clean : CellClean c.lowerReplay.target (abiObservationInput x))
    (start : x.hostState.stackSp = stackCell) (zero : Proofs.loadBytes x.initMem stackCell .b8 = 0)
    (hRun : ∃ y, MonoHalts c.lowerReplay.monoProg c.lowerReplay.rodata (abiObservationInput x) y ∧
      OutputRep (abiObservationInput x) y rc post) :
    ∃ z, MachineHalts c.machineReplay.whole c.optReplay.optProg.rodata x z ∧
      z.retCode = rc ∧ observeHost z.finalHost = observeHost post.toMeta ∧
      (∀ addr, ACC_MEM_LO.toNat ≤ addr.toNat → z.finalMem addr = post.mem addr) ∧
      (∀ n, (machineRun c.machineReplay.whole c.optReplay.optProg.rodata n (initState x)).status ≠ .trapped) ∧
      (∀ other, MachineHalts c.machineReplay.whole c.optReplay.optProg.rodata x other → other = z) :=
  c.machineHalts_of_lowered ha
    (c.lowerReplay.cell_sound (abiObservationInput x) clean start zero)
    (fun _ h => cellPriv_below_acc h) hRun

/-- One source run of a top-level input is one machine run. -/
theorem FullCursorReplayCertificate.machineHalts_of_runEntry {P : Input → SvmState → Prop}
    (hImpl : ∀ x s, P x s → RuntimeInputContract x s)
    (hAbi : ∀ x s, P x s → P (abiObservationInput x) s)
    (c : FullCursorReplayCertificate) (dispatch : Entrypoint)
    (hSource : SourceCorrespondenceOn P dispatch c.lowerReplay.monoProg c.lowerReplay.rodata)
    {x : Input} {s post : SvmState} {rc : UInt64}
    (hP : P x s) (hIn : CursorRuntimeInput c x)
    (hr : SolanaM.runEntry (dispatch x.ptr) s = (rc, post)) :
    ∃ z, MachineHalts c.machineReplay.whole c.optReplay.optProg.rodata x z ∧
      z.retCode = rc ∧ observeHost z.finalHost = observeHost post.toMeta ∧
      (∀ addr, ACC_MEM_LO.toNat ≤ addr.toNat → z.finalMem addr = post.mem addr) ∧
      (∀ n, (machineRun c.machineReplay.whole c.optReplay.optProg.rodata n (initState x)).status ≠ .trapped) ∧
      (∀ other, MachineHalts c.machineReplay.whole c.optReplay.optProg.rodata x other → other = z) := by
  have h := hImpl x s hP
  have hContractAbi := runtimeInputContract_abiObservation h
  exact c.machineHalts_of_admissible (c.toRuntimeAdmissibility h hIn) (c.clean_of_contract h hIn)
    (stackStart_of h.inputRep.2 h.modelStackStart) h.stackZero
    (hSource (abiObservationInput x) s hContractAbi.inputRep (hAbi x s hP) rc post hr)

private theorem machineHalts_with_privateRegion {insns : Array Insn} {rodata : ByteArray}
    {x : Input} {z : Output} {priv : Ptr → Prop}
    (h : MachineHalts insns rodata { x with privateRegion := priv } z) :
    MachineHalts insns rodata x z := by
  rcases h with ⟨s0, sN, hIn, hRun, hOut⟩
  exact ⟨s0, sN, hIn, hRun, hOut⟩

/-- **AUDIT-SURFACE BRIDGE (`FullCursorReplayCertificate.toChainRefines`)**: discharges the
    compiler-validator-free `LeanSVM.Svm.ChainRefines` theorem directly from a closed
    `FullCursorReplayCertificate`, `ElfReplay.assemble_of_replay`, and `assemble_sound`, keeping
    `FullCursorReplayCertificate` and `CursorRuntimeInput` strictly proof-only
    (zero compiler symbols in the resulting `ChainRefines` statement). -/
theorem FullCursorReplayCertificate.toChainRefines (c : FullCursorReplayCertificate)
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
        (cursorSpillPriv c.optReplay.optProg c.frame c.machineReplay sbpfInitStackSp)
        cpi (fun _ _ => none))
    (hSource : SourceCorrespondenceOn RuntimeInputContract dispatch c.lowerReplay.monoProg
      c.lowerReplay.rodata)
    (hCalls : ∀ (x : Input) (s : SvmState), RuntimeInputContract x s → x.initStackSp = sbpfInitStackSp →
      cpiTcb x.hostState.cpiHandler → x.hostState.cpiReturnDataHandler = (fun _ _ => none) →
      CellInvoke.CellCalls c.lowerReplay.target x)
    (hErrNz : ∀ (x : Input) (s : SvmState) (errCode : UInt64) (post : SvmState),
      RuntimeInputContract x s → dispatch ACC_MEM_LO s = .err errCode post → errCode ≠ 0) :
    LeanSVM.Svm.ChainRefines c.elfBytes c.elfReplay.textChunk.bytes c.optReplay.optProg.rodata
      (if c.optReplay.optProg.rodata.size > 0 then 8 else 0) cpiTcb dispatch := by
  let priv := cursorSpillPriv c.optReplay.optProg c.frame c.machineReplay sbpfInitStackSp
  let roBase : UInt64 := if c.optReplay.optProg.rodata.size > 0 then 8 else 0
  have mkRun : ∀ (s : SvmState) (x : Input) (rc : UInt64) (post : SvmState),
      LeanSVM.Svm.ChainExecSpec c.optReplay.optProg.rodata roBase cpiTcb s x →
      SolanaM.runEntry (dispatch x.ptr) s = (rc, post) →
      ∃ z : Output, MachineHalts c.machineReplay.whole c.optReplay.optProg.rodata x z ∧
        z.retCode = rc ∧ AccMemEq (machineSvmState z) post := by
    intro s x rc post hExec hRun
    obtain ⟨ch, pId, metas, signers, ix, cpi, hsEq, hRic, hSp, hRo, hMir, hCpi⟩ := hExec
    let x' : Input := { x with privateRegion := priv }
    have hRic' : RuntimeInputContract x' s := hRic.with_privateRegion priv c.cursorSpillPriv_below_acc
    have hHostEq : x.hostState = s.toMeta := hRic.inputRep.2
    have hCpiEq : x'.hostState.cpiHandler = cpi := by
      change x.hostState.cpiHandler = cpi
      rw [hHostEq, hsEq]
      rfl
    have hRetEq : x'.hostState.cpiReturnDataHandler = fun _ _ => none := by
      change x.hostState.cpiReturnDataHandler = fun _ _ => none
      rw [hHostEq, hsEq]
      rfl
    have hIn' : CursorRuntimeInput c x' :=
      { spEq := hSp
        privEq := by
          change priv = cursorSpillPriv c.optReplay.optProg c.frame c.machineReplay x.initStackSp
          rw [hSp]
        rodata := hRo ▸ hMir
        roBound := hRo ▸ hRoBound
        cpiPriv := by
          rw [hCpiEq, hRetEq]
          change HostRespectsPrivate (cursorSpillPriv c.optReplay.optProg c.frame
            c.machineReplay x.initStackSp) cpi (fun _ _ => none)
          rw [hSp]
          exact hCpiPriv cpi hCpi
        cellCalls := hCalls x' s hRic' hSp (hCpiEq ▸ hCpi) hRetEq }
    obtain ⟨z, hHalts, hRc, _, hMem, _, _⟩ :=
      c.machineHalts_of_runEntry (fun _ _ h => h) (fun _ _ h => runtimeInputContract_abiObservation h)
        dispatch hSource hRic' hIn' hRun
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

/-- **CLEAN AUDITOR-FACING BRIDGE (`FullCursorReplayCertificate.toChainRefines_of_tcb`)**:
    Discharges `LeanSVM.Svm.ChainRefines` using ONLY `c.checkAsmBridge = true`, CPI privacy,
    and the explicit `NamedFrontendTcb` record (facts-as-data, ZERO `computeRegFacts`,
    ZERO `computeNarrowFacts`). -/
theorem FullCursorReplayCertificate.toChainRefines_of_tcb (c : FullCursorReplayCertificate)
    (dispatch : Entrypoint) (cpiTcb : VerifyCpiHandler → Prop)
    (hAsm : c.checkAsmBridge = true)
    (hCell : ∀ cpi, cpiTcb cpi → HostRespectsPrivate (CellByte true) cpi (fun _ _ => none))
    (hCpiPriv : ∀ cpi, cpiTcb cpi →
      HostRespectsPrivate
        (cursorSpillPriv c.optReplay.optProg c.frame c.machineReplay sbpfInitStackSp)
        cpi (fun _ _ => none))
    (hTcb : NamedFrontendTcb c dispatch)
    (never : ∀ (x : Input) (s : SvmState), RuntimeInputContract x s → x.initStackSp = sbpfInitStackSp →
      ¬ SourceRefuses c.lowerReplay.monoProg c.lowerReplay.rodata x) :
    LeanSVM.Svm.ChainRefines c.elfBytes c.elfReplay.textChunk.bytes c.optReplay.optProg.rodata
      (if c.optReplay.optProg.rodata.size > 0 then 8 else 0) cpiTcb dispatch := by
  simp only [FullCursorReplayCertificate.checkAsmBridge, Bool.and_eq_true, decide_eq_true_eq] at hAsm
  let priv := cursorSpillPriv c.optReplay.optProg c.frame c.machineReplay sbpfInitStackSp
  let roBase : UInt64 := if c.optReplay.optProg.rodata.size > 0 then 8 else 0
  have mkRun : ∀ (s : SvmState) (x : Input) (rc : UInt64) (post : SvmState),
      LeanSVM.Svm.ChainExecSpec c.optReplay.optProg.rodata roBase cpiTcb s x →
      SolanaM.runEntry (dispatch x.ptr) s = (rc, post) →
      ∃ z : Output, MachineHalts c.machineReplay.whole c.optReplay.optProg.rodata x z ∧
        z.retCode = rc ∧ AccMemEq (machineSvmState z) post := by
    intro s x rc post hExec hRun
    obtain ⟨ch, pId, metas, signers, ix, cpi, hsEq, hRic, hSp, hRo, hMir, hCpi⟩ := hExec
    let x' : Input := { x with privateRegion := priv }
    have hRic' : RuntimeInputContract x' s := hRic.with_privateRegion priv c.cursorSpillPriv_below_acc
    have hHostEq : x.hostState = s.toMeta := hRic.inputRep.2
    have hCpiEq : x'.hostState.cpiHandler = cpi := by
      change x.hostState.cpiHandler = cpi
      rw [hHostEq, hsEq]
      rfl
    have hRetEq : x'.hostState.cpiReturnDataHandler = fun _ _ => none := by
      change x.hostState.cpiReturnDataHandler = fun _ _ => none
      rw [hHostEq, hsEq]
      rfl
    have hIn' : CursorRuntimeInput c x' :=
      { spEq := hSp
        privEq := by
          change priv = cursorSpillPriv c.optReplay.optProg c.frame c.machineReplay x.initStackSp
          rw [hSp]
        rodata := hRo ▸ hMir
        roBound := hRo ▸ hAsm.2
        cpiPriv := by
          rw [hCpiEq, hRetEq]
          change HostRespectsPrivate (cursorSpillPriv c.optReplay.optProg c.frame
            c.machineReplay x.initStackSp) cpi (fun _ _ => none)
          rw [hSp]
          exact hCpiPriv cpi hCpi
        cellCalls := hTcb.cellCalls x' s hRic' hSp (by
          rw [hCpiEq, hRetEq]
          exact hCell cpi hCpi) }
    obtain ⟨z, hHalts, hRc, _, hMem, _, _⟩ :=
      c.machineHalts_of_runEntry (fun _ _ h => h.1)
        (fun _ _ h => ⟨runtimeInputContract_abiObservation h.1, h.2⟩)
        dispatch (hTcb.sourceCorrespondence.of_never fun x s h => never x s h.1 h.2) ⟨hRic', hSp⟩ hIn' hRun
    exact ⟨z, machineHalts_with_privateRegion hHalts, hRc, fun addr hLo => hMem addr hLo⟩
  exact LeanSVM.Svm.ChainRefines.of_assembledMachine
    (asm := { bytes := c.elfReplay.textChunk.bytes, insnCount := c.elfReplay.textChunk.endPc })
    c.hReadback (ElfReplay.assemble_of_replay c.elfReplay) hAsm.1.1.1.1 hAsm.1.1.1.2 hAsm.1.1.2 hAsm.1.2
    (fun s x post hExec hDisp => by
      have ⟨_, _, _, _, _, _, _, hRic, _, _, _, _⟩ := hExec
      have hRun : SolanaM.runEntry (dispatch x.ptr) s = (0, post) := by
        unfold SolanaM.runEntry
        rw [hRic.ptrEq, hDisp]
      exact mkRun s x 0 post hExec hRun)
    (fun s x errCode post hExec hDisp => by
      have ⟨_, _, _, _, _, _, _, hRic, hSp, _, _, _⟩ := hExec
      have hNz : errCode ≠ 0 := hTcb.errNonZero x s errCode post hRic hSp hDisp
      have hBeq : (errCode == 0) = false := beq_false_of_ne hNz
      have hRun : SolanaM.runEntry (dispatch x.ptr) s = (errCode, post) := by
        unfold SolanaM.runEntry
        rw [hRic.ptrEq, hDisp]
        simp only [hBeq, Bool.false_eq_true, ↓reduceIte]
      exact mkRun s x errCode post hExec hRun)

/-- **0-CPI CONVENIENCE BRIDGE (`FullCursorReplayCertificate.toChainRefines_defaultCpi`)**:
    Specializes `toChainRefines_of_tcb` to `cpiTcb := (· = defaultCpiHandler)` (for pure
    account-processing programs such as `Percolator.Matcher`). -/
theorem FullCursorReplayCertificate.toChainRefines_defaultCpi (c : FullCursorReplayCertificate)
    (dispatch : Entrypoint) (hAsm : c.checkAsmBridge = true)
    (hTcb : NamedFrontendTcb c dispatch)
    (never : ∀ (x : Input) (s : SvmState), RuntimeInputContract x s → x.initStackSp = sbpfInitStackSp →
      ¬ SourceRefuses c.lowerReplay.monoProg c.lowerReplay.rodata x) :
    LeanSVM.Svm.ChainRefines c.elfBytes c.elfReplay.textChunk.bytes c.optReplay.optProg.rodata
      (if c.optReplay.optProg.rodata.size > 0 then 8 else 0)
      (fun cpi => cpi = defaultCpiHandler) dispatch :=
  c.toChainRefines_of_tcb dispatch (fun cpi => cpi = defaultCpiHandler) hAsm
    (fun _cpi hEq => hEq ▸ defaultCpiHandler_respects_private _)
    (fun _cpi hEq => hEq ▸ defaultCpiHandler_respects_private _) hTcb never

/-! ## 4. Concrete Zero-Premise Non-Vacuous Witness -/
/-- Concrete entrypoint that succeeds at once. -/
def okEntry : Entrypoint := fun _ => pure ()
def cursorWitnessCode0 : MonoCode := .letBind 2 (.ctor 0 [.erased, .erased]) (.ret 2)
def cursorWitnessMono : MonoProgram := ⟨`entry, [⟨`entry, [0], cursorWitnessCode0⟩]⟩
theorem cursorWitness_sourceCorr : SourceCorrespondence okEntry cursorWitnessMono [] := by
  intro x s hi rc post hr
  dsimp only [SolanaM.runEntry, okEntry, Pure.pure] at hr
  cases hr
  refine ⟨⟨0, x.initMem, x.hostState⟩, .step (.letVal rfl) (.step (.retTop rfl) (.refl _)),
    OutputRep.of_exact rfl hi.2 hi.1⟩
def cursorWitnessBlock : Block := ⟨0, #[], #[.constImm 2 0], .ret 2⟩
def cursorWitnessFunc : Func :=
  { name := "entry", labelPrefix := "entry", isEntry := true, params := #[0],
    nextVReg := 3, stackAllocBytes := 0, blocks := #[cursorWitnessBlock] }
def cursorWitnessProg : Program := { entry := cursorWitnessFunc, helpers := #[], rodata := ByteArray.empty }
def cursorWitnessLowerCert : LowerCertificate.LowerCert :=
  ⟨#[⟨0, cursorWitnessCode0, ⟨none, 0, 0⟩, [(0, .reg 0)], [], some 0, .layout, [1], .direct none⟩,
     ⟨1, .ret 2, ⟨none, 0, 0⟩, [(2, .ctorTag 0 [.erased, .erased])], [], some 0, .ret, [], .direct none⟩], 0, #[]⟩
def cursorWitnessLowerReplay : LowerProgramReplay :=
  ⟨cursorWitnessMono, [], cursorWitnessProg, cursorWitnessLowerCert,
   CheckedRegFacts.ofParts cursorWitnessProg (LowerRegFacts.computeRegFacts cursorWitnessProg)
     (by decide) (by decide) [] rfl,
   CheckedNarrowFacts.ofParts cursorWitnessProg (LowerNarrowMask.computeNarrowFacts cursorWitnessProg)
     (by decide) (by decide) [] rfl,
   by decide, by decide, by decide, by decide, by decide, by decide, by decide,
   ⟨none, by decide⟩, [], rfl, by decide⟩
def cursorWitnessOptReplay : OptProgramReplay :=
  ⟨cursorWitnessProg, cursorWitnessProg, ⟨[], #[], []⟩, FunctionOptReplay.refl cursorWitnessFunc, [],
   rfl, rfl, rfl, rfl, rfl, rfl, checkPrunedHelpers_of_eq rfl, rfl⟩
def cursorWitnessFuncCert : FuncCert :=
  ⟨cursorWitnessFunc, ⟨(({} : Std.HashMap VReg Loc).insert 0 (.reg .r1)).insert 2 (.imm 0),
    #[cursorWitnessBlock], 0, 0, false⟩, [(0, [])], [(0, [])]⟩
def cursorWitnessInsns : Array Insn :=
  #[.label "entrypoint", .alu64Imm .mov .r0 0, .exit]
def cursorWitnessMachReplay : MachineReplay :=
  let br : BlockReplay := ⟨cursorWitnessProg, ⟨cursorWitnessInsns, cursorWitnessFuncCert, 0, cursorWitnessBlock, 0,
    Nat.zero_le _, by cbv, by cbv, by cbv⟩, by cbv, by cbv⟩
  ⟨cursorWitnessProg, cursorWitnessInsns,
   ⟨cursorWitnessProg, cursorWitnessInsns, cursorWitnessFunc, cursorWitnessFuncCert, 0, rfl, rfl, rfl,
    by cbv, rfl, by cbv, by cbv, by cbv, by cbv, by cbv, by cbv, [br],
    fun _ hbr => by cases List.mem_singleton.mp hbr
                    exact ⟨rfl, rfl, rfl, rfl⟩,
    fun b hb => by change b ∈ [cursorWitnessBlock] ++ [cursorWitnessBlock] at hb
                   simp only [List.mem_append, or_self, List.mem_singleton] at hb
                   exact ⟨br, List.mem_cons_self .., hb.symm⟩⟩,
   [], by cbv, rfl, rfl, rfl, rfl, rfl, rfl, trivial, by cbv⟩
def cursorWitnessLabels : LabelTableWitness := ⟨cursorWitnessInsns.toList, [], 0, [("entrypoint", 0)], 2, rfl⟩
def cursorWitnessText : TextChunkWitness cursorWitnessLabels.finalLabels 0 0 :=
  ⟨cursorWitnessInsns.toList, 0, 2,
    match encodeSegment [("entrypoint", 0)] 0 0 0 cursorWitnessInsns.toList with
    | .ok (b, _) => b | .error _ => ByteArray.empty, rfl⟩
def cursorWitnessElf : ByteArray :=
  elfHeaderPrefix ByteArray.empty cursorWitnessText.bytes.size ++ cursorWitnessText.bytes ++
    elfSectionSuffix ByteArray.empty cursorWitnessText.bytes.size
private theorem cursorWitness_readback :
    verifyCertifiedElfBytes cursorWitnessElf cursorWitnessText.bytes ByteArray.empty = .ok () := by
  have h : (verifyCertifiedElfBytes cursorWitnessElf cursorWitnessText.bytes ByteArray.empty).isOk = true := by
    decide +kernel
  cases hr : verifyCertifiedElfBytes cursorWitnessElf cursorWitnessText.bytes ByteArray.empty with
  | ok u => cases u
            rfl
  | error _ => exact Bool.noConfusion (hr ▸ h)
def cursorWitnessShaChunk : SHA256Chunk :=
  ⟨Verify.sha256Pad cursorWitnessElf.data.toList, (cursorWitnessElf.data.toList.length + 72) / 64,
    Verify.sha256InitState,
    Verify.sha256CompressBlocks _ (Verify.sha256Pad cursorWitnessElf.data.toList) Verify.sha256InitState,
    sha256Pad_length _, rfl⟩
/-- Complete kernel-checked `FullCursorReplayCertificate` for `okEntry`. -/
def witnessFullCursorCert : FullCursorReplayCertificate :=
  let dig := ByteArray.mk (Verify.sha256StateToBytes cursorWitnessShaChunk.finalState).toArray
  ⟨cursorWitnessLowerReplay, cursorWitnessOptReplay, rfl, cursorWitnessMachReplay, rfl,
   cursorWitnessElf, ⟨cursorWitnessLabels, cursorWitnessText, rfl, rfl, rfl, rfl, rfl, rfl⟩,
   cursorWitness_readback, dig, ⟨cursorWitnessShaChunk, rfl, rfl, rfl⟩, cursorWitnessElf.size,
   CertificateSHA256.toHex dig, rfl, rfl, ⟨0, 128, 0, []⟩, by decide, by decide,
   ⟨0x200000000,
    { blocks := [(0, { entries := [(0, .inputPtr 0 0)] })],
      summary := ⟨#[0], { entries := [(0, .inputPtr 0 0)] }, .const 0, [], [], false, false, .unknown, .unknown⟩ },
    [], false, none⟩,
   by decide, 0, rfl, rfl,
   fun _ _ _ _ _ => .inl (syscallPreservesRodata_of_checkHostSafePure (by decide)),
   fun _ _ _ _ _ _ => hostSafe_of_checkHostSafePure (by decide),
   fun _ _ _ _ _ _ _ _ _ _ => CellClean.of_no_alloc (by decide)⟩
/-- Zero-premise compiler-discharged `LeanSVM.Svm.ChainRefines` witness for `okEntry`: composes `witnessFullCursorCert` (`LowerProgramReplay
    .cell` + `OptProgramReplay` + `MachineReplay` + `ElfReplay` + `SpillProgCert`) through `assemble_sound` into the compiler-validator-free `ChainRefines`
    statement with ZERO `hOk`/`hErr` refinement premises. -/
theorem witness_ok_chainRefines :
    LeanSVM.Svm.ChainRefines cursorWitnessElf cursorWitnessText.bytes ByteArray.empty 0
      (fun cpi => cpi = defaultCpiHandler) okEntry :=
  witnessFullCursorCert.toChainRefines okEntry (fun cpi => cpi = defaultCpiHandler)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (fun cpi hEq => hEq ▸ defaultCpiHandler_respects_private _)
    (fun x s hi _ rc post hr => cursorWitness_sourceCorr x s hi rc post hr)
    (fun _ _ _ _ _ _ => CellInvoke.of_free (by decide))
    (fun _ s _ _ _ hErr => by
      dsimp only [okEntry, Pure.pure, SolanaM.pure] at hErr
      cases hErr)
end LeanSVM.Compiler.StrictElfDischargeCursor
open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Compiler.StrictElfDischargeCursor."
