/- LeanSVM.Compiler.StrictElfDischargeCursor (M15-cursor, `#169` / `lean-svm#73`):
   Capstone strict ELF discharge for `.cursorScratch` lowering + per-frame `frameSpillPrivate`
   (`stackAllocBytes > 0`, `.rodataLoad`, M10 `FrameLayoutCert`, M11b `checkSpillProgFrame`,
   M12 `SyscallArgsSafe` / `HostMemoryContract`, M13a-d `CursorReplayBundle`, and
   `LowerReachEndToEnd.checkedCursorRuntimeObligations_of_replay`). Zero `Lean.Environment`. -/
import LeanSVM.Compiler.StrictElfDischarge
import LeanSVM.Compiler.LowerReachEndToEnd
import LeanSVM.Compiler.HostSafeCert
import LeanSVM.Svm.Chain
import LeanSVM.Verify.CheckedProgramAutoCore
import LeanSVM.Verify.Hygiene
set_option autoImplicit false
namespace LeanSVM.Compiler.StrictElfDischargeCursor
open LeanSVM SBPF Verify Compiler LowerObservation LowerSource LowerSemantics EntrypointSemantics LowerProofs
open LowerCertificate LowerScratchObs LowerABIEndToEnd LowerCursorDisplaced LowerStackAlloc
open ProgramRefinement ProgramMachine ProgramEndToEnd ProgramBlockRefinement ProgramCallRefinement
open CertifiedElf CertifiedEmission CertifiedAdmissibility CertificateSHA256 CertificateSHA256Chunks
open ExecutionContract RuntimeFrameSafety SpillReachability RuntimeHostSafety RuntimeHostHandlers
open LowerSyscallFraming LowerProgramReplay LowerFactsReplay OptimizeReplay MachineReplay ElfReplay
open LowerReachSafety LowerReachAlloc LowerReachClock LowerReachEndToEnd StrictElfDischarge CheckedProgramAuto
open HostSafePrimitives HostSafeCert

/-! ## 1. Per-Frame Privacy, Static Source Checkers & Source Cursor Obligations -/
/-- Per-frame backend spill-private region induced by `FrameLayoutCert` and `MachineReplay`. -/
abbrev cursorSpillPriv (p : Program) (fcert : FrameLayoutCert) (mr : MachineReplay)
    (initStackSp : UInt64) : Ptr → Prop :=
  frameSpillPrivate p fcert mr.entryReplay.fc (mr.helperReplays.map (·.fc)) initStackSp

/-- Syntactic check that a `MonoCode` contains zero `LeanSVM.rawStackAlloc` calls. -/
def monoCodeHasNoStackAlloc : MonoCode → Bool
  | .letBind _ (.app fn _) body => (fn != `LeanSVM.rawStackAlloc) && monoCodeHasNoStackAlloc body
  | .letBind _ _ body => monoCodeHasNoStackAlloc body
  | .jp _ _ jpBody body => monoCodeHasNoStackAlloc jpBody && monoCodeHasNoStackAlloc body
  | .jmp _ _ | .ret _ | .unreach => true
  | .cases _ alts def? =>
    let rec goAlts : List (Nat × List MonoVar × MonoCode) → Bool
      | [] => true
      | (_, _, c) :: rest => monoCodeHasNoStackAlloc c && goAlts rest
    goAlts alts && match def? with | some c => monoCodeHasNoStackAlloc c | none => true

/-- Syntactic check that every declaration in a `MonoProgram` contains zero `rawStackAlloc` calls. -/
def monoProgHasNoStackAlloc (m : MonoProgram) : Bool :=
  m.decls.all fun d => monoCodeHasNoStackAlloc d.body

/-- Per-input source-level cursor obligations required by `cursorConditions_of_replay_cert`. -/
structure CursorSourceObligations (b : CursorReplayBundle) (ctx : LowerCtx) (x : Input) : Prop where
  acc : ∀ s, MonoStepStar ctx.source ctx.rodata (MonoState.init ctx.source x) s →
    BoundaryAddrsInAccountMem b.loads ctx x s
  extra : ∀ s,
    MonoStepStar ctx.source ctx.rodata (MonoState.init ctx.source x) s →
    ExtraSyscallSafe b.loads (lowerPrivate ctx x) s

/-- No node takes a buffer in a stack frame, so the source run owes nothing about its stack pointer. -/
def checkNoStackSites (rf : LowerRegFacts.RegFactsCert) (b : CursorReplayBundle) (ctx : LowerCtx) : Bool :=
  checkNoAllocOrClockWith rf ctx && b.loads.allowedStackLoadNodes.isEmpty && b.loads.allowedStackShaNodes.isEmpty

/-! ## 2. Bundled `FullCursorReplayCertificate` (Facts-as-Data — ZERO `computeRegFacts`!) -/
/-- Complete cursor-scratch replay certificate bundling M7c (`LowerProgramReplay .cursorScratch`),
    M7a (`OptProgramReplay`), M6 (`MachineReplay`), M8 (`ElfReplay` + `SHA256Trace`), M10 (`FrameLayoutCert`),
    M11b (`SpillProgCert` + `checkSpillProgFrame`), M12 (`HostSafePriv`), and M13a-d (`CursorReplayBundle`).
    Uses **certificate-checked facts-as-data** (`lowerReplay.regFacts.hCheck` / `narrowFacts.hCheck`)
    with ZERO `computeRegFacts` or `computeNarrowFacts` equations required! -/
structure FullCursorReplayCertificate where
  lowerReplay : LowerProgramReplay .cursorScratch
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
  cursorBundle : CursorReplayBundle
  hCursorBundle : checkCursorReplayBundleWith lowerReplay.regFacts.cert cursorBundle lowerReplay.ctx = true
  /-- No node has a buffer in a stack frame: the lowering takes buffers with `alloc` (#173). -/
  hNoStackSites : checkNoStackSites lowerReplay.regFacts.cert cursorBundle lowerReplay.ctx = true := by
    decide +kernel
  hFrameLayout : checkFrameLayout cursorBundle.frame optReplay.optProg = true
  hCertFrames : checkCertFrames cursorBundle.frame machineReplay.entryReplay.fc
    (machineReplay.helperReplays.map (·.fc)) = true
  spillCert : SpillProgCert
  hSpillProgFrame : checkSpillProgFrame cursorBundle.frame machineReplay.entryReplay.fc
    (machineReplay.helperReplays.map (·.fc)) (sbpfInitStackSp.toNat : Int) spillCert optReplay.optProg = true
  entryParam : VReg
  hSpillEntryParams : optReplay.optProg.entry.params = #[entryParam]
  hSpillEntryEnv : spillCert.entry.summary.calleeEntry = { entries := [(entryParam, .inputPtr 0 0)] }
  syscallPreservesRodata : ∀ (x : Input) (s : SvmState),
    RuntimeInputContract x s → x.initStackSp = sbpfInitStackSp →
    x.rodataBase.toNat + optReplay.optProg.rodata.size ≤ STACK_MEM_LO.toNat →
    SyscallPreservesRodata optReplay.optProg x
  hostSafe : ∀ (x : Input) (s : SvmState),
    RuntimeInputContract x s → x.initStackSp = sbpfInitStackSp →
    x.privateRegion = cursorSpillPriv optReplay.optProg cursorBundle.frame machineReplay x.initStackSp →
    HostRespectsPrivate (cursorSpillPriv optReplay.optProg cursorBundle.frame machineReplay x.initStackSp)
      x.hostState.cpiHandler x.hostState.cpiReturnDataHandler →
    HostSafePriv optReplay.optProg machineReplay.entryReplay.fc (machineReplay.helperReplays.map (·.fc))
      (cursorSpillPriv optReplay.optProg cursorBundle.frame machineReplay x.initStackSp) x

/-- Per-input certificate-specific runtime preconditions for per-frame `frameSpillPrivate` admissibility
    (kept separate from `RuntimeInputContract` so `StrictCursorDischargeSpecOn` never duplicates `P x s`). -/
structure CursorRuntimeInput (c : FullCursorReplayCertificate) (x : Input) : Prop where
  spEq : x.initStackSp = sbpfInitStackSp
  privEq : x.privateRegion = cursorSpillPriv c.optReplay.optProg c.cursorBundle.frame c.machineReplay
    x.initStackSp
  rodata : RodataMirror x.initMem x.rodataBase c.optReplay.optProg.rodata
  roBound : x.rodataBase.toNat + c.optReplay.optProg.rodata.size ≤ STACK_MEM_LO.toNat
  cpiPriv : HostRespectsPrivate (cursorSpillPriv c.optReplay.optProg c.cursorBundle.frame c.machineReplay
    x.initStackSp) x.hostState.cpiHandler x.hostState.cpiReturnDataHandler

namespace FullCursorReplayCertificate
def toLowerEvidence (c : FullCursorReplayCertificate) : LowerEvidence :=
  ⟨c.lowerReplay.monoProg, c.lowerReplay.rodata, c.lowerReplay.cert, true⟩
def toCompileResult (c : FullCursorReplayCertificate) : CertifiedCompileResult :=
  ⟨⟨c.optReplay.optProg.entry.name, c.elfBytes, c.machineReplay.whole, c.elfReplay.textChunk.endPc,
    c.elfReplay.textChunk.bytes.size, c.optReplay.optProg.rodata.size,
    c.machineReplay.entryReplay.fc.alloc.totalStackBytes, c.machineReplay.entryReplay.fc.alloc.spillCount,
    c.machineReplay.helperReplays.length, 0, c.elfBytes.size, "", "", ""⟩,
   c.lowerReplay.target, c.optReplay.optProg, c.optReplay.cert, c.machineReplay.entryReplay.fc,
   c.machineReplay.helperReplays.map (·.fc), c.machineReplay.whole, c.elfBytes, true, true,
   c.optReplay.cert.entryTrace.length, true, some c.toLowerEvidence, true⟩
/-- Environment-independent `.cursorScratch` `CheckedArtifact` (legacy bridge requiring
    equality with `computeRegFacts`/`computeNarrowFacts`). For facts-as-data `ChainRefines`,
    use `toChainRefines` / `toChainRefines_of_tcb` directly (zero `computeRegFacts`). -/
def toCheckedArtifact (c : FullCursorReplayCertificate)
    (hRegFacts : c.lowerReplay.regFacts.cert = LowerRegFacts.computeRegFacts c.lowerReplay.target)
    (hNarrowFacts : c.lowerReplay.narrowFacts.cert = LowerNarrowMask.computeNarrowFacts c.lowerReplay.target) :
    CheckedArtifact c.expectedSize c.expectedSha256Hex :=
  ⟨c.toCompileResult, c.toLowerEvidence, c.elfSha256,
   c.lowerReplay.cursor_validate_abi hRegFacts hNarrowFacts,
   by simpa only [toCompileResult, ← c.hOptLink] using c.optReplay.validate,
   by simpa only [toCompileResult, ← c.hMachLink] using c.machineReplay.validateMachineProgram,
   by simpa only [toCompileResult, ← c.hMachLink] using c.machineReplay.hWhole,
   checkElfImage_of_replay c.elfReplay c.hReadback, c.shaTrace.sound, c.hSize, c.hHex⟩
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
    hIn.cpiPriv (.inl (c.syscallPreservesRodata x s hContract hIn.spEq hIn.roBound))
    (c.hostSafe x s hContract hIn.spEq hIn.privEq hIn.cpiPriv)
/-- Discharge all five M13a-d `CursorObligationsCert` via `cursorConditions_of_replay_cert`
    using certificate-checked facts-as-data (ZERO `computeRegFacts`). -/
theorem toCursorObligationsCert (c : FullCursorReplayCertificate) {x : Input}
    (hSp : x.initStackSp = sbpfInitStackSp) (hSrc : CursorSourceObligations c.cursorBundle c.lowerReplay.ctx x) :
    CursorObligationsCert c.lowerReplay.regFacts.cert (lowerPrivate c.lowerReplay.ctx) c.lowerReplay.ctx x := by
  have hL := c.hFrameLayout
  simp only [checkFrameLayout, Bool.and_eq_true, decide_eq_true_eq] at hL
  have hB := sbpfInitStackSp_frame_bounds hL.1.1.2 hL.1.1.1
  have hFast := c.hNoStackSites
  simp only [checkNoStackSites, Bool.and_eq_true, List.isEmpty_iff] at hFast
  exact cursorConditions_of_replay_cert_noAlloc c.hCursorBundle hFast.1.1 hFast.1.2 hFast.2
    (hSp ▸ hB.1) (hSp ▸ hB.2) (fun _ => hSrc.acc) (fun _ => hSrc.extra)
/-- Legacy `CursorObligations` discharge when `regFacts.cert = computeRegFacts`. -/
theorem toCursorObligations (c : FullCursorReplayCertificate)
    (hRegFacts : c.lowerReplay.regFacts.cert = LowerRegFacts.computeRegFacts c.lowerReplay.target)
    {x : Input} (hSp : x.initStackSp = sbpfInitStackSp)
    (hSrc : CursorSourceObligations c.cursorBundle c.lowerReplay.ctx x) :
    CursorObligations (lowerPrivate c.lowerReplay.ctx) c.lowerReplay.ctx x := by
  have h := c.toCursorObligationsCert hSp hSrc
  refine ⟨h.scratch, h.access, fun st hst code env k mc hms n hn hCode site hSite d hd hChk => ?_,
    h.clock, h.privSub⟩
  exact h.frontier st hst code env k mc hms n hn hCode site (hRegFacts ▸ hSite) d hd (hRegFacts ▸ hChk)
/-- Discharge `CheckedCursorRuntimeObligations` via `checkedCursorRuntimeObligations_of_replay`. -/
theorem toCheckedCursorRuntimeObligations (c : FullCursorReplayCertificate)
    (hRegFacts : c.lowerReplay.regFacts.cert = LowerRegFacts.computeRegFacts c.lowerReplay.target)
    (hNarrowFacts : c.lowerReplay.narrowFacts.cert = LowerNarrowMask.computeNarrowFacts c.lowerReplay.target)
    (dispatch : Entrypoint)
    (hCorr : SourceCorrespondence dispatch c.lowerReplay.monoProg c.lowerReplay.rodata)
    {x : Input} {s : SvmState} (hContract : RuntimeInputContract x s) (hIn : CursorRuntimeInput c x)
    (hSrc : CursorSourceObligations c.cursorBundle c.lowerReplay.ctx (abiObservationInput x)) :
    CheckedCursorRuntimeObligations (c.toCheckedArtifact hRegFacts hNarrowFacts) dispatch
      (lowerPrivate c.lowerReplay.ctx) x s :=
  checkedCursorRuntimeObligations_of_replay rfl hCorr
    (c.toCursorObligations hRegFacts (x := abiObservationInput x) hIn.spEq hSrc)
    (c.toRuntimeAdmissibility hContract hIn) hContract.inputRep
/-- Every per-frame spill-private address of a valid `FullCursorReplayCertificate` lies strictly
    below `ACC_MEM_LO`. -/
theorem cursorSpillPriv_below_acc (c : FullCursorReplayCertificate) :
    ∀ addr : UInt64,
      cursorSpillPriv c.optReplay.optProg c.cursorBundle.frame c.machineReplay sbpfInitStackSp addr →
      addr.toNat < ACC_MEM_LO.toNat := by
  have hL := c.hFrameLayout
  simp only [checkFrameLayout, Bool.and_eq_true, decide_eq_true_eq] at hL
  have hB := sbpfInitStackSp_frame_bounds hL.1.1.2 hL.1.1.1
  intro addr hP
  exact Nat.lt_trans (frameSpillPrivate_subset_backendPrivate hL.1.1.2 c.hCertFrames hB.1 hB.2 hP).2
    (by decide)
/-- Discharge `CheckedCursorRuntimeObligations` directly from `RuntimeInputContract`. -/
theorem checkedCursorRuntimeObligations_of_contract (c : FullCursorReplayCertificate)
    (hRegFacts : c.lowerReplay.regFacts.cert = LowerRegFacts.computeRegFacts c.lowerReplay.target)
    (hNarrowFacts : c.lowerReplay.narrowFacts.cert = LowerNarrowMask.computeNarrowFacts c.lowerReplay.target)
    (dispatch : Entrypoint)
    (hCorr : SourceCorrespondence dispatch c.lowerReplay.monoProg c.lowerReplay.rodata)
    {x : Input} {s : SvmState} (hContract : RuntimeInputContract x s)
    (hSp : x.initStackSp = sbpfInitStackSp)
    (hMir : RodataMirror x.initMem x.rodataBase c.optReplay.optProg.rodata)
    (hRoBound : x.rodataBase.toNat + c.optReplay.optProg.rodata.size ≤ STACK_MEM_LO.toNat)
    (hCpiPriv : HostRespectsPrivate
      (cursorSpillPriv c.optReplay.optProg c.cursorBundle.frame c.machineReplay sbpfInitStackSp)
      x.hostState.cpiHandler x.hostState.cpiReturnDataHandler)
    (hSrc : CursorSourceObligations c.cursorBundle c.lowerReplay.ctx
      (abiObservationInput ({ x with
        privateRegion := (cursorSpillPriv c.optReplay.optProg c.cursorBundle.frame c.machineReplay
          sbpfInitStackSp) }))) :
    CheckedCursorRuntimeObligations (c.toCheckedArtifact hRegFacts hNarrowFacts) dispatch
      (lowerPrivate c.lowerReplay.ctx)
      ({ x with privateRegion := (cursorSpillPriv c.optReplay.optProg c.cursorBundle.frame
        c.machineReplay sbpfInitStackSp) }) s :=
  c.toCheckedCursorRuntimeObligations hRegFacts hNarrowFacts dispatch hCorr
    (hContract.with_privateRegion _ c.cursorSpillPriv_below_acc)
    ⟨hSp, by rw [hSp], hMir, hRoBound, by rwa [hSp]⟩ hSrc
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

/-! ## 3. Master Capstone Theorem & Named Front-End TCB (`NamedFrontendTcb`) -/
/-- Explicit, minimal named front-end / source-lowering TCB record (`lean-svm#127` R4/R5).
    All statically-checkable obligations (`checkRegFacts`, `checkNarrowFacts`, `checkHostSafe`,
    `ExtraSyscallSafe` when `extraSyscallSyms = []`, `SrcBumpReady` when `monoProgHasNoStackAlloc`,
    `MonoTrackable` when `checkNoAllocOrClockWith` + no stack loads, and `checkAsmBridge`) are
    kernel-checked automatically — only the genuine front-end correspondence and dynamic account
    boundary checks remain explicitly named here for auditors. -/
structure NamedFrontendTcb (c : FullCursorReplayCertificate) (dispatch : Entrypoint) : Prop where
  sourceCorrespondence :
    SourceCorrespondenceOrRefusesOn (fun x s => RuntimeInputContract x s ∧ x.initStackSp = sbpfInitStackSp)
      dispatch c.lowerReplay.monoProg c.lowerReplay.rodata
  boundaryAddrs : checkNoPrivate c.lowerReplay.ctx = false → ∀ (x : Input) (s : SvmState),
    RuntimeInputContract x s → x.initStackSp = sbpfInitStackSp →
    ∀ st, MonoStepStar c.lowerReplay.monoProg c.lowerReplay.rodata
      (MonoState.init c.lowerReplay.monoProg x) st →
      BoundaryAddrsInAccountMem c.cursorBundle.loads c.lowerReplay.ctx x st
  extraSyscalls : checkNoPrivate c.lowerReplay.ctx = false → c.cursorBundle.loads.extraSyscallSyms ≠ [] →
    ∀ (x : Input) (s : SvmState), RuntimeInputContract x s → x.initStackSp = sbpfInitStackSp →
    ∀ st, MonoStepStar c.lowerReplay.monoProg c.lowerReplay.rodata
      (MonoState.init c.lowerReplay.monoProg x) st →
      ExtraSyscallSafe c.cursorBundle.loads (lowerPrivate c.lowerReplay.ctx x) st
  errNonZero : ∀ (x : Input) (s : SvmState) (errCode : UInt64) (post : SvmState),
    RuntimeInputContract x s → x.initStackSp = sbpfInitStackSp →
    dispatch ACC_MEM_LO s = .err errCode post → errCode ≠ 0

/-- Discharge `CursorObligationsCert` from per-input front-end facts, automatically closing `ExtraSyscallSafe`
    (when `extraSyscallSyms = []`). -/
theorem cursorObligationsCert_of_frontend (c : FullCursorReplayCertificate) {x : Input}
    (hSp : x.initStackSp = sbpfInitStackSp)
    (hAcc : checkNoPrivate c.lowerReplay.ctx = false → ∀ st,
      MonoStepStar c.lowerReplay.monoProg c.lowerReplay.rodata (MonoState.init c.lowerReplay.monoProg x) st →
      BoundaryAddrsInAccountMem c.cursorBundle.loads c.lowerReplay.ctx x st)
    (hExtraSys : checkNoPrivate c.lowerReplay.ctx = false → c.cursorBundle.loads.extraSyscallSyms ≠ [] →
      ∀ st, MonoStepStar c.lowerReplay.monoProg c.lowerReplay.rodata
        (MonoState.init c.lowerReplay.monoProg x) st →
        ExtraSyscallSafe c.cursorBundle.loads (lowerPrivate c.lowerReplay.ctx x) st) :
    CursorObligationsCert c.lowerReplay.regFacts.cert (lowerPrivate c.lowerReplay.ctx)
      c.lowerReplay.ctx x := by
  have hExtra : checkNoPrivate c.lowerReplay.ctx = false → ∀ st,
      MonoStepStar c.lowerReplay.monoProg c.lowerReplay.rodata (MonoState.init c.lowerReplay.monoProg x) st →
      ExtraSyscallSafe c.cursorBundle.loads (lowerPrivate c.lowerReplay.ctx x) st :=
    fun hNo st hst =>
      if hNil : c.cursorBundle.loads.extraSyscallSyms = [] then extraSyscallSafe_nil hNil _ st
      else hExtraSys hNo hNil st hst
  have hFast := c.hNoStackSites
  simp only [checkNoStackSites, Bool.and_eq_true, List.isEmpty_iff] at hFast
  have hL := c.hFrameLayout
  simp only [checkFrameLayout, Bool.and_eq_true, decide_eq_true_eq] at hL
  have hB := sbpfInitStackSp_frame_bounds hL.1.1.2 hL.1.1.1
  exact cursorConditions_of_replay_cert_noAlloc c.hCursorBundle hFast.1.1 hFast.1.2 hFast.2
    (hSp ▸ hB.1) (hSp ▸ hB.2) hAcc hExtra

/-- Discharge `CursorObligationsCert` directly from `NamedFrontendTcb`. -/
theorem NamedFrontendTcb.toCursorObligationsCert {c : FullCursorReplayCertificate}
    {dispatch : Entrypoint} (hTcb : NamedFrontendTcb c dispatch)
    {x : Input} {s : SvmState} (hRic : RuntimeInputContract x s) (hSp : x.initStackSp = sbpfInitStackSp) :
    CursorObligationsCert c.lowerReplay.regFacts.cert (lowerPrivate c.lowerReplay.ctx)
      c.lowerReplay.ctx x :=
  cursorObligationsCert_of_frontend c hSp (fun h => hTcb.boundaryAddrs h x s hRic hSp)
    (fun hNo h => hTcb.extraSyscalls hNo h x s hRic hSp)

/-- End-to-end cursor-scratch specification over domain `P` (legacy `CheckedArtifact` view). -/
def StrictCursorDischargeSpecOn (P : Input → SvmState → Prop)
    (c : FullCursorReplayCertificate)
    (hRegFacts : c.lowerReplay.regFacts.cert = LowerRegFacts.computeRegFacts c.lowerReplay.target)
    (hNarrowFacts : c.lowerReplay.narrowFacts.cert = LowerNarrowMask.computeNarrowFacts c.lowerReplay.target)
    (progId : Pubkey) (dispatch : Entrypoint) : Prop :=
  ∃ (art : CheckedArtifact c.expectedSize c.expectedSha256Hex) (a : LoadedArtifact),
    art = c.toCheckedArtifact hRegFacts hNarrowFacts ∧ a.elfBytes = c.elfBytes ∧ a.elfBytes.size = c.expectedSize ∧
    a.sha256Hex = c.expectedSha256Hex ∧ ArtifactBinding a c.machineReplay.whole c.optReplay.optProg.rodata ∧
    SourceCorrespondenceOn P dispatch c.lowerReplay.monoProg c.lowerReplay.rodata ∧
    TransactionRefinement progId dispatch c.lowerReplay.monoProg c.lowerReplay.rodata ∧
    ∀ (x : Input) (s post : SvmState) (rc : UInt64),
      P x s → CursorRuntimeInput c x →
      CursorSourceObligations c.cursorBundle c.lowerReplay.ctx (abiObservationInput x) →
      SolanaM.runEntry (dispatch x.ptr) s = (rc, post) →
      RuntimeAdmissibility c.optReplay.optProg c.machineReplay.entryReplay.fc
        (c.machineReplay.helperReplays.map (·.fc)) x ∧
      CursorObligations (lowerPrivate c.lowerReplay.ctx) c.lowerReplay.ctx (abiObservationInput x) ∧
      (SourceCorrespondence dispatch c.lowerReplay.monoProg c.lowerReplay.rodata →
        CheckedCursorRuntimeObligations art dispatch (lowerPrivate c.lowerReplay.ctx) x s) ∧
      ∃ z, MachineHalts c.machineReplay.whole c.optReplay.optProg.rodata x z ∧
        z.retCode = rc ∧ observeHost z.finalHost = observeHost post.toMeta ∧
        (∀ addr, ACC_MEM_LO.toNat ≤ addr.toNat → z.finalMem addr = post.mem addr) ∧
        (∀ n, (machineRun c.machineReplay.whole c.optReplay.optProg.rodata n (initState x)).status ≠ .trapped) ∧
        (∀ other, MachineHalts c.machineReplay.whole c.optReplay.optProg.rodata x other → other = z)

abbrev StrictCursorDischargeSpec (c : FullCursorReplayCertificate)
    (hRegFacts : c.lowerReplay.regFacts.cert = LowerRegFacts.computeRegFacts c.lowerReplay.target)
    (hNarrowFacts : c.lowerReplay.narrowFacts.cert = LowerNarrowMask.computeNarrowFacts c.lowerReplay.target)
    (progId : Pubkey) (dispatch : Entrypoint) : Prop :=
  StrictCursorDischargeSpecOn RuntimeInputContract c hRegFacts hNarrowFacts progId dispatch

/-- From a lowered refinement to the machine run: whatever the lowering check, with `priv` the source private
region it leaves. -/
theorem FullCursorReplayCertificate.machineHalts_of_lowered (c : FullCursorReplayCertificate)
    {x : Input} {post : SvmState} {rc : UInt64} {priv : Input → Ptr → Prop}
    (ha : RuntimeAdmissibility c.optReplay.optProg c.machineReplay.entryReplay.fc
      (c.machineReplay.helperReplays.map (·.fc)) x)
    (hl : LowerRefinesCursorAt priv c.lowerReplay.monoProg c.lowerReplay.rodata c.lowerReplay.target
      (abiObservationInput x))
    (hsub : ∀ addr, priv (abiObservationInput x) addr → (abiObservationInput x).privateRegion addr)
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
  have hsep : ∀ addr, ¬ xa.privateRegion addr →
      ¬ CombinedPrivate priv (fun _ => x.privateRegion) xa addr :=
    fun addr hv hp => hp.elim (fun h => hv (hsub addr h)) (fun h => hv (Or.inr h))
  have hout : CursorObsEq xa ⟨rc, post.mem, post.toMeta⟩ z :=
    (ObsEq.cursor ⟨hrep.1.symm, hrep.2.1.symm, MemAgreeOutside.symm hrep.2.2⟩).trans
      ⟨hobs.1, hobs.2.1, fun addr hv => hobs.2.2 addr (hsep addr hv)⟩
  exact ⟨z, hz', hout.1.symm, hout.2.1.symm,
    fun addr had => (hout.2.2 addr (abiObservationInput_account_visible ha addr had)).symm,
    machineHalts_fault_free hz', fun other ho => machineHalts_deterministic _ _ _ _ _ ho hz'⟩

/-- Refinement step from `RuntimeAdmissibility` and one source run, independent of which
    input contract produced them (shared by top-level and CPI-callee entry). -/
theorem FullCursorReplayCertificate.machineHalts_of_admissible (c : FullCursorReplayCertificate)
    {x : Input} {post : SvmState} {rc : UInt64}
    (ha : RuntimeAdmissibility c.optReplay.optProg c.machineReplay.entryReplay.fc
      (c.machineReplay.helperReplays.map (·.fc)) x)
    (hObs : CursorObligationsCert c.lowerReplay.regFacts.cert
      (lowerPrivate c.lowerReplay.ctx) c.lowerReplay.ctx (abiObservationInput x))
    (hRun : ∃ y, MonoHalts c.lowerReplay.monoProg c.lowerReplay.rodata (abiObservationInput x) y ∧
      OutputRep (abiObservationInput x) y rc post) :
    ∃ z, MachineHalts c.machineReplay.whole c.optReplay.optProg.rodata x z ∧
      z.retCode = rc ∧ observeHost z.finalHost = observeHost post.toMeta ∧
      (∀ addr, ACC_MEM_LO.toNat ≤ addr.toNat → z.finalMem addr = post.mem addr) ∧
      (∀ n, (machineRun c.machineReplay.whole c.optReplay.optProg.rodata n (initState x)).status ≠ .trapped) ∧
      (∀ other, MachineHalts c.machineReplay.whole c.optReplay.optProg.rodata x other → other = z) :=
  c.machineHalts_of_lowered ha
    (c.lowerReplay.cursor_sound_checked (lowerPrivate c.lowerReplay.ctx) (abiObservationInput x)
      hObs.scratch hObs.access hObs.frontier hObs.clock)
    (fun addr h => Or.inl (hObs.privSub addr h).1.2) hRun

/-- Core refinement step taking `CursorObligationsCert` directly (supports alloc-free
    discharge without `MonoTrackable`). -/
theorem FullCursorReplayCertificate.machineHalts_of_runEntry_cert {P : Input → SvmState → Prop}
    (hImpl : ∀ x s, P x s → RuntimeInputContract x s)
    (hAbi : ∀ x s, P x s → P (abiObservationInput x) s)
    (c : FullCursorReplayCertificate) (dispatch : Entrypoint)
    (hSource : SourceCorrespondenceOn P dispatch c.lowerReplay.monoProg c.lowerReplay.rodata)
    {x : Input} {s post : SvmState} {rc : UInt64}
    (hP : P x s) (hIn : CursorRuntimeInput c x)
    (hObs : CursorObligationsCert c.lowerReplay.regFacts.cert
      (lowerPrivate c.lowerReplay.ctx) c.lowerReplay.ctx (abiObservationInput x))
    (hr : SolanaM.runEntry (dispatch x.ptr) s = (rc, post)) :
    ∃ z, MachineHalts c.machineReplay.whole c.optReplay.optProg.rodata x z ∧
      z.retCode = rc ∧ observeHost z.finalHost = observeHost post.toMeta ∧
      (∀ addr, ACC_MEM_LO.toNat ≤ addr.toNat → z.finalMem addr = post.mem addr) ∧
      (∀ n, (machineRun c.machineReplay.whole c.optReplay.optProg.rodata n (initState x)).status ≠ .trapped) ∧
      (∀ other, MachineHalts c.machineReplay.whole c.optReplay.optProg.rodata x other → other = z) := by
  have hContractAbi := runtimeInputContract_abiObservation (hImpl x s hP)
  exact c.machineHalts_of_admissible (c.toRuntimeAdmissibility (hImpl x s hP) hIn) hObs
    (hSource (abiObservationInput x) s hContractAbi.inputRep (hAbi x s hP) rc post hr)

/-- Shared core refinement step (facts-as-data, ZERO `computeRegFacts` or `computeNarrowFacts`). -/
theorem FullCursorReplayCertificate.machineHalts_of_runEntry {P : Input → SvmState → Prop}
    (hImpl : ∀ x s, P x s → RuntimeInputContract x s)
    (hAbi : ∀ x s, P x s → P (abiObservationInput x) s)
    (c : FullCursorReplayCertificate) (dispatch : Entrypoint)
    (hSource : SourceCorrespondenceOn P dispatch c.lowerReplay.monoProg c.lowerReplay.rodata)
    {x : Input} {s post : SvmState} {rc : UInt64}
    (hP : P x s) (hIn : CursorRuntimeInput c x)
    (hSrc : CursorSourceObligations c.cursorBundle c.lowerReplay.ctx (abiObservationInput x))
    (hr : SolanaM.runEntry (dispatch x.ptr) s = (rc, post)) :
    ∃ z, MachineHalts c.machineReplay.whole c.optReplay.optProg.rodata x z ∧
      z.retCode = rc ∧ observeHost z.finalHost = observeHost post.toMeta ∧
      (∀ addr, ACC_MEM_LO.toNat ≤ addr.toNat → z.finalMem addr = post.mem addr) ∧
      (∀ n, (machineRun c.machineReplay.whole c.optReplay.optProg.rodata n (initState x)).status ≠ .trapped) ∧
      (∀ other, MachineHalts c.machineReplay.whole c.optReplay.optProg.rodata x other → other = z) :=
  c.machineHalts_of_runEntry_cert hImpl hAbi dispatch hSource hP hIn
    (c.toCursorObligationsCert (x := abiObservationInput x) hIn.spEq hSrc) hr

/-- Domain-generalized cursor-scratch capstone (`fullCursorReplay_to_checkedArtifact_on`). -/
theorem fullCursorReplay_to_checkedArtifact_on (P : Input → SvmState → Prop)
    (hImpl : ∀ x s, P x s → RuntimeInputContract x s)
    (hAbi : ∀ x s, P x s → P (abiObservationInput x) s)
    (c : FullCursorReplayCertificate)
    (hRegFacts : c.lowerReplay.regFacts.cert = LowerRegFacts.computeRegFacts c.lowerReplay.target)
    (hNarrowFacts : c.lowerReplay.narrowFacts.cert = LowerNarrowMask.computeNarrowFacts c.lowerReplay.target)
    (progId : Pubkey) (dispatch : Entrypoint)
    (hTxRef : TransactionRefinement progId dispatch c.lowerReplay.monoProg c.lowerReplay.rodata)
    (hSource : SourceCorrespondenceOn P dispatch c.lowerReplay.monoProg c.lowerReplay.rodata) :
    StrictCursorDischargeSpecOn P c hRegFacts hNarrowFacts progId dispatch := by
  refine ⟨c.toCheckedArtifact hRegFacts hNarrowFacts,
    ⟨c.elfBytes, c.expectedSha256Hex, c.elfReplay.textChunk.bytes⟩,
    rfl, rfl, c.hSize, rfl, c.toArtifactBinding, hSource, hTxRef, ?_⟩
  intro x s post rc hP hIn hSrc hr
  have hContract := hImpl x s hP
  exact ⟨c.toRuntimeAdmissibility hContract hIn,
    c.toCursorObligations hRegFacts (x := abiObservationInput x) hIn.spEq hSrc,
    fun hCorr => c.toCheckedCursorRuntimeObligations hRegFacts hNarrowFacts dispatch hCorr hContract hIn hSrc,
    c.machineHalts_of_runEntry hImpl hAbi dispatch hSource hP hIn hSrc hr⟩

/-- **MASTER CURSOR CAPSTONE (`fullCursorReplay_to_checkedArtifact`)**. -/
theorem fullCursorReplay_to_checkedArtifact (c : FullCursorReplayCertificate)
    (hRegFacts : c.lowerReplay.regFacts.cert = LowerRegFacts.computeRegFacts c.lowerReplay.target)
    (hNarrowFacts : c.lowerReplay.narrowFacts.cert = LowerNarrowMask.computeNarrowFacts c.lowerReplay.target)
    (progId : Pubkey) (dispatch : Entrypoint)
    (hSource : SourceCorrespondenceOn RuntimeInputContract dispatch c.lowerReplay.monoProg c.lowerReplay.rodata) :
    StrictCursorDischargeSpec c hRegFacts hNarrowFacts progId dispatch :=
  fullCursorReplay_to_checkedArtifact_on RuntimeInputContract (fun _ _ h => h)
    (fun _ _ h => runtimeInputContract_abiObservation h) c hRegFacts hNarrowFacts progId dispatch
    (transactionRefinement_of_sourceCorrespondenceOn hSource) hSource

private theorem machineHalts_with_privateRegion {insns : Array Insn} {rodata : ByteArray}
    {x : Input} {z : Output} {priv : Ptr → Prop}
    (h : MachineHalts insns rodata { x with privateRegion := priv } z) :
    MachineHalts insns rodata x z := by
  rcases h with ⟨s0, sN, hIn, hRun, hOut⟩
  exact ⟨s0, sN, hIn, hRun, hOut⟩

/-- **AUDIT-SURFACE BRIDGE (`FullCursorReplayCertificate.toChainRefines`)**: discharges the
    compiler-validator-free `LeanSVM.Svm.ChainRefines` theorem directly from a closed
    `FullCursorReplayCertificate`, `ElfReplay.assemble_of_replay`, and `assemble_sound`, keeping
    `FullCursorReplayCertificate`, `CheckedArtifact`, and `CursorRuntimeInput` strictly proof-only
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
        (cursorSpillPriv c.optReplay.optProg c.cursorBundle.frame c.machineReplay sbpfInitStackSp)
        cpi (fun _ _ => none))
    (hSource : SourceCorrespondenceOn RuntimeInputContract dispatch c.lowerReplay.monoProg
      c.lowerReplay.rodata)
    (hSrcObs : ∀ (x : Input) (s : SvmState),
      RuntimeInputContract x s → x.initStackSp = sbpfInitStackSp →
      CursorSourceObligations c.cursorBundle c.lowerReplay.ctx x)
    (hErrNz : ∀ (x : Input) (s : SvmState) (errCode : UInt64) (post : SvmState),
      RuntimeInputContract x s → dispatch ACC_MEM_LO s = .err errCode post → errCode ≠ 0) :
    LeanSVM.Svm.ChainRefines c.elfBytes c.elfReplay.textChunk.bytes c.optReplay.optProg.rodata
      (if c.optReplay.optProg.rodata.size > 0 then 8 else 0) cpiTcb dispatch := by
  let priv := cursorSpillPriv c.optReplay.optProg c.cursorBundle.frame c.machineReplay sbpfInitStackSp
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
          change priv = cursorSpillPriv c.optReplay.optProg c.cursorBundle.frame c.machineReplay x.initStackSp
          rw [hSp]
        rodata := hRo ▸ hMir
        roBound := hRo ▸ hRoBound
        cpiPriv := by
          rw [hCpiEq, hRetEq]
          change HostRespectsPrivate (cursorSpillPriv c.optReplay.optProg c.cursorBundle.frame
            c.machineReplay x.initStackSp) cpi (fun _ _ => none)
          rw [hSp]
          exact hCpiPriv cpi hCpi }
    obtain ⟨z, hHalts, hRc, _, hMem, _, _⟩ :=
      c.machineHalts_of_runEntry (fun _ _ h => h) (fun _ _ h => runtimeInputContract_abiObservation h)
        dispatch hSource hRic' hIn'
        (hSrcObs (abiObservationInput x') s (runtimeInputContract_abiObservation hRic') hSp) hRun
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
    ZERO `computeNarrowFacts`, automatic `MonoTrackable` / `SrcBumpReady` / `ExtraSyscallSafe`
    discharge for alloc-free / non-extra-syscall programs). -/
theorem FullCursorReplayCertificate.toChainRefines_of_tcb (c : FullCursorReplayCertificate)
    (dispatch : Entrypoint) (cpiTcb : VerifyCpiHandler → Prop)
    (hAsm : c.checkAsmBridge = true)
    (hCpiPriv : ∀ cpi, cpiTcb cpi →
      HostRespectsPrivate
        (cursorSpillPriv c.optReplay.optProg c.cursorBundle.frame c.machineReplay sbpfInitStackSp)
        cpi (fun _ _ => none))
    (hTcb : NamedFrontendTcb c dispatch)
    (never : ∀ (x : Input) (s : SvmState), RuntimeInputContract x s → x.initStackSp = sbpfInitStackSp →
      ¬ SourceRefuses c.lowerReplay.monoProg c.lowerReplay.rodata x) :
    LeanSVM.Svm.ChainRefines c.elfBytes c.elfReplay.textChunk.bytes c.optReplay.optProg.rodata
      (if c.optReplay.optProg.rodata.size > 0 then 8 else 0) cpiTcb dispatch := by
  simp only [FullCursorReplayCertificate.checkAsmBridge, Bool.and_eq_true, decide_eq_true_eq] at hAsm
  let priv := cursorSpillPriv c.optReplay.optProg c.cursorBundle.frame c.machineReplay sbpfInitStackSp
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
          change priv = cursorSpillPriv c.optReplay.optProg c.cursorBundle.frame c.machineReplay x.initStackSp
          rw [hSp]
        rodata := hRo ▸ hMir
        roBound := hRo ▸ hAsm.2
        cpiPriv := by
          rw [hCpiEq, hRetEq]
          change HostRespectsPrivate (cursorSpillPriv c.optReplay.optProg c.cursorBundle.frame
            c.machineReplay x.initStackSp) cpi (fun _ _ => none)
          rw [hSp]
          exact hCpiPriv cpi hCpi }
    obtain ⟨z, hHalts, hRc, _, hMem, _, _⟩ :=
      c.machineHalts_of_runEntry_cert (fun _ _ h => h.1)
        (fun _ _ h => ⟨runtimeInputContract_abiObservation h.1, h.2⟩)
        dispatch (hTcb.sourceCorrespondence.of_never fun x s h => never x s h.1 h.2) ⟨hRic', hSp⟩ hIn'
        (hTcb.toCursorObligationsCert (runtimeInputContract_abiObservation hRic') hSp) hRun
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
    (fun _cpi hEq => hEq ▸ defaultCpiHandler_respects_private _) hTcb never

/-! ## 4. Concrete Zero-Premise Non-Vacuous `.cursorScratch` Witness -/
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
def cursorWitnessLowerReplay : LowerProgramReplay .cursorScratch :=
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
def cursorWitnessBundle : CursorReplayBundle :=
  ⟨⟨0, 128, 0, []⟩, ⟨#[⟨0, none⟩, ⟨0, none⟩], []⟩, ⟨-56, -96, 40, 112⟩, ⟨[], [], [], [], []⟩⟩
/-- Complete kernel-checked `FullCursorReplayCertificate` for `okEntry`. -/
def witnessFullCursorCert : FullCursorReplayCertificate :=
  let dig := ByteArray.mk (Verify.sha256StateToBytes cursorWitnessShaChunk.finalState).toArray
  ⟨cursorWitnessLowerReplay, cursorWitnessOptReplay, rfl, cursorWitnessMachReplay, rfl,
   cursorWitnessElf, ⟨cursorWitnessLabels, cursorWitnessText, rfl, rfl, rfl, rfl, rfl, rfl⟩,
   cursorWitness_readback, dig, ⟨cursorWitnessShaChunk, rfl, rfl, rfl⟩, cursorWitnessElf.size,
   CertificateSHA256.toHex dig, rfl, rfl, cursorWitnessBundle, by decide +kernel, by decide +kernel, by decide,
   by decide,
   ⟨0x200000000,
    { blocks := [(0, { entries := [(0, .inputPtr 0 0)] })],
      summary := ⟨#[0], { entries := [(0, .inputPtr 0 0)] }, .const 0, [], [], false, false, .unknown, .unknown⟩ },
    [], false, none⟩,
   by decide, 0, rfl, rfl,
   fun _ _ _ _ _ => syscallPreservesRodata_of_checkHostSafePure (by decide),
   fun _ _ _ _ _ _ => hostSafe_of_checkHostSafePure (by decide)⟩
/-- Non-vacuous master discharge of `fullCursorReplay_to_checkedArtifact` (zero premises). -/
theorem witness_cursor_strict_discharge (progId : Pubkey) :
    StrictCursorDischargeSpec witnessFullCursorCert rfl rfl progId okEntry :=
  fullCursorReplay_to_checkedArtifact witnessFullCursorCert rfl rfl progId okEntry
    (fun x s hi _ rc post hr => cursorWitness_sourceCorr x s hi rc post hr)
private theorem step_star_eq {m ro s₀ s₁ st} (hd : MonoStep m ro s₀ s₁) (h : MonoStepStar m ro s₀ st) :
    st = s₀ ∨ MonoStepStar m ro s₁ st := by
  cases h with
  | refl => exact Or.inl rfl
  | step h1 hr => exact Or.inr (monoStep_deterministic h1 hd ▸ hr)
private theorem witness_cursor_srcObs (x : Input) :
    CursorSourceObligations cursorWitnessBundle cursorWitnessLowerReplay.ctx x := by
  let e0 := MonoEnv.empty.bind 0 (.scalar x.ptr)
  let mc : MonoMach := ⟨x.initMem, x.hostState⟩
  let s0 : MonoState := .running cursorWitnessCode0 e0 [] mc
  let s1 : MonoState := .running (.ret 2) (e0.bind 2 (.ctor 0 [.erased, .erased])) [] mc
  let sh : MonoState := .halted ⟨0, x.initMem, x.hostState⟩
  have h01 : MonoStep cursorWitnessMono [] s0 s1 := .letVal rfl
  have h1h : MonoStep cursorWitnessMono [] s1 sh := .retTop rfl
  have hInit : MonoState.init cursorWitnessMono x = s0 := by
    rfl
  have hReach : ∀ st, MonoStepStar cursorWitnessMono [] (MonoState.init cursorWitnessMono x) st →
      st = s0 ∨ st = s1 ∨ st = sh := fun st hst =>
    (step_star_eq h01 (hInit ▸ hst)).imp id fun h => (step_star_eq h1h h).imp id fun h => by
      cases h with
      | refl => rfl
      | step h4 _ => dsimp only [sh] at h4
                     cases h4
  refine ⟨fun st hst => ?_, fun _ _ => extraSyscallSafe_nil rfl _ _⟩
  refine ⟨fun _ _ _ _ _ _ _ _ _ _ _ hm hC _ _ => ?_, fun _ _ _ _ _ _ _ _ _ _ _ hm hC _ => ?_⟩
  all_goals
    rcases hReach st hst with rfl | rfl | rfl
    all_goals try cases ((MonoState.running.inj hm).1.trans hC)
    exact absurd hm (by simp [sh])
/-- Concrete end-to-end `.cursorScratch` execution witness on an Agave-serialized transaction:
    discharges EVERY hypothesis, yields `CheckedCursorRuntimeObligations`, and proves `MachineHalts`. -/
theorem witness_cursor_concrete_tx_halts (progId : Pubkey) :
    let emptyChain : Chain := { accts := fun _ => none }
    let s := serializeTxWithCpiSp emptyChain [] [] ByteArray.empty progId defaultCpiHandler STACK_MEM_HI
    let priv := cursorSpillPriv cursorWitnessProg cursorWitnessBundle.frame cursorWitnessMachReplay sbpfInitStackSp
    let x := Input.ofSvmState ACC_MEM_LO s sbpfInitStackSp 0 priv
    let post := s
    ∃ (a : LoadedArtifact) (z : Output),
      CheckedCursorRuntimeObligations (witnessFullCursorCert.toCheckedArtifact rfl rfl) okEntry
        (lowerPrivate cursorWitnessLowerReplay.ctx) x s ∧
      a.elfBytes = cursorWitnessElf ∧ ArtifactBinding a cursorWitnessInsns ByteArray.empty ∧
      MachineHalts cursorWitnessInsns ByteArray.empty x z ∧ z.retCode = 0 ∧
      observeHost z.finalHost = observeHost post.toMeta ∧
      (∀ addr, ACC_MEM_LO.toNat ≤ addr.toNat → z.finalMem addr = post.mem addr) ∧
      (∀ n, (machineRun cursorWitnessInsns ByteArray.empty n (initState x)).status ≠ .trapped) := by
  intro emptyChain s priv x post
  obtain ⟨art, a, hArtEq, hBytes, _, _, hBind, _, _, hRef⟩ := witness_cursor_strict_discharge progId
  subst hArtEq
  have hPrivAcc : ∀ addr : UInt64, priv addr → addr.toNat < ACC_MEM_LO.toNat := fun addr hP =>
    Nat.lt_trans (frameSpillPrivate_subset_backendPrivate (p := cursorWitnessProg) (by decide) (by decide)
      (by decide) (by decide) hP).2 (by decide)
  have hContract := RuntimeInputContract.of_serializeTxWithCpiSp emptyChain [] [] ByteArray.empty
    progId defaultCpiHandler sbpfInitStackSp 0 priv sbpfInitStackSp_geometry
    (by decide) (fun _ hm => nomatch hm) (by decide) hPrivAcc
  obtain ⟨_, _, hCurObs, z, hHalts, hRc, hHost, hMem, hNoTrap, _⟩ :=
    hRef x s post 0 hContract ⟨rfl, rfl, rodataMirror_empty _ _,
      show (0 : UInt64).toNat + 0 ≤ STACK_MEM_LO.toNat from by decide,
      defaultCpiHandler_respects_private _⟩
        (witness_cursor_srcObs (abiObservationInput x)) rfl
  exact ⟨a, z, hCurObs cursorWitness_sourceCorr, hBytes, hBind, hHalts, hRc, hHost, hMem, hNoTrap⟩
/-- Direct `RuntimeInputContract ⇒ CheckedCursorRuntimeObligations` discharge for
    `witnessFullCursorCert` (`okEntry`): zero `CursorRuntimeInput` or
    `CursorSourceObligations` premises required from callers. -/
theorem witness_checkedCursorRuntimeObligations_of_contract
    {x : Input} {s : SvmState} (hContract : RuntimeInputContract x s)
    (hSp : x.initStackSp = sbpfInitStackSp) (hRo : x.rodataBase = 0)
    (hCpi : x.hostState.cpiHandler = defaultCpiHandler)
    (hRet : x.hostState.cpiReturnDataHandler = fun _ _ => none) :
    CheckedCursorRuntimeObligations (witnessFullCursorCert.toCheckedArtifact rfl rfl) okEntry
      (lowerPrivate cursorWitnessLowerReplay.ctx)
      ({ x with privateRegion := (cursorSpillPriv cursorWitnessProg cursorWitnessBundle.frame
        cursorWitnessMachReplay sbpfInitStackSp) }) s :=
  witnessFullCursorCert.checkedCursorRuntimeObligations_of_contract rfl rfl okEntry
    cursorWitness_sourceCorr hContract hSp (rodataMirror_empty _ _)
    (by rw [hRo]
        decide)
    (by rw [hCpi, hRet]
        exact defaultCpiHandler_respects_private _)
    (witness_cursor_srcObs (abiObservationInput _))
/-- Zero-premise compiler-discharged `LeanSVM.Svm.ChainRefines` witness for `okEntry`: composes `witnessFullCursorCert` (`LowerProgramReplay
    .cursorScratch` + `OptProgramReplay` + `MachineReplay` + `ElfReplay` + `SpillProgCert` +
    `CursorReplayBundle`) through `assemble_sound` into the compiler-validator-free `ChainRefines`
    statement with ZERO `hOk`/`hErr` refinement premises. -/
theorem witness_ok_chainRefines :
    LeanSVM.Svm.ChainRefines cursorWitnessElf cursorWitnessText.bytes ByteArray.empty 0
      (fun cpi => cpi = defaultCpiHandler) okEntry :=
  witnessFullCursorCert.toChainRefines okEntry (fun cpi => cpi = defaultCpiHandler)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (fun cpi hEq => hEq ▸ defaultCpiHandler_respects_private _)
    (fun x s hi _ rc post hr => cursorWitness_sourceCorr x s hi rc post hr)
    (fun x _ _ _ => witness_cursor_srcObs x)
    (fun _ s _ _ _ hErr => by
      dsimp only [okEntry, Pure.pure, SolanaM.pure] at hErr
      cases hErr)
end LeanSVM.Compiler.StrictElfDischargeCursor
open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Compiler.StrictElfDischargeCursor."
