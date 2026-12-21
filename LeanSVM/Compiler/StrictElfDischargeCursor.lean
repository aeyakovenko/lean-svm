/- LeanSVM.Compiler.StrictElfDischargeCursor (M15-cursor, `#169` / `lean-svm#73`):
   Capstone strict ELF discharge for `.cursorScratch` lowering + per-frame `frameSpillPrivate`
   (`stackAllocBytes > 0`, `.rodataLoad`, M10 `FrameLayoutCert`, M11b `checkSpillProgFrame`,
   M12 `SyscallArgsSafe` / `HostMemoryContract`, M13a-d `CursorReplayBundle`, and
   `LowerReachEndToEnd.checkedCursorRuntimeObligations_of_replay`). Zero `Lean.Environment`. -/
import LeanSVM.Compiler.StrictElfDischarge
import LeanSVM.Compiler.LowerReachEndToEnd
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

/-! ## 1. Per-Frame Privacy, Host Noninterference & Source Cursor Obligations -/
/-- Per-frame backend spill-private region induced by `FrameLayoutCert` and `MachineReplay`. -/
abbrev cursorSpillPriv (p : Program) (fcert : FrameLayoutCert) (mr : MachineReplay)
    (initStackSp : UInt64) : Ptr → Prop :=
  frameSpillPrivate p fcert mr.entryReplay.fc (mr.helperReplays.map (·.fc)) initStackSp
/-- Per-input source-level cursor obligations required by `cursorConditions_of_replay`. -/
structure CursorSourceObligations (b : CursorReplayBundle) (ctx : LowerCtx) (x : Input) : Prop where
  track : MonoTrackable ctx x
  bump : ∀ s, MonoStepStar ctx.source ctx.rodata (MonoState.init ctx.source x) s → SrcBumpReady b.clock x s
  acc : ∀ s, MonoStepStar ctx.source ctx.rodata (MonoState.init ctx.source x) s →
    BoundaryAddrsInAccountMem b.loads ctx x s
  extra : ∀ s, MonoStepStar ctx.source ctx.rodata (MonoState.init ctx.source x) s →
    ExtraSyscallSafe b.loads (lowerPrivate ctx x) s

/-! ## 2. Bundled `FullCursorReplayCertificate` -/
/-- Complete cursor-scratch replay certificate bundling M7c (`LowerProgramReplay .cursorScratch`),
    M7a (`OptProgramReplay`), M6 (`MachineReplay`), M8 (`ElfReplay` + `SHA256Trace`), M10 (`FrameLayoutCert`),
    M11b (`SpillProgCert` + `checkSpillProgFrame`), M12 (`HostSafePriv`), and M13a-d (`CursorReplayBundle`). -/
structure FullCursorReplayCertificate where
  lowerReplay : LowerProgramReplay .cursorScratch
  hRegFacts : lowerReplay.regFacts.cert = LowerRegFacts.computeRegFacts lowerReplay.target
  hNarrowFacts : lowerReplay.narrowFacts.cert = LowerNarrowMask.computeNarrowFacts lowerReplay.target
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
  hCursorBundle : checkCursorReplayBundle cursorBundle lowerReplay.ctx = true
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
/-- Environment-independent `.cursorScratch` `CheckedArtifact` (0 `Lean.Environment`). -/
def toCheckedArtifact (c : FullCursorReplayCertificate) : CheckedArtifact c.expectedSize c.expectedSha256Hex :=
  ⟨c.toCompileResult, c.toLowerEvidence, c.elfSha256,
   c.lowerReplay.cursor_validate_abi c.hRegFacts c.hNarrowFacts,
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
    hIn.cpiPriv (c.syscallPreservesRodata x s hContract hIn.spEq hIn.roBound)
    (c.hostSafe x s hContract hIn.spEq hIn.privEq hIn.cpiPriv)
/-- Discharge all five M13a-d `CursorObligations` via `LowerReachEndToEnd.cursorConditions_of_replay`. -/
theorem toCursorObligations (c : FullCursorReplayCertificate) {x : Input}
    (hSp : x.initStackSp = sbpfInitStackSp) (hSrc : CursorSourceObligations c.cursorBundle c.lowerReplay.ctx x) :
    CursorObligations (lowerPrivate c.lowerReplay.ctx) c.lowerReplay.ctx x := by
  have hL := c.hFrameLayout
  simp only [checkFrameLayout, Bool.and_eq_true, decide_eq_true_eq] at hL
  have hB := sbpfInitStackSp_frame_bounds hL.1.1.2 hL.1.1.1
  exact cursorConditions_of_replay c.hCursorBundle (hSp ▸ hB.1) (hSp ▸ hB.2)
    (hSp ▸ sbpfInitStackSp_geometry.2.2) hSrc.track hSrc.bump hSrc.acc hSrc.extra
/-- Discharge `CheckedCursorRuntimeObligations` via `checkedCursorRuntimeObligations_of_replay`. -/
theorem toCheckedCursorRuntimeObligations (c : FullCursorReplayCertificate) (dispatch : Entrypoint)
    (hCorr : SourceCorrespondence dispatch c.lowerReplay.monoProg c.lowerReplay.rodata)
    {x : Input} {s : SvmState} (hContract : RuntimeInputContract x s) (hIn : CursorRuntimeInput c x)
    (hSrc : CursorSourceObligations c.cursorBundle c.lowerReplay.ctx (abiObservationInput x)) :
    CheckedCursorRuntimeObligations c.toCheckedArtifact dispatch (lowerPrivate c.lowerReplay.ctx) x s :=
  checkedCursorRuntimeObligations_of_replay rfl hCorr
    (c.toCursorObligations (x := abiObservationInput x) hIn.spEq hSrc)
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
/-- Discharge `CheckedCursorRuntimeObligations` directly from `RuntimeInputContract` (eliminating
    any caller-side `CursorRuntimeInput.privEq` premise by re-indexing `x.privateRegion` to
    `cursorSpillPriv`, which preserves `InputRep`, `RuntimeInputContract`, and `MachineHalts`). -/
theorem checkedCursorRuntimeObligations_of_contract (c : FullCursorReplayCertificate)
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
    CheckedCursorRuntimeObligations c.toCheckedArtifact dispatch (lowerPrivate c.lowerReplay.ctx)
      ({ x with privateRegion := (cursorSpillPriv c.optReplay.optProg c.cursorBundle.frame
        c.machineReplay sbpfInitStackSp) }) s :=
  c.toCheckedCursorRuntimeObligations dispatch hCorr
    (hContract.with_privateRegion _ c.cursorSpillPriv_below_acc)
    ⟨hSp, by rw [hSp], hMir, hRoBound, by rwa [hSp]⟩ hSrc
end FullCursorReplayCertificate

/-! ## 3. Master Capstone Theorem (`fullCursorReplay_to_checkedArtifact`) -/
/-- End-to-end cursor-scratch specification over domain `P` discharged by
    `fullCursorReplay_to_checkedArtifact_on`. -/
def StrictCursorDischargeSpecOn (P : Input → SvmState → Prop)
    (c : FullCursorReplayCertificate) (progId : Pubkey) (dispatch : Entrypoint) : Prop :=
  ∃ (art : CheckedArtifact c.expectedSize c.expectedSha256Hex) (a : LoadedArtifact),
    art = c.toCheckedArtifact ∧ a.elfBytes = c.elfBytes ∧ a.elfBytes.size = c.expectedSize ∧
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

/-- End-to-end cursor-scratch specification over `RuntimeInputContract`.
    `RuntimeInputContract` (`cpiBaselineNone`) covers top-level transaction executions, not CPI
    callee re-entry where `marshalCpiCalleeStateWith` sets `cpiBaselineMem := some calMem`. -/
abbrev StrictCursorDischargeSpec (c : FullCursorReplayCertificate) (progId : Pubkey)
    (dispatch : Entrypoint) : Prop :=
  StrictCursorDischargeSpecOn RuntimeInputContract c progId dispatch

/-- Shared core refinement step: given a `FullCursorReplayCertificate`, `SourceCorrespondenceOn P`,
    `RuntimeInputContract`, `CursorRuntimeInput`, and `CursorSourceObligations`, produce the
    halting symbolic sBPF machine execution with exact return code, host observation, account-memory
    agreement, trap-freedom, and determinism. -/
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
      (∀ other, MachineHalts c.machineReplay.whole c.optReplay.optProg.rodata x other → other = z) := by
  have hContract := hImpl x s hP
  have ha := c.toRuntimeAdmissibility hContract hIn
  have hObs := c.toCursorObligations (x := abiObservationInput x) hIn.spEq hSrc
  let xa := abiObservationInput x
  have hContractAbi := runtimeInputContract_abiObservation hContract
  obtain ⟨y, hy, hrep⟩ := hSource xa s hContractAbi.inputRep (hAbi x s hP) rc post hr
  have hl := c.lowerReplay.cursor_sound_checked (lowerPrivate c.lowerReplay.ctx) xa
    hObs.scratch hObs.access (fun st hst => c.hRegFacts ▸ hObs.frontier st hst) hObs.clock
  obtain ⟨z, hz, hobs⟩ := compose_validated_lower_and_machine_cursor_obs (spillPriv := fun _ => x.privateRegion) hl
    (c.hOptLink ▸ c.optReplay.validate) (c.hMachLink ▸ c.machineReplay.validateMachineProgram)
    (machineAdmissible_of_runtime ha) hy
  have hz' : MachineHalts c.machineReplay.whole c.optReplay.optProg.rodata x z := by
    rwa [show c.machineReplay.whole = certifiedInsns c.optReplay.optProg c.machineReplay.entryReplay.fc
      (c.machineReplay.helperReplays.map (·.fc)) from c.hMachLink ▸ c.machineReplay.hWhole]
  have hsep : ∀ addr, ¬ xa.privateRegion addr →
      ¬ CombinedPrivate (lowerPrivate c.lowerReplay.ctx) (fun _ => x.privateRegion) xa addr :=
    fun addr hv hp => hp.elim (fun h => hv (Or.inl (hObs.privSub addr h).1.2)) (fun h => hv (Or.inr h))
  have hout : CursorObsEq xa ⟨rc, post.mem, post.toMeta⟩ z :=
    (ObsEq.cursor ⟨hrep.1.symm, hrep.2.1.symm, MemAgreeOutside.symm hrep.2.2⟩).trans
      ⟨hobs.1, hobs.2.1, fun addr hv => hobs.2.2 addr (hsep addr hv)⟩
  exact ⟨z, hz', hout.1.symm, hout.2.1.symm,
    fun addr had => (hout.2.2 addr (abiObservationInput_account_visible ha addr had)).symm,
    machineHalts_fault_free hz', fun other ho => machineHalts_deterministic _ _ _ _ _ ho hz'⟩

/-- Domain-generalized cursor-scratch capstone (`fullCursorReplay_to_checkedArtifact_on`). -/
theorem fullCursorReplay_to_checkedArtifact_on (P : Input → SvmState → Prop)
    (hImpl : ∀ x s, P x s → RuntimeInputContract x s)
    (hAbi : ∀ x s, P x s → P (abiObservationInput x) s)
    (c : FullCursorReplayCertificate) (progId : Pubkey) (dispatch : Entrypoint)
    (hTxRef : TransactionRefinement progId dispatch c.lowerReplay.monoProg c.lowerReplay.rodata)
    (hSource : SourceCorrespondenceOn P dispatch c.lowerReplay.monoProg c.lowerReplay.rodata) :
    StrictCursorDischargeSpecOn P c progId dispatch := by
  refine ⟨c.toCheckedArtifact, ⟨c.elfBytes, c.expectedSha256Hex, c.elfReplay.textChunk.bytes⟩,
    rfl, rfl, c.hSize, rfl, c.toArtifactBinding, hSource, hTxRef, ?_⟩
  intro x s post rc hP hIn hSrc hr
  have hContract := hImpl x s hP
  exact ⟨c.toRuntimeAdmissibility hContract hIn,
    c.toCursorObligations (x := abiObservationInput x) hIn.spEq hSrc,
    fun hCorr => c.toCheckedCursorRuntimeObligations dispatch hCorr hContract hIn hSrc,
    c.machineHalts_of_runEntry hImpl hAbi dispatch hSource hP hIn hSrc hr⟩

/-- **MASTER CURSOR CAPSTONE (`fullCursorReplay_to_checkedArtifact`)**: composes `FullCursorReplayCertificate`
    + `SourceCorrespondenceOn RuntimeInputContract` into `CheckedArtifact`, `ArtifactBinding`,
    `RuntimeAdmissibility`, `CursorObligations`, `CheckedCursorRuntimeObligations`, and `MachineHalts`. -/
theorem fullCursorReplay_to_checkedArtifact (c : FullCursorReplayCertificate) (progId : Pubkey)
    (dispatch : Entrypoint)
    (hSource : SourceCorrespondenceOn RuntimeInputContract dispatch c.lowerReplay.monoProg c.lowerReplay.rodata) :
    StrictCursorDischargeSpec c progId dispatch :=
  fullCursorReplay_to_checkedArtifact_on RuntimeInputContract (fun _ _ h => h)
    (fun _ _ h => runtimeInputContract_abiObservation h) c progId dispatch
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
    have hHostEq : x.hostState = s.toMeta := hRic.inputRep.2.2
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

/-! ## 4. Concrete Zero-Premise Non-Vacuous `.cursorScratch` Witness -/
/-- Concrete entrypoint performing `rawStackAlloc 8` followed by `pure ()`. -/
def allocOkEntry : Entrypoint := fun _ => do
  let _ ← rawStackAlloc 8
  pure ()
def cursorWitnessCode0 : MonoCode :=
  .letBind 1 (.app `LeanSVM.rawStackAlloc [.lit (.uint64 8), .erased])
    (.letBind 2 (.ctor 0 [.erased, .erased]) (.ret 2))
def cursorWitnessMono : MonoProgram := ⟨`entry, [⟨`entry, [0], cursorWitnessCode0⟩]⟩
theorem cursorWitness_sourceCorr : SourceCorrespondence allocOkEntry cursorWitnessMono [] := by
  intro x s hi rc post hr
  dsimp only [SolanaM.runEntry, allocOkEntry, rawStackAlloc, Bind.bind, Pure.pure] at hr
  cases hr
  refine ⟨⟨0, x.initMem, { x.hostState with stackSp := x.initStackSp - sourceAlign8 8 }⟩,
    .step (.letVal rfl) (.step (.letVal rfl) (.step (.retTop rfl) (.refl _))),
    OutputRep.of_exact rfl (by rw [hi.2.2, hi.2.1]
                               rfl) hi.1⟩
def cursorWitnessBlock : Block := ⟨0, #[], #[.stackAddr 1 (-8), .constImm 2 0], .ret 2⟩
def cursorWitnessFunc : Func :=
  { name := "entry", labelPrefix := "entry", isEntry := true, params := #[0],
    nextVReg := 3, stackAllocBytes := 16, blocks := #[cursorWitnessBlock] }
def cursorWitnessProg : Program := { entry := cursorWitnessFunc, helpers := #[], rodata := ByteArray.empty }
def cursorWitnessLowerCert : LowerCertificate.LowerCert :=
  ⟨#[⟨0, cursorWitnessCode0, ⟨none, 0, 0⟩, [(0, .reg 0)], [], some 0, .mem, [1], .direct none⟩,
     ⟨1, .letBind 2 (.ctor 0 [.erased, .erased]) (.ret 2), ⟨none, 0, 1⟩,
      [(1, .ctorTag 0 [.reg 1, .erased])], [], some 0, .layout, [2], .direct none⟩,
     ⟨2, .ret 2, ⟨none, 0, 1⟩, [(2, .ctorTag 0 [.erased, .erased])], [], some 0, .ret, [], .direct none⟩], 0, #[]⟩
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
  ⟨cursorWitnessFunc, ⟨((({} : Std.HashMap VReg Loc).insert 0 (.reg .r1)).insert 1 (.reg .r2)).insert 2 (.imm 0),
    #[cursorWitnessBlock], 16, 0, false⟩, [(0, [])], [(0, [])]⟩
def cursorWitnessInsns : Array Insn :=
  #[.label "entrypoint", .alu64Reg .mov .r2 .r10, .alu64Imm .add .r2 (-8), .alu64Imm .mov .r0 0, .exit]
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
def cursorWitnessLabels : LabelTableWitness := ⟨cursorWitnessInsns.toList, [], 0, [("entrypoint", 0)], 4, rfl⟩
def cursorWitnessText : TextChunkWitness cursorWitnessLabels.finalLabels 0 0 :=
  ⟨cursorWitnessInsns.toList, 0, 4,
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
  ⟨⟨0, 128, 0, []⟩, ⟨#[⟨0, none⟩, ⟨-8, none⟩, ⟨-8, none⟩], []⟩, ⟨-56, -96, 40, 112⟩, ⟨[], [], [], [], []⟩⟩
/-- Complete kernel-checked `FullCursorReplayCertificate` for `allocOkEntry` (`stackAllocBytes = 16`). -/
def witnessFullCursorCert : FullCursorReplayCertificate :=
  let dig := ByteArray.mk (Verify.sha256StateToBytes cursorWitnessShaChunk.finalState).toArray
  ⟨cursorWitnessLowerReplay, rfl, rfl, cursorWitnessOptReplay, rfl, cursorWitnessMachReplay, rfl,
   cursorWitnessElf, ⟨cursorWitnessLabels, cursorWitnessText, rfl, rfl, rfl, rfl, rfl, rfl⟩,
   cursorWitness_readback, dig, ⟨cursorWitnessShaChunk, rfl, rfl, rfl⟩, cursorWitnessElf.size,
   CertificateSHA256.toHex dig, rfl, rfl, cursorWitnessBundle, by decide +kernel, by decide, by decide,
   ⟨0x200000000,
    { blocks := [(0, { entries := [(0, .inputPtr 0 0)] })],
      summary := ⟨#[0], { entries := [(0, .inputPtr 0 0)] }, .const 0, [], [], false, false⟩ },
    [], false⟩,
   by decide, 0, rfl, rfl, fun x _ _ _ _ => noSyscalls_preservesRodata (by decide),
   fun x _ _ _ _ _ => noSyscalls_hostContract_priv _ (by decide) x⟩
/-- Non-vacuous master discharge of `fullCursorReplay_to_checkedArtifact` (zero premises). -/
theorem witness_cursor_strict_discharge (progId : Pubkey) :
    StrictCursorDischargeSpec witnessFullCursorCert progId allocOkEntry :=
  fullCursorReplay_to_checkedArtifact witnessFullCursorCert progId allocOkEntry
    (fun x s hi _ rc post hr => cursorWitness_sourceCorr x s hi rc post hr)
private theorem step_star_eq {m ro s₀ s₁ st} (hd : MonoStep m ro s₀ s₁) (h : MonoStepStar m ro s₀ st) :
    st = s₀ ∨ MonoStepStar m ro s₁ st := by
  cases h with
  | refl => exact Or.inl rfl
  | step h1 hr => exact Or.inr (monoStep_deterministic h1 hd ▸ hr)
private theorem witness_cursor_srcObs (x : Input) (hSp : x.initStackSp = sbpfInitStackSp) :
    CursorSourceObligations cursorWitnessBundle cursorWitnessLowerReplay.ctx x := by
  let sp1 : UInt64 := sbpfInitStackSp - sourceAlign8 8
  let e1 := (MonoEnv.empty.bind 0 (.scalar x.ptr)).bind 1 (okVal (.scalar sp1))
  let mc1 : MonoMach := ⟨x.initMem, { x.hostState with stackSp := sp1 }, sp1⟩
  let s0 : MonoState := .running cursorWitnessCode0 (MonoEnv.empty.bind 0 (.scalar x.ptr)) []
    ⟨x.initMem, x.hostState, sbpfInitStackSp⟩
  let s1 : MonoState := .running (.letBind 2 (.ctor 0 [.erased, .erased]) (.ret 2)) e1 [] mc1
  let s2 : MonoState := .running (.ret 2) (e1.bind 2 (.ctor 0 [.erased, .erased])) [] mc1
  let sh : MonoState := .halted ⟨0, x.initMem, { x.hostState with stackSp := sp1 }⟩
  have h01 : MonoStep cursorWitnessMono [] s0 s1 := .letVal rfl
  have h12 : MonoStep cursorWitnessMono [] s1 s2 := .letVal rfl
  have h2h : MonoStep cursorWitnessMono [] s2 sh := .retTop rfl
  have hInit : MonoState.init cursorWitnessMono x = s0 := by
    unfold MonoState.init cursorWitnessMono
    rw [hSp]
    rfl
  have hReach : ∀ st, MonoStepStar cursorWitnessMono [] (MonoState.init cursorWitnessMono x) st →
      st = s0 ∨ st = s1 ∨ st = s2 ∨ st = sh := fun st hst =>
    (step_star_eq h01 (hInit ▸ hst)).imp id fun h => (step_star_eq h12 h).imp id fun h =>
      (step_star_eq h2h h).imp id fun h => by
        cases h with
        | refl => rfl
        | step h4 _ => dsimp only [sh] at h4
                       cases h4
  have hr0 : ReachableAllocNode cursorWitnessLowerReplay.ctx x 0 [] s0 := .init hInit rfl rfl
  have hr1 : ReachableAllocNode cursorWitnessLowerReplay.ctx x 1 [] s1 :=
    .stepLocal hr0 h01 rfl List.mem_cons_self rfl rfl
  refine ⟨fun _ _ _ _ hs => ?_, fun st hst _ _ _ _ hm => ?_, fun st hst => ?_,
    fun _ _ => extraSyscallSafe_nil rfl _ _⟩
  · rcases hReach _ hs with h | h | h | h
    · exact ⟨0, [], h ▸ hr0⟩
    · exact ⟨1, [], h ▸ hr1⟩
    · exact ⟨2, [], h ▸ .stepLocal hr1 h12 rfl List.mem_cons_self rfl rfl⟩
    · exact absurd h (by simp [sh])
  · rcases hReach st hst with rfl | rfl | rfl | rfl
    · obtain ⟨_, _, _, rfl⟩ := MonoState.running.inj hm
      rw [hSp]
      exact (show sbpfInitStackSp.toNat - 40 ≤ sbpfInitStackSp.toNat ∧
        sbpfInitStackSp.toNat ≤ sbpfInitStackSp.toNat ∧ sbpfInitStackSp.toNat % 8 = 0 from by decide)
    all_goals try (obtain ⟨_, _, _, rfl⟩ := MonoState.running.inj hm
                   rw [hSp]
                   exact (show sbpfInitStackSp.toNat - 40 ≤ sp1.toNat ∧
                     sp1.toNat ≤ sbpfInitStackSp.toNat ∧ sp1.toNat % 8 = 0 from by decide))
    exact absurd hm (by simp [sh])
  · refine ⟨fun _ _ _ _ _ _ _ _ _ _ _ hm hC hLk _ => ?_, fun _ _ _ _ _ _ _ _ _ _ _ hm hC _ => ?_⟩
    · rcases hReach st hst with rfl | rfl | rfl | rfl
      · cases ((MonoState.running.inj hm).1.trans hC)
        rw [show loadOps.lookup `LeanSVM.rawStackAlloc = none from by decide] at hLk
        cases hLk
      all_goals try cases ((MonoState.running.inj hm).1.trans hC)
      exact absurd hm (by simp [sh])
    · rcases hReach st hst with rfl | rfl | rfl | rfl
      all_goals try cases ((MonoState.running.inj hm).1.trans hC)
      exact absurd hm (by simp [sh])
/-- Concrete end-to-end `.cursorScratch` execution witness on an Agave-serialized transaction:
    discharges EVERY hypothesis, yields `CheckedCursorRuntimeObligations`, and proves `MachineHalts`. -/
theorem witness_cursor_concrete_tx_halts (progId : Pubkey) :
    let emptyChain : Chain := { accts := fun _ => none }
    let s := serializeTxWithCpiSp emptyChain [] [] ByteArray.empty progId defaultCpiHandler sbpfInitStackSp
    let priv := cursorSpillPriv cursorWitnessProg cursorWitnessBundle.frame cursorWitnessMachReplay sbpfInitStackSp
    let x := Input.ofSvmState ACC_MEM_LO s s.stackSp 0 priv
    let post := { s with stackSp := s.stackSp - sourceAlign8 8 }
    ∃ (a : LoadedArtifact) (z : Output),
      CheckedCursorRuntimeObligations witnessFullCursorCert.toCheckedArtifact allocOkEntry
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
      defaultCpiHandler_respects_private _⟩ (witness_cursor_srcObs (abiObservationInput x) rfl) rfl
  exact ⟨a, z, hCurObs cursorWitness_sourceCorr, hBytes, hBind, hHalts, hRc, hHost, hMem, hNoTrap⟩
/-- Direct `RuntimeInputContract ⇒ CheckedCursorRuntimeObligations` discharge for
    `witnessFullCursorCert` (`allocOkEntry`, `stackAllocBytes = 16`): zero `CursorRuntimeInput` or
    `CursorSourceObligations` premises required from callers. -/
theorem witness_checkedCursorRuntimeObligations_of_contract
    {x : Input} {s : SvmState} (hContract : RuntimeInputContract x s)
    (hSp : x.initStackSp = sbpfInitStackSp) (hRo : x.rodataBase = 0)
    (hCpi : x.hostState.cpiHandler = defaultCpiHandler)
    (hRet : x.hostState.cpiReturnDataHandler = fun _ _ => none) :
    CheckedCursorRuntimeObligations witnessFullCursorCert.toCheckedArtifact allocOkEntry
      (lowerPrivate cursorWitnessLowerReplay.ctx)
      ({ x with privateRegion := (cursorSpillPriv cursorWitnessProg cursorWitnessBundle.frame
        cursorWitnessMachReplay sbpfInitStackSp) }) s :=
  witnessFullCursorCert.checkedCursorRuntimeObligations_of_contract allocOkEntry
    cursorWitness_sourceCorr hContract hSp (rodataMirror_empty _ _)
    (by rw [hRo]
        decide)
    (by rw [hCpi, hRet]
        exact defaultCpiHandler_respects_private _)
    (witness_cursor_srcObs (abiObservationInput _) hSp)
/-- Zero-premise compiler-discharged `LeanSVM.Svm.ChainRefines` witness for `allocOkEntry`
    (`rawStackAlloc 8`, `stackAllocBytes = 16`): composes `witnessFullCursorCert` (`LowerProgramReplay
    .cursorScratch` + `OptProgramReplay` + `MachineReplay` + `ElfReplay` + `SpillProgCert` +
    `CursorReplayBundle`) through `assemble_sound` into the compiler-validator-free `ChainRefines`
    statement with ZERO `hOk`/`hErr` refinement premises. -/
theorem witness_allocOk_chainRefines :
    LeanSVM.Svm.ChainRefines cursorWitnessElf cursorWitnessText.bytes ByteArray.empty 0
      (fun cpi => cpi = defaultCpiHandler) allocOkEntry :=
  witnessFullCursorCert.toChainRefines allocOkEntry (fun cpi => cpi = defaultCpiHandler)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (fun cpi hEq => hEq ▸ defaultCpiHandler_respects_private _)
    (fun x s hi _ rc post hr => cursorWitness_sourceCorr x s hi rc post hr)
    (fun x _ _ hSp => witness_cursor_srcObs x hSp)
    (fun _ s _ _ _ hErr => by
      dsimp only [allocOkEntry, rawStackAlloc, Bind.bind, Pure.pure, SolanaM.bind, SolanaM.pure] at hErr
      cases hErr)
end LeanSVM.Compiler.StrictElfDischargeCursor
open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Compiler.StrictElfDischargeCursor."
