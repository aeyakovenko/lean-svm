/-
  LeanSVM.Compiler.StrictElfDischarge (Milestone M15, `#169` / `lean-svm#73`):
  Capstone end-to-end strict ELF discharge composing M3–M14c (`CheckedArtifact`, `MachineReplay`,
  `OptimizeReplay`, `LowerProgramReplay`, `ElfReplay`, `SHA256Trace`, `ExecutionContract`,
  `RuntimeFrameSafety`, `SpillReachability`, `RuntimeHostSafety`, `SourceSimulationGen`)
  into `fullReplay_to_checkedArtifact`. Zero `Lean.Environment`, strictly standard axioms.
-/
import LeanSVM.Compiler.CheckedArtifact
import LeanSVM.Compiler.MachineReplay
import LeanSVM.Compiler.OptimizeReplay
import LeanSVM.Compiler.LowerProgramReplay
import LeanSVM.Compiler.ElfReplay
import LeanSVM.Compiler.ExecutionContract
import LeanSVM.Compiler.RuntimeFrameSafety
import LeanSVM.Compiler.SpillReachability
import LeanSVM.Compiler.RuntimeHostSafety
import LeanSVM.Compiler.SourceSimulationGen
import LeanSVM.Verify.Hygiene

set_option autoImplicit false
namespace LeanSVM.Compiler.StrictElfDischarge

open LeanSVM LeanSVM.SBPF LeanSVM.Verify LeanSVM.Compiler
open LowerObservation LowerSource LowerSemantics EntrypointSemantics LowerProofs
open ProgramRefinement ProgramMachine ProgramEndToEnd ProgramBlockRefinement
open CertifiedElf CertifiedEmission CertifiedAdmissibility CertificateSHA256 CertificateSHA256Chunks
open ExecutionContract RuntimeFrameSafety SpillReachability RuntimeHostSafety LowerSyscallFraming
open LowerProgramReplay LowerFactsReplay OptimizeReplay MachineReplay ElfReplay SourceSimulationGen
open SourceSimulation SourceSimulationPrim

/-! ## 1. Algebraic Bridges & Static Host Contract -/

/-- Algebraic bridge from an `ElfReplay` + readback witness to `checkElfImage = true`. -/
theorem checkElfImage_of_replay {insns : Array Insn} {rodata elfBytes : ByteArray}
    (r : ElfReplay insns rodata elfBytes)
    (hReadback : verifyCertifiedElfBytes elfBytes r.textChunk.bytes rodata = .ok ()) :
    checkElfImage elfBytes insns rodata = true := by
  simp only [checkElfImage, assemble_of_replay r, hReadback, emitElf_of_replay r, beq_self_eq_true]

/-- Widening `privateRegion` with `abiObservationInput` preserves `RuntimeInputContract`. -/
theorem runtimeInputContract_abiObservation {x : Input} {s : SvmState}
    (h : RuntimeInputContract x s) : RuntimeInputContract (abiObservationInput x) s :=
  ⟨h.inputRep, h.ptrEq, h.stackGeometry, fun addr hPriv => by
    rcases hPriv with hLo | hOld
    · have hGap : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
      omega
    · exact h.observableAccounts addr hOld,
    h.cleanReturnData, h.supportedHostOps, h.cpiBaselineNone, h.callerOrigLensValid⟩

/-- Computable check that a function or program contains no `.syscall` statements. -/
def noSyscallsFunc (f : Func) : Bool :=
  f.blocks.toList.all fun b => b.stmts.toList.all fun | .syscall .. => false | _ => true
def noSyscallsProg (p : Program) : Bool :=
  noSyscallsFunc p.entry && p.helpers.toList.all noSyscallsFunc

private def NoSysLoc (f : Func) : Location → Prop
  | .block _ => True
  | .stmts ss => ∀ s ∈ ss, ∃ b ∈ f.blocks.toList, s ∈ b.stmts.toList

private theorem reach_noSyscalls_inv {p ec hs x f fc d saved loc ir env}
    (hNoSys : noSyscallsProg p = true) (hr : Reach p ec hs x f fc d saved loc ir env) :
    noSyscallsFunc f = true ∧ NoSysLoc f loc := by
  have hParts : noSyscallsFunc p.entry = true ∧
      ∀ hf ∈ p.helpers.toList, noSyscallsFunc hf = true := by
    unfold noSyscallsProg at hNoSys
    simpa only [Bool.and_eq_true, List.all_eq_true] using hNoSys
  induction hr with
  | entry => exact ⟨hParts.1, trivial⟩
  | body _ hb ih => exact ⟨ih.1, fun _ hs => ⟨_, List.mem_of_find?_eq_some hb, hs⟩⟩
  | plain _ _ ih | syscall _ _ ih | resume _ _ _ _ ih =>
    exact ⟨ih.1, fun s hs => ih.2 s (List.mem_cons_of_mem _ hs)⟩
  | callee _ hFind _ _ _ _ => exact ⟨hParts.2 _ (List.mem_of_find?_eq_some hFind), trivial⟩
  | jump _ _ _ _ _ _ ih => exact ⟨ih.1, trivial⟩

/-- Any syscall-free program vacuously discharges M12 `HostSafePriv` for any privacy region. -/
theorem noSyscalls_hostContract_priv {p : Program} {ec : FuncCert} {hs : List FuncCert}
    (priv : Ptr → Prop) (hNoSys : noSyscallsProg p = true) (x : Input) :
    HostSafePriv p ec hs priv x := by
  intro f fc d saved dst sym args ss D ir env hr
  obtain ⟨hFunc, hLoc⟩ := reach_noSyscalls_inv hNoSys hr.toReach
  obtain ⟨b, hb, hsMem⟩ := hLoc _ (List.mem_cons_self ..)
  cases List.all_eq_true.mp (List.all_eq_true.mp hFunc b hb) (.syscall dst sym args) hsMem

/-- Any syscall-free program vacuously discharges M12 `SyscallArgsSafe` / `HostMemoryContract`. -/
theorem noSyscalls_hostContract {p : Program} {ec : FuncCert} {hs : List FuncCert}
    (hNoSys : noSyscallsProg p = true) (x : Input) :
    HostSafePriv p ec hs backendPrivate x :=
  noSyscalls_hostContract_priv backendPrivate hNoSys x

/-- Explicit M12 `HostMemoryContract` specialization for CPI (`sol_invoke_signed_c`). -/
theorem cpi_syscallArgsSafe_of_contract (vis prot priv : Ptr → Prop)
    {a : UInt64 × UInt64 × UInt64 × UInt64 × UInt64}
    {env : Host} {irMem machMem : UInt64 → UInt8}
    (hc : HostMemoryContract priv env a irMem machMem) :
    SyscallArgsSafe vis prot priv "sol_invoke_signed_c" a env irMem machMem :=
  hc

/-! ## 2. Bundled `FullReplayCertificate` -/

/-- Per-frame backend spill-private region for direct-ABI replay. -/
abbrev directSpillPriv (p : Program) (fcert : FrameLayoutCert) (mr : MachineReplay)
    (initStackSp : UInt64) : Ptr → Prop :=
  frameSpillPrivate p fcert mr.entryReplay.fc (mr.helperReplays.map (·.fc)) initStackSp

/-- Shared M10 (`FrameSafe`), M11b (`AccessSafe` via `reach_access_disjoint_frameSpills`),
    and M12 (`HostSafe`) discharge into `RuntimeAdmissibility`. -/
theorem runtimeAdmissibility_of_frameSpill {p : Program} {ec : FuncCert} {hs : List FuncCert}
    {fcert : FrameLayoutCert} {scert : SpillProgCert} {entryParam : VReg}
    {x : Input} {s : SvmState}
    (hLay : checkFrameLayout fcert p = true) (hCert : checkCertFrames fcert ec hs = true)
    (hProg : checkSpillProgFrame fcert ec hs (sbpfInitStackSp.toNat : Int) scert p = true)
    (hParams : p.entry.params = #[entryParam])
    (hEnv : scert.entry.summary.calleeEntry = ⟨[(entryParam, .inputPtr 0 0)]⟩)
    (hContract : RuntimeInputContract x s) (hSp : x.initStackSp = sbpfInitStackSp)
    (hPriv : x.privateRegion = frameSpillPrivate p fcert ec hs x.initStackSp)
    (hRodata : RodataMirror x.initMem x.rodataBase p.rodata)
    (hRoBound : x.rodataBase.toNat + p.rodata.size ≤ STACK_MEM_LO.toNat)
    (hCpiPriv : HostRespectsPrivate (frameSpillPrivate p fcert ec hs x.initStackSp)
      x.hostState.cpiHandler x.hostState.cpiReturnDataHandler)
    (hSysRo : SyscallPreservesRodata p x)
    (hHost : HostSafePriv p ec hs (frameSpillPrivate p fcert ec hs x.initStackSp) x) :
    RuntimeAdmissibility p ec hs x := by
  have hL := hLay
  have hC := hCert
  simp only [checkFrameLayout, checkCertFrames, Bool.and_eq_true, decide_eq_true_eq] at hL hC
  have hBounds := sbpfInitStackSp_frame_bounds hL.1.1.2 hL.1.1.1
  obtain ⟨specs, ixLen, hVal⟩ := hContract.serializedValid
  let ws : SpillWalkSpec := ⟨s, specs, ixLen, hContract.ptrEq ▸ hVal⟩
  let walk? : Option SpillWalkSpec := if scert.useAccWalk then some ws else none
  have hWalk : walk?.isSome = scert.useAccWalk := by
    cases hc : scert.useAccWalk
    all_goals simp [walk?, hc]
  have hInitMem : ∀ ws', walk? = some ws' → ∀ a : UInt64,
      ACC_MEM_LO.toNat ≤ a.toNat → x.initMem a = ws'.initMem a := by
    intro ws' hEq a _
    cases hc : scert.useAccWalk
    all_goals simp only [walk?, hc, Bool.false_eq_true, ↓reduceIte] at hEq
    · cases hEq
    · cases Option.some.inj hEq
      exact congrFun hContract.inputRep.1 a
  have hInitSpill : SpillTransfer.SpillEnvModels (x.initStackSp.toNat : Int) scert.frameLo
      scert.entry.summary.calleeEntry
      (initFuncIRState p.entry [x.ptr] x.initMem x.initStackSp x.rodataBase p.rodata) walk? :=
    hEnv ▸ initEntry_models_walk walk? hInitMem rfl hParams rfl (hContract.ptrEq ▸ ⟨by decide, by decide⟩)
  obtain ⟨hAccess, hFrame⟩ := reach_access_disjoint_frameSpills_walk walk? hWalk hLay hCert
    (hSp ▸ hBounds.1) (hSp ▸ hBounds.2) (hSp ▸ hProg) hPriv
    hInitSpill hRodata hRoBound hSysRo
  exact
    { aligned := hSp ▸ sbpfInitStackSp_geometry.2.2,
      stack_lo := by
        have hLo : STACK_MEM_LO.toNat + fcert.maxFrameBytes ≤ x.initStackSp.toNat := hSp ▸ hBounds.1
        have hEF := hC.1
        omega,
      stack_hi := hSp ▸ sbpfInitStackSp_geometry.2.1,
      stack_min := hSp ▸ (show 4096 ≤ sbpfInitStackSp.toNat from by decide),
      account_lo := hContract.ptrEq ▸ Nat.le_refl _,
      account_visible := fun a ha => hPriv ▸ frameSpillPrivate_account_visible hL.1.1.2
        hCert (hSp ▸ hBounds.1) (hSp ▸ hBounds.2) ha,
      rodata := hRodata,
      frame := hFrame,
      access := hAccess,
      host := reach_host_spillFrame_priv hPriv hCpiPriv hHost }

/-- Static/computable replay certificate bundling M7c (`LowerProgramReplay`), M7a (`OptProgramReplay`),
    M6 (`MachineReplay`), M8 (`ElfReplay` + `SHA256Trace`), M10 (`FrameLayoutCert`),
    M11b (`SpillProgCert` + `checkSpillProgFrame`), and M12 (`HostSafePriv`). -/
structure FullReplayCertificate where
  lowerReplay : LowerProgramReplay .direct
  hNoAlloc : LowerABIEndToEnd.certHasStackAlloc lowerReplay.cert = false
  hRegFacts : lowerReplay.regFacts.cert = LowerRegFacts.computeRegFacts lowerReplay.target
  hNarrowFacts : lowerReplay.narrowFacts.cert = [] ∨
    lowerReplay.narrowFacts.cert = LowerNarrowMask.computeNarrowFacts lowerReplay.target
  optReplay : OptProgramReplay
  hOptLink : optReplay.rawProg = lowerReplay.target
  machineReplay : MachineReplay
  hMachLink : machineReplay.prog = optReplay.optProg
  elfBytes : ByteArray
  elfReplay : ElfReplay machineReplay.whole optReplay.optProg.rodata elfBytes
  hReadback : verifyCertifiedElfBytes elfBytes elfReplay.textChunk.bytes
    optReplay.optProg.rodata = .ok ()
  elfSha256 : ByteArray
  shaTrace : SHA256Trace elfBytes elfSha256
  expectedSize : Nat
  expectedSha256Hex : String
  hSize : elfBytes.size = expectedSize
  hHex : CertificateSHA256.toHex elfSha256 = expectedSha256Hex
  frameCert : FrameLayoutCert
  hFrameLayout : checkFrameLayout frameCert optReplay.optProg = true
  hCertFrames : checkCertFrames frameCert machineReplay.entryReplay.fc
    (machineReplay.helperReplays.map (·.fc)) = true
  spillCert : SpillProgCert
  hSpillProgFrame : checkSpillProgFrame frameCert machineReplay.entryReplay.fc
    (machineReplay.helperReplays.map (·.fc)) (sbpfInitStackSp.toNat : Int)
    spillCert optReplay.optProg = true
  entryParam : VReg
  hSpillEntryParams : optReplay.optProg.entry.params = #[entryParam]
  hSpillEntryEnv : spillCert.entry.summary.calleeEntry = ⟨[(entryParam, .inputPtr 0 0)]⟩
  syscallPreservesRodata : ∀ (x : Input) (s : SvmState),
    RuntimeInputContract x s → x.initStackSp = sbpfInitStackSp →
    x.rodataBase.toNat + optReplay.optProg.rodata.size ≤ STACK_MEM_LO.toNat →
    SyscallPreservesRodata optReplay.optProg x
  hostSafe : ∀ (x : Input) (s : SvmState),
    RuntimeInputContract x s → x.initStackSp = sbpfInitStackSp →
    x.privateRegion = directSpillPriv optReplay.optProg frameCert machineReplay x.initStackSp →
    HostRespectsPrivate (directSpillPriv optReplay.optProg frameCert machineReplay x.initStackSp)
      x.hostState.cpiHandler x.hostState.cpiReturnDataHandler →
    HostSafePriv optReplay.optProg machineReplay.entryReplay.fc
      (machineReplay.helperReplays.map (·.fc))
      (directSpillPriv optReplay.optProg frameCert machineReplay x.initStackSp) x

namespace FullReplayCertificate

def toLowerEvidence (c : FullReplayCertificate) : LowerEvidence :=
  ⟨c.lowerReplay.monoProg, c.lowerReplay.rodata, c.lowerReplay.cert, false⟩

def toCompileResult (c : FullReplayCertificate) : CertifiedCompileResult :=
  { entryName := c.optReplay.optProg.entry.name, elfBytes := c.elfBytes,
    insns := c.machineReplay.whole, insnCount := c.elfReplay.textChunk.endPc,
    textBytes := c.elfReplay.textChunk.bytes.size, rodataBytes := c.optReplay.optProg.rodata.size,
    stackBytes := c.machineReplay.entryReplay.fc.alloc.totalStackBytes,
    spillCount := c.machineReplay.entryReplay.fc.alloc.spillCount,
    helperCount := c.machineReplay.helperReplays.length, heapBytes := 0,
    elfSize := c.elfBytes.size, rawIrDump := "", optIrDump := "", asmDump := "",
    rawProg := c.lowerReplay.target, optProg := c.optReplay.optProg, optCert := c.optReplay.cert,
    entryCert := c.machineReplay.entryReplay.fc,
    helperCerts := c.machineReplay.helperReplays.map (·.fc),
    prePeepholeInsns := c.machineReplay.whole, prePeepholeElf := c.elfBytes,
    lowerValid := true, optValid := true, optStepsCount := c.optReplay.cert.entryTrace.length,
    refinementValid := true, lowerEvidence? := some c.toLowerEvidence, translationValid := true }

/-- Environment-independent `CheckedArtifact` (0 `Lean.Environment`, 0 `compileEntrypointCertifiedStrict`). -/
def toCheckedArtifact (c : FullReplayCertificate) :
    CheckedArtifact c.expectedSize c.expectedSha256Hex where
  result := c.toCompileResult
  evidence := c.toLowerEvidence
  elfSha256 := c.elfSha256
  lowerAccepted := c.lowerReplay.direct_validate_abi c.hNoAlloc c.hRegFacts c.hNarrowFacts
  optAccepted := by simpa only [toCompileResult, ← c.hOptLink] using c.optReplay.validate
  machineAccepted := by simpa only [toCompileResult, ← c.hMachLink] using c.machineReplay.validateMachineProgram
  insnsEq := by simpa only [toCompileResult, ← c.hMachLink] using c.machineReplay.hWhole
  imageAccepted := checkElfImage_of_replay c.elfReplay c.hReadback
  sha256_eq := c.shaTrace.sound
  size_eq := c.hSize
  digest_eq := c.hHex

/-- Exact ELF + SHA-256 `ArtifactBinding` from `FullReplayCertificate`. -/
theorem toArtifactBinding (c : FullReplayCertificate) :
    ArtifactBinding ⟨c.elfBytes, c.expectedSha256Hex, c.elfReplay.textChunk.bytes⟩
      c.machineReplay.whole c.optReplay.optProg.rodata :=
  c.elfReplay.artifactBinding c.hReadback c.shaTrace c.hHex

/-- Compose M10 (`FrameSafe`), M11b (`AccessSafe` via `reach_access_disjoint_frameSpills`),
    and M12 (`HostSafe` via `reach_host_spillFrame_priv`) into `RuntimeAdmissibility`. -/
theorem toRuntimeAdmissibility (c : FullReplayCertificate) {x : Input} {s : SvmState}
    (hContract : RuntimeInputContract x s) (hSp : x.initStackSp = sbpfInitStackSp)
    (hPriv : x.privateRegion = directSpillPriv c.optReplay.optProg c.frameCert c.machineReplay
      x.initStackSp)
    (hRodata : RodataMirror x.initMem x.rodataBase c.optReplay.optProg.rodata)
    (hRoBound : x.rodataBase.toNat + c.optReplay.optProg.rodata.size ≤ STACK_MEM_LO.toNat)
    (hCpiPriv : HostRespectsPrivate (directSpillPriv c.optReplay.optProg c.frameCert
      c.machineReplay x.initStackSp) x.hostState.cpiHandler x.hostState.cpiReturnDataHandler) :
    RuntimeAdmissibility c.optReplay.optProg c.machineReplay.entryReplay.fc
      (c.machineReplay.helperReplays.map (·.fc)) x :=
  runtimeAdmissibility_of_frameSpill c.hFrameLayout c.hCertFrames c.hSpillProgFrame
    c.hSpillEntryParams c.hSpillEntryEnv hContract hSp hPriv hRodata hRoBound hCpiPriv
    (c.syscallPreservesRodata x s hContract hSp hRoBound)
    (c.hostSafe x s hContract hSp hPriv hCpiPriv)

end FullReplayCertificate

/-! ## 3. Master Capstone Theorem (`fullReplay_to_checkedArtifact`) -/

/-- End-to-end specification over domain `P` discharged by `fullReplay_to_checkedArtifact_on`. -/
def StrictDischargeSpecOn (P : Input → SvmState → Prop) (c : FullReplayCertificate)
    (progId : Pubkey) (dispatch : Entrypoint) : Prop :=
  ∃ (art : CheckedArtifact c.expectedSize c.expectedSha256Hex) (a : LoadedArtifact),
    art = c.toCheckedArtifact ∧ a.elfBytes = c.elfBytes ∧ a.elfBytes.size = c.expectedSize ∧
    a.sha256Hex = c.expectedSha256Hex ∧
    ArtifactBinding a c.machineReplay.whole c.optReplay.optProg.rodata ∧
    SourceCorrespondenceOn P dispatch c.lowerReplay.monoProg c.lowerReplay.rodata ∧
    TransactionRefinement progId dispatch c.lowerReplay.monoProg c.lowerReplay.rodata ∧
    ∀ (x : Input) (s post : SvmState) (rc : UInt64),
      P x s → x.initStackSp = sbpfInitStackSp →
      x.privateRegion = directSpillPriv c.optReplay.optProg c.frameCert c.machineReplay
        x.initStackSp →
      RodataMirror x.initMem x.rodataBase c.optReplay.optProg.rodata →
      x.rodataBase.toNat + c.optReplay.optProg.rodata.size ≤ STACK_MEM_LO.toNat →
      HostRespectsPrivate (directSpillPriv c.optReplay.optProg c.frameCert c.machineReplay
        x.initStackSp) x.hostState.cpiHandler x.hostState.cpiReturnDataHandler →
      CertifiedEndToEnd.LowerEvidence.RefinementConditions
        c.toLowerEvidence c.lowerReplay.target (abiObservationInput x) →
      SolanaM.runEntry (dispatch x.ptr) s = (rc, post) →
      RuntimeAdmissibility c.optReplay.optProg c.machineReplay.entryReplay.fc
        (c.machineReplay.helperReplays.map (·.fc)) x ∧
      ∃ z, MachineHalts c.machineReplay.whole c.optReplay.optProg.rodata x z ∧
        z.retCode = rc ∧ z.finalHost = post.toMeta ∧
        (∀ addr, ACC_MEM_LO.toNat ≤ addr.toNat → z.finalMem addr = post.mem addr) ∧
        (∀ n, (machineRun c.machineReplay.whole c.optReplay.optProg.rodata n (initState x)).status ≠
          .trapped) ∧
        (∀ other, MachineHalts c.machineReplay.whole c.optReplay.optProg.rodata x other →
          other = z)

/-- End-to-end specification over `RuntimeInputContract` discharged by `fullReplay_to_checkedArtifact`.
    `RuntimeInputContract` (`cpiBaselineNone`) covers top-level transaction executions, not CPI
    callee re-entry where `marshalCpiCalleeStateWith` sets `cpiBaselineMem := some calMem`. -/
abbrev StrictDischargeSpec (c : FullReplayCertificate) (progId : Pubkey) (dispatch : Entrypoint) :
    Prop :=
  StrictDischargeSpecOn RuntimeInputContract c progId dispatch

/-- Domain-generalized capstone theorem (`fullReplay_to_checkedArtifact_on`), supporting
    CPI-enabled programs whose `SourceCorrespondenceOn` is guarded by `P` while
    `TransactionRefinement` holds on all `RuntimeInputContract` inputs. -/
theorem fullReplay_to_checkedArtifact_on (P : Input → SvmState → Prop)
    (hImpl : ∀ x s, P x s → RuntimeInputContract x s)
    (hAbi : ∀ x s, P x s → P (abiObservationInput x) s)
    (c : FullReplayCertificate) (progId : Pubkey) (dispatch : Entrypoint)
    (hTxRef : TransactionRefinement progId dispatch c.lowerReplay.monoProg c.lowerReplay.rodata)
    (hSource : SourceCorrespondenceOn P dispatch c.lowerReplay.monoProg c.lowerReplay.rodata) :
    StrictDischargeSpecOn P c progId dispatch := by
  refine ⟨c.toCheckedArtifact, ⟨c.elfBytes, c.expectedSha256Hex, c.elfReplay.textChunk.bytes⟩,
    rfl, rfl, c.hSize, rfl, c.toArtifactBinding, hSource, hTxRef, ?_⟩
  intro x s post rc hP hSp hPriv hRodata hRoBound hCpiPriv hLower hr
  have hContract := hImpl x s hP
  have ha := c.toRuntimeAdmissibility hContract hSp hPriv hRodata hRoBound hCpiPriv
  refine ⟨ha, ?_⟩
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

/-- **MASTER CAPSTONE THEOREM (`fullReplay_to_checkedArtifact`)**:
    Composes `FullReplayCertificate` + `SourceCorrespondenceOn RuntimeInputContract` (from
    `svm_source_sim`) into `CheckedArtifact`, `ArtifactBinding`, `RuntimeAdmissibility`
    (`FrameSafe` + `AccessSafe` + `HostSafe`), `TransactionRefinement`, and `MachineHalts`. -/
theorem fullReplay_to_checkedArtifact (c : FullReplayCertificate)
    (progId : Pubkey) (dispatch : Entrypoint)
    (hSource : SourceCorrespondenceOn RuntimeInputContract dispatch
      c.lowerReplay.monoProg c.lowerReplay.rodata) :
    StrictDischargeSpec c progId dispatch :=
  fullReplay_to_checkedArtifact_on RuntimeInputContract (fun _ _ h => h)
    (fun _ _ h => runtimeInputContract_abiObservation h) c progId dispatch
    (transactionRefinement_of_sourceCorrespondenceOn hSource) hSource

/-! ## 4. Concrete Non-Vacuous End-to-End Witness (Zero Uninstantiated Premises) -/

def witnessMono : MonoProgram :=
  ⟨`entry, [⟨`entry, [0], .letBind 1 (.ctor 0 [.erased, .erased]) (.ret 1)⟩]⟩
/-- 1-line automated source correspondence via `svm_source_sim`. -/
theorem witness_sourceSim :
    SourceCorrespondenceOn RuntimeInputContract constOkEntry witnessMono [] := by svm_source_sim

def witnessBlock : Block := { id := 0, params := #[], stmts := #[.constImm 1 0], term := .ret 1 }
def witnessFunc : Func :=
  { name := "entry", labelPrefix := "entry", isEntry := true, params := #[0],
    nextVReg := 2, stackAllocBytes := 0, blocks := #[witnessBlock] }
def witnessProg : Program := { entry := witnessFunc, helpers := #[], rodata := ByteArray.empty }
def witnessLowerCert : LowerCertificate.LowerCert :=
  ⟨#[⟨0, .letBind 1 (.ctor 0 [.erased, .erased]) (.ret 1), ⟨none, 0, 0⟩, [(0, .reg 0)], [],
      some 0, .layout, [1], .direct none⟩,
     ⟨1, .ret 1, ⟨none, 0, 0⟩, [(1, .ctorTag 0 [.erased, .erased])], [],
      some 0, .ret, [], .direct none⟩], 0, #[]⟩
def witnessLowerReplay : LowerProgramReplay .direct :=
  { monoProg := witnessMono, rodata := [], target := witnessProg, cert := witnessLowerCert,
    regFacts := CheckedRegFacts.ofParts witnessProg (LowerRegFacts.computeRegFacts witnessProg)
      (by decide) (by decide) [] rfl,
    narrowFacts := CheckedNarrowFacts.ofParts witnessProg
      (LowerNarrowMask.computeNarrowFacts witnessProg) (by decide) (by decide) [] rfl,
    hMono := by decide, hCFG := by decide, hCertProg := by decide, hRodata := by decide,
    hKinds := by decide, hRoot := by decide, hLinks := by decide,
    entryReplay := ⟨none, by decide⟩, helperReplays := [], hEntryLabel := rfl, hCoverage := by decide }
def witnessOptReplay : OptProgramReplay :=
  { rawProg := witnessProg, optProg := witnessProg,
    cert := { entryTrace := [], optHelpers := #[], helperTraces := [] },
    entryReplay := FunctionOptReplay.refl witnessFunc, helperReplays := [],
    hEntryRaw := rfl, hEntryOpt := rfl, hEntryTrace := rfl, hHelpersRaw := rfl,
    hHelpersOpt := rfl, hHelperTraces := rfl, hPruned := checkPrunedHelpers_of_eq rfl, hRodata := rfl }
def witnessFuncCert : FuncCert :=
  { func := witnessFunc, inCert := [(0, [])], outCert := [(0, [])],
    alloc := { locs := (({} : Std.HashMap VReg Loc).insert 0 (.reg .r1)).insert 1 (.imm 0),
               orderedBlocks := #[witnessBlock], totalStackBytes := 0,
               spillCount := 0, usesScratch := false } }
def witnessInsns : Array Insn := #[.label "entrypoint", .alu64Imm .mov .r0 0, .exit]
private def witnessBlockReplay : BlockReplay :=
  ⟨witnessProg, ⟨witnessInsns, witnessFuncCert, 0, witnessBlock, 0, Nat.zero_le _, by cbv, by cbv, by cbv⟩,
    by cbv, by cbv⟩
def witnessMachReplay : MachineReplay :=
  { prog := witnessProg, whole := witnessInsns, helperReplays := [],
    hProgramCFG := by cbv, hEntryIsEntry := rfl, hEntryProg := rfl, hEntryWhole := rfl,
    hEntryFunc := rfl, hEntryOffset := rfl, hHelpersFunc := rfl, hHelpersChain := trivial,
    hWhole := by cbv,
    entryReplay :=
      { prog := witnessProg, whole := witnessInsns, func := witnessFunc, fc := witnessFuncCert,
        offset := 0, hName := rfl, hLabelPrefix := rfl, hParamsEq := rfl,
        hBlocksEquiv := by cbv, hStack := rfl, hRefinement := by cbv, hEmission := by cbv,
        hPrologue := by cbv, hParameters := by cbv, hPlaced := by cbv, hLabels := by cbv,
        blockReplays := [witnessBlockReplay],
        hBlocksWellFormed := fun _ hbr => by
          cases List.mem_singleton.mp hbr
          exact ⟨rfl, rfl, rfl, rfl⟩,
        hBlocksCover := fun b hb => by
          change b ∈ [witnessBlock] ++ [witnessBlock] at hb
          simp only [List.mem_append, or_self, List.mem_singleton] at hb
          exact ⟨witnessBlockReplay, List.mem_cons_self .., hb.symm⟩ } }
def witnessLabels : LabelTableWitness := ⟨witnessInsns.toList, [], 0, [("entrypoint", 0)], 2, rfl⟩
private def witnessEncBytes : ByteArray :=
  match encodeSegment [("entrypoint", 0)] 0 0 0 witnessInsns.toList with
  | .ok (b, _) => b | .error _ => ByteArray.empty
def witnessText : TextChunkWitness witnessLabels.finalLabels 0 0 :=
  ⟨witnessInsns.toList, 0, 2, witnessEncBytes, rfl⟩
def witnessElf : ByteArray :=
  elfHeaderPrefix ByteArray.empty witnessText.bytes.size ++ witnessText.bytes ++
    elfSectionSuffix ByteArray.empty witnessText.bytes.size
private theorem witness_readback :
    verifyCertifiedElfBytes witnessElf witnessText.bytes ByteArray.empty = .ok () := by
  have h : (verifyCertifiedElfBytes witnessElf witnessText.bytes ByteArray.empty).isOk = true := by
    decide +kernel
  cases hr : verifyCertifiedElfBytes witnessElf witnessText.bytes ByteArray.empty with
  | ok u => cases u
            rfl
  | error _ => rw [hr] at h
               cases h
def witnessShaChunk : SHA256Chunk :=
  ⟨Verify.sha256Pad witnessElf.data.toList, (witnessElf.data.toList.length + 72) / 64,
    Verify.sha256InitState,
    Verify.sha256CompressBlocks _ (Verify.sha256Pad witnessElf.data.toList) Verify.sha256InitState,
    sha256Pad_length _, rfl⟩
def witnessShaDigest : ByteArray :=
  ByteArray.mk (Verify.sha256StateToBytes witnessShaChunk.finalState).toArray

/-- Complete kernel-checked `FullReplayCertificate` for `constOkEntry`. -/
def witnessFullCert : FullReplayCertificate :=
  { lowerReplay := witnessLowerReplay, hNoAlloc := by decide,
    hRegFacts := rfl, hNarrowFacts := Or.inr rfl, optReplay := witnessOptReplay, hOptLink := rfl,
    machineReplay := witnessMachReplay, hMachLink := rfl, elfBytes := witnessElf,
    elfReplay := ⟨witnessLabels, witnessText, rfl, rfl, rfl, rfl, rfl, rfl⟩,
    hReadback := witness_readback, elfSha256 := witnessShaDigest,
    shaTrace := ⟨witnessShaChunk, rfl, rfl, rfl⟩, expectedSize := witnessElf.size,
    expectedSha256Hex := CertificateSHA256.toHex witnessShaDigest, hSize := rfl, hHex := rfl,
    frameCert := { maxDepth := 0, maxFrameBytes := 64, entryRank := 0, helperRanks := [] },
    hFrameLayout := by decide, hCertFrames := by decide,
    spillCert := ⟨0x200000000,
      ⟨[(0, ⟨[(0, .inputPtr 0 0)]⟩)], ⟨#[0], ⟨[(0, .inputPtr 0 0)]⟩, .const 0, [], [], false, false⟩, []⟩,
      [], false⟩,
    hSpillProgFrame := by decide,
    entryParam := 0, hSpillEntryParams := rfl, hSpillEntryEnv := rfl,
    syscallPreservesRodata := fun _ _ _ _ _ => noSyscalls_preservesRodata (by decide),
    hostSafe := fun x _ _ _ _ _ => noSyscalls_hostContract_priv _ (by decide) x }

/-- Non-vacuous master discharge of `fullReplay_to_checkedArtifact` (zero uninstantiated premises). -/
theorem witness_strict_discharge (progId : Pubkey) :
    StrictDischargeSpec witnessFullCert progId constOkEntry :=
  fullReplay_to_checkedArtifact witnessFullCert progId constOkEntry witness_sourceSim

/-- Concrete end-to-end execution witness on an Agave-serialized transaction: discharges EVERY
    hypothesis and proves the emitted sBPF ELF halts with return code `0`, exact host state,
    exact account bytes, and fault freedom. -/
theorem witness_concrete_tx_halts (progId : Pubkey) :
    let emptyChain : Chain := { accts := fun _ => none }
    let s := serializeTxWithCpiSp emptyChain [] [] ByteArray.empty progId defaultCpiHandler
      sbpfInitStackSp
    let priv := directSpillPriv witnessFullCert.optReplay.optProg witnessFullCert.frameCert
      witnessFullCert.machineReplay sbpfInitStackSp
    let x := Input.ofSvmState ACC_MEM_LO s s.stackSp 0 priv
    ∃ (a : LoadedArtifact) (z : Output),
      a.elfBytes = witnessElf ∧ ArtifactBinding a witnessInsns ByteArray.empty ∧
      MachineHalts witnessInsns ByteArray.empty x z ∧ z.retCode = 0 ∧ z.finalHost = s.toMeta ∧
      (∀ addr, ACC_MEM_LO.toNat ≤ addr.toNat → z.finalMem addr = s.mem addr) ∧
      (∀ n, (machineRun witnessInsns ByteArray.empty n (initState x)).status ≠ .trapped) := by
  intro emptyChain s priv x
  obtain ⟨_, a, _, hBytes, _, _, hBind, _, _, hRef⟩ := witness_strict_discharge progId
  have hPrivAcc : ∀ addr : UInt64, priv addr → addr.toNat < ACC_MEM_LO.toNat := fun addr hP =>
    Nat.lt_trans (frameSpillPrivate_subset_backendPrivate (p := witnessProg) (by decide) (by decide)
      (by decide) (by decide) hP).2 (by decide)
  have hContract := RuntimeInputContract.of_serializeTxWithCpiSp emptyChain [] [] ByteArray.empty
    progId defaultCpiHandler sbpfInitStackSp 0 priv sbpfInitStackSp_geometry
    (by decide) (fun _ hm => nomatch hm) (by decide) hPrivAcc
  obtain ⟨_, z, hHalts, hRc, hHost, hMem, hNoTrap, _⟩ :=
    hRef x s s 0 hContract rfl rfl (rodataMirror_empty _ _)
      (show (0 : UInt64).toNat + 0 ≤ STACK_MEM_LO.toNat from by decide)
      (defaultCpiHandler_respects_private _) (Or.inl (by decide)) rfl
  exact ⟨a, z, hBytes, hBind, hHalts, hRc, hHost, hMem, hNoTrap⟩

/-! ## 5. Non-Vacuity Witnesses for `#110` Fixes #1 and #4 -/

/-- Fix #1 non-vacuity witness: a program with a genuine backend spill slot (`spillCount = 1`,
    non-empty `frameSpillPrivate`) and a reachable `sol_invoke_signed_c` satisfies
    `RuntimeInputContract`-guarded `HostSafePriv` across arbitrary serialized inputs and
    any private-respecting `(cpiHandler, cpiReturnDataHandler)` pair. -/
def cpiHostWitnessBlock : Block :=
  { id := 0, params := #[],
    stmts := #[
      .storeStackImm .b8 (-40) 0,
      .storeStackImm .b8 (-32) 0,
      .storeStackImm .b8 (-24) 0,
      .storeStackImm .b8 (-16) 0,
      .storeStackImm .b8 (-8) 0,
      .stackAddr 3 (-40),
      .constImm 1 0,
      .syscall (some 2) "sol_invoke_signed_c" #[3, 1, 1, 1, 1] ],
    term := .ret 2 }
def cpiHostWitnessFunc : Func :=
  { name := "entry", labelPrefix := "entry", isEntry := true, params := #[0],
    nextVReg := 4, stackAllocBytes := 40, blocks := #[cpiHostWitnessBlock] }
def cpiHostWitnessProg : Program :=
  { entry := cpiHostWitnessFunc, helpers := #[], rodata := ByteArray.empty }
def cpiHostWitnessFrameCert : FrameLayoutCert :=
  { maxDepth := 0, maxFrameBytes := 64, entryRank := 0, helperRanks := [] }
def cpiHostWitnessFuncCert : FuncCert :=
  { func := cpiHostWitnessFunc, inCert := [(0, [])], outCert := [(0, [])],
    alloc := { locs := {}, orderedBlocks := #[cpiHostWitnessBlock],
               totalStackBytes := 48, spillCount := 1, usesScratch := false } }

private theorem singleBlockSpill_bounds {p : Program} {fcert : FrameLayoutCert} {fc : FuncCert}
    (hDepth : fcert.maxDepth = 0) (hTot : fcTotal fc ≤ 4096)
    {a : Ptr} (ha : frameSpillPrivate p fcert fc [] sbpfInitStackSp a) :
    sbpfInitStackSp.toNat - fcTotal fc ≤ a.toNat ∧ a.toNat < sbpfInitStackSp.toNat - fcBase fc := by
  obtain ⟨d, hc, u, ⟨hd, hu, hMem⟩, hSpill⟩ := ha
  have hD0 : d = 0 := Nat.eq_zero_of_le_zero (hDepth ▸ hd)
  subst hD0
  simp only [reachNodesAtDepth, List.mem_singleton] at hu
  subst hu
  simp only [nodeCerts, List.mem_singleton] at hMem
  subst hMem
  have hSp0 : sbpfInitStackSp + 4096 * UInt64.ofNat 0 = sbpfInitStackSp := rfl
  rw [hSp0] at hSpill
  obtain ⟨off, k, hLo, hHi, hk, rfl⟩ := hSpill
  have hSp : sbpfInitStackSp.toNat = 0x200001000 := by decide
  have hSE : (Proofs.signExt16 off).toNat = 2 ^ 64 - (-off.toInt).toNat := by
    unfold Proofs.signExt16
    have hMod : (Int64.ofInt off.toInt).toUInt64.toNat = (off.toInt % (2 ^ 64 : Int)).toNat := rfl
    rw [hMod, show off.toInt % (2 ^ 64 : Int) = off.toInt + 2 ^ 64 from by
      rw [← Int.add_emod_right, Int.emod_eq_of_lt (by omega) (by omega)]]
    omega
  have hMid : (sbpfInitStackSp + Proofs.signExt16 off).toNat =
      sbpfInitStackSp.toNat - (-off.toInt).toNat := by
    rw [UInt64.toNat_add, hSE]
    change (sbpfInitStackSp.toNat + (2 ^ 64 - (-off.toInt).toNat)) % 2 ^ 64 = _
    rw [show sbpfInitStackSp.toNat + (2 ^ 64 - (-off.toInt).toNat) =
      (sbpfInitStackSp.toNat - (-off.toInt).toNat) + 2 ^ 64 from by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  have hkM : (UInt64.ofNat k).toNat = k := by
    rw [UInt64.toNat_ofNat']
    exact Nat.mod_eq_of_lt (by omega)
  rw [UInt64.toNat_add, hMid, hkM, Nat.mod_eq_of_lt (by omega)]
  omega

/-- Non-vacuity check: `cpiHostWitnessFuncCert` has `spillCount = 1` and a genuinely non-empty
    spill-private region (`sbpfInitStackSp - 48 ∈ frameSpillPrivate ...`). -/
theorem cpiHostWitness_priv_nonempty :
    cpiHostWitnessFuncCert.alloc.spillCount = 1 ∧
    ∃ a, frameSpillPrivate cpiHostWitnessProg cpiHostWitnessFrameCert cpiHostWitnessFuncCert []
      sbpfInitStackSp a :=
  ⟨rfl, sbpfInitStackSp - 48, 0, cpiHostWitnessFuncCert, 0,
    ⟨Nat.le_refl _, List.mem_cons_self .., List.mem_cons_self ..⟩,
    (-48 : Int16), 0, by decide, by decide, by decide, by decide⟩

/-- Concrete serialized zero-account transaction DOES reach `sol_invoke_signed_c` in `cpiHostWitnessProg`. -/
theorem cpiHostWitness_reachable (progId : Pubkey) :
    let emptyChain : Chain := { accts := fun _ => none }
    let s := serializeTxWithCpiSp emptyChain [] [] ByteArray.empty progId defaultCpiHandler
      sbpfInitStackSp
    let x := Input.ofSvmState ACC_MEM_LO s s.stackSp 0
      (frameSpillPrivate cpiHostWitnessProg cpiHostWitnessFrameCert cpiHostWitnessFuncCert []
        s.stackSp)
    ∃ ir env, Reach cpiHostWitnessProg cpiHostWitnessFuncCert [] x cpiHostWitnessFunc
      cpiHostWitnessFuncCert 0 []
      (.stmts [.syscall (some 2) "sol_invoke_signed_c" #[3, 1, 1, 1, 1]]) ir env := by
  intro emptyChain s x
  have hb0 : Reach cpiHostWitnessProg cpiHostWitnessFuncCert [] x cpiHostWitnessFunc
      cpiHostWitnessFuncCert 0 [] (.block 0)
      (initFuncIRState cpiHostWitnessProg.entry [x.ptr] x.initMem x.initStackSp
        x.rodataBase cpiHostWitnessProg.rodata) x.hostState := .entry
  have bs0 := Reach.body (b := cpiHostWitnessBlock) hb0 rfl
  have bs1 := Reach.plain bs0 rfl
  have bs2 := Reach.plain bs1 rfl
  have bs3 := Reach.plain bs2 rfl
  have bs4 := Reach.plain bs3 rfl
  have bs5 := Reach.plain bs4 rfl
  have bs6 := Reach.plain bs5 rfl
  exact ⟨_, _, Reach.plain bs6 rfl⟩

private theorem storeBytes_b8_zero_in (mem : Memory) (p : Ptr) (k : Nat) (hk : k < 8) :
    Proofs.storeBytes mem p .b8 0 (p + UInt64.ofNat k) = 0 := by
  simp only [Proofs.storeBytes, Proofs.writeByte, show (0 : UInt64).toUInt8 = 0 from rfl,
    show ((0 : UInt64) >>> 8).toUInt8 = 0 from rfl, show ((0 : UInt64) >>> 16).toUInt8 = 0 from rfl,
    show ((0 : UInt64) >>> 24).toUInt8 = 0 from rfl, show ((0 : UInt64) >>> 32).toUInt8 = 0 from rfl,
    show ((0 : UInt64) >>> 40).toUInt8 = 0 from rfl, show ((0 : UInt64) >>> 48).toUInt8 = 0 from rfl,
    show ((0 : UInt64) >>> 56).toUInt8 = 0 from rfl]
  match k, hk with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => simp

private theorem storeZero8_step {m0 mem : Memory} {k : Nat} (hk : k < 5)
    (hAcc : ∀ addr : Ptr, ACC_MEM_LO.toNat ≤ addr.toNat → mem addr = m0 addr)
    (hZeros : ∀ off < 8 * k, mem (sbpfInitStackSp - 40 + UInt64.ofNat off) = 0)
    {off16 : Int16}
    (hOff : sbpfInitStackSp + Proofs.signExt16 off16 = sbpfInitStackSp - 40 + UInt64.ofNat (8 * k)) :
    let mem' := Proofs.storeBytes mem (sbpfInitStackSp + Proofs.signExt16 off16) .b8 0
    (∀ addr : Ptr, ACC_MEM_LO.toNat ≤ addr.toNat → mem' addr = m0 addr) ∧
    (∀ off < 8 * (k + 1), mem' (sbpfInitStackSp - 40 + UInt64.ofNat off) = 0) := by
  have hSp : sbpfInitStackSp.toNat = 0x200001000 := by decide
  have hBase : (sbpfInitStackSp - 40).toNat = 0x200001000 - 40 := by decide
  have hAL : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have hOf : ∀ n : Nat, (UInt64.ofNat n).toNat = n % 2 ^ 64 := fun _ => rfl
  have hk5 : k ≤ 4 := Nat.le_of_lt_succ hk
  have hkM : (8 * k) % 2 ^ 64 = 8 * k := Nat.mod_eq_of_lt (by omega)
  have hAddK : (sbpfInitStackSp - 40 + UInt64.ofNat (8 * k)).toNat =
      (sbpfInitStackSp - 40).toNat + 8 * k := by
    rw [UInt64.toNat_add, hOf, hkM]
    exact Nat.mod_eq_of_lt (by omega)
  refine ⟨fun addr hA => ?_, fun off hoff => ?_⟩
  · rw [storeBytes_eq_outside _ _ .b8 0 addr fun j hj heq => by
      have hj8 : j < 8 := hj
      have hjM : j % 2 ^ 64 = j := Nat.mod_eq_of_lt (by omega)
      rw [hOff] at heq
      have hB := congrArg UInt64.toNat heq
      rw [UInt64.toNat_add, hAddK, hOf, hjM, Nat.mod_eq_of_lt (by omega)] at hB
      omega]
    exact hAcc addr hA
  · by_cases hOld : off < 8 * k
    · rw [storeBytes_eq_outside _ _ .b8 0 _ fun j hj heq => by
        have hj8 : j < 8 := hj
        have hjM : j % 2 ^ 64 = j := Nat.mod_eq_of_lt (by omega)
        have hoM : off % 2 ^ 64 = off := Nat.mod_eq_of_lt (by omega)
        rw [hOff] at heq
        have hB := congrArg UInt64.toNat heq
        rw [UInt64.toNat_add, UInt64.toNat_add, hAddK, hOf, hOf, hoM, hjM,
          Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hB
        omega]
      exact hZeros off hOld
    · have hj : off - 8 * k < 8 := by omega
      have hPt : sbpfInitStackSp - 40 + UInt64.ofNat off =
          sbpfInitStackSp + Proofs.signExt16 off16 + UInt64.ofNat (off - 8 * k) := by
        rw [hOff]
        apply UInt64.toNat_inj.mp
        have hoM : off % 2 ^ 64 = off := Nat.mod_eq_of_lt (by omega)
        have hdM : (off - 8 * k) % 2 ^ 64 = off - 8 * k := Nat.mod_eq_of_lt (by omega)
        rw [UInt64.toNat_add, UInt64.toNat_add, hAddK, hOf, hOf, hoM, hdM]
        omega
      rw [hPt]
      exact storeBytes_b8_zero_in mem (sbpfInitStackSp + Proofs.signExt16 off16) (off - 8 * k) hj

private theorem cpiStoreStep {m0 : Memory} {ir ir' : IRState} {k : Nat} (hk : k < 5)
    (hSp : ir.stackPtr = sbpfInitStackSp)
    (hAcc : ∀ addr : Ptr, ACC_MEM_LO.toNat ≤ addr.toNat → ir.mem addr = m0 addr)
    (hZ : ∀ off < 8 * k, ir.mem (sbpfInitStackSp - 40 + UInt64.ofNat off) = 0)
    {off16 : Int16}
    (hOff : sbpfInitStackSp + Proofs.signExt16 off16 = sbpfInitStackSp - 40 + UInt64.ofNat (8 * k))
    (hStep : evalIRStmt (.storeStackImm .b8 off16 0) ir = some ir') :
    ir'.stackPtr = sbpfInitStackSp ∧
    (∀ addr : Ptr, ACC_MEM_LO.toNat ≤ addr.toNat → ir'.mem addr = m0 addr) ∧
    ∀ off < 8 * (k + 1), ir'.mem (sbpfInitStackSp - 40 + UInt64.ofNat off) = 0 := by
  have hSt := storeZero8_step hk hAcc hZ hOff
  dsimp only [evalIRStmt, Proofs.signExt32] at hStep
  rw [hSp] at hStep
  cases hStep
  exact ⟨hSp, hSt.1, hSt.2⟩

private def CpiWitnessInv (x : Input) (ir : IRState) (env : Host) : Location → Prop
  | .block _ =>
      ir.stackPtr = sbpfInitStackSp ∧ env = x.hostState ∧
      ∀ addr : Ptr, ACC_MEM_LO.toNat ≤ addr.toNat → ir.mem addr = x.initMem addr
  | .stmts [] => True
  | .stmts ss =>
      ir.stackPtr = sbpfInitStackSp ∧
      (∀ addr : Ptr, ACC_MEM_LO.toNat ≤ addr.toNat → ir.mem addr = x.initMem addr) ∧
      ((∃ k : Nat, k ≤ 5 ∧ ss = cpiHostWitnessBlock.stmts.toList.drop k ∧ env = x.hostState ∧
         ∀ off < 8 * k, ir.mem (sbpfInitStackSp - 40 + UInt64.ofNat off) = 0) ∨
       (ss = cpiHostWitnessBlock.stmts.toList.drop 6 ∧ env = x.hostState ∧
         ir.vregs 3 = sbpfInitStackSp - 40 ∧
         ∀ off < 40, ir.mem (sbpfInitStackSp - 40 + UInt64.ofNat off) = 0) ∨
       (ss = cpiHostWitnessBlock.stmts.toList.drop 7 ∧ env = x.hostState ∧
         ir.vregs 3 = sbpfInitStackSp - 40 ∧ ir.vregs 1 = 0 ∧
         ∀ off < 40, ir.mem (sbpfInitStackSp - 40 + UInt64.ofNat off) = 0))

private theorem cpiHostWitness_reach {x : Input} (hSp : x.initStackSp = sbpfInitStackSp)
    {f fc d saved loc ir env}
    (hr : Reach cpiHostWitnessProg cpiHostWitnessFuncCert [] x f fc d saved loc ir env) :
    f = cpiHostWitnessFunc ∧ CpiWitnessInv x ir env loc := by
  induction hr with
  | entry => exact ⟨rfl, hSp, rfl, fun _ _ => rfl⟩
  | callee _ hh _ _ _ ih | resume _ hh _ _ ih =>
    rcases ih with ⟨rfl, _⟩
    simp [cpiHostWitnessProg, findHelper?] at hh
  | body _ hb ih =>
    rcases ih with ⟨rfl, hI⟩
    have hbMem := List.mem_of_find?_eq_some hb
    simp only [cpiHostWitnessFunc, List.mem_singleton] at hbMem
    subst hbMem
    exact ⟨rfl, hI.1, hI.2.2, Or.inl ⟨0, Nat.zero_le _, rfl, hI.2.1, fun _ h => absurd h (Nat.not_lt_zero _)⟩⟩
  | plain _ hStep ih =>
    rcases ih with ⟨rfl, hIRsp, hAcc, hCase⟩
    rcases hCase with ⟨k, hkLe, hEq, hEnv, hZ⟩ | ⟨hEq, hEnv, hV3, hZ⟩ | ⟨hEq, hEnv, hV3, hV1, hZ⟩
    · rcases Nat.lt_or_eq_of_le hkLe with hk | rfl
      · have hOffs : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
        rcases hOffs with rfl | rfl | rfl | rfl | rfl
        all_goals
          injection hEq with hS hR
          subst hS hR
          have hSt := cpiStoreStep (by decide) hIRsp hAcc hZ (by decide) hStep
          exact ⟨rfl, hSt.1, hSt.2.1, Or.inl ⟨_, by decide, rfl, hEnv, hSt.2.2⟩⟩
      · injection hEq with hS hR
        subst hS hR
        dsimp only [evalIRStmt] at hStep
        rw [hIRsp] at hStep
        cases hStep
        have hA : sbpfInitStackSp + Proofs.signExt16 (-40) = sbpfInitStackSp - 40 := by decide
        exact ⟨rfl, hIRsp, hAcc, Or.inr (Or.inl ⟨rfl, hEnv, by simp [IRState.setVReg, hA], hZ⟩)⟩
    · injection hEq with hS hR
      subst hS hR
      dsimp only [evalIRStmt] at hStep
      cases hStep
      exact ⟨rfl, hIRsp, hAcc, Or.inr (Or.inr
        ⟨rfl, hEnv, by simp [IRState.setVReg, hV3], by simp [IRState.setVReg], hZ⟩)⟩
    · injection hEq with hS hR
      subst hS
      cases hStep
  | syscall _ _ ih =>
    rcases ih with ⟨rfl, _, _, hCase⟩
    rcases hCase with ⟨k, _, hEq, _⟩ | ⟨hEq, _⟩ | ⟨hEq, _⟩
    · have hk : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 := by omega
      rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
      all_goals
        injection hEq with hS _
        cases hS
    · injection hEq with hS _
      cases hS
    · injection hEq with hS hR
      cases hS
      subst hR
      exact ⟨rfl, trivial⟩
  | jump _ hb _ ht _ _ ih =>
    rcases ih with ⟨rfl, _⟩
    have hbMem := List.mem_of_find?_eq_some hb
    simp only [cpiHostWitnessFunc, List.mem_singleton] at hbMem
    subst hbMem
    simp [cpiHostWitnessBlock, evalIRTerm] at ht

private theorem callerSlots_of_valid {s : SvmState} {accs : List SerializedAccSpec} {ixLen : UInt64}
    (hv : ValidSerializedInput s ACC_MEM_LO accs ixLen)
    (hOrig : ∀ (k : Nat) (hk : k < accs.length), (accs[k]'hk).isDup = false →
      (s.callerSlotOrigDataLens (accPtr ACC_MEM_LO accs k)).getD (accs[k]'hk).dataLen =
        (accs[k]'hk).dataLen)
    {irMem machMem : Memory}
    (hIrS : ∀ addr : Ptr, ACC_MEM_LO.toNat ≤ addr.toNat → irMem addr = s.mem addr)
    (hAgAcc : ∀ addr : Ptr, ACC_MEM_LO.toNat ≤ addr.toNat → irMem addr = machMem addr) :
    decodeCpiCallerSlots irMem s.callerSlotOrigDataLens =
      decodeCpiCallerSlots machMem s.callerSlotOrigDataLens ∧
    ∀ cs ∈ decodeCpiCallerSlots irMem s.callerSlotOrigDataLens,
      ACC_MEM_LO.toNat ≤ cs.info.keyPtr.toNat ∧ cs.info.keyPtr.toNat + 32 < 2 ^ 64 ∧
      ACC_MEM_LO.toNat ≤ cs.info.ownerPtr.toNat ∧ cs.info.ownerPtr.toNat + 32 < 2 ^ 64 ∧
      ACC_MEM_LO.toNat ≤ cs.info.lamportsPtr.toNat ∧ cs.info.lamportsPtr.toNat + 8 < 2 ^ 64 ∧
      ACC_MEM_LO.toNat ≤ cs.info.dataPtr.toNat ∧ cs.info.dataPtr.toNat + cs.info.dataLen.toNat < 2 ^ 64 := by
  have hOf : ∀ n : Nat, (UInt64.ofNat n).toNat = n % 2 ^ 64 := fun _ => rfl
  have hRdU64 : ∀ (m₁ m₂ : Memory) (p : Ptr), ACC_MEM_LO.toNat ≤ p.toNat → p.toNat + 8 ≤ 2 ^ 64 →
      (∀ addr : Ptr, ACC_MEM_LO.toNat ≤ addr.toNat → m₁ addr = m₂ addr) →
      memReadU64 m₁ p = memReadU64 m₂ p := fun m₁ m₂ p hLo hHi hEq =>
    RuntimeCpiPrivacy.eqU64 (priv := fun a => a.toNat < ACC_MEM_LO.toNat)
      (fun a ha => hEq a (Nat.not_lt.mp ha))
      (fun off ho => by
        dsimp only
        rw [UInt64.toNat_add, hOf, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
        omega)
  have hAccLo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have hNumIr : memReadU64 irMem ACC_MEM_LO = UInt64.ofNat accs.length :=
    (hRdU64 irMem s.mem ACC_MEM_LO (Nat.le_refl _) (by decide) hIrS).trans hv.numAccsEq
  have hNumMach : memReadU64 machMem ACC_MEM_LO = memReadU64 irMem ACC_MEM_LO :=
    (hRdU64 machMem irMem ACC_MEM_LO (Nat.le_refl _) (by decide) fun a ha => (hAgAcc a ha).symm)
  unfold decodeCpiCallerSlots
  rw [hNumMach, hNumIr]
  by_cases hSkip : (UInt64.ofNat accs.length == 0 || UInt64.ofNat accs.length > 255) = true
  · simp [hSkip]
  · have hLe255 : accs.length ≤ 255 := by
      have hGt := (Bool.or_eq_false_iff.mp (Bool.eq_false_iff.mpr hSkip)).2
      have hLt := hv.lenLt64
      rw [decide_eq_false_iff_not] at hGt
      change ¬ ((255 : UInt64).toNat < (UInt64.ofNat accs.length).toNat) at hGt
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hLt] at hGt
      exact Nat.le_of_not_lt hGt
    have hLoop : ∀ rem k, k + rem = accs.length →
        decodeCpiCallerSlotsLoop irMem (accPtr ACC_MEM_LO accs k) rem s.callerSlotOrigDataLens =
          decodeCpiCallerSlotsLoop machMem (accPtr ACC_MEM_LO accs k) rem s.callerSlotOrigDataLens ∧
        ∀ cs ∈ decodeCpiCallerSlotsLoop irMem (accPtr ACC_MEM_LO accs k) rem s.callerSlotOrigDataLens,
          ACC_MEM_LO.toNat ≤ cs.info.keyPtr.toNat ∧ cs.info.keyPtr.toNat + 32 < 2 ^ 64 ∧
          ACC_MEM_LO.toNat ≤ cs.info.ownerPtr.toNat ∧ cs.info.ownerPtr.toNat + 32 < 2 ^ 64 ∧
          ACC_MEM_LO.toNat ≤ cs.info.lamportsPtr.toNat ∧ cs.info.lamportsPtr.toNat + 8 < 2 ^ 64 ∧
          ACC_MEM_LO.toNat ≤ cs.info.dataPtr.toNat ∧ cs.info.dataPtr.toNat + cs.info.dataLen.toNat < 2 ^ 64 := by
      intro rem
      induction rem with
      | zero =>
        intro k _
        exact ⟨rfl, fun _ h => by cases h⟩
      | succ r ih =>
        intro k hkSum
        have hk : k < accs.length := by omega
        have hNoWrap := hv.noWrap
        have hTot := accOffsetNat_add_stride_le_total hk
        have hPk := hv.accPtr_toNat (Nat.le_of_lt hk)
        have hPk1 := hv.accPtr_toNat (Nat.succ_le_of_lt hk)
        have hAbv := hv.aboveAccLo
        have hPkLo : ACC_MEM_LO.toNat ≤ (accPtr ACC_MEM_LO accs k).toNat := by omega
        have hSlot := hv.slotsValid k hk
        unfold ValidAccSlot at hSlot
        cases hDup : (accs[k]'hk).isDup with
        | true =>
          simp only [hDup, ↓reduceIte] at hSlot
          have hP0Ir : irMem (accPtr ACC_MEM_LO accs k) = s.mem (accPtr ACC_MEM_LO accs k) := hIrS _ hPkLo
          have hP0M : machMem (accPtr ACC_MEM_LO accs k) = irMem (accPtr ACC_MEM_LO accs k) :=
            (hAgAcc _ hPkLo).symm
          have hNe : (irMem (accPtr ACC_MEM_LO accs k) == ABI.nonDupMarker) = false := by
            rw [hP0Ir]
            exact beq_false_of_ne (by
              change s.readU8 _ ≠ _
              rw [hSlot.1]
              exact hSlot.2)
          have hStride : (accs[k]'hk).stride = 8 := by simp [SerializedAccSpec.stride, hDup]
          have hNext : accPtr ACC_MEM_LO accs k + 8 = accPtr ACC_MEM_LO accs (k + 1) := by
            apply UInt64.toNat_inj.mp
            rw [UInt64.toNat_add, hPk, hPk1, accOffsetNat_succ hk]
            change (ACC_MEM_LO.toNat + 8 + accOffsetNat accs k + 8) % 2 ^ 64 = _
            have hStr8 : (accs[k]'hk).stride.toNat = 8 := by simp [hStride]
            rw [hStr8] at hTot
            rw [Nat.mod_eq_of_lt (by omega)]
            omega
          obtain ⟨hEqR, hBdR⟩ := ih (k + 1) (by omega)
          unfold decodeCpiCallerSlotsLoop
          simp only [hP0M, hNe, Bool.false_eq_true, ↓reduceIte, hNext]
          exact ⟨hEqR, hBdR⟩
        | false =>
          simp only [hDup, Bool.false_eq_true, ↓reduceIte] at hSlot
          rcases hSlot with ⟨hRd, _, _, _, _, _, _, hDlen, hSmall⟩
          obtain ⟨hB1, hB2⟩ := accStride_bounds (accs[k]'hk).dataLen hSmall
          have hMaxInc : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
          have hStrideEq : (accs[k]'hk).stride =
              ((accs[k]'hk).dataLen + ABI.accStrideRoundAdd) &&& ABI.align8Mask := by
            simp [SerializedAccSpec.stride, hDup]
          have hStrideNat : (accs[k]'hk).stride.toNat =
              (((accs[k]'hk).dataLen + ABI.accStrideRoundAdd) &&& ABI.align8Mask).toNat := by
            rw [hStrideEq]
          have hPk88 : (accPtr ACC_MEM_LO accs k).toNat + 88 < 2 ^ 64 := by omega
          have hP0Ir : irMem (accPtr ACC_MEM_LO accs k) = ABI.nonDupMarker := (hIrS _ hPkLo).trans hRd
          have hP0M : machMem (accPtr ACC_MEM_LO accs k) = ABI.nonDupMarker :=
            (hAgAcc _ hPkLo).symm.trans hP0Ir
          have hDlIr : memReadU64 irMem (accPtr ACC_MEM_LO accs k + ABI.accDataLenOffset) =
              (accs[k]'hk).dataLen := by
            have h80 : (accPtr ACC_MEM_LO accs k + ABI.accDataLenOffset).toNat =
                (accPtr ACC_MEM_LO accs k).toNat + 80 := by
              rw [UInt64.toNat_add, show ABI.accDataLenOffset.toNat = 80 from rfl, Nat.mod_eq_of_lt (by omega)]
            exact (hRdU64 irMem s.mem _ (by omega) (by omega) hIrS).trans hDlen
          have hDlM : memReadU64 machMem (accPtr ACC_MEM_LO accs k + ABI.accDataLenOffset) =
              (accs[k]'hk).dataLen := by
            have h80 : (accPtr ACC_MEM_LO accs k + ABI.accDataLenOffset).toNat =
                (accPtr ACC_MEM_LO accs k).toNat + 80 := by
              rw [UInt64.toNat_add, show ABI.accDataLenOffset.toNat = 80 from rfl, Nat.mod_eq_of_lt (by omega)]
            exact (hRdU64 machMem irMem _ (by omega) (by omega) fun a ha => (hAgAcc a ha).symm).trans hDlIr
          have hByte : ∀ (off : UInt64), off.toNat < 88 →
              irMem (accPtr ACC_MEM_LO accs k + off) = machMem (accPtr ACC_MEM_LO accs k + off) :=
            fun off ho => hAgAcc _ (by
              rw [UInt64.toNat_add]
              omega)
          have hOrigIr : (s.callerSlotOrigDataLens (accPtr ACC_MEM_LO accs k)).getD (accs[k]'hk).dataLen =
              (accs[k]'hk).dataLen := hOrig k hk hDup
          have hNext : accPtr ACC_MEM_LO accs k +
              (((accs[k]'hk).dataLen + ABI.accStrideRoundAdd) &&& ABI.align8Mask) =
              accPtr ACC_MEM_LO accs (k + 1) := by
            apply UInt64.toNat_inj.mp
            rw [UInt64.toNat_add, hPk, hPk1, accOffsetNat_succ hk, ← hStrideEq]
            rw [Nat.mod_eq_of_lt (by omega)]
            omega
          obtain ⟨hEqR, hBdR⟩ := ih (k + 1) (by omega)
          unfold decodeCpiCallerSlotsLoop
          simp only [hP0Ir, hP0M, beq_self_eq_true, ↓reduceIte, hDlIr, hDlM, hOrigIr, hNext,
            hByte ABI.accIsSignerOffset (by decide), hByte ABI.accIsWritableOffset (by decide),
            hByte ABI.accIsExecutableOffset (by decide)]
          refine ⟨congrArg _ hEqR, fun cs hcs => ?_⟩
          rcases List.mem_cons.mp hcs with rfl | hTail
          · dsimp only
            have hKey : (accPtr ACC_MEM_LO accs k + ABI.accKeyOffset).toNat =
                (accPtr ACC_MEM_LO accs k).toNat + 8 := by
              rw [UInt64.toNat_add, show ABI.accKeyOffset.toNat = 8 from rfl, Nat.mod_eq_of_lt (by omega)]
            have hOwn : (accPtr ACC_MEM_LO accs k + ABI.accOwnerOffset).toNat =
                (accPtr ACC_MEM_LO accs k).toNat + 40 := by
              rw [UInt64.toNat_add, show ABI.accOwnerOffset.toNat = 40 from rfl, Nat.mod_eq_of_lt (by omega)]
            have hLam : (accPtr ACC_MEM_LO accs k + ABI.accLamportsOffset).toNat =
                (accPtr ACC_MEM_LO accs k).toNat + 72 := by
              rw [UInt64.toNat_add, show ABI.accLamportsOffset.toNat = 72 from rfl, Nat.mod_eq_of_lt (by omega)]
            have hDat : (accPtr ACC_MEM_LO accs k + ABI.accDataOffset).toNat =
                (accPtr ACC_MEM_LO accs k).toNat + 88 := by
              rw [UInt64.toNat_add, show ABI.accDataOffset.toNat = 88 from rfl, Nat.mod_eq_of_lt (by omega)]
            exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
          · exact hBdR cs hTail
    simp only [Bool.not_eq_true] at hSkip
    simp only [hSkip, Bool.false_eq_true, ↓reduceIte, UInt64.toNat_ofNat', Nat.mod_eq_of_lt hv.lenLt64]
    have hOff0 : accOffsetNat accs 0 = 0 := by
      cases accs
      · rfl
      · rfl
    simpa only [accPtr, hOff0, show UInt64.ofNat 0 = 0 from rfl, UInt64.add_zero] using
      hLoop accs.length 0 (Nat.zero_add _)

/-- Under Fix #1 (`RuntimeInputContract.cpiBaselineNone`) and extended `HostRespectsPrivate`,
    `cpiHostWitnessProg` satisfies `HostSafePriv` with NON-EMPTY `spillCount = 1`
    `frameSpillPrivate` across arbitrary `RuntimeInputContract x s` inputs. -/
theorem cpiHostWitness_hostSafe :
    ∀ (x : Input) (s : SvmState),
      RuntimeInputContract x s → x.initStackSp = sbpfInitStackSp →
      x.privateRegion =
        frameSpillPrivate cpiHostWitnessProg cpiHostWitnessFrameCert cpiHostWitnessFuncCert []
          x.initStackSp →
      HostRespectsPrivate
        (frameSpillPrivate cpiHostWitnessProg cpiHostWitnessFrameCert cpiHostWitnessFuncCert []
          x.initStackSp)
        x.hostState.cpiHandler x.hostState.cpiReturnDataHandler →
      HostSafePriv cpiHostWitnessProg cpiHostWitnessFuncCert []
        (frameSpillPrivate cpiHostWitnessProg cpiHostWitnessFrameCert cpiHostWitnessFuncCert []
          x.initStackSp) x := by
  intro x s hContract hSp hPriv _ f fc d saved dst sym args ss D ir env hr _ hDPriv machMem hAgree hResp
  obtain ⟨rfl, hInv⟩ := cpiHostWitness_reach hSp hr.toReach
  rcases hInv with ⟨hIRsp, hAcc, hCase⟩
  rcases hCase with ⟨k, hkLe, hEq, _⟩ | ⟨hEq, _⟩ | ⟨hEq, hEnvEq, hV3, hV1, hZeros⟩
  · have hk : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 := by omega
    rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals cases hEq
  · cases hEq
  injection hEq with hSy _
  cases hSy
  rw [show evalCallArgs ir #[3, 1, 1, 1, 1] = (sbpfInitStackSp - 40, 0, 0, 0, 0) by
    simp [evalCallArgs, hV3, hV1]]
  let priv := frameSpillPrivate cpiHostWitnessProg cpiHostWitnessFrameCert cpiHostWitnessFuncCert []
    x.initStackSp
  have hPrivB : ∀ {a : Ptr}, priv a →
      sbpfInitStackSp.toNat - 48 ≤ a.toNat ∧ a.toNat < sbpfInitStackSp.toNat - 40 := fun {a} ha =>
    singleBlockSpill_bounds (p := cpiHostWitnessProg) (fcert := cpiHostWitnessFrameCert)
      (fc := cpiHostWitnessFuncCert) rfl (by decide)
      (by
        dsimp only [priv] at ha
        rwa [hSp] at ha)
  have hSpNat : sbpfInitStackSp.toNat = 0x200001000 := by decide
  have hBaseNat : (sbpfInitStackSp - 40).toNat = 0x200001000 - 40 := by decide
  have hAL : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have hOf : ∀ n : Nat, (UInt64.ofNat n).toNat = n % 2 ^ 64 := fun _ => rfl
  have hAccVis : ∀ {p : Ptr} {n : Nat}, ACC_MEM_LO.toNat ≤ p.toNat → p.toNat + n < 2 ^ 64 →
      RuntimeCpiPrivacy.SpanVis priv p n := fun hLo hHi off ho ha => by
    have hB := hPrivB ha
    rw [UInt64.toNat_add, hOf, Nat.mod_eq_of_lt (by omega)] at hB
    omega
  have hLowVis : RuntimeCpiPrivacy.SpanVis priv 0 32 := fun off ho ha => by
    have hB := hPrivB ha
    rw [UInt64.toNat_add, show (0 : UInt64).toNat = 0 from rfl, hOf] at hB
    omega
  have hIxVis : RuntimeCpiPrivacy.SpanVis priv (sbpfInitStackSp - 40) 40 := fun off ho ha => by
    have hB := hPrivB ha
    rw [UInt64.toNat_add, hBaseNat, hOf, Nat.mod_eq_of_lt (by omega)] at hB
    omega
  obtain ⟨specs, ixLen, hv, hOrig⟩ := hContract.callerOrigLensValid
  rw [hContract.ptrEq] at hv hOrig
  have hIrS : ∀ addr : Ptr, ACC_MEM_LO.toNat ≤ addr.toNat → ir.mem addr = s.mem addr := fun addr ha =>
    (hAcc addr ha).trans (congrFun hContract.inputRep.1 addr)
  have hAgPriv : MemAgreeOutside priv ir.mem machMem := fun addr hNP => hAgree addr fun hD => hNP (hDPriv addr hD)
  have hAgAcc : ∀ addr : Ptr, ACC_MEM_LO.toNat ≤ addr.toNat → ir.mem addr = machMem addr := fun addr ha =>
    hAgPriv addr fun hp => by
      have hB := hPrivB hp
      omega
  have hOrigEnv : env.callerSlotOrigDataLens = s.callerSlotOrigDataLens := by
    rw [hEnvEq, hContract.inputRep.2.2]
    rfl
  have hOrigS : ∀ (k : Nat) (hk : k < specs.length), (specs[k]'hk).isDup = false →
      (s.callerSlotOrigDataLens (accPtr ACC_MEM_LO specs k)).getD (specs[k]'hk).dataLen =
        (specs[k]'hk).dataLen := by
    rw [hContract.inputRep.2.2] at hOrig
    exact hOrig
  obtain ⟨hSlotsEq, hSlotsBd⟩ := callerSlots_of_valid hv hOrigS hIrS hAgAcc
  rw [← hOrigEnv] at hSlotsEq hSlotsBd
  exact zeroIxCpiContract hAgPriv
    ((RuntimeHostHandlers.reach_host_handlers hr.toReach).2.2 hContract.cpiBaselineNone)
    hResp hLowVis hIxVis hZeros hSlotsEq fun cs hcs => by
      obtain ⟨hK0, hK1, hO0, hO1, hL0, hL1, hD0, hD1⟩ := hSlotsBd cs hcs
      exact ⟨hAccVis hK0 hK1, fun _ => ⟨hAccVis hO0 hO1, hAccVis hL0 hL1, hAccVis hD0 hD1⟩⟩

private theorem irStmts_plain {σ : Type} {p : Program} {sys : IRSyscallSem σ} {fuel : Nat}
    {s : Stmt} {rest : List Stmt} {ir ir' : IRState} {env : σ}
    (h1 : ∀ d sym a, s ≠ .syscall d sym a) (h2 : ∀ d l a, s ≠ .call d l a)
    (he : evalIRStmt s ir = some ir') :
    evalIRProgBlocks.evalIRProgStmts p sys fuel (s :: rest) ir env =
      evalIRProgBlocks.evalIRProgStmts p sys fuel rest ir' env := by
  cases s
  all_goals try exact absurd rfl (h1 _ _ _)
  all_goals try exact absurd rfl (h2 _ _ _)
  all_goals simp only [evalIRProgBlocks.evalIRProgStmts, he]

private theorem irStmts_nil {σ : Type} {p : Program} {sys : IRSyscallSem σ} {fuel : Nat}
    {ir : IRState} {env : σ} :
    evalIRProgBlocks.evalIRProgStmts p sys fuel [] ir env = some (ir, env) := by
  simp [evalIRProgBlocks.evalIRProgStmts]

private theorem irStmts_sys_some {σ : Type} {p : Program} {sys : IRSyscallSem σ} {fuel : Nat}
    {r : VReg} {sym : String} {args : Array VReg} {rest : List Stmt}
    {ir : IRState} {env env' : σ} {rv : UInt64} {mem' : Memory}
    (hSys : sys.call sym (evalCallArgs ir args) ir.mem env = some (rv, mem', env')) :
    evalIRProgBlocks.evalIRProgStmts p sys fuel (.syscall (some r) sym args :: rest) ir env =
      evalIRProgBlocks.evalIRProgStmts p sys fuel rest ((ir.setMem mem').setVReg r rv) env' := by
  simp only [evalIRProgBlocks.evalIRProgStmts, hSys]

private theorem cpi_step67 {st0 : IRState} {m5 : Memory} (hSp0 : st0.stackPtr = sbpfInitStackSp) :
    ∃ st6 st7, evalIRStmt (.stackAddr 3 (-40)) (st0.setMem m5) = some st6 ∧
      evalIRStmt (.constImm 1 0) st6 = some st7 ∧
      st7.vregs 3 = sbpfInitStackSp - 40 ∧ st7.vregs 1 = 0 ∧ st7.mem = m5 := by
  have hA : sbpfInitStackSp + Proofs.signExt16 (-40) = sbpfInitStackSp - 40 := by decide
  let st6 := (st0.setMem m5).setVReg 3 (sbpfInitStackSp - 40)
  let st7 := st6.setVReg 1 0
  have hStep6 : evalIRStmt (.stackAddr 3 (-40)) (st0.setMem m5) = some st6 := by
    have hSp5 : (st0.setMem m5).stackPtr = sbpfInitStackSp := hSp0
    dsimp only [evalIRStmt]
    rw [hSp5, hA]
  have hStep7 : evalIRStmt (.constImm 1 0) st6 = some st7 := by dsimp only [evalIRStmt]
  exact ⟨st6, st7, hStep6, hStep7, by simp [st7, st6, IRState.setVReg], rfl, rfl⟩

private theorem cpi_tail_run {p : Program} {sys : IRSyscallSem Host}
    {st5 st6 st7 : IRState} {env env2 : Host} {mOut : Memory}
    (h1 : evalIRStmt (.stackAddr 3 (-40)) st5 = some st6)
    (h2 : evalIRStmt (.constImm 1 0) st6 = some st7)
    (h3 : sys.call "sol_invoke_signed_c" (evalCallArgs st7 #[3, 1, 1, 1, 1]) st7.mem env =
      some (0, mOut, env2)) :
    evalIRProgBlocks.evalIRProgStmts p sys 0
      [.stackAddr 3 (-40), .constImm 1 0,
       .syscall (some 2) "sol_invoke_signed_c" #[3, 1, 1, 1, 1]] st5 env =
      some ((st7.setMem mOut).setVReg 2 0, env2) := by
  rw [irStmts_plain (fun _ _ _ h => by cases h) (fun _ _ _ h => by cases h) h1,
      irStmts_plain (fun _ _ _ h => by cases h) (fun _ _ _ h => by cases h) h2,
      irStmts_sys_some h3, irStmts_nil]

private theorem solanaSyscallSem_invoke_signed_c (args : UInt64 × UInt64 × UInt64 × UInt64 × UInt64)
    (mem : Memory) (env : Host) :
    CompileProofs.solanaSyscallSem.call "sol_invoke_signed_c" args mem env =
      match sysInvokeSignedC args.1 args.2.1 args.2.2.1 args.2.2.2.1 args.2.2.2.2
          (SvmState.ofMemMeta mem env) with
      | .ok rc s' => some (rc, s'.mem, s'.toMeta)
      | .err _ _ => none := rfl

private theorem evalIRProgBlocks_ret1 {σ : Type} {prog : Program} {sys : IRSyscallSem σ} {f : Func}
    {bid : BlockId} {blk : Block} {irst irst1 : IRState} {env env1 : σ} {v : VReg}
    (hFind : findBlock? f.blocks.toList bid = some blk)
    (hStmts : evalIRProgBlocks.evalIRProgStmts prog sys 0 blk.stmts.toList irst env = some (irst1, env1))
    (hTerm : blk.term = .ret v) :
    evalIRProgBlocks prog sys f 1 bid irst env = .halted (irst1.vregs v) irst1.mem env1 := by
  rw [evalIRProgBlocks, hFind]
  dsimp only
  rw [hStmts]
  dsimp only
  rw [hTerm]
  simp only [evalIRTerm]

theorem sysInvokeSignedC_zeroIx_ok {mem : Memory} {env : Host} {payload pid : List UInt8}
    (ixPtr : Ptr) (hIx : ixPtr ≠ 0)
    (hBase : env.cpiBaselineMem = none) (hTx : env.txDataAllocated = 0)
    (hZero : ∀ off < 40, mem (ixPtr + UInt64.ofNat off) = 0)
    (hNum0 : memReadU64 mem ACC_MEM_LO = 0)
    (hCpi : ∀ inv, inv.progKeyPtr = 0 → env.cpiHandler mem inv = (0, mem))
    (hRet : ∀ inv, inv.progKeyPtr = 0 → env.cpiReturnDataHandler mem inv = some (pid, payload))
    (hPay : payload ≠ []) :
    ∃ s', sysInvokeSignedC ixPtr 0 0 0 0 (SvmState.ofMemMeta mem env) = .ok 0 s' ∧
      s'.toMeta.returnData = payload := by
  have hSlots : decodeCpiCallerSlots mem env.callerSlotOrigDataLens = [] := by
    simp [decodeCpiCallerSlots, hNum0]
  have hR0 : memReadU64 mem ixPtr = 0 := by
    simpa only [UInt64.add_zero] using RuntimeHostSafety.zeroIx_readU64 hZero 0 (by decide)
  let inv0 : CpiInvocation :=
    { progKeyPtr := 0, metasPtr := 0, metasLen := 0, dataPtr := 0, dataLen := 0,
      infos := [], seedsPtr := 0, seedsLen := 0, callerProgramId := env.callerProgramId,
      txDataAllocated := 0, callerSlotPrivileges := env.callerSlotPrivileges,
      callerSlots := [], slot := env.slot, epochStartTimestamp := env.epochStartTimestamp,
      epoch := env.epoch, leaderScheduleEpoch := env.leaderScheduleEpoch,
      unixTimestamp := env.unixTimestamp, rent := env.rent }
  have hInv : decodeCpiInvocation mem ixPtr 0 0 0 0 env.callerProgramId
      env.txDataAllocated env.callerSlotPrivileges env.slot env.epochStartTimestamp env.epoch
      env.leaderScheduleEpoch env.unixTimestamp env.rent env.callerSlotOrigDataLens = inv0 := by
    simp only [decodeCpiInvocation, hR0, RuntimeHostSafety.zeroIx_readU64 hZero 8 (by decide),
      RuntimeHostSafety.zeroIx_readU64 hZero 16 (by decide),
      RuntimeHostSafety.zeroIx_readU64 hZero 24 (by decide),
      RuntimeHostSafety.zeroIx_readU64 hZero 32 (by decide),
      UInt64.toNat_zero, decodeCpiInfos, hSlots, hTx]
    rfl
  have hEmp : payload.isEmpty = false := by
    cases payload with
    | nil => exact absurd rfl hPay
    | cons _ _ => rfl
  unfold sysInvokeSignedC
  split
  · next hBad =>
    simp [beq_false_of_ne hIx] at hBad
  · dsimp only [SvmState.ofMemMeta]
    rw [show decodeCpiInvocation mem ixPtr 0 0 0 0 env.callerProgramId
      env.txDataAllocated env.callerSlotPrivileges env.slot env.epochStartTimestamp env.epoch
      env.leaderScheduleEpoch env.unixTimestamp env.rent env.callerSlotOrigDataLens = inv0 from hInv]
    simp [cpiPrivilegesValid, inv0, cpiSignerSeedsValid, cpiAccountInfosValid,
      hBase, hCpi inv0 rfl, cpiCommittedWritebackOk, cpiActiveInfos, cpiDataLensValid,
      cpiTotalDataIncrease, hTx, MAX_TX_DATA_ALLOC, hRet inv0 rfl, hEmp]
    exact rfl

private theorem irStmts_storeZero8 {σ : Type} {p : Program} {sys : IRSyscallSem σ} {fuel : Nat}
    {off16 : Int16} {rest : List Stmt} {st : IRState} {env : σ} {m0 : Memory} {k : Nat}
    (hk : k < 5) (hSp : st.stackPtr = sbpfInitStackSp)
    (hAcc : ∀ addr : Ptr, ACC_MEM_LO.toNat ≤ addr.toNat → st.mem addr = m0 addr)
    (hZ : ∀ off < 8 * k, st.mem (sbpfInitStackSp - 40 + UInt64.ofNat off) = 0)
    (hOff : sbpfInitStackSp + Proofs.signExt16 off16 = sbpfInitStackSp - 40 + UInt64.ofNat (8 * k)) :
    ∃ mem' : Memory,
      evalIRProgBlocks.evalIRProgStmts p sys fuel (.storeStackImm .b8 off16 0 :: rest) st env =
        evalIRProgBlocks.evalIRProgStmts p sys fuel rest (st.setMem mem') env ∧
      (∀ addr : Ptr, ACC_MEM_LO.toNat ≤ addr.toNat → mem' addr = m0 addr) ∧
      (∀ off < 8 * (k + 1), mem' (sbpfInitStackSp - 40 + UInt64.ofNat off) = 0) := by
  have hSig0 : Proofs.signExt32 0 = 0 := by decide
  have hStep : evalIRStmt (.storeStackImm .b8 off16 0) st =
      some (st.setMem (Proofs.storeBytes st.mem (sbpfInitStackSp + Proofs.signExt16 off16) .b8 0)) := by
    simp only [evalIRStmt, hSp, hSig0]
  have hInv := storeZero8_step hk hAcc hZ hOff
  exact ⟨_, irStmts_plain (fun _ _ _ h => by cases h) (fun _ _ _ h => by cases h) hStep, hInv.1, hInv.2⟩

private theorem irStmts_storeZero5 {σ : Type} {p : Program} {sys : IRSyscallSem σ} {fuel : Nat}
    {rest : List Stmt} {st : IRState} {env : σ}
    (hSp : st.stackPtr = sbpfInitStackSp) :
    ∃ m5 : Memory,
      evalIRProgBlocks.evalIRProgStmts p sys fuel
        ([.storeStackImm .b8 (-40) 0, .storeStackImm .b8 (-32) 0,
          .storeStackImm .b8 (-24) 0, .storeStackImm .b8 (-16) 0,
          .storeStackImm .b8 (-8) 0] ++ rest) st env =
        evalIRProgBlocks.evalIRProgStmts p sys fuel rest (st.setMem m5) env ∧
      (∀ addr : Ptr, ACC_MEM_LO.toNat ≤ addr.toNat → m5 addr = st.mem addr) ∧
      (∀ off < 40, m5 (sbpfInitStackSp - 40 + UInt64.ofNat off) = 0) := by
  obtain ⟨m1, hE0, hA0, hZ0⟩ := irStmts_storeZero8 (p := p) (sys := sys) (fuel := fuel)
    (off16 := -40) (rest := [.storeStackImm .b8 (-32) 0, .storeStackImm .b8 (-24) 0,
      .storeStackImm .b8 (-16) 0, .storeStackImm .b8 (-8) 0] ++ rest)
    (st := st) (env := env) (m0 := st.mem) (k := 0) (by decide) hSp (fun _ _ => rfl)
    (fun _ h => absurd h (Nat.not_lt_zero _)) (by decide)
  obtain ⟨m2, hE1, hA1, hZ1⟩ := irStmts_storeZero8 (p := p) (sys := sys) (fuel := fuel)
    (off16 := -32) (rest := [.storeStackImm .b8 (-24) 0,
      .storeStackImm .b8 (-16) 0, .storeStackImm .b8 (-8) 0] ++ rest)
    (st := st.setMem m1) (env := env) (m0 := st.mem) (k := 1) (by decide) hSp hA0 hZ0 (by decide)
  obtain ⟨m3, hE2, hA2, hZ2⟩ := irStmts_storeZero8 (p := p) (sys := sys) (fuel := fuel)
    (off16 := -24) (rest := [.storeStackImm .b8 (-16) 0, .storeStackImm .b8 (-8) 0] ++ rest)
    (st := st.setMem m2) (env := env) (m0 := st.mem) (k := 2) (by decide) hSp hA1 hZ1 (by decide)
  obtain ⟨m4, hE3, hA3, hZ3⟩ := irStmts_storeZero8 (p := p) (sys := sys) (fuel := fuel)
    (off16 := -16) (rest := [.storeStackImm .b8 (-8) 0] ++ rest)
    (st := st.setMem m3) (env := env) (m0 := st.mem) (k := 3) (by decide) hSp hA2 hZ2 (by decide)
  obtain ⟨m5, hE4, hA4, hZ4⟩ := irStmts_storeZero8 (p := p) (sys := sys) (fuel := fuel)
    (off16 := -8) (rest := rest)
    (st := st.setMem m4) (env := env) (m0 := st.mem) (k := 4) (by decide) hSp hA3 hZ3 (by decide)
  refine ⟨m5, ?_, hA4, hZ4⟩
  dsimp only [List.cons_append, List.nil_append] at hE0 hE1 hE2 hE3 hE4 ⊢
  rw [hE0]
  have h1 : (st.setMem m1).setMem m2 = st.setMem m2 := rfl
  have h2 : (st.setMem m2).setMem m3 = st.setMem m3 := rfl
  have h3 : (st.setMem m3).setMem m4 = st.setMem m4 := rfl
  have h4 : (st.setMem m4).setMem m5 = st.setMem m5 := rfl
  rw [hE1, h1, hE2, h2, hE3, h3, hE4, h4]

private theorem cpiHostWitness_halts_of (st0 : IRState) (env : Host) (payload : List UInt8)
    (hSp0 : st0.stackPtr = sbpfInitStackSp) (hBase : env.cpiBaselineMem = none)
    (hTx : env.txDataAllocated = 0) (hNum0 : memReadU64 st0.mem ACC_MEM_LO = 0)
    (hCpi : ∀ (m : Memory) (inv : CpiInvocation), inv.progKeyPtr = 0 → env.cpiHandler m inv = (0, m))
    (hRet : ∀ (m : Memory) (inv : CpiInvocation), inv.progKeyPtr = 0 →
      env.cpiReturnDataHandler m inv = some (memReadBytes m 0 32, payload))
    (hPay : payload ≠ []) :
    ∃ mem' env',
      evalIRProgBlocks cpiHostWitnessProg CompileProofs.solanaSyscallSem cpiHostWitnessFunc 1 0
        st0 env = .halted 0 mem' env' ∧
      env'.returnData = payload := by
  obtain ⟨m5, hE5, hA5, hZ5⟩ := irStmts_storeZero5 (p := cpiHostWitnessProg)
    (sys := CompileProofs.solanaSyscallSem) (fuel := 0)
    (rest := [.stackAddr 3 (-40), .constImm 1 0,
      .syscall (some 2) "sol_invoke_signed_c" #[3, 1, 1, 1, 1]])
    (st := st0) (env := env) hSp0
  have hNum5 : memReadU64 m5 ACC_MEM_LO = 0 := by
    have hEq := RuntimeCpiPrivacy.eqU64 (priv := fun a => a.toNat < ACC_MEM_LO.toNat) (p := ACC_MEM_LO)
      (fun a ha => hA5 a (Nat.not_lt.mp ha))
      (fun off ho => by
        dsimp only
        have hAL : ACC_MEM_LO.toNat = 0x400000000 := rfl
        rw [UInt64.toNat_add, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
        omega)
    exact hEq.trans hNum0
  obtain ⟨s', hSysOk, hRetD⟩ := sysInvokeSignedC_zeroIx_ok (sbpfInitStackSp - 40) (by decide)
    (mem := m5) (env := env) (pid := memReadBytes m5 0 32) hBase hTx hZ5 hNum5
    (hCpi m5) (hRet m5) hPay
  obtain ⟨st6, st7, hStep6, hStep7, hv3, hv1, hm7⟩ := cpi_step67 (st0 := st0) (m5 := m5) hSp0
  have hArgs : evalCallArgs st7 #[3, 1, 1, 1, 1] = (sbpfInitStackSp - 40, 0, 0, 0, 0) := by
    change (st7.vregs 3, st7.vregs 1, st7.vregs 1, st7.vregs 1, st7.vregs 1) = _
    rw [hv3, hv1]
  have hSysCall : CompileProofs.solanaSyscallSem.call "sol_invoke_signed_c"
      (evalCallArgs st7 #[3, 1, 1, 1, 1]) st7.mem env =
      some (0, s'.mem, s'.toMeta) := by
    rw [solanaSyscallSem_invoke_signed_c, hArgs, hm7]
    dsimp only
    rw [hSysOk]
  have hStmtsEq : cpiHostWitnessBlock.stmts.toList =
      [.storeStackImm .b8 (-40) 0, .storeStackImm .b8 (-32) 0, .storeStackImm .b8 (-24) 0,
       .storeStackImm .b8 (-16) 0, .storeStackImm .b8 (-8) 0] ++
      [.stackAddr 3 (-40), .constImm 1 0,
       .syscall (some 2) "sol_invoke_signed_c" #[3, 1, 1, 1, 1]] := rfl
  have hEnd : evalIRProgBlocks.evalIRProgStmts cpiHostWitnessProg CompileProofs.solanaSyscallSem
      0 cpiHostWitnessBlock.stmts.toList st0 env =
      some ((st7.setMem s'.mem).setVReg 2 0, s'.toMeta) := by
    rw [hStmtsEq, hE5]
    exact cpi_tail_run hStep6 hStep7 hSysCall
  refine ⟨s'.mem, s'.toMeta, ?_, hRetD⟩
  have hFind : findBlock? cpiHostWitnessFunc.blocks.toList 0 = some cpiHostWitnessBlock := rfl
  have hv2 : ((st7.setMem s'.mem).setVReg 2 0).vregs 2 = 0 := rfl
  have hm8 : ((st7.setMem s'.mem).setVReg 2 0).mem = s'.mem := rfl
  rw [evalIRProgBlocks_ret1 hFind hEnd rfl, hv2, hm8]

/-- Concrete `HostSafe` end-to-end discharge for `cpiHostWitnessProg` (`spillCount = 1`,
    non-empty `frameSpillPrivate`) on a serialized transaction with a succeeding CPI (`rc = 0`)
    whose `cpiReturnDataHandler` actually fires and populates non-empty `returnData`. -/
theorem cpiHostWitness_concrete_hostSafe (progId : Pubkey) (payload : List UInt8)
    (hPayload : payload ≠ []) :
    let emptyChain : Chain := { accts := fun _ => none }
    let okCpi : CpiHandler := fun mem _ => (0, mem)
    let retH : CpiReturnDataHandler := fun mem inv => some (memReadBytes mem inv.progKeyPtr 32, payload)
    let s0 := serializeTxWithCpiSp emptyChain [] [] ByteArray.empty progId okCpi sbpfInitStackSp
    let s := { s0 with cpiReturnDataHandler := retH }
    let priv := frameSpillPrivate cpiHostWitnessProg cpiHostWitnessFrameCert cpiHostWitnessFuncCert []
      s0.stackSp
    let x := Input.ofSvmState ACC_MEM_LO s s.stackSp 0 priv
    checkFrameLayout cpiHostWitnessFrameCert cpiHostWitnessProg = true ∧
    checkCertFrames cpiHostWitnessFrameCert cpiHostWitnessFuncCert [] = true ∧
    cpiHostWitnessFuncCert.alloc.spillCount = 1 ∧
    (∃ a, priv a) ∧
    HostSafe cpiHostWitnessProg cpiHostWitnessFuncCert [] x ∧
    ∃ mem' env',
      evalIRProgBlocks cpiHostWitnessProg CompileProofs.solanaSyscallSem cpiHostWitnessFunc 1 0
        (initFuncIRState cpiHostWitnessFunc [x.ptr] x.initMem x.initStackSp x.rodataBase
          cpiHostWitnessProg.rodata) x.hostState = .halted 0 mem' env' ∧
      env'.returnData = payload := by
  intro emptyChain okCpi retH s0 s priv x
  have hPrivAcc : ∀ addr : UInt64, priv addr → addr.toNat < ACC_MEM_LO.toNat := fun addr hP => by
    have hSp0 : s0.stackSp = sbpfInitStackSp := rfl
    dsimp only [priv] at hP
    rw [hSp0] at hP
    exact Nat.lt_trans (frameSpillPrivate_subset_backendPrivate (p := cpiHostWitnessProg) (by decide)
      (by decide) (by decide) (by decide) hP).2 (by decide)
  have hC0 := RuntimeInputContract.of_serializeTxWithCpiSp emptyChain [] [] ByteArray.empty
    progId okCpi sbpfInitStackSp 0 priv sbpfInitStackSp_geometry
    (by decide) (fun _ hm => nomatch hm) (by decide) hPrivAcc
  have hContract : RuntimeInputContract x s := hC0.with_cpiReturnDataHandler retH
  have hResp : HostRespectsPrivate priv x.hostState.cpiHandler x.hostState.cpiReturnDataHandler :=
    ⟨fun _ _ _ hm _ => ⟨rfl, hm⟩,
     RuntimeCpiPrivacy.progKeyReturnData_respects_private priv payload⟩
  have hValid := serializeTxWithCpiSp_valid_input emptyChain [] [] ByteArray.empty progId okCpi
    sbpfInitStackSp (by decide) (fun _ hm => nomatch hm) (by decide)
  exact ⟨by decide, by decide, rfl, cpiHostWitness_priv_nonempty.2,
    reach_host_spillFrame_priv rfl hResp
      (cpiHostWitness_hostSafe x s hContract rfl rfl hResp),
    cpiHostWitness_halts_of
      (initFuncIRState cpiHostWitnessFunc [x.ptr] x.initMem x.initStackSp x.rodataBase
        cpiHostWitnessProg.rodata)
      x.hostState payload rfl rfl rfl hValid.numAccsEq (fun _ _ _ => rfl)
      (fun m inv hPk => by
        dsimp only [x, s, Input.ofSvmState, SvmState.toMeta, retH]
        rw [hPk]) hPayload⟩

/-- Fix #4 non-vacuity witness (`EvilMatcher` ABI stack shape): direct ABI `stackAddr r10-16`,
    `storeStackImm [r10-8] := 42`, and `loadStack [r10-8]` with active backend spill slot (`spillCount = 1`).
    Rejected by legacy `checkSpillProg` at `frameLo = 0x300000000`, accepted by `checkSpillProgFrame`
    under per-frame `frameSpillPrivate`. -/
def evilMatcherBlock : Block :=
  { id := 0, params := #[],
    stmts := #[.storeStackImm .b8 (-8) 42, .stackAddr 1 (-16),
      .loadStack .b8 2 (-8), .load .b8 3 1 0],
    term := .ret 2 }
def evilMatcherFunc : Func :=
  { name := "entry", labelPrefix := "entry", isEntry := true, params := #[0],
    nextVReg := 4, stackAllocBytes := 16, blocks := #[evilMatcherBlock] }
def evilMatcherProg : Program :=
  { entry := evilMatcherFunc, helpers := #[], rodata := ByteArray.empty }
def evilMatcherFrameCert : FrameLayoutCert :=
  { maxDepth := 0, maxFrameBytes := 64, entryRank := 0, helperRanks := [] }
def evilMatcherFuncCert : FuncCert :=
  { func := evilMatcherFunc, inCert := [(0, [])], outCert := [(0, [])],
    alloc := { locs := {}, orderedBlocks := #[evilMatcherBlock],
               totalStackBytes := 24, spillCount := 1, usesScratch := false } }
def evilMatcherSpillCert : SpillProgCert :=
  ⟨0x200000000,
    ⟨[(0, ⟨[(0, .inputPtr 0 0)]⟩)], ⟨#[0], ⟨[(0, .inputPtr 0 0)]⟩, .unknown, [], [], false, false⟩, []⟩,
    [], false⟩

theorem evilMatcher_rejected_legacy :
    checkSpillProg { evilMatcherSpillCert with frameLo := 0x300000000 } evilMatcherProg = false := by
  decide

theorem evilMatcher_accepted_frame :
    checkSpillProgFrame evilMatcherFrameCert evilMatcherFuncCert [] (sbpfInitStackSp.toNat : Int)
      evilMatcherSpillCert evilMatcherProg = true := by
  decide

theorem evilMatcher_access_and_frame {x : Input} {s : SvmState}
    (hContract : RuntimeInputContract x s) (hSp : x.initStackSp = sbpfInitStackSp)
    (hPriv : x.privateRegion =
      frameSpillPrivate evilMatcherProg evilMatcherFrameCert evilMatcherFuncCert [] x.initStackSp)
    (hMir : RodataMirror x.initMem x.rodataBase evilMatcherProg.rodata)
    (hRo : x.rodataBase.toNat + evilMatcherProg.rodata.size ≤ STACK_MEM_LO.toNat) :
    AccessSafe evilMatcherProg evilMatcherFuncCert [] x ∧
    FrameSafe evilMatcherProg evilMatcherFuncCert [] x := by
  have hB : STACK_MEM_LO.toNat + evilMatcherFrameCert.maxFrameBytes ≤ x.initStackSp.toNat ∧
      x.initStackSp.toNat + 4096 * evilMatcherFrameCert.maxDepth ≤ STACK_MEM_HI.toNat := by
    rw [hSp]
    decide
  have hInit : SpillTransfer.SpillEnvModels (x.initStackSp.toNat : Int)
      evilMatcherSpillCert.frameLo evilMatcherSpillCert.entry.summary.calleeEntry
      (initFuncIRState evilMatcherProg.entry [x.ptr] x.initMem x.initStackSp
        x.rodataBase evilMatcherProg.rodata) :=
    initEntry_models rfl rfl (hContract.ptrEq ▸ ⟨by decide, by decide⟩)
  exact reach_access_disjoint_frameSpills (by decide) (by decide) hB.1 hB.2
    (hSp ▸ evilMatcher_accepted_frame) hPriv hInit hMir hRo
    (noSyscalls_preservesRodata (by decide))

private theorem evilMatcher_slot_outside_priv {m : Nat} (hm : m ≤ 16) :
    ¬ frameSpillPrivate evilMatcherProg evilMatcherFrameCert evilMatcherFuncCert [] sbpfInitStackSp
      (sbpfInitStackSp - UInt64.ofNat m) := by
  intro h
  obtain ⟨_, hHi⟩ := singleBlockSpill_bounds rfl (by decide) h
  have hSp : sbpfInitStackSp.toNat = 0x200001000 := by decide
  have hBase : (fcBase evilMatcherFuncCert : Nat) = 16 := rfl
  have hmLt : UInt64.ofNat m ≤ sbpfInitStackSp := UInt64.le_iff_toNat_le.mpr (by
    rw [UInt64.toNat_ofNat']
    omega)
  rw [UInt64.toNat_sub_of_le _ _ hmLt, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)] at hHi
  omega

theorem evilMatcher_abi_slot_reachable (progId : Pubkey) :
    let emptyChain : Chain := { accts := fun _ => none }
    let s := serializeTxWithCpiSp emptyChain [] [] ByteArray.empty progId defaultCpiHandler
      sbpfInitStackSp
    let priv := frameSpillPrivate evilMatcherProg evilMatcherFrameCert evilMatcherFuncCert []
      sbpfInitStackSp
    let x := Input.ofSvmState ACC_MEM_LO s s.stackSp 0 priv
    ¬ priv (sbpfInitStackSp - 8) ∧ ¬ priv (sbpfInitStackSp - 16) ∧
    priv (sbpfInitStackSp - 24) ∧
    ∃ ir env, Reach evilMatcherProg evilMatcherFuncCert [] x evilMatcherFunc
      evilMatcherFuncCert 0 [] (.stmts [.loadStack .b8 2 (-8), .load .b8 3 1 0]) ir env := by
  intro emptyChain s priv x
  have h24 : priv (sbpfInitStackSp - 24) :=
    ⟨0, evilMatcherFuncCert, 0, ⟨Nat.le_refl _, List.mem_cons_self .., List.mem_cons_self ..⟩,
      (-24 : Int16), 0, by decide, by decide, by decide, by decide⟩
  have hb0 : Reach evilMatcherProg evilMatcherFuncCert [] x evilMatcherFunc
      evilMatcherFuncCert 0 [] (.block 0)
      (initFuncIRState evilMatcherProg.entry [x.ptr] x.initMem x.initStackSp
        x.rodataBase evilMatcherProg.rodata) x.hostState := .entry
  have bs0 := Reach.body (b := evilMatcherBlock) hb0 rfl
  have bs1 := Reach.plain bs0 rfl
  exact ⟨evilMatcher_slot_outside_priv (by decide), evilMatcher_slot_outside_priv (by decide),
    h24, _, _, Reach.plain bs1 rfl⟩

/-- End-to-end `RuntimeAdmissibility` for the unguarded looping `parseIxOnlyProg`
    (`useAccWalk = true`) discharged from `RuntimeInputContract` via `SpillWalkSpec`. -/
theorem parseIxOnly_runtimeAdmissibility {x : Input} {s : SvmState}
    (hContract : RuntimeInputContract x s) (hSp : x.initStackSp = sbpfInitStackSp)
    (hPriv : x.privateRegion = frameSpillPrivate parseIxOnlyProg parseIxOnlyFrameCert
      parseIxOnlyCert [] x.initStackSp)
    (hRo : x.rodataBase.toNat + parseIxOnlyProg.rodata.size ≤ STACK_MEM_LO.toNat)
    (hCpiPriv : HostRespectsPrivate (frameSpillPrivate parseIxOnlyProg parseIxOnlyFrameCert
      parseIxOnlyCert [] x.initStackSp) x.hostState.cpiHandler x.hostState.cpiReturnDataHandler) :
    RuntimeAdmissibility parseIxOnlyProg parseIxOnlyCert [] x :=
  runtimeAdmissibility_of_frameSpill (by decide) (by decide) parseIxOnly_checkSpillProgFrame
    rfl rfl hContract hSp hPriv (fun _ hk => absurd hk (Nat.not_lt_zero _)) hRo hCpiPriv
    (noSyscalls_preservesRodata (by decide)) (noSyscalls_hostContract_priv _ (by decide) x)

private def SysInitLoc (x : Input) (ir : IRState) : Func → FuncCert → Saved → Location → Prop
  | f, fc, saved, loc =>
    (f = syscallInitEntry ∧ fc = syscallInitEntryCert ∧ saved = [] ∧
      ir.stackPtr = x.initStackSp ∧
      (loc = .block 0 ∨ loc = .stmts syscallInitEntry.blocks[0]!.stmts.toList ∨
        loc = .stmts [.call (some 1) "sysA" #[]] ∨ loc = .stmts [])) ∨
    (f = siblingSpillB ∧ fc = siblingSpillBCert ∧ saved = [(x.initStackSp, 0, 0)] ∧
      ir.stackPtr = x.initStackSp + 4096 ∧
      (loc = .block 0 ∨ loc = .stmts siblingSpillB.blocks[0]!.stmts.toList ∨ loc = .stmts [])) ∨
    (f = syscallInitHelperA ∧ fc = syscallInitHelperCerts[1] ∧ saved = [(x.initStackSp, 0, 0)] ∧
      ir.stackPtr = x.initStackSp + 4096 ∧
      (loc = .block 0 ∨ loc = .stmts syscallInitHelperA.blocks[0]!.stmts.toList ∨
        (loc = .stmts [.constImm 11 85, .constImm 12 8,
            .syscall (some 13) "sol_memset_" #[10, 11, 12], .loadStack .b8 14 (-8)] ∧
          ir.vregs 10 = x.initStackSp + 4096 + Proofs.signExt16 (-8)) ∨
        (loc = .stmts [.constImm 12 8,
            .syscall (some 13) "sol_memset_" #[10, 11, 12], .loadStack .b8 14 (-8)] ∧
          ir.vregs 10 = x.initStackSp + 4096 + Proofs.signExt16 (-8)) ∨
        (loc = .stmts [.syscall (some 13) "sol_memset_" #[10, 11, 12], .loadStack .b8 14 (-8)] ∧
          ir.vregs 10 = x.initStackSp + 4096 + Proofs.signExt16 (-8) ∧ ir.vregs 12 = 8) ∨
        loc = .stmts [.loadStack .b8 14 (-8)] ∨ loc = .stmts []))

private theorem syscallInit_reach_inv {x : Input} {f fc d saved loc ir env}
    (hr : Reach syscallInitProg syscallInitEntryCert syscallInitHelperCerts x f fc d saved loc ir env) :
    SysInitLoc x ir f fc saved loc := by
  induction hr with
  | entry => exact Or.inl ⟨rfl, rfl, rfl, rfl, Or.inl rfl⟩
  | body _ hb ih =>
    rcases ih with ⟨rfl, rfl, rfl, hSp, hL⟩ | ⟨rfl, rfl, rfl, hSp, hL⟩ | ⟨rfl, rfl, rfl, hSp, hL⟩
    · rcases hL with hB | h | h | h
      · simp [syscallInitEntry, findBlock?] at hb
        rcases hb with ⟨rfl, rfl⟩
        exact Or.inl ⟨rfl, rfl, rfl, hSp, Or.inr (Or.inl rfl)⟩
      all_goals cases h
    · rcases hL with hB | h | h
      · simp [siblingSpillB, findBlock?] at hb
        rcases hb with ⟨rfl, rfl⟩
        exact Or.inr (Or.inl ⟨rfl, rfl, rfl, hSp, Or.inr (Or.inl rfl)⟩)
      all_goals cases h
    · rcases hL with hB | h | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | h | h
      · simp [syscallInitHelperA, findBlock?] at hb
        rcases hb with ⟨rfl, rfl⟩
        exact Or.inr (Or.inr ⟨rfl, rfl, rfl, hSp, Or.inr (Or.inl rfl)⟩)
      all_goals cases h
  | plain _ hs ih =>
    rcases ih with ⟨rfl, rfl, rfl, hSp, hL⟩ | ⟨rfl, rfl, rfl, hSp, hL⟩ | ⟨rfl, rfl, rfl, hSp, hL⟩
    · rcases hL with hB | hS | hS2 | hS3
      · cases hB
      · dsimp only [syscallInitEntry] at hS
        cases hS
        cases hs
      · cases hS2
        cases hs
      · cases hS3
    · rcases hL with hB | hS | hS2
      · cases hB
      · dsimp only [siblingSpillB] at hS
        cases hS
        cases hs
        exact Or.inr (Or.inl ⟨rfl, rfl, rfl, hSp, Or.inr (Or.inr rfl)⟩)
      · cases hS2
    · rcases hL with hB | hS | ⟨hS1, hv10⟩ | ⟨hS2, hv10⟩ | ⟨hS3, _⟩ | hS4 | hS5
      · cases hB
      · dsimp only [syscallInitHelperA] at hS
        cases hS
        cases hs
        exact Or.inr (Or.inr ⟨rfl, rfl, rfl, hSp, Or.inr (Or.inr (Or.inl ⟨rfl, by simp [IRState.setVReg, hSp]⟩))⟩)
      · cases hS1
        cases hs
        exact Or.inr (Or.inr ⟨rfl, rfl, rfl, hSp,
          Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, by simp [IRState.setVReg, hv10]⟩)))⟩)
      · cases hS2
        cases hs
        exact Or.inr (Or.inr ⟨rfl, rfl, rfl, hSp,
          Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, by simp [IRState.setVReg, hv10], rfl⟩))))⟩)
      · cases hS3
        cases hs
      · cases hS4
        cases hs
        exact Or.inr (Or.inr ⟨rfl, rfl, rfl, hSp,
          Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))⟩)
      · cases hS5
  | syscall _ _ ih =>
    rcases ih with ⟨rfl, rfl, rfl, hSp, hL⟩ | ⟨rfl, rfl, rfl, hSp, hL⟩ | ⟨rfl, rfl, rfl, hSp, hL⟩
    · rcases hL with hB | hS | hS2 | hS3
      · cases hB
      · dsimp only [syscallInitEntry] at hS
        cases hS
      · cases hS2
      · cases hS3
    · rcases hL with hB | hS | hS2
      · cases hB
      · dsimp only [siblingSpillB] at hS
        cases hS
      · cases hS2
    · rcases hL with hB | hS | ⟨hS1, _⟩ | ⟨hS2, _⟩ | ⟨hS3, _⟩ | hS4 | hS5
      · cases hB
      · dsimp only [syscallInitHelperA] at hS
        cases hS
      · cases hS1
      · cases hS2
      · cases hS3
        exact Or.inr (Or.inr ⟨rfl, rfl, rfl, hSp, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))⟩)
      · cases hS4
      · cases hS5
  | callee _ hFind _ hMem hName ih =>
    rcases ih with ⟨rfl, rfl, rfl, hSp, hL⟩ | ⟨rfl, rfl, rfl, hSp, hL⟩ | ⟨rfl, rfl, rfl, hSp, hL⟩
    · rcases hL with hB | hS | hS2 | hS3
      · cases hB
      · dsimp only [syscallInitEntry] at hS
        cases hS
        cases (by rfl : findHelper? syscallInitProg.helpers.toList "siblingB" =
            some siblingSpillB).symm.trans hFind
        rcases List.mem_cons.mp hMem with rfl | hMem2
        · exact Or.inr (Or.inl ⟨rfl, rfl, by
            simp [hSp, show fcBase syscallInitEntryCert = 0 from by decide,
              show fcTotal syscallInitEntryCert = 0 from by decide],
            by simp [initFuncIRState, hSp], Or.inl rfl⟩)
        · rw [List.mem_singleton.mp hMem2] at hName
          exact absurd hName (by decide)
      · cases hS2
        cases (by rfl : findHelper? syscallInitProg.helpers.toList "sysA" =
            some syscallInitHelperA).symm.trans hFind
        rcases List.mem_cons.mp hMem with rfl | hMem2
        · exact absurd hName (by decide)
        · rw [List.mem_singleton.mp hMem2]
          exact Or.inr (Or.inr ⟨rfl, rfl, by
            simp [hSp, show fcBase syscallInitEntryCert = 0 from by decide,
              show fcTotal syscallInitEntryCert = 0 from by decide],
            by simp [initFuncIRState, hSp], Or.inl rfl⟩)
      · cases hS3
    · rcases hL with hB | hS | hS2
      · cases hB
      · dsimp only [siblingSpillB] at hS
        cases hS
      · cases hS2
    · rcases hL with hB | hS | ⟨hS1, _⟩ | ⟨hS2, _⟩ | ⟨hS3, _⟩ | hS4 | hS5
      · cases hB
      · dsimp only [syscallInitHelperA] at hS
        cases hS
      · cases hS1
      · cases hS2
      · cases hS3
      · cases hS4
      · cases hS5
  | resume _ hFind _ _ ih =>
    rcases ih with ⟨rfl, rfl, rfl, hSp, hL⟩ | ⟨rfl, rfl, rfl, hSp, hL⟩ | ⟨rfl, rfl, rfl, hSp, hL⟩
    · rcases hL with hB | hS | hS2 | hS3
      · cases hB
      · dsimp only [syscallInitEntry] at hS
        cases hS
        exact Or.inl ⟨rfl, rfl, rfl, hSp, Or.inr (Or.inr (Or.inl rfl))⟩
      · cases hS2
        exact Or.inl ⟨rfl, rfl, rfl, hSp, Or.inr (Or.inr (Or.inr rfl))⟩
      · cases hS3
    · rcases hL with hB | hS | hS2
      · cases hB
      · dsimp only [siblingSpillB] at hS
        cases hS
      · cases hS2
    · rcases hL with hB | hS | ⟨hS1, _⟩ | ⟨hS2, _⟩ | ⟨hS3, _⟩ | hS4 | hS5
      · cases hB
      · dsimp only [syscallInitHelperA] at hS
        cases hS
      · cases hS1
      · cases hS2
      · cases hS3
      · cases hS4
      · cases hS5
  | jump _ hb _ ht _ _ ih =>
    rcases ih with ⟨rfl, rfl, rfl, _, hL⟩ | ⟨rfl, rfl, rfl, _, hL⟩ | ⟨rfl, rfl, rfl, _, hL⟩
    · rcases hL with hB | h | h | h
      · simp [syscallInitEntry, findBlock?] at hb
        rcases hb with ⟨rfl, rfl⟩
        simp [evalIRTerm] at ht
      all_goals cases h
    · rcases hL with hB | h | h
      · simp [siblingSpillB, findBlock?] at hb
        rcases hb with ⟨rfl, rfl⟩
        simp [evalIRTerm] at ht
      all_goals cases h
    · rcases hL with hB | h | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | h | h
      · simp [syscallInitHelperA, findBlock?] at hb
        rcases hb with ⟨rfl, rfl⟩
        simp [evalIRTerm] at ht
      all_goals cases h

/-- End-to-end `RuntimeAdmissibility` (and `HostSafe`) discharge for `syscallInitProg` through
    `runtimeAdmissibility_of_frameSpill`: sibling B dirties `[sp1 - 64, sp1)` (`Dpre (sp1 - 8)`),
    and `sysA`'s `sol_memset_` writes `[sp1 - 8, sp1)` (`¬ Dpost (sp1 - 8)`), enabled specifically
    because `SyscallArgsSafe` only enforces separation against `ActiveAndSaved` rather than all `priv`. -/
theorem syscallInit_runtimeAdmissibility {x : Input} {s : SvmState}
    (hContract : RuntimeInputContract x s) (hSp : x.initStackSp = sbpfInitStackSp)
    (hPriv : x.privateRegion = frameSpillPrivate syscallInitProg syscallInitFrameCert
      syscallInitEntryCert syscallInitHelperCerts x.initStackSp)
    (hRo : x.rodataBase.toNat + syscallInitProg.rodata.size ≤ STACK_MEM_LO.toNat)
    (hCpiPriv : HostRespectsPrivate (frameSpillPrivate syscallInitProg syscallInitFrameCert
      syscallInitEntryCert syscallInitHelperCerts x.initStackSp)
      x.hostState.cpiHandler x.hostState.cpiReturnDataHandler) :
    RuntimeAdmissibility syscallInitProg syscallInitEntryCert syscallInitHelperCerts x := by
  refine runtimeAdmissibility_of_frameSpill (by decide) (by decide)
    (show checkSpillProgFrame syscallInitFrameCert syscallInitEntryCert syscallInitHelperCerts
      (sbpfInitStackSp.toNat : Int) syscallInitSpillCert syscallInitProg = true from by decide +kernel)
    rfl rfl hContract hSp hPriv (fun _ hk => absurd hk (Nat.not_lt_zero _)) hRo hCpiPriv
    (fun _ _ _ _ _ _ _ _ _ _ _ _ _ k hk => absurd hk (Nat.not_lt_zero _)) ?_
  intro f fc d saved dst sym args ss D ir env hr _ _ _ _ _
  have hInv := syscallInit_reach_inv hr.toReach
  clear hr
  rcases hInv with ⟨rfl, rfl, rfl, _, hL⟩ | ⟨rfl, rfl, rfl, _, hL⟩ | ⟨rfl, rfl, rfl, _, hL⟩
  · rcases hL with hB | hS | hS2 | hS3
    · cases hB
    · dsimp only [syscallInitEntry] at hS
      cases hS
    · cases hS2
    · cases hS3
  · rcases hL with hB | hS | hS2
    · cases hB
    · dsimp only [siblingSpillB] at hS
      cases hS
    · cases hS2
  · rcases hL with hB | hS | ⟨hS1, _⟩ | ⟨hS2, _⟩ | ⟨hS3, _⟩ | hS4 | hS5
    · cases hB
    · dsimp only [syscallInitHelperA] at hS
      cases hS
    · cases hS1
    · cases hS2
    · cases hS3
      intro addr hAct _
      rcases hAct with ⟨off, k, hLo, hHi, _, _⟩ | ⟨fr, hFr, ⟨off, k, hLo, hHi, _, _⟩⟩
      · simp only [show fcBase syscallInitHelperCerts[1] = 8 from by decide,
          show fcTotal syscallInitHelperCerts[1] = 8 from by decide] at hLo hHi
        omega
      · simp only [List.mem_singleton] at hFr
        subst hFr
        dsimp only at hLo hHi
        omega
    · cases hS4
    · cases hS5

/-! ## 5. Stage 2G Walk Witness: Down-Counting Loop, Post-Walk Store, and Syscalls -/
private def noSysList : List Stmt → Bool
  | [] => true
  | .syscall .. :: _ => false
  | _ :: rest => noSysList rest
def evilWalkBb7 : Block :=
  { parseIxOnlyBb7 with stmts := parseIxOnlyBb7.stmts.set! 4 (.binImm .add64 13 5 (-1)) }
def evilWalkBb10 : Block :=
  { id := 10,
    stmts := #[.load .b8 14 4 0, .store .b8 0 96 14, .stackAddr 15 (-64),
      .syscall (some 16) "sol_get_clock_sysvar" #[15],
      .syscall none "sol_log_64_" #[14, 16, 1, 0, 0]],
    term := .ret 16 }
/-- Concrete `useAccWalk = true` witness reusing `parseIxOnly`:
    EvilMatcher `binImm .add64 ... (-1)` down-counting walk (`bb5`/`bb6`/`bb8`/`bb7`), followed
    after walk exit in `bb10` by an account-data store (`≥ ACC_MEM_LO`) and post-walk syscalls
    (`sol_get_clock_sysvar` on stack + `sol_log_64_`). -/
def evilWalkEntry : Func :=
  { name := "entry", params := #[0], stackAllocBytes := 64, nextVReg := 17,
    blocks := #[
      { id := 0, stmts := #[.load .b8 1 0 0, .binImm .add64 2 0 8, .mov 3 1],
        term := .jmp 5 #[2, 3] },
      { id := 5, params := #[4, 5], stmts := #[], term := .brCmpImm .eq 5 0 10 #[] 6 #[] },
      parseIxOnlyEntry.blocks[2]!,
      { id := 8, stmts := #[.binImm .add64 7 4 8, .binImm .add64 8 5 (-1)], term := .jmp 5 #[7, 8] },
      evilWalkBb7, evilWalkBb10] }
def evilWalkProg : Program := { parseIxOnlyProg with entry := evilWalkEntry }
def evilWalkCert : FuncCert :=
  let a := parseIxOnlyCert.alloc
  { func := evilWalkEntry,
    alloc := { a with orderedBlocks := evilWalkEntry.blocks, totalStackBytes := 80 },
    inCert := parseIxOnlyCert.inCert,
    outCert := parseIxOnlyCert.outCert }
def evilWalkFrameCert : FrameLayoutCert := { parseIxOnlyFrameCert with maxFrameBytes := 80 }
def evilWalkSpillCert : SpillProgCert :=
  { parseIxOnlySpillCert with
    entry :=
      ⟨[(0, ⟨[(0, .inputPtr 0 0)]⟩),
        (5, ⟨[(0, .inputPtr 0 0), (4, .accWalk false .any), (5, .accIdx true false false), (1, .accCount)]⟩),
        (6, ⟨[(0, .inputPtr 0 0), (4, .accWalk false .inBounds), (5, .accIdx true false true), (1, .accCount)]⟩),
        (8, ⟨[(0, .inputPtr 0 0), (4, .accWalk false .dup), (5, .accIdx true false true), (1, .accCount)]⟩),
        (7, ⟨[(0, .inputPtr 0 0), (4, .accWalk false .nonDup), (5, .accIdx true false true), (1, .accCount)]⟩),
        (10, ⟨[(0, .inputPtr 0 0), (4, .accWalk false .atEnd), (5, .accIdx true false false), (1, .accCount)]⟩)],
       ⟨#[0], ⟨[(0, .inputPtr 0 0)]⟩, .unknown, [], [], false, false⟩, []⟩ }
private def evilWalkBadEntry : Func :=
  { evilWalkEntry with
    blocks := evilWalkEntry.blocks.set! 4
      { evilWalkBb7 with stmts := #[.syscall none "sol_log_64_" #[4, 5, 1, 0, 4]] ++ evilWalkBb7.stmts } }
private def evilWalkBadCert : FuncCert :=
  { evilWalkCert with
    func := evilWalkBadEntry,
    alloc := { evilWalkCert.alloc with orderedBlocks := evilWalkBadEntry.blocks } }
theorem evilWalk_check :
    checkSpillProgFrame evilWalkFrameCert evilWalkCert []
      (sbpfInitStackSp.toNat : Int) evilWalkSpillCert evilWalkProg = true ∧
    checkFrameLayout evilWalkFrameCert { evilWalkProg with entry := evilWalkBadEntry } = true ∧
    checkCertFrames evilWalkFrameCert evilWalkBadCert [] = true ∧
    checkSpillProgFrame evilWalkFrameCert evilWalkBadCert [] (sbpfInitStackSp.toNat : Int) evilWalkSpillCert
      { evilWalkProg with entry := evilWalkBadEntry } = false := by
  decide +kernel
private def EvilLoc (x : Input) (f : Func) (fc : FuncCert) (d : Nat)
    (saved : List (UInt64 × Nat × Nat)) (loc : Location) (ir : IRState) : Prop :=
  f = evilWalkEntry ∧ fc = evilWalkCert ∧ d = 0 ∧ saved = [] ∧
  match loc with
  | .block _ => True
  | .stmts ss => noSysList ss = true ∨ ∃ n < 5,
      ss = evilWalkBb10.stmts.toList.drop n ∧
        (n = 3 → ir.vregs 15 = x.initStackSp + Proofs.signExt16 (-64))
private theorem evilWalk_reach_inv {f fc d saved loc ir env x}
    (hr : Reach evilWalkProg evilWalkCert [] x f fc d saved loc ir env) :
    EvilLoc x f fc d saved loc ir := by
  induction hr with
  | entry => exact ⟨rfl, rfl, rfl, rfl, trivial⟩
  | callee _ hFind _ _ _ _ => cases hFind
  | resume _ hFind _ _ _ => cases hFind
  | jump _ _ _ _ _ _ ih =>
    rcases ih with ⟨rfl, rfl, rfl, rfl, _⟩
    exact ⟨rfl, rfl, rfl, rfl, trivial⟩
  | body _ hb ih =>
    rcases ih with ⟨rfl, rfl, rfl, rfl, _⟩
    refine ⟨rfl, rfl, rfl, rfl, ?_⟩
    have hMem := List.mem_of_find?_eq_some hb
    simp only [evilWalkEntry, List.mem_cons, List.not_mem_nil, or_false] at hMem
    rcases hMem with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals try exact Or.inl (by decide)
    exact Or.inr ⟨0, by decide, rfl, fun h => by cases h⟩
  | plain hPre hs ih =>
    rcases ih with ⟨rfl, rfl, rfl, rfl, hL⟩
    refine ⟨rfl, rfl, rfl, rfl, ?_⟩
    rcases hL with hNo | ⟨n, hn, hDrop, _⟩
    · left
      cases ‹Stmt›
      all_goals simp only [noSysList] at hNo
      all_goals try exact False.elim (Bool.noConfusion hNo)
      all_goals exact hNo
    · match n with
      | 0 =>
        cases hDrop
        exact Or.inr ⟨1, by decide, rfl, fun h => by cases h⟩
      | 1 =>
        cases hDrop
        exact Or.inr ⟨2, by decide, rfl, fun h => by cases h⟩
      | 2 =>
        cases hDrop
        have hSp1 := reach_stackPtr hPre
        simp only [evalIRStmt, Option.some.injEq] at hs
        refine Or.inr ⟨3, by decide, rfl, fun _ => ?_⟩
        simp [← hs, IRState.setVReg, hSp1]
      | 3 | 4 =>
        cases hDrop
        cases hs
      | n + 5 => omega
  | syscall _ _ ih =>
    rcases ih with ⟨rfl, rfl, rfl, rfl, hL⟩
    refine ⟨rfl, rfl, rfl, rfl, ?_⟩
    rcases hL with hNo | ⟨n, hn, hDrop, _⟩
    · cases hNo
    · match n with
      | 0 | 1 | 2 => cases hDrop
      | 3 =>
        cases hDrop
        exact Or.inr ⟨4, by decide, rfl, fun h => by cases h⟩
      | 4 =>
        cases hDrop
        exact Or.inl rfl
      | n + 5 => omega
/-- End-to-end `RuntimeAdmissibility` discharge via `runtimeAdmissibility_of_frameSpill` for
    `evilWalkProg` (`useAccWalk = true` with `add64 (-1)` loop, post-walk account store,
    stack `sol_get_clock_sysvar`, and `sol_log_64_`). -/
theorem evilWalk_runtimeAdmissibility {x : Input} {s : SvmState}
    (hContract : RuntimeInputContract x s) (hSp : x.initStackSp = sbpfInitStackSp)
    (hPriv : x.privateRegion = frameSpillPrivate evilWalkProg evilWalkFrameCert evilWalkCert [] x.initStackSp)
    (hRo : x.rodataBase.toNat + evilWalkProg.rodata.size ≤ STACK_MEM_LO.toNat)
    (hCpiPriv : HostRespectsPrivate
      (frameSpillPrivate evilWalkProg evilWalkFrameCert evilWalkCert [] x.initStackSp)
      x.hostState.cpiHandler x.hostState.cpiReturnDataHandler) :
    RuntimeAdmissibility evilWalkProg evilWalkCert [] x := by
  refine runtimeAdmissibility_of_frameSpill (by decide) (by decide)
    evilWalk_check.1 rfl rfl hContract hSp hPriv
    (fun _ hk => absurd hk (Nat.not_lt_zero _)) hRo hCpiPriv
    (fun _ _ _ _ _ _ _ _ _ _ _ _ _ k hk => absurd hk (Nat.not_lt_zero _)) ?_
  intro f fc d saved dst sym args ss D ir env hr _ _ _ _ _
  obtain ⟨rfl, rfl, rfl, rfl, hL⟩ := evilWalk_reach_inv hr.toReach
  have hSpIr : ir.stackPtr = x.initStackSp := by simpa using reach_stackPtr hr.toReach
  rcases hL with hNo | ⟨n, hn, hDrop, h15⟩
  · cases hNo
  · match n with
    | 0 | 1 | 2 => cases hDrop
    | 3 =>
      cases hDrop
      intro _ _ _
      have hV15 : (evalCallArgs ir #[15]).1.toNat = 0x200000fc0 := by
        change (ir.vregs 15).toNat = 0x200000fc0
        rw [h15 rfl, hSp]
        decide
      refine ⟨by omega, fun addr ⟨hALo, hAHi⟩ hAct => ?_⟩
      rcases hAct with ⟨off, k, hLo, hHi, hIn, rfl⟩ | ⟨_, hNil, _⟩
      · simp only [show fcBase evilWalkCert = 64 from by decide,
          show fcTotal evilWalkCert = 80 from by decide] at hLo hHi
        have hSpN : ir.stackPtr.toNat = 0x200001000 := by
          rw [hSpIr, hSp]
          decide
        have hSE : (Proofs.signExt16 off).toNat = 2 ^ 64 - (-off.toInt).toNat := by
          change (BitVec.ofInt 64 off.toInt).toNat = _
          rw [BitVec.toNat_ofInt]
          change (off.toInt % (2 ^ 64 : Int)).toNat = _
          rw [← Int.add_emod_right, Int.emod_eq_of_lt (by omega) (by omega)]
          omega
        have hMid : (ir.stackPtr + Proofs.signExt16 off).toNat =
            ir.stackPtr.toNat - (-off.toInt).toNat := by
          rw [UInt64.toNat_add, hSE]
          have hEq : ir.stackPtr.toNat + (2 ^ 64 - (-off.toInt).toNat) =
              (ir.stackPtr.toNat - (-off.toInt).toNat) + 2 ^ 64 := by omega
          rw [hEq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [UInt64.toNat_add, hMid, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega),
          Nat.mod_eq_of_lt (by omega)] at hALo
        omega
      · cases hNil
    | 4 =>
      cases hDrop
      trivial
    | n + 5 => omega

/-! ## 6. Stage 2H Helper-Walk Witnesses (`entry → fn_0_` Loop & `entry → fn_1_ → fn_2_` Step-Helper) -/
private def mkWalkCert (f : Func) : FuncCert :=
  { func := f, inCert := [(0, [])], outCert := [(0, [])],
    alloc := { locs := {}, orderedBlocks := f.blocks,
               totalStackBytes := 16, spillCount := 0, usesScratch := false } }
private def callEntry (fn : String) : Func :=
  { name := "entry", params := #[0], stackAllocBytes := 0, nextVReg := 2,
    blocks := #[{ id := 0, stmts := #[.call (some 1) fn #[0]], term := .ret 1 }] }
private def helperLoopFn0 : Func :=
  { evilWalkEntry with
    name := "fn_0_", labelPrefix := "fn_0_", isEntry := false, stackAllocBytes := 0,
    blocks := evilWalkEntry.blocks.set! 5
      { id := 10, stmts := #[.load .b8 14 4 0], term := .ret 14 } }
def helperLoopProg : Program :=
  { entry := callEntry "fn_0_", helpers := #[helperLoopFn0], rodata := .empty }
def helperLoopEntryCert : FuncCert := mkWalkCert helperLoopProg.entry
def helperLoopHelperCerts : List FuncCert := [mkWalkCert helperLoopFn0]
def helperLoopFrameCert : FrameLayoutCert :=
  { maxDepth := 1, maxFrameBytes := 64, entryRank := 1, helperRanks := [("fn_0_", 0)] }
def helperLoopSpillCert : SpillProgCert :=
  { frameLo := 0x200000000, useAccWalk := true,
    entry := ⟨[(0, ⟨[(0, .inputPtr 0 0)]⟩)],
      ⟨#[0], ⟨[(0, .inputPtr 0 0)]⟩, .unknown, [], [], false, false⟩, []⟩,
    helpers := [("fn_0_", ⟨evilWalkSpillCert.entry.blocks,
      ⟨#[0], ⟨[(0, .inputPtr 0 0)]⟩, .unknown, [], [], true, false⟩, []⟩)] }
theorem helperLoop_check :
    checkSpillProgFrame helperLoopFrameCert helperLoopEntryCert helperLoopHelperCerts
      (sbpfInitStackSp.toNat : Int) helperLoopSpillCert helperLoopProg = true := by
  decide +kernel
theorem helperLoop_runtimeAdmissibility {x : Input} {s : SvmState}
    (hContract : RuntimeInputContract x s) (hSp : x.initStackSp = sbpfInitStackSp)
    (hPriv : x.privateRegion = frameSpillPrivate helperLoopProg helperLoopFrameCert
      helperLoopEntryCert helperLoopHelperCerts x.initStackSp)
    (hRo : x.rodataBase.toNat + helperLoopProg.rodata.size ≤ STACK_MEM_LO.toNat)
    (hCpiPriv : HostRespectsPrivate
      (frameSpillPrivate helperLoopProg helperLoopFrameCert helperLoopEntryCert
        helperLoopHelperCerts x.initStackSp)
      x.hostState.cpiHandler x.hostState.cpiReturnDataHandler) :
    RuntimeAdmissibility helperLoopProg helperLoopEntryCert helperLoopHelperCerts x :=
  runtimeAdmissibility_of_frameSpill (by decide) (by decide) helperLoop_check
    rfl rfl hContract hSp hPriv (fun _ hk => absurd hk (Nat.not_lt_zero _)) hRo hCpiPriv
    (noSyscalls_preservesRodata (by decide)) (noSyscalls_hostContract_priv _ (by decide) x)

private def stepHelperFn2 : Func :=
  { name := "fn_2_", labelPrefix := "fn_2_", isEntry := false, params := #[20],
    stackAllocBytes := 0, nextVReg := 27,
    blocks := #[
      { id := 0, stmts := #[.load .b1 21 20 0], term := .brCmpImm .eq 21 255 1 #[] 2 #[] },
      { id := 1, stmts := #[.load .b8 22 20 80, .binImm .add64 23 22 10343,
          .binImm .and64 24 23 (-8), .binOp .add64 25 20 24], term := .ret 25 },
      { id := 2, stmts := #[.binImm .add64 26 20 8], term := .ret 26 }] }
private def stepHelperFn1 : Func :=
  { name := "fn_1_", labelPrefix := "fn_1_", isEntry := false, params := #[0],
    stackAllocBytes := 0, nextVReg := 15,
    blocks := #[
      { id := 0, stmts := #[.load .b8 1 0 0, .binImm .add64 2 0 8, .constImm 3 0],
        term := .jmp 5 #[2, 3] },
      { id := 5, params := #[4, 5], stmts := #[], term := .brCmp .ult 5 1 6 #[] 10 #[] },
      { id := 6, stmts := #[.call (some 7) "fn_2_" #[4], .binImm .add64 8 5 1],
        term := .jmp 5 #[7, 8] },
      { id := 10, stmts := #[.load .b8 14 4 0], term := .ret 14 }] }
def stepHelperProg : Program :=
  { entry := callEntry "fn_1_", helpers := #[stepHelperFn1, stepHelperFn2], rodata := .empty }
def stepHelperEntryCert : FuncCert := mkWalkCert stepHelperProg.entry
def stepHelperHelperCerts : List FuncCert := [mkWalkCert stepHelperFn1, mkWalkCert stepHelperFn2]
def stepHelperFrameCert : FrameLayoutCert :=
  { maxDepth := 2, maxFrameBytes := 64, entryRank := 2,
    helperRanks := [("fn_1_", 1), ("fn_2_", 0)] }
def stepHelperSpillCert : SpillProgCert :=
  { frameLo := 0x200000000, useAccWalk := true,
    entry := ⟨[(0, ⟨[(0, .inputPtr 0 0)]⟩)],
      ⟨#[0], ⟨[(0, .inputPtr 0 0)]⟩, .unknown, [], [], false, false⟩, []⟩,
    helpers := [
      ("fn_1_", ⟨[(0, ⟨[(0, .inputPtr 0 0)]⟩),
          (5, ⟨[(4, .accWalk false .any), (5, .accIdx false false false), (1, .accCount)]⟩),
          (6, ⟨[(4, .accWalk false .inBounds), (5, .accIdx false false true), (1, .accCount)]⟩),
          (10, ⟨[(4, .accWalk false .atEnd), (5, .accIdx false false false), (1, .accCount)]⟩)],
        ⟨#[0], ⟨[(0, .inputPtr 0 0)]⟩, .unknown, [], [], true, false⟩, []⟩),
      ("fn_2_", ⟨[(0, ⟨[(20, .accWalk false .inBounds)]⟩),
          (1, ⟨[(20, .accWalk false .nonDup)]⟩),
          (2, ⟨[(20, .accWalk false .dup)]⟩)],
        ⟨#[20], ⟨[(20, .accWalk false .inBounds)]⟩,
          .accWalk true .any, [], [], true, true⟩, []⟩)] }
theorem stepHelperLoop_check :
    checkSpillProgFrame stepHelperFrameCert stepHelperEntryCert stepHelperHelperCerts
      (sbpfInitStackSp.toNat : Int) stepHelperSpillCert stepHelperProg = true ∧
    checkSpillProgFrame stepHelperFrameCert stepHelperEntryCert stepHelperHelperCerts
      (sbpfInitStackSp.toNat : Int)
      { stepHelperSpillCert with
        helpers := [stepHelperSpillCert.helpers[0]!,
          ("fn_2_", { stepHelperSpillCert.helpers[1]!.2 with
            summary := { stepHelperSpillCert.helpers[1]!.2.summary with preservesAccClean := false } })] }
      stepHelperProg = false := by
  decide +kernel
theorem stepHelperLoop_runtimeAdmissibility {x : Input} {s : SvmState}
    (hContract : RuntimeInputContract x s) (hSp : x.initStackSp = sbpfInitStackSp)
    (hPriv : x.privateRegion = frameSpillPrivate stepHelperProg stepHelperFrameCert
      stepHelperEntryCert stepHelperHelperCerts x.initStackSp)
    (hRo : x.rodataBase.toNat + stepHelperProg.rodata.size ≤ STACK_MEM_LO.toNat)
    (hCpiPriv : HostRespectsPrivate
      (frameSpillPrivate stepHelperProg stepHelperFrameCert stepHelperEntryCert
        stepHelperHelperCerts x.initStackSp)
      x.hostState.cpiHandler x.hostState.cpiReturnDataHandler) :
    RuntimeAdmissibility stepHelperProg stepHelperEntryCert stepHelperHelperCerts x :=
  runtimeAdmissibility_of_frameSpill (by decide) (by decide) stepHelperLoop_check.1
    rfl rfl hContract hSp hPriv (fun _ hk => absurd hk (Nat.not_lt_zero _)) hRo hCpiPriv
    (noSyscalls_preservesRodata (by decide)) (noSyscalls_hostContract_priv _ (by decide) x)
theorem stepHelperLoop_exec_2accts :
    let emptyChain : Chain := { accts := fun _ => none }
    let metas : List TxAccMeta := [⟨Pubkey.zero, false⟩, ⟨Pubkey.zero, false⟩]
    let ix := ByteArray.mk #[1, 2, 3]
    let s := serializeTxWithCpiSp emptyChain metas [] ix Pubkey.zero defaultCpiHandler sbpfInitStackSp
    ValidSerializedInput s ACC_MEM_LO (txAccSpecs emptyChain metas []) 3 ∧
    evalIRProgBlocks stepHelperProg CompileProofs.solanaSyscallSem stepHelperProg.entry 20 0
      (initFuncIRState stepHelperProg.entry [ACC_MEM_LO] s.mem sbpfInitStackSp 0 ByteArray.empty)
      s.toMeta = .halted 3 s.mem s.toMeta := by
  intro emptyChain metas ix s
  refine ⟨serializeTxWithCpiSp_valid_input emptyChain metas [] ix Pubkey.zero defaultCpiHandler
      sbpfInitStackSp (by decide)
      (fun m _ => by
        simp [emptyChain, Chain.acctOrEmpty]
        decide) (by decide), ?_⟩
  cbv

end LeanSVM.Compiler.StrictElfDischarge
open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Compiler.StrictElfDischarge."
