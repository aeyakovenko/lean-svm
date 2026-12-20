/-
  LeanSVM.Verify.CheckedProgramAuto
  Environment-independent consumer-facing refinement kit over `CheckedArtifact`.

  Connects `CheckedArtifact expectedSize expectedSha256Hex` (with NO `Lean.Environment`
  parameter and NO `compileEntrypointCertifiedStrict` equation) to `SolanaM.runEntry`,
  dispatch ok/err outcomes, external loader execution, account-memory readback (`AccMemEq`),
  and `Chain` transactions. Includes concrete kernel-checked `CheckedArtifact` non-vacuity
  witnesses for the constant-success and 408-byte checked-counter programs.

  Strictly pure Lean 4 kernel proofs (`[propext, Classical.choice, Quot.sound]` only).
-/
import LeanSVM.Compiler.CheckedArtifact
import LeanSVM.Verify.CertifiedProgramAuto
import LeanSVM.Verify.Hygiene

set_option autoImplicit false

namespace LeanSVM.Compiler.CheckedArtifact

open LeanSVM.Verify.CertifiedProgramAuto

/-- Forget `Lean.Environment` and `compileEntrypointCertifiedStrict` from any `StrictElfArtifact`,
    preserving full backward compatibility. -/
def ofStrict {env entry opts sz hex}
    (art : StrictElfArtifact env entry opts sz hex) : CheckedArtifact sz hex :=
  CheckedArtifact.ofStrictCompile env entry opts art.result art.evidence art.elfSha256
    art.compiled art.hasEvidence art.sha256_eq art.size_eq art.digest_eq

end LeanSVM.Compiler.CheckedArtifact

namespace LeanSVM.Verify.CheckedProgramAuto

open LeanSVM LeanSVM.Verify LeanSVM.Compiler LeanSVM.Compiler.LowerObservation
open LeanSVM.Compiler.LowerSemantics LeanSVM.Compiler.EntrypointSemantics
open LeanSVM.Compiler.ProgramRefinement LeanSVM.Compiler.ProgramMachine
open LeanSVM.Compiler.ProgramEndToEnd LeanSVM.Compiler.CertifiedElf
open LeanSVM.Compiler.CertifiedAdmissibility LeanSVM.Compiler.CertificateSHA256
open LeanSVM.Compiler.CheckedArtifact LeanSVM.Verify.CertifiedProgramAuto

/-! ### 1. Per-Input Runtime Obligation Bundles -/

/-- Direct-ABI lowering condition parameterized by an explicit scratch-privacy predicate `lowerPriv`
    (no existential quantifier). Implies `LowerEvidence.RefinementConditions`. -/
def DirectLowerConditions (t : LowerEvidence) (raw : Program)
    (lowerPriv : Input → Ptr → Prop) (x : Input) : Prop :=
  LowerEndToEnd.validateLowerProgram t.monoProg t.rodata raw t.lowerCert = true ∨
    (t.cursorScratch = false ∧
      LowerABIEndToEnd.ReachableScratchAt lowerPriv ⟨t.monoProg, t.rodata, raw, t.lowerCert⟩ x ∧
      (∀ state, MonoStepStar t.monoProg t.rodata (MonoState.init t.monoProg x) state →
        LowerMemory.LoadsOutsidePrivate { x with privateRegion := lowerPriv x } state) ∧
      (∀ addr, lowerPriv x addr → x.privateRegion addr))

/-- Explicit per-input runtime obligations for direct-ABI refinement over `CheckedArtifact`. -/
structure DirectRuntimeObligations {sz hex} (art : CheckedArtifact sz hex)
    (dispatch : Ptr → SolanaM Unit) (lowerPriv : Input → Ptr → Prop)
    (x : Input) (s : SvmState) : Prop where
  sourceCorr : SourceCorrespondence dispatch art.evidence.monoProg art.evidence.rodata
  lowerCond : DirectLowerConditions art.evidence art.result.rawProg lowerPriv (abiObservationInput x)
  runtimeAdm : RuntimeAdmissibility art.result.optProg art.result.entryCert art.result.helperCerts x
  inputRep : InputRep x s

/-- Explicit per-input runtime obligations for cursor-scratch refinement over `CheckedArtifact`. -/
structure CheckedCursorRuntimeObligations {sz hex} (art : CheckedArtifact sz hex)
    (dispatch : Ptr → SolanaM Unit) (lowerPriv : Input → Ptr → Prop)
    (x : Input) (s : SvmState) : Prop where
  cursorScratch : art.evidence.cursorScratch = true
  sourceCorr : SourceCorrespondence dispatch art.evidence.monoProg art.evidence.rodata
  scratch : LowerABIEndToEnd.ReachableScratchAt lowerPriv
    ⟨art.evidence.monoProg, art.evidence.rodata, art.result.rawProg, art.evidence.lowerCert⟩
    (abiObservationInput x)
  access : ∀ st, MonoStepStar art.evidence.monoProg art.evidence.rodata
    (MonoState.init art.evidence.monoProg (abiObservationInput x)) st →
    LowerCursorDisplaced.BoundaryLoadsOutsidePrivate
      ⟨art.evidence.monoProg, art.evidence.rodata, art.result.rawProg, art.evidence.lowerCert⟩
      { abiObservationInput x with privateRegion := lowerPriv (abiObservationInput x) } st
  frontier : LowerABIEndToEnd.Cursor.ReachableFrontierAt
    ⟨art.evidence.monoProg, art.evidence.rodata, art.result.rawProg, art.evidence.lowerCert⟩
    (abiObservationInput x)
  clock : LowerABIEndToEnd.ReachableDisplacedClockAt lowerPriv
    ⟨art.evidence.monoProg, art.evidence.rodata, art.result.rawProg, art.evidence.lowerCert⟩
    (abiObservationInput x)
  privSub : ∀ addr, lowerPriv (abiObservationInput x) addr → (abiObservationInput x).privateRegion addr
  runtimeAdm : RuntimeAdmissibility art.result.optProg art.result.entryCert art.result.helperCerts x
  inputRep : InputRep x s

/-- Transport `CursorScratchRuntimeObligations` across `CheckedArtifact.ofStrict`. -/
theorem CheckedCursorRuntimeObligations.ofStrict {env entry opts sz hex}
    {art : StrictElfArtifact env entry opts sz hex} {dispatch : Ptr → SolanaM Unit}
    {lowerPriv : Input → Ptr → Prop} {x : Input} {s : SvmState}
    (obs : CursorScratchRuntimeObligations art dispatch lowerPriv x s) :
    CheckedCursorRuntimeObligations (CheckedArtifact.ofStrict art) dispatch lowerPriv x s :=
  ⟨obs.cursorScratch, obs.sourceCorr, obs.scratch, obs.access, obs.frontier, obs.clock,
    obs.privSub, obs.runtimeAdm, obs.inputRep⟩

/-! ### 2. Machine Outcomes & Direct / Cursor-Scratch Refinement Wrappers -/

/-- Shared machine-level outcome for an environment-independent `CheckedArtifact`. -/
def CheckedOutcomeCore {sz hex} (art : CheckedArtifact sz hex) (hostRel : Host → Host → Prop)
    (x : Input) (rc : UInt64) (post : SvmState) : Prop :=
  ∃ (a : LoadedArtifact) (z : Output),
    a.elfBytes = art.result.elfBytes ∧ a.elfBytes.size = sz ∧ a.sha256Hex = hex ∧
    ArtifactBinding a art.result.insns art.result.optProg.rodata ∧
    MachineHalts art.result.insns art.result.optProg.rodata x z ∧
    z.retCode = rc ∧ hostRel z.finalHost post.toMeta ∧ AccMemEq (machineSvmState z) post ∧
    (∀ n, (machineRun art.result.insns art.result.optProg.rodata n (initState x)).status ≠ .trapped) ∧
    (∀ other, MachineHalts art.result.insns art.result.optProg.rodata x other → other = z)

/-- Direct-ABI machine outcome preserving exact `z.finalHost = post.toMeta`. -/
abbrev CheckedExactMachineOutcome {sz hex} (art : CheckedArtifact sz hex) :=
  CheckedOutcomeCore art Eq

/-- Cursor-scratch machine outcome preserving `observeHost` equality. -/
abbrev CheckedCursorMachineOutcome {sz hex} (art : CheckedArtifact sz hex) :=
  CheckedOutcomeCore art (fun h₁ h₂ => observeHost h₁ = observeHost h₂)

/-- Direct-ABI bridge: any `SolanaM.runEntry (dispatch x.ptr) s = (rc, post)` lifts to `art`. -/
theorem checked_refines_runEntry {sz hex} (art : CheckedArtifact sz hex)
    {dispatch : Ptr → SolanaM Unit} {lowerPriv : Input → Ptr → Prop}
    {x : Input} {s post : SvmState} {rc : UInt64}
    (obs : DirectRuntimeObligations art dispatch lowerPriv x s)
    (hRun : SolanaM.runEntry (dispatch x.ptr) s = (rc, post)) :
    CheckedExactMachineOutcome art x rc post :=
  checked_runtime_outcome art obs.sourceCorr
    (obs.lowerCond.imp id fun ⟨hpol, hs, ha, hp⟩ => ⟨hpol, lowerPriv, hs, ha, hp⟩)
    obs.runtimeAdm obs.inputRep hRun

/-- Direct-ABI dispatch-success specialization (`rc = 0`). -/
theorem checked_refines_dispatch_ok {sz hex} (art : CheckedArtifact sz hex)
    {dispatch : Ptr → SolanaM Unit} {lowerPriv : Input → Ptr → Prop}
    {x : Input} {s post : SvmState}
    (obs : DirectRuntimeObligations art dispatch lowerPriv x s)
    (hOk : dispatch x.ptr s = .ok () post) :
    CheckedExactMachineOutcome art x 0 post := by
  apply checked_refines_runEntry art obs
  unfold SolanaM.runEntry
  rw [hOk]

/-- Direct-ABI dispatch-error specialization: normalized nonzero return code on `art`. -/
theorem checked_refines_dispatch_err {sz hex} (art : CheckedArtifact sz hex)
    {dispatch : Ptr → SolanaM Unit} {lowerPriv : Input → Ptr → Prop}
    {x : Input} {s post : SvmState} {code : UInt64}
    (obs : DirectRuntimeObligations art dispatch lowerPriv x s)
    (hErr : dispatch x.ptr s = .err code post) :
    let norm := if code == 0 then Err.customBase else code
    CheckedExactMachineOutcome art x norm post ∧ norm ≠ 0 := by
  have hRun : SolanaM.runEntry (dispatch x.ptr) s =
      (if code == 0 then Err.customBase else code, post) := by
    unfold SolanaM.runEntry
    rw [hErr]
  refine ⟨checked_refines_runEntry art obs hRun, ?_⟩
  by_cases hz : code = 0
  · simp [hz, Err.customBase]
  · simp [hz]

/-- Cursor-scratch bridge: any `SolanaM.runEntry (dispatch x.ptr) s = (rc, post)` lifts to `art`. -/
theorem checked_cursor_refines_runEntry {sz hex} (art : CheckedArtifact sz hex)
    {dispatch : Ptr → SolanaM Unit} {lowerPriv : Input → Ptr → Prop}
    {x : Input} {s post : SvmState} {rc : UInt64}
    (obs : CheckedCursorRuntimeObligations art dispatch lowerPriv x s)
    (hRun : SolanaM.runEntry (dispatch x.ptr) s = (rc, post)) :
    CheckedCursorMachineOutcome art x rc post :=
  checked_runtime_outcome_cursor art obs.cursorScratch obs.sourceCorr obs.scratch obs.access
    obs.frontier obs.clock obs.privSub obs.runtimeAdm obs.inputRep hRun

/-- Cursor-scratch dispatch-success specialization (`rc = 0`). -/
theorem checked_cursor_refines_dispatch_ok {sz hex} (art : CheckedArtifact sz hex)
    {dispatch : Ptr → SolanaM Unit} {lowerPriv : Input → Ptr → Prop}
    {x : Input} {s post : SvmState}
    (obs : CheckedCursorRuntimeObligations art dispatch lowerPriv x s)
    (hOk : dispatch x.ptr s = .ok () post) :
    CheckedCursorMachineOutcome art x 0 post := by
  apply checked_cursor_refines_runEntry art obs
  unfold SolanaM.runEntry
  rw [hOk]

/-- Cursor-scratch dispatch-error specialization: normalized nonzero return code on `art`. -/
theorem checked_cursor_refines_dispatch_err {sz hex} (art : CheckedArtifact sz hex)
    {dispatch : Ptr → SolanaM Unit} {lowerPriv : Input → Ptr → Prop}
    {x : Input} {s post : SvmState} {code : UInt64}
    (obs : CheckedCursorRuntimeObligations art dispatch lowerPriv x s)
    (hErr : dispatch x.ptr s = .err code post) :
    let norm := if code == 0 then Err.customBase else code
    CheckedCursorMachineOutcome art x norm post ∧ norm ≠ 0 := by
  have hRun : SolanaM.runEntry (dispatch x.ptr) s =
      (if code == 0 then Err.customBase else code, post) := by
    unfold SolanaM.runEntry
    rw [hErr]
  refine ⟨checked_cursor_refines_runEntry art obs hRun, ?_⟩
  by_cases hz : code = 0
  · simp [hz, Err.customBase]
  · simp [hz]

/-! ### 3. `Chain`-Transaction Lifts over `CheckedArtifact` -/

/-- Direct-ABI `Chain`-transaction lift from `executeChainTxnWithCpiSp` to `CheckedArtifact`. -/
theorem lift_chain_txn_to_checked_elf {sz hex} (art : CheckedArtifact sz hex)
    {dispatch : Ptr → SolanaM Unit} {lowerPriv : Input → Ptr → Prop}
    {c : Chain} {progId : Pubkey} {metas : List TxAccMeta}
    {signers : List Pubkey} {ix : ByteArray} {cpi : VerifyCpiHandler} {initSp : UInt64}
    {x : Input} {post : SvmState} (hPtr : x.ptr = ACC_MEM_LO)
    (obs : DirectRuntimeObligations art dispatch lowerPriv x
      (serializeTxWithCpiSp c metas signers ix progId cpi initSp))
    (hOk : dispatch ACC_MEM_LO
      (serializeTxWithCpiSp c metas signers ix progId cpi initSp) = .ok () post)
    (hFit : CommitSlotsInAccMem c metas signers post) :
    ∃ (a : LoadedArtifact) (z : Output),
      a.elfBytes = art.result.elfBytes ∧ a.elfBytes.size = sz ∧ a.sha256Hex = hex ∧
      ArtifactBinding a art.result.insns art.result.optProg.rodata ∧
      MachineHalts art.result.insns art.result.optProg.rodata x z ∧ z.retCode = 0 ∧
      commitTx c metas signers (machineSvmState z) =
        executeChainTxnWithCpiSp c progId dispatch metas signers ix cpi initSp ∧
      (∀ n, (machineRun art.result.insns art.result.optProg.rodata n (initState x)).status ≠
        .trapped) ∧
      (∀ other, MachineHalts art.result.insns art.result.optProg.rodata x other → other = z) := by
  obtain ⟨a, z, hBytes, hSz, hSha, hBind, hHalts, hRc, _, hMem, hFault, hDet⟩ :=
    checked_refines_dispatch_ok art obs (hPtr ▸ hOk)
  refine ⟨a, z, hBytes, hSz, hSha, hBind, hHalts, hRc, ?_, hFault, hDet⟩
  rw [hMem.commitTx_eq hFit]
  simp only [executeChainTxnWithCpiSp, hOk]

/-- Cursor-scratch `Chain`-transaction lift from `executeChainTxnWithCpiSp` to `CheckedArtifact`. -/
theorem lift_chain_txn_cursor_to_checked_elf {sz hex} (art : CheckedArtifact sz hex)
    {dispatch : Ptr → SolanaM Unit} {lowerPriv : Input → Ptr → Prop}
    {c : Chain} {progId : Pubkey} {metas : List TxAccMeta}
    {signers : List Pubkey} {ix : ByteArray} {cpi : VerifyCpiHandler} {initSp : UInt64}
    {x : Input} {post : SvmState} (hPtr : x.ptr = ACC_MEM_LO)
    (obs : CheckedCursorRuntimeObligations art dispatch lowerPriv x
      (serializeTxWithCpiSp c metas signers ix progId cpi initSp))
    (hOk : dispatch ACC_MEM_LO
      (serializeTxWithCpiSp c metas signers ix progId cpi initSp) = .ok () post)
    (hFit : CommitSlotsInAccMem c metas signers post) :
    ∃ (a : LoadedArtifact) (z : Output),
      a.elfBytes = art.result.elfBytes ∧ a.elfBytes.size = sz ∧ a.sha256Hex = hex ∧
      ArtifactBinding a art.result.insns art.result.optProg.rodata ∧
      MachineHalts art.result.insns art.result.optProg.rodata x z ∧ z.retCode = 0 ∧
      commitTx c metas signers (machineSvmState z) =
        executeChainTxnWithCpiSp c progId dispatch metas signers ix cpi initSp ∧
      (∀ n, (machineRun art.result.insns art.result.optProg.rodata n (initState x)).status ≠
        .trapped) ∧
      (∀ other, MachineHalts art.result.insns art.result.optProg.rodata x other → other = z) := by
  obtain ⟨a, z, hBytes, hSz, hSha, hBind, hHalts, hRc, _, hMem, hFault, hDet⟩ :=
    checked_cursor_refines_dispatch_ok art obs (hPtr ▸ hOk)
  refine ⟨a, z, hBytes, hSz, hSha, hBind, hHalts, hRc, ?_, hFault, hDet⟩
  rw [hMem.commitTx_eq hFit]
  simp only [executeChainTxnWithCpiSp, hOk]

/-- Lift a canonical `executeChainTxnWithCpi` transaction to cursor-scratch `CheckedArtifact`
    via `StackSpAccAgreement` at an admissible `initSp`. -/
theorem lift_chain_txn_canon_cursor_to_checked_elf {sz hex} (art : CheckedArtifact sz hex)
    {dispatch : Ptr → SolanaM Unit} {lowerPriv : Input → Ptr → Prop}
    {c : Chain} {progId : Pubkey} {metas : List TxAccMeta}
    {signers : List Pubkey} {ix : ByteArray} {cpi : VerifyCpiHandler} {initSp : UInt64}
    {x : Input} {postCanon : SvmState} (hPtr : x.ptr = ACC_MEM_LO)
    (obs : CheckedCursorRuntimeObligations art dispatch lowerPriv x
      (serializeTxWithCpiSp c metas signers ix progId cpi initSp))
    (hCanon : dispatch ACC_MEM_LO (serializeTxWithCpi c metas signers ix progId cpi) =
      .ok () postCanon)
    (hAgree : StackSpAccAgreement dispatch ACC_MEM_LO
      (serializeTxWithCpi c metas signers ix progId cpi)
      (serializeTxWithCpiSp c metas signers ix progId cpi initSp))
    (hFit : CommitSlotsInAccMem c metas signers postCanon) :
    ∃ (a : LoadedArtifact) (z : Output),
      a.elfBytes = art.result.elfBytes ∧ a.elfBytes.size = sz ∧ a.sha256Hex = hex ∧
      ArtifactBinding a art.result.insns art.result.optProg.rodata ∧
      MachineHalts art.result.insns art.result.optProg.rodata x z ∧ z.retCode = 0 ∧
      commitTx c metas signers (machineSvmState z) =
        executeChainTxnWithCpi c progId dispatch metas signers ix cpi ∧
      (∀ n, (machineRun art.result.insns art.result.optProg.rodata n (initState x)).status ≠
        .trapped) ∧
      (∀ other, MachineHalts art.result.insns art.result.optProg.rodata x other → other = z) := by
  obtain ⟨postSp, hSpOk, hAccEq⟩ := hAgree postCanon hCanon
  obtain ⟨a, z, hBytes, hSz, hSha, hBind, hHalts, hRc, _, hMem, hFault, hDet⟩ :=
    checked_cursor_refines_dispatch_ok art obs (hPtr ▸ hSpOk)
  refine ⟨a, z, hBytes, hSz, hSha, hBind, hHalts, hRc, ?_, hFault, hDet⟩
  rw [(hMem.trans hAccEq).commitTx_eq hFit]
  simp only [executeChainTxnWithCpi, hCanon]

/-! ### 4. Concrete Kernel-Checked `CheckedArtifact` Non-Vacuity Witnesses

    Constructed directly from reified production compiler outputs with ZERO `Lean.Environment`
    and ZERO `compileEntrypointCertifiedStrict` hypotheses. -/

/-- Kernel-checked `CheckedArtifact` for the real unary constant-success sBPF ELF. -/
def constantCheckedArtifact :
    CheckedArtifact CertifiedEndToEnd.constantResult.elfBytes.size
      (sha256Hex CertifiedEndToEnd.constantResult.elfBytes) where
  result := CertifiedEndToEnd.constantResult
  evidence := CertifiedEndToEnd.constantEvidence
  elfSha256 := CertificateSHA256.sha256 CertifiedEndToEnd.constantResult.elfBytes
  lowerAccepted := by decide +kernel
  optAccepted := CertifiedEndToEnd.constant_frontend.2
  machineAccepted := CertifiedEndToEnd.constant_accepts.1
  insnsEq := CertifiedEndToEnd.constant_emits
  imageAccepted := CertifiedEndToEnd.constant_accepts.2
  sha256_eq := rfl
  size_eq := rfl
  digest_eq := rfl

/-- Kernel-checked `CheckedArtifact` for the real 408-byte checked-counter sBPF ELF. -/
def counterCheckedArtifact :
    CheckedArtifact 408 (sha256Hex CertifiedEndToEnd.checkedResult.elfBytes) where
  result := CertifiedEndToEnd.checkedResult
  evidence := CertifiedEndToEnd.checkedEvidence
  elfSha256 := CertificateSHA256.sha256 CertifiedEndToEnd.checkedResult.elfBytes
  lowerAccepted := by decide +kernel
  optAccepted := CertifiedEndToEnd.checked_frontend.2
  machineAccepted := CertifiedEndToEnd.checked_accepts.2.1
  insnsEq := CertifiedEndToEnd.checked_emits
  imageAccepted := CertifiedEndToEnd.checked_accepts.2.2
  sha256_eq := rfl
  size_eq := CertifiedEndToEnd.checked_accepts.1
  digest_eq := rfl

/-- Concrete loaded-artifact binding witness for the 408-byte checked counter (no `Environment`). -/
theorem counter_checked_loaded_artifact :
    ∃ a : LoadedArtifact,
      a.elfBytes = CertifiedEndToEnd.checkedResult.elfBytes ∧
      a.elfBytes.size = 408 ∧
      a.sha256Hex = sha256Hex CertifiedEndToEnd.checkedResult.elfBytes ∧
      ArtifactBinding a CertifiedEndToEnd.checkedResult.insns
        CertifiedEndToEnd.checkedResult.optProg.rodata :=
  counterCheckedArtifact.loadedArtifact

private def constantBlock : Block := CertifiedEndToEnd.constantResult.optProg.entry.blocks[0]!

private def ConstantFlatLocation : Location → Prop
  | .block bid => bid = 0
  | .stmts ss => ss = [.constImm 1 0] ∨ ss = []

private theorem constant_reach {x f fc d saved loc ir env}
    (h : Reach CertifiedEndToEnd.constantResult.optProg CertifiedEndToEnd.constantResult.entryCert
      [] x f fc d saved loc ir env) :
    f = CertifiedEndToEnd.constantResult.optProg.entry ∧
      fc = CertifiedEndToEnd.constantResult.entryCert ∧
      d = 0 ∧ saved = [] ∧ ir.stackPtr = x.initStackSp ∧ ConstantFlatLocation loc := by
  induction h with
  | entry => exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  | body hr hb ih =>
    obtain ⟨rfl, rfl, rfl, rfl, hsp, hloc⟩ := ih
    change _ = 0 at hloc
    subst hloc
    change some constantBlock = _ at hb
    cases hb
    exact ⟨rfl, rfl, rfl, rfl, hsp, Or.inl rfl⟩
  | plain hr he ih =>
    obtain ⟨rfl, rfl, rfl, rfl, hsp, hloc⟩ := ih
    rcases hloc with hloc | hloc
    · cases hloc
      cases he
      exact ⟨rfl, rfl, rfl, rfl, hsp, Or.inr rfl⟩
    · cases hloc
  | syscall hr he ih =>
    rcases ih.2.2.2.2.2 with hloc | hloc
    all_goals cases hloc
  | callee hr hf ha hc hn ih => cases hc
  | resume hr hf ha he ih =>
    rcases ih.2.2.2.2.2 with hloc | hloc
    all_goals cases hloc
  | jump hr hb he hj ht ha ih =>
    obtain ⟨rfl, rfl, rfl, rfl, hsp, hloc⟩ := ih
    change _ = 0 at hloc
    subst hloc
    change some constantBlock = _ at hb
    cases hb
    cases hj

/-- End-to-end kernel-checked non-vacuity witness: `constantCheckedArtifact` refines
    `constOkEntry` on any serialized transaction at `initSp = STACK_MEM_LO + 4096`,
    with ZERO `Lean.Environment` and ZERO `compileEntrypointCertifiedStrict`. -/
theorem constant_checked_refines_nonvacuous
    (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey)
    (ix : ByteArray) (progId : Pubkey) (cpi : VerifyCpiHandler) :
    let initSp : UInt64 := STACK_MEM_LO + 4096
    let s := serializeTxWithCpiSp c metas signers ix progId cpi initSp
    let x : Input := {
      ptr := ACC_MEM_LO
      initMem := s.mem
      initStackSp := initSp
      hostState := s.toMeta
      rodataBase := 0
      privateRegion := fun _ => False }
    CheckedExactMachineOutcome constantCheckedArtifact x 0 s := by
  dsimp only
  let initSp : UInt64 := STACK_MEM_LO + 4096
  let s := serializeTxWithCpiSp c metas signers ix progId cpi initSp
  let x : Input := {
    ptr := ACC_MEM_LO
    initMem := s.mem
    initStackSp := initSp
    hostState := s.toMeta
    rodataBase := 0
    privateRegion := fun _ => False }
  have hAdm : RuntimeAdmissibility constantCheckedArtifact.result.optProg
      constantCheckedArtifact.result.entryCert constantCheckedArtifact.result.helperCerts x := by
    apply RuntimeAdmissibility.ofGlobal
    · change (STACK_MEM_LO + 4096).toNat % 8 = 0
      decide
    · change STACK_MEM_LO.toNat +
          ProgramBlockRefinement.fcTotal CertifiedEndToEnd.constantResult.entryCert ≤
        (STACK_MEM_LO + 4096).toNat
      decide
    · change (STACK_MEM_LO + 4096).toNat ≤ STACK_MEM_HI.toNat
      decide
    · change 4096 ≤ (STACK_MEM_LO + 4096).toNat
      decide
    · change ACC_MEM_LO.toNat ≤ ACC_MEM_LO.toNat
      decide
    · intro _ _ hp
      exact hp
    · intro i hi
      change i < 0 at hi
      omega
    · intro f fc d saved loc ir env hr
      obtain ⟨rfl, rfl, rfl, rfl, hsp, _⟩ := constant_reach hr
      refine ⟨?_, by decide, ?_, ?_, ?_, ?_, ?_⟩
      · simpa using hsp
      · change (STACK_MEM_LO + 4096).toNat + 4096 * 0 < 2 ^ 64
        decide
      · rw [hsp]
        change STACK_MEM_LO.toNat +
            ProgramBlockRefinement.fcTotal CertifiedEndToEnd.constantResult.entryCert ≤
          (STACK_MEM_LO + 4096).toNat
        decide
      · rw [hsp]
        change (STACK_MEM_LO + 4096).toNat ≤ STACK_MEM_HI.toNat
        decide
      · intro a ha
        exact False.elim (empty_spill ir.stackPtr a ha)
      · intro fr hf
        cases hf
    · intro f fc d saved stmt ss ir env hr
      obtain ⟨_, _, _, _, _, hloc⟩ := constant_reach hr
      rcases hloc with hloc | hloc
      · cases hloc
        trivial
      · cases hloc
    · intro f fc d saved dst sym args ss ir env hr
      rcases (constant_reach hr).2.2.2.2.2 with hloc | hloc
      all_goals cases hloc
  have obs : DirectRuntimeObligations constantCheckedArtifact constOkEntry
      LowerScratchObs.EmptyPrivate x s := {
    sourceCorr := CertifiedEndToEnd.constant_correspondence
    lowerCond := Or.inl CertifiedEndToEnd.constant_frontend.1
    runtimeAdm := hAdm
    inputRep := ⟨rfl, rfl, rfl⟩ }
  exact checked_refines_dispatch_ok constantCheckedArtifact obs rfl

end LeanSVM.Verify.CheckedProgramAuto

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Compiler.CheckedArtifact."
  LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.CheckedProgramAuto."
