/-
  LeanSVM.Compiler.CheckedArtifact
  Environment-independent checked compiler artifact bound to its expected byte size
  and pure FIPS 180-4 SHA-256 hex digest.

  Stores concrete compiler evidence and validator acceptance directly, with no
  `Lean.Environment` parameter and no `compileEntrypointCertifiedStrict` equation.
  Strictly pure Lean 4 kernel proofs (`[propext, Classical.choice, Quot.sound]` only).
-/
import LeanSVM.Compiler.CertifiedAdmissibilityCore
import LeanSVM.Verify.Hygiene

set_option autoImplicit false

namespace LeanSVM.Compiler

open LeanSVM LeanSVM.Verify
open LowerObservation LowerSource LowerSemantics EntrypointSemantics
open ProgramRefinement ProgramMachine ProgramEndToEnd
open LowerScratchObs CertifiedElf CertifiedEmission CertifiedAdmissibility
open CertificateSHA256

/-- Environment-independent checked sBPF ELF artifact bound to its expected byte size
    and pure FIPS 180-4 SHA-256 hex digest. -/
structure CheckedArtifact (expectedSize : Nat) (expectedSha256Hex : String) where
  result : CertifiedCompileResult
  evidence : LowerEvidence
  elfSha256 : ByteArray
  lowerAccepted :
    (if evidence.cursorScratch then
      LowerABIEndToEnd.validateLowerProgramABICursorScratch
        evidence.monoProg evidence.rodata result.rawProg evidence.lowerCert
    else
      LowerABIEndToEnd.validateLowerProgramABI
        evidence.monoProg evidence.rodata result.rawProg evidence.lowerCert) = true
  optAccepted :
    OptimizeProofs.validateOptProgram result.rawProg result.optProg result.optCert = true
  machineAccepted :
    validateMachineProgram result.optProg result.entryCert result.helperCerts = true
  insnsEq :
    result.insns = certifiedInsns result.optProg result.entryCert result.helperCerts
  imageAccepted :
    checkCertifiedImage result = true
  sha256_eq : CertificateSHA256.sha256 result.elfBytes = elfSha256
  size_eq : result.elfBytes.size = expectedSize
  digest_eq : CertificateSHA256.toHex elfSha256 = expectedSha256Hex

namespace CheckedArtifact

/-- Forget `Lean.Environment` and `compileEntrypointCertifiedStrict` from a strict compile result. -/
def ofStrictCompile {sz hex}
    (env : Lean.Environment) (entry : Lean.Name) (opts : CompileOptions)
    (r : CertifiedCompileResult) (ev : LowerEvidence) (elfSha256 : ByteArray)
    (compiled : compileEntrypointCertifiedStrict env entry opts = .ok r)
    (hasEvidence : r.lowerEvidence? = some ev)
    (sha256_eq : CertificateSHA256.sha256 r.elfBytes = elfSha256)
    (size_eq : r.elfBytes.size = sz)
    (digest_eq : CertificateSHA256.toHex elfSha256 = hex) : CheckedArtifact sz hex where
  result := r
  evidence := ev
  elfSha256 := elfSha256
  lowerAccepted := by
    obtain ⟨ev', hev', _, _, hv, _, _⟩ :=
      Proofs.compileEntrypointCertified_certifies_lower env entry opts r compiled
    have hEq : ev' = ev := Option.some.inj (hev'.symm.trans hasEvidence)
    exact hEq ▸ hv
  optAccepted :=
    (Proofs.compileEntrypointCertifiedWith_certifies_all .strict env entry opts r compiled).2.1
  machineAccepted :=
    (CertifiedEndToEnd.strict_checks env entry opts r compiled).1
  insnsEq := by
    obtain ⟨c, hcore, _, hp, _, hec, hhs, hi', _, _, _, _, _, _⟩ :=
      Proofs.compileEntrypointCertifiedWith_facts .strict env entry opts r compiled
    rw [hi', hp, hec, hhs]
    exact (Proofs.compileEntrypointCertifiedCore_facts env entry c hcore).2.2.2.2.2.2.2
  imageAccepted :=
    (CertifiedEndToEnd.strict_checks env entry opts r compiled).2
  sha256_eq := sha256_eq
  size_eq := size_eq
  digest_eq := digest_eq

theorem elfSha256_size {sz hex} (art : CheckedArtifact sz hex) : art.elfSha256.size = 32 :=
  art.sha256_eq ▸ CertificateSHA256.sha256_size art.result.elfBytes

theorem sha256Hex_eq {sz hex} (art : CheckedArtifact sz hex) :
    sha256Hex art.result.elfBytes = hex := by
  unfold sha256Hex
  rw [art.sha256_eq, art.digest_eq]

theorem certifiedImage {sz hex} (art : CheckedArtifact sz hex) :
    CertifiedImage art.result.elfBytes art.result.insns art.result.optProg.rodata :=
  checkCertifiedImage_sound art.result art.imageAccepted

theorem loadedArtifact {sz hex} (art : CheckedArtifact sz hex) :
    ∃ a : LoadedArtifact, a.elfBytes = art.result.elfBytes ∧ a.elfBytes.size = sz ∧
      a.sha256Hex = hex ∧ ArtifactBinding a art.result.insns art.result.optProg.rodata := by
  obtain ⟨a, hBytes, hBind⟩ := artifact_of_certifiedImage art.certifiedImage
  exact ⟨a, hBytes, hBytes ▸ art.size_eq,
    hBind.1.trans ((congrArg sha256Hex hBytes).trans art.sha256Hex_eq), hBind⟩

/-- Direct-ABI runtime refinement from a `CheckedArtifact` (no `Lean.Environment` needed).
    Reuses `strict_runtime_outcome_of_checked` and binds exact size and SHA-256 hex digest. -/
theorem checked_runtime_outcome {sz hex} (art : CheckedArtifact sz hex) {f : Entrypoint}
    (hs : SourceCorrespondence f art.evidence.monoProg art.evidence.rodata)
    {x : Input} {s post : SvmState} {rc : UInt64}
    (hlower : CertifiedEndToEnd.LowerEvidence.RefinementConditions
      art.evidence art.result.rawProg (abiObservationInput x))
    (ha : RuntimeAdmissibility art.result.optProg art.result.entryCert art.result.helperCerts x)
    (hi : InputRep x s) (hr : SolanaM.runEntry (f x.ptr) s = (rc, post)) :
    ∃ a z, a.elfBytes = art.result.elfBytes ∧ a.elfBytes.size = sz ∧ a.sha256Hex = hex ∧
      ArtifactBinding a art.result.insns art.result.optProg.rodata ∧
      MachineHalts art.result.insns art.result.optProg.rodata x z ∧
      z.retCode = rc ∧ z.finalHost = post.toMeta ∧
      (∀ addr, ACC_MEM_LO.toNat ≤ addr.toNat → z.finalMem addr = post.mem addr) ∧
      (∀ n, (machineRun art.result.insns art.result.optProg.rodata n (initState x)).status ≠
        .trapped) ∧
      (∀ other, MachineHalts art.result.insns art.result.optProg.rodata x other → other = z) := by
  obtain ⟨a, z, hBytes, hBind, hHalts, hRc, hHost, hMem, hFault, hDet⟩ :=
    strict_runtime_outcome_of_checked art.lowerAccepted art.optAccepted art.machineAccepted
      art.imageAccepted art.insnsEq hs hlower ha hi hr
  exact ⟨a, z, hBytes, hBytes ▸ art.size_eq,
    hBind.1.trans ((congrArg sha256Hex hBytes).trans art.sha256Hex_eq),
    hBind, hHalts, hRc, hHost, hMem, hFault, hDet⟩

/-- Cursor-scratch runtime refinement from a `CheckedArtifact` (no `Lean.Environment` needed).
    Preserves exact return code, all non-cursor host effects (`observeHost`), every account byte,
    fault freedom, determinism, and exact ELF size/SHA-256 binding. -/
theorem checked_runtime_outcome_cursor {sz hex} (art : CheckedArtifact sz hex) {f : Entrypoint}
    (hcurFlag : art.evidence.cursorScratch = true)
    (hs : SourceCorrespondence f art.evidence.monoProg art.evidence.rodata)
    {x : Input} {s post : SvmState} {rc : UInt64}
    {priv : Input → Ptr → Prop}
    (hscratch : LowerABIEndToEnd.ReachableScratchAt priv
      ⟨art.evidence.monoProg, art.evidence.rodata, art.result.rawProg, art.evidence.lowerCert⟩
      (abiObservationInput x))
    (haccess : ∀ st, LowerSemantics.MonoStepStar art.evidence.monoProg art.evidence.rodata
      (LowerSemantics.MonoState.init art.evidence.monoProg (abiObservationInput x)) st →
      LowerCursorDisplaced.BoundaryLoadsOutsidePrivate
        ⟨art.evidence.monoProg, art.evidence.rodata, art.result.rawProg, art.evidence.lowerCert⟩
        { abiObservationInput x with privateRegion := priv (abiObservationInput x) } st)
    (hfrontier : LowerABIEndToEnd.Cursor.ReachableFrontierAt
      ⟨art.evidence.monoProg, art.evidence.rodata, art.result.rawProg, art.evidence.lowerCert⟩
      (abiObservationInput x))
    (hclock : LowerABIEndToEnd.ReachableDisplacedClockAt priv
      ⟨art.evidence.monoProg, art.evidence.rodata, art.result.rawProg, art.evidence.lowerCert⟩
      (abiObservationInput x))
    (hprivate : ∀ addr, priv (abiObservationInput x) addr → (abiObservationInput x).privateRegion addr)
    (ha : RuntimeAdmissibility art.result.optProg art.result.entryCert art.result.helperCerts x)
    (hi : InputRep x s) (hr : SolanaM.runEntry (f x.ptr) s = (rc, post)) :
    ∃ a z, a.elfBytes = art.result.elfBytes ∧ a.elfBytes.size = sz ∧ a.sha256Hex = hex ∧
      ArtifactBinding a art.result.insns art.result.optProg.rodata ∧
      MachineHalts art.result.insns art.result.optProg.rodata x z ∧
      z.retCode = rc ∧ observeHost z.finalHost = observeHost post.toMeta ∧
      (∀ addr, ACC_MEM_LO.toNat ≤ addr.toNat → z.finalMem addr = post.mem addr) ∧
      (∀ n, (machineRun art.result.insns art.result.optProg.rodata n (initState x)).status ≠
        .trapped) ∧
      (∀ other, MachineHalts art.result.insns art.result.optProg.rodata x other → other = z) := by
  let xa := abiObservationInput x
  have hv' : LowerABIEndToEnd.validateLowerProgramABICursorScratch
      art.evidence.monoProg art.evidence.rodata art.result.rawProg art.evidence.lowerCert = true := by
    simpa [hcurFlag] using art.lowerAccepted
  have hl := LowerABIEndToEnd.validateLowerProgramABICursorScratch_sound_at
    _ _ _ _ priv xa hv' hscratch haccess hfrontier hclock
  obtain ⟨y, hy, hrep⟩ := hs xa s hi rc post hr
  obtain ⟨z, hz, hobs⟩ := compose_validated_lower_and_machine_cursor_obs
    (spillPriv := fun _ => x.privateRegion) hl art.optAccepted art.machineAccepted
    (machineAdmissible_of_runtime ha) hy
  have hz' : MachineHalts art.result.insns art.result.optProg.rodata x z := by
    rwa [art.insnsEq]
  have hsep : ∀ addr, ¬ xa.privateRegion addr →
      ¬ CombinedPrivate priv (fun _ => x.privateRegion) xa addr := by
    intro addr hvisible hp
    exact hp.elim (fun h => hvisible (hprivate addr h)) (fun h => hvisible (Or.inr h))
  have hsourceObs : ObsEq xa ⟨rc, post.mem, post.toMeta⟩ y :=
    ⟨hrep.1.symm, hrep.2.1.symm, MemAgreeOutside.symm hrep.2.2⟩
  have hout : CursorObsEq xa ⟨rc, post.mem, post.toMeta⟩ z :=
    hsourceObs.cursor.trans ⟨hobs.1, hobs.2.1, fun addr hv => hobs.2.2 addr (hsep addr hv)⟩
  obtain ⟨a, hBytes, hBind⟩ := artifact_of_certifiedImage art.certifiedImage
  exact ⟨a, z, hBytes, hBytes ▸ art.size_eq,
    hBind.1.trans ((congrArg sha256Hex hBytes).trans art.sha256Hex_eq),
    hBind, hz', hout.1.symm, hout.2.1.symm,
    fun addr had => (hout.2.2 addr (abiObservationInput_account_visible ha addr had)).symm,
    machineHalts_fault_free hz', fun other ho => machineHalts_deterministic _ _ _ _ _ ho hz'⟩

end CheckedArtifact

end LeanSVM.Compiler

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Compiler.CheckedArtifact."
