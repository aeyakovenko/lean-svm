import Examples.StrictFallibleReplay.PackedFallibleReadback
import Examples.StrictFallibleReplay.PackedFallibleSerialized

namespace Examples.StrictFallibleReplay

open LeanSVM LeanSVM.Compiler LowerSource LowerCertificate LowerABIEndToEnd

theorem packedFallible_strict_lower :
    validateLowerProgramABI packedFallibleStrictEvidence.monoProg packedFallibleStrictEvidence.rodata
      packedFallibleStrict.rawProg packedFallibleStrictEvidence.lowerCert = true := by
  decide +kernel

theorem packedFallible_strict_machine :
    ProgramEndToEnd.validateMachineProgram packedFallibleStrict.optProg packedFallibleStrict.entryCert
      packedFallibleStrict.helperCerts = true := by
  change ProgramEndToEnd.validateMachineProgram packedFallibleBackend.1 packedFallibleBackend.2.1
    packedFallibleBackend.2.2.1 = true
  cbv

theorem packedFallible_strict_assembly :
    SBPF.assemble packedFallibleStrict.insns (if packedFallibleStrict.optProg.rodata.size > 0 then 8 else 0)
      packedFallibleStrict.optProg.rodata.size = .ok packedFallibleAssembly := by
  decide +kernel

theorem packedFallible_strict_image :
    CertifiedElf.checkElfImage packedFallibleStrict.elfBytes packedFallibleStrict.insns
      packedFallibleStrict.optProg.rodata = true :=
  CertifiedElf.CertifiedImage.check
    ⟨⟨_, packedFallible_strict_assembly, packedFallible_strict_readback⟩, _, packedFallible_strict_serialized⟩

/-- Independent kernel acceptance of all three strict validation stages. -/
theorem packedFallible_strict_checks :
    validateLowerProgramABI packedFallibleStrictEvidence.monoProg packedFallibleStrictEvidence.rodata
      packedFallibleStrict.rawProg packedFallibleStrictEvidence.lowerCert = true ∧
    ProgramEndToEnd.validateMachineProgram packedFallibleStrict.optProg packedFallibleStrict.entryCert
      packedFallibleStrict.helperCerts = true ∧
    CertifiedElf.checkElfImage packedFallibleStrict.elfBytes packedFallibleStrict.insns
      packedFallibleStrict.optProg.rodata = true :=
  ⟨packedFallible_strict_lower, packedFallible_strict_machine, packedFallible_strict_image⟩

/-- Complete ELF bytes and their SHA-256 identifier are bound together, without digest injectivity. -/
theorem packedFallible_strict_artifact :
    ∃ a : CertifiedAdmissibility.LoadedArtifact, a.elfBytes = packedFallibleStrict.elfBytes ∧
      a.sha256Hex = CertifiedAdmissibility.sha256Hex packedFallibleStrict.elfBytes ∧
      CertifiedAdmissibility.ArtifactBinding a packedFallibleStrict.insns packedFallibleStrict.optProg.rodata := by
  obtain ⟨a, he, hb⟩ := CertifiedAdmissibility.artifact_of_certifiedImage
    (CertifiedElf.checkElfImage_sound _ _ _ packedFallible_strict_checks.2.2)
  exact ⟨a, he, hb.1.trans (congrArg CertifiedAdmissibility.sha256Hex he), hb⟩

/-- The canonical SHA-256 sidecar can be issued for the exact strict compiler output. -/
theorem packedFallible_strict_issuance : CertificateArtifact.canIssue packedFallibleStrict = true := by
  have he : packedFallibleStrict.lowerEvidence? = some packedFallibleStrictEvidence := rfl
  have ht : packedFallibleStrict.translationValid = true := rfl
  have hf : packedFallibleStrict.lowerValid = true ∧ packedFallibleStrict.optValid = true ∧
      packedFallibleStrict.refinementValid = true := ⟨rfl, rfl, rfl⟩
  have ho : OptimizeProofs.validateOptProgram packedFallibleStrict.rawProg packedFallibleStrict.optProg
      packedFallibleStrict.optCert = true := by decide +kernel
  have hi : packedFallibleStrict.insns = CertifiedEmission.certifiedInsns packedFallibleStrict.optProg
      packedFallibleStrict.entryCert packedFallibleStrict.helperCerts := by
    change packedFallibleBackend.2.2.2 = CertifiedEmission.certifiedInsns packedFallibleBackend.1
      packedFallibleBackend.2.1 packedFallibleBackend.2.2.1
    cbv
  simp only [CertificateArtifact.canIssue, ht, he, ↓reduceIte, packedFallible_strict_checks.1,
    hf.1, hf.2.1, hf.2.2, packedFallible_strict_checks.2.1,
    CertifiedElf.checkCertifiedImage, packedFallible_strict_checks.2.2, ho]
  change (packedFallibleStrict.insns == CertifiedEmission.certifiedInsns packedFallibleStrict.optProg
    packedFallibleStrict.entryCert packedFallibleStrict.helperCerts) = true
  rw [← hi]
  change (packedFallibleBackend.2.2.2 == packedFallibleBackend.2.2.2) = true
  cbv

theorem packedFallible_strict_sidecar :
    CertificateArtifact.checkCertificate packedFallibleStrict
      (CertificateArtifact.certificateBytes packedFallibleStrict) = true :=
  CertificateArtifact.checkCertificate_self _ packedFallible_strict_issuance

/-- Pinned SHA-256 of every byte of the strict ELF, independently reduced in the kernel. -/
theorem packedFallible_strict_sha256 :
    CertifiedAdmissibility.sha256Hex packedFallibleStrict.elfBytes =
      "80a9dad7c42c14db5fb5fc7b50050d12fbcca378ad0cd8fd332d1f6550d6028b" := by
  decide +kernel

end Examples.StrictFallibleReplay
