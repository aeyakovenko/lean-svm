import Examples.StrictFallibleReplay.EvilReadback
import Examples.StrictFallibleReplay.EvilSerialized

namespace Examples.StrictFallibleReplay

open LeanSVM LeanSVM.Compiler LowerSource LowerCertificate LowerABIEndToEnd

theorem evil_strict_lower :
    validateLowerProgramABI evilStrictEvidence.monoProg evilStrictEvidence.rodata
      evilStrict.rawProg evilStrictEvidence.lowerCert = true := by
  decide +kernel

theorem evil_strict_machine :
    ProgramEndToEnd.validateMachineProgram evilStrict.optProg evilStrict.entryCert
      evilStrict.helperCerts = true := by
  change ProgramEndToEnd.validateMachineProgram evilBackend.1 evilBackend.2.1
    evilBackend.2.2.1 = true
  cbv

theorem evil_strict_assembly :
    SBPF.assemble evilStrict.insns (if evilStrict.optProg.rodata.size > 0 then 8 else 0)
      evilStrict.optProg.rodata.size = .ok evilAssembly := by
  decide +kernel

theorem evil_strict_image :
    CertifiedElf.checkElfImage evilStrict.elfBytes evilStrict.insns evilStrict.optProg.rodata = true :=
  CertifiedElf.CertifiedImage.check
    ⟨⟨_, evil_strict_assembly, evil_strict_readback⟩, _, evil_strict_serialized⟩

/-- Independent kernel acceptance of all three strict validation stages. -/
theorem evil_strict_checks :
    validateLowerProgramABI evilStrictEvidence.monoProg evilStrictEvidence.rodata
      evilStrict.rawProg evilStrictEvidence.lowerCert = true ∧
    ProgramEndToEnd.validateMachineProgram evilStrict.optProg evilStrict.entryCert
      evilStrict.helperCerts = true ∧
    CertifiedElf.checkElfImage evilStrict.elfBytes evilStrict.insns evilStrict.optProg.rodata = true :=
  ⟨evil_strict_lower, evil_strict_machine, evil_strict_image⟩

/-- Complete ELF bytes and their SHA-256 identifier are bound together, without digest injectivity. -/
theorem evil_strict_artifact :
    ∃ a : CertifiedAdmissibility.LoadedArtifact, a.elfBytes = evilStrict.elfBytes ∧
      a.sha256Hex = CertifiedAdmissibility.sha256Hex evilStrict.elfBytes ∧
      CertifiedAdmissibility.ArtifactBinding a evilStrict.insns evilStrict.optProg.rodata := by
  obtain ⟨a, he, hb⟩ := CertifiedAdmissibility.artifact_of_certifiedImage
    (CertifiedElf.checkElfImage_sound _ _ _ evil_strict_checks.2.2)
  exact ⟨a, he, hb.1.trans (congrArg CertifiedAdmissibility.sha256Hex he), hb⟩

/-- The canonical SHA-256 sidecar can be issued for the exact strict compiler output. -/
theorem evil_strict_issuance : CertificateArtifact.canIssue evilStrict = true := by
  have he : evilStrict.lowerEvidence? = some evilStrictEvidence := rfl
  have ht : evilStrict.translationValid = true := rfl
  have hf : evilStrict.lowerValid = true ∧ evilStrict.optValid = true ∧
      evilStrict.refinementValid = true := ⟨rfl, rfl, rfl⟩
  have ho : OptimizeProofs.validateOptProgram evilStrict.rawProg evilStrict.optProg
      evilStrict.optCert = true := by decide +kernel
  have hi : evilStrict.insns = CertifiedEmission.certifiedInsns evilStrict.optProg
      evilStrict.entryCert evilStrict.helperCerts := by
    change evilBackend.2.2.2 = CertifiedEmission.certifiedInsns evilBackend.1
      evilBackend.2.1 evilBackend.2.2.1
    cbv
  simp only [CertificateArtifact.canIssue, ht, he, ↓reduceIte, evil_strict_checks.1,
    hf.1, hf.2.1, hf.2.2, evil_strict_checks.2.1,
    CertifiedElf.checkCertifiedImage, evil_strict_checks.2.2, ho]
  change (evilStrict.insns == CertifiedEmission.certifiedInsns evilStrict.optProg
    evilStrict.entryCert evilStrict.helperCerts) = true
  rw [← hi]
  change (evilBackend.2.2.2 == evilBackend.2.2.2) = true
  cbv

theorem evil_strict_sidecar :
    CertificateArtifact.checkCertificate evilStrict (CertificateArtifact.certificateBytes evilStrict) = true :=
  CertificateArtifact.checkCertificate_self _ evil_strict_issuance

/-- Pinned SHA-256 of every byte of the strict ELF, independently reduced in the kernel. -/
theorem evil_strict_sha256 :
    CertifiedAdmissibility.sha256Hex evilStrict.elfBytes =
      "3704ee7f872a1da2f638bccfa73e096312072db8376a2d282613b0a7d86a6467" := by
  decide +kernel

end Examples.StrictFallibleReplay
