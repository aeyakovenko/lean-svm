import Examples.StrictFallibleReplay.Base

namespace Examples.StrictFallibleReplay

open LeanSVM LeanSVM.Compiler LowerSource LowerCertificate LowerABIEndToEnd

def directEvilResult : Program × LowerEvidence := strict_fallible_fixture directEvilEntry

theorem direct_evil_accepted :
    validateLowerProgramABI directEvilResult.2.monoProg directEvilResult.2.rodata
      directEvilResult.1 directEvilResult.2.lowerCert = true := by decide +kernel

theorem evil_accepted :
    validateLowerProgramABI evilResult.2.monoProg evilResult.2.rodata
      evilResult.1 evilResult.2.lowerCert = true := by decide +kernel

/-- The helper call has independent success and error resumes and both return tags. -/
theorem evil_rules :
    evilResult.2.lowerCert.nodes.toList.any (fun n => n.rule == .helperCall && n.succs.length == 3) = true ∧
      evilResult.2.lowerCert.nodes.toList.any (fun n => n.rule == .fallibleRet &&
        match n.srcCode with
        | .ret v => match n.varMap.lookup? v with
          | some (.ctorTag 0 _) => true
          | _ => false
        | _ => false) = true ∧
      evilResult.2.lowerCert.nodes.toList.any (fun n => n.rule == .fallibleRet &&
        match n.srcCode with
        | .ret v => match n.varMap.lookup? v with
          | some (.ctorTag 1 _) => true
          | _ => false
        | _ => false) = true := by decide +kernel

/-- Production strict compilation, including the machine checker and exact ELF checker. -/
def evilStrict : CertifiedCompileResult := strict_fixture evilEntry

def evilBackend : StrictBackend := strict_backend_fixture evilEntry

def evilAssembly : SBPF.AssembledText := strict_assembly_fixture evilEntry

def evilStrictEvidence : LowerEvidence :=
  evilStrict.lowerEvidence?.getD evilResult.2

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

theorem evil_strict_readback :
    verifyCertifiedElfBytes evilStrict.elfBytes evilAssembly.bytes
      evilStrict.optProg.rodata = .ok () := by
  decide +kernel

theorem evil_strict_serialized :
    SBPF.emitElf evilStrict.insns evilStrict.optProg.rodata =
      .ok (evilStrict.elfBytes, evilAssembly) := by
  decide +kernel

theorem evil_strict_image :
    CertifiedElf.checkElfImage evilStrict.elfBytes evilStrict.insns evilStrict.optProg.rodata = true := by
  simp only [CertifiedElf.checkElfImage, evil_strict_assembly, evil_strict_readback,
    evil_strict_serialized, beq_self_eq_true]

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
