import LeanSVM.Compiler.CertificateCanonical
import LeanSVM.Compiler.Certify

/-!
Version 1 certificate artifacts bind compiled fields and caller-supplied source and
lowering-certificate bytes. Missing external bytes are hashed as the empty message.
Diagnostic dumps and statistics do not enter the manifest. Checking compares the
complete canonical encoding, including its header, lengths, and end of input.
-/

namespace LeanSVM.Compiler.CertificateArtifact

open CertificateEncoding

/-- Bind the artifact payloads to their canonical SHA-256 digests. -/
def mkManifest (r : CertifiedCompileResult)
    (sourceBytes lowerCertBytes : ByteArray := ByteArray.empty) : CertificateManifest where
  version := 1
  entryName := r.entryName
  sourceSHA256 := CertificateSHA256.sha256 sourceBytes
  rawIRSHA256 := CertificateCanonical.hashProgram r.rawProg
  optIRSHA256 := CertificateCanonical.hashProgram r.optProg
  textSHA256 := CertificateCanonical.hashInsns r.insns
  rodataSHA256 := CertificateSHA256.sha256 r.optProg.rodata
  elfSHA256 := CertificateSHA256.sha256 r.elfBytes
  lowerCertHash := CertificateSHA256.sha256 lowerCertBytes
  optCertHash := CertificateCanonical.hashOptProgramCert r.optCert
  allocCertHash := CertificateCanonical.hashAllocCerts r.entryCert r.helperCerts

/-- Canonical bytes suitable for a certificate sidecar file. -/
def certificateBytes (r : CertifiedCompileResult)
    (sourceBytes lowerCertBytes : ByteArray := ByteArray.empty) : ByteArray :=
  encodeManifest (mkManifest r sourceBytes lowerCertBytes)

/-- Accept exactly the certificate bytes recomputed from the supplied artifacts. -/
def checkCertificate (r : CertifiedCompileResult) (bytes : ByteArray)
    (sourceBytes lowerCertBytes : ByteArray := ByteArray.empty) : Bool :=
  bytes.data == (certificateBytes r sourceBytes lowerCertBytes).data

/-- Write the same canonical bytes used by the checker. -/
def writeCertificate (path : System.FilePath) (r : CertifiedCompileResult)
    (sourceBytes lowerCertBytes : ByteArray := ByteArray.empty) : IO Unit :=
  IO.FS.writeBinFile path (certificateBytes r sourceBytes lowerCertBytes)

/-- Only the entry name needs a length hypothesis: every digest has size 32. -/
theorem mkManifest_wellFormed (r : CertifiedCompileResult) (s l : ByteArray)
    (hname : r.entryName.toUTF8.size < 2 ^ 32) : (mkManifest r s l).WellFormed := by
  change ∀ b ∈ [r.entryName.toUTF8, CertificateSHA256.sha256 s,
    CertificateCanonical.hashProgram r.rawProg, CertificateCanonical.hashProgram r.optProg,
    CertificateCanonical.hashInsns r.insns, CertificateSHA256.sha256 r.optProg.rodata,
    CertificateSHA256.sha256 r.elfBytes, CertificateSHA256.sha256 l,
    CertificateCanonical.hashOptProgramCert r.optCert,
    CertificateCanonical.hashAllocCerts r.entryCert r.helperCerts], b.size < 256 ^ 4
  intro b hb
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with h | h | h | h | h | h | h | h | h | h
  all_goals subst b
  all_goals first
    | exact hname
    | simpa only [CertificateSHA256.sha256_size, CertificateCanonical.hashProgram_size,
        CertificateCanonical.hashInsns_size, CertificateCanonical.hashOptProgramCert_size,
        CertificateCanonical.hashAllocCerts_size] using (show 32 < 256 ^ 4 by decide)

/-- The sidecar decodes to precisely the manifest constructed from the artifacts. -/
theorem decode_certificateBytes (r : CertifiedCompileResult) (s l : ByteArray)
    (hname : r.entryName.toUTF8.size < 2 ^ 32) :
    decodeManifest (certificateBytes r s l) = some (mkManifest r s l) :=
  decode_encode _ (mkManifest_wellFormed r s l hname)

/-- A successful check implies equality of the entire sidecar, without length assumptions. -/
theorem checkCertificate_sound (r : CertifiedCompileResult) (bytes s l : ByteArray)
    (h : checkCertificate r bytes s l = true) : bytes = certificateBytes r s l := by
  have hd : bytes.data = (certificateBytes r s l).data := by
    exact beq_iff_eq.mp h
  exact congrArg ByteArray.mk hd

/-- Every generated certificate passes its own checker. -/
theorem checkCertificate_self (r : CertifiedCompileResult) (s l : ByteArray) :
    checkCertificate r (certificateBytes r s l) s l = true := by
  simp [checkCertificate]

/-- Only the entry identity and compiled fields affect the artifact, never diagnostics or statistics.
    Entry equality is necessary because the manifest explicitly records the inherited string name. -/
theorem certificateBytes_deterministic (r₁ r₂ : CertifiedCompileResult) (s l : ByteArray)
    (hname : r₁.entryName = r₂.entryName)
    (hraw : r₁.rawProg = r₂.rawProg) (hopt : r₁.optProg = r₂.optProg)
    (hcert : r₁.optCert = r₂.optCert) (hentry : r₁.entryCert = r₂.entryCert)
    (hhelpers : r₁.helperCerts = r₂.helperCerts) (hinsns : r₁.insns = r₂.insns)
    (helf : r₁.elfBytes = r₂.elfBytes) : certificateBytes r₁ s l = certificateBytes r₂ s l := by
  simp only [certificateBytes, mkManifest, hname, hraw, hopt, hcert, hentry, hhelpers, hinsns, helf]

/-- Equal options give equal successful results of the pure certified compiler.
    The options contain `dumpIR` and `dumpAsm`, so equality of full results is stated
    under equal options rather than claiming those diagnostic fields are ignored. -/
theorem compileEntrypointCertified_deterministic_of_eq
    (env : Lean.Environment) (entryName : Lean.Name) (o₁ o₂ : CompileOptions)
    (r₁ r₂ : CertifiedCompileResult) (ho : o₁ = o₂)
    (h₁ : compileEntrypointCertified env entryName o₁ = .ok r₁)
    (h₂ : compileEntrypointCertified env entryName o₂ = .ok r₂) : r₁ = r₂ := by
  subst o₂
  rw [h₁] at h₂
  exact Except.ok.inj h₂

/-- Concrete artifact fixture with terminating IR and explicit certificates.
    This is a serialization witness, not a claim that arbitrary records pass compilation validation. -/
def exampleResult : CertifiedCompileResult where
  entryName := "entry"
  elfBytes := ⟨#[0]⟩
  insns := #[.alu64Imm .mov LeanSVM.SBPF.Reg.r0 7, .exit]
  insnCount := 2
  textBytes := 16
  rodataBytes := 1
  stackBytes := 0
  spillCount := 0
  elfSize := 1
  rawIrDump := ""
  optIrDump := ""
  asmDump := ""
  rawProg := CertificateCanonical.exampleProgram 0
  optProg := CertificateCanonical.exampleProgram 0
  optCert := ⟨[], #[], []⟩
  entryCert := CertificateCanonical.exampleFuncCert LeanSVM.SBPF.Reg.r0
  helperCerts := []
  prePeepholeInsns := #[.alu64Imm .mov LeanSVM.SBPF.Reg.r0 7, .exit]
  prePeepholeElf := ⟨#[0]⟩

/-- The concrete fixture passes the actual byte checker. -/
theorem example_check : checkCertificate exampleResult (certificateBytes exampleResult) = true :=
  checkCertificate_self _ _ _

/-- The concrete fixture also passes the actual manifest decoder. -/
theorem example_roundtrip :
    decodeManifest (certificateBytes exampleResult) = some (mkManifest exampleResult) :=
  decode_certificateBytes _ _ _ (by decide)

/-- Flip the low bit of the only ELF payload byte, retaining every other result field. -/
def tamperedResult : CertifiedCompileResult :=
  { exampleResult with elfBytes := exampleResult.elfBytes.set! 0 1 }

/-- Concrete SHA-256 separation, checked by the kernel without a collision assumption. -/
private theorem example_elf_digest_ne :
    CertificateSHA256.sha256 tamperedResult.elfBytes ≠
      CertificateSHA256.sha256 exampleResult.elfBytes := by
  intro h
  have hbyte := congrArg (fun b : ByteArray => b[0]!) h
  change (75 : UInt8) = 110 at hbyte
  contradiction

/-- A single flipped ELF byte is rejected by the real checker. -/
theorem example_tamper_detected :
    checkCertificate tamperedResult (certificateBytes exampleResult) = false := by
  cases hc : checkCertificate tamperedResult (certificateBytes exampleResult) with
  | false => rfl
  | true =>
    have he := checkCertificate_sound _ _ _ _ hc
    have hm := encodeManifest_injective _ _
      (mkManifest_wellFormed exampleResult ByteArray.empty ByteArray.empty (by decide))
      (mkManifest_wellFormed tamperedResult ByteArray.empty ByteArray.empty (by decide)) he
    have hd := congrArg CertificateManifest.elfSHA256 hm
    exact False.elim (example_elf_digest_ne hd.symm)

end LeanSVM.Compiler.CertificateArtifact

open Lean Elab Command in
#eval show CommandElabM Unit from
  liftTermElabM (LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Compiler.CertificateArtifact.")
