import LeanSVM.Verify.CheckedProgramAutoCore
import LeanSVM.Verify.CertifiedProgramAuto
import LeanSVM.Compiler.CertifiedEndToEnd
import LeanSVM.Verify.Hygiene

set_option autoImplicit false

namespace LeanSVM.Verify.CheckedProgramAuto

open LeanSVM LeanSVM.Verify LeanSVM.Compiler LeanSVM.Compiler.LowerObservation
open LeanSVM.Compiler.LowerSemantics LeanSVM.Compiler.EntrypointSemantics
open LeanSVM.Compiler.ProgramRefinement LeanSVM.Compiler.ProgramMachine
open LeanSVM.Compiler.ProgramEndToEnd LeanSVM.Compiler.CertifiedElf
open LeanSVM.Compiler.CertifiedAdmissibility LeanSVM.Compiler.CertificateSHA256
open LeanSVM.Compiler.CheckedArtifact LeanSVM.Verify.CertifiedProgramAuto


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
  | calleeTagWord hr hf ha hc hn ih => cases hc
  | resumeTagWord hr hf ha he ih =>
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
    · decide +kernel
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
