/-
  LeanSVM.Svm.FrontendDischargeTest (`lean-svm#173`): `namedFrontendTcb_of_safeEntry` closes the
  whole `NamedFrontendTcb` for two certified ELFs, so both reach `ChainRefines` with no premise.
  `miniMatcherEntry` (616 bytes) has a self-recursive helper, so it reuses the loop lemma behind
  `miniMatcher_safe`. `helperCertFixtureEntry` (480 bytes) is closed by the tactics alone.
-/
import LeanSVM.Compiler.FrontendDischarge
import LeanSVM.Svm.SourceSimExecChainTest

set_option autoImplicit false

namespace LeanSVM.Svm.FrontendDischargeTest

open LeanSVM LeanSVM.Compiler ExecutionContract StrictElfDischargeCursor FrontendDischarge
open LeanSVM.Svm.RealBytesChainProg

theorem miniMatcher_neverErr0 : NeverErr0 (miniMatcherEntry ACC_MEM_LO) := by
  svm_never_err0 [miniMatcherEntry]

theorem miniMatcher_chainRefines :
    LeanSVM.Svm.ChainRefines RealBytesChainTest.fullCert.elfBytes
      RealBytesChainTest.fullCert.elfReplay.textChunk.bytes
      RealBytesChainTest.fullCert.optReplay.optProg.rodata 0 (fun cpi => cpi = defaultCpiHandler)
      miniMatcherEntry :=
  RealBytesChainTest.chainRefines_of_tcb
    (namedFrontendTcb_of_safeEntry (c := RealBytesChainTest.fullCert)
      SourceSimExecChainTest.miniMatcher_safe rfl (by decide +kernel) (by decide +kernel)
      (by decide +kernel) rfl miniMatcher_neverErr0)
    fun x s h hs => (SourceSimExec.SafeEntry.sourceCorrespondence
      (P := fun x s => RuntimeInputContract x s ∧ x.initStackSp = sbpfInitStackSp)
      SourceSimExecChainTest.miniMatcher_safe rfl (fun _ _ h => h.1.ptrEq)
      (fun _ _ _ _ => trivial)).never_refuses x s h.inputRep ⟨h, hs⟩

theorem helperFixture_neverErr0 : NeverErr0 (helperCertFixtureEntry ACC_MEM_LO) := by
  svm_never_err0 [helperCertFixtureEntry, helperAddTen]

theorem helperFixture_chainRefines :
    LeanSVM.Svm.ChainRefines CertDumpHelperTest.fullCert.elfBytes
      CertDumpHelperTest.fullCert.elfReplay.textChunk.bytes
      CertDumpHelperTest.fullCert.optReplay.optProg.rodata
      (if CertDumpHelperTest.fullCert.optReplay.optProg.rodata.size > 0 then 8 else 0)
      (fun cpi => cpi = defaultCpiHandler) helperCertFixtureEntry :=
  CertDumpHelperTest.chainRefines_of_tcb
    (namedFrontendTcb_of_safeEntry (c := CertDumpHelperTest.fullCert)
      SourceSimExecChainTest.helperFixture_safe rfl (by decide +kernel) (by decide +kernel)
      (by decide +kernel) rfl helperFixture_neverErr0)
    fun x s h hs => (SourceSimExec.SafeEntry.sourceCorrespondence
      (P := fun x s => RuntimeInputContract x s ∧ x.initStackSp = sbpfInitStackSp)
      SourceSimExecChainTest.helperFixture_safe rfl (fun _ _ h => h.1.ptrEq)
      (fun _ _ _ _ => trivial)).never_refuses x s h.inputRep ⟨h, hs⟩

/-! ## Rejection: error code zero is not discharged -/

private def failsWithZero (input : Ptr) : SolanaM Unit := do
  let n ← rawLoadU64 input
  if n == 0 then SolanaM.fail 0 else pure ()

example : True := by
  fail_if_success
    have : NeverErr0 (failsWithZero ACC_MEM_LO) := by
      svm_never_err0 [failsWithZero]
  trivial

/-- The rejection above is not a tactic limitation: the statement is false. -/
example : ¬ NeverErr0 (failsWithZero ACC_MEM_LO) := by
  intro h
  let s0 : SvmState := serializeTxWithRodata 0 ByteArray.empty { accts := fun _ => none } [] []
    ByteArray.empty default defaultCpiHandler sbpfInitStackSp
  let s : SvmState := { s0 with mem := fun _ => 0 }
  have hRun : failsWithZero ACC_MEM_LO s = .err 0 s := by
    have h0 : s.readU64 ACC_MEM_LO = 0 := by decide +kernel
    simp only [failsWithZero, rawLoadU64, Bind.bind, SolanaM.bind, h0]
    rfl
  exact h s 0 s hRun rfl

end LeanSVM.Svm.FrontendDischargeTest

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Svm.FrontendDischargeTest."
