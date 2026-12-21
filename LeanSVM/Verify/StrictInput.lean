import LeanSVM.Verify.StrictInputCore
import LeanSVM.Verify.HandlerCertified

/-! Certified-artifact bridge for `StrictInput.Rejects` (`Rejects.checked`).
    Core alias rejection and `StrictInput.Prefix` live in `LeanSVM.Verify.StrictInputCore`. -/
namespace LeanSVM.Verify.HandlerContract.StrictInput
open CheckedDispatch CertifiedProgramAuto

variable {c : Chain} {ix : ByteArray} {prog : Ptr → SolanaM Unit} {scope : Scope} {code : UInt64}

open LeanSVM.Compiler LeanSVM.Compiler.LowerObservation LeanSVM.Compiler.CertifiedAdmissibility in
theorem Rejects.checked {sz hex} {art : CheckedArtifact sz hex} {lowerPriv : Input → Ptr → Prop}
    {x : Input} {sp : UInt64} (reject : Rejects prog c scope ix code) (nz : code ≠ 0)
    (ptr : x.ptr = ACC_MEM_LO)
    (obs : CheckedCursorRuntimeObligations art prog lowerPriv x
      (serializeTxSp c scope.metas scope.signers ix scope.program sp)) :
    CheckedCursorMachineOutcome art x code
      (serializeTxSp c scope.metas scope.signers ix scope.program sp) :=
  (checked_cursor_refines_err_nonzero art obs (ptr.symm ▸ reject sp) nz).1

end LeanSVM.Verify.HandlerContract.StrictInput
#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.HandlerContract.StrictInput."
