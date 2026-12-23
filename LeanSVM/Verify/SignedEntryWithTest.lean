import LeanSVM.Verify.TransactionHandlerSignedTest
import LeanSVM.Verify.HandlerMeets

/-!
# A handler that stores the bump and signs with it (`lean-svm#137`)

The pool of `TransactionHandlerSignedTest`, which also writes the bump of its address into its data at 24.
`Handler.signedEntryWith` certifies, and `ran_signed_with` says of a run that the bump stored is the one of the check
with which the call was signed.
-/
set_option autoImplicit false

namespace LeanSVM.Verify.SignedEntryWithTest
open LeanSVM LeanSVM.Verify ConstructiveChainAuto TxForward
open LeanSVM.Verify.Query LeanSVM.Verify.DslBoundCpiExt LeanSVM.Verify.DslPdaExt
open LeanSVM.Verify.CallRecord LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.DslMultiWrite
open LeanSVM.Verify.DslGenericEntry TransactionHandlerSignedTest

/-- `startEpoch`, and the bump at 24. -/
@[inline] def storeBump (signer : PdaSigner (Fin 5)) (now : UInt64) : VerifiedHandlerN 1 (Fin 5) 1 UInt64 Unit :=
  { startEpoch now with
    fields := fun _ _ _ _ => Writes.put 8 0 (Writes.put 16 now (Writes.put 24 signer.bump.toUInt64 Writes.nil)) }

def storeBumpEntry (input : Ptr) : SolanaM Unit :=
  unroll_entry (Handler.signedEntryWith authority storeBump sendRewards (fun due _ _ => due != 0) (input := input))

#eval show Lean.Elab.Command.CommandElabM Unit from do
  match LeanSVM.Compiler.compileEntrypointCertifiedStrict (← Lean.getEnv) ``storeBumpEntry with
  | .ok res =>
    if !res.lowerValid || res.heapBytes != 0 then throwError "storeBumpEntry: {res.lowerValid} {res.heapBytes}"
    IO.println s!"[STRICT-CERT OK] storeBumpEntry: insns={res.insnCount}"
  | .error err => throwError "storeBumpEntry does not certify: {err}"

end LeanSVM.Verify.SignedEntryWithTest
