import LeanSVM.Verify.SignedHandlerForm
import LeanSVM.Verify.HandlerClosesForm
import LeanSVM.Compiler.CertifyDriver
import LeanSVM.Verify.DslGenericEntry

/-!
A call that passes on the accounts after the declared ones (`lean-svm#216`), signed for an address of the program,
with a close after it. The runtime behaviour is checked in `svm-runner/tests/passed_accounts.rs`.
-/
set_option autoImplicit false

namespace LeanSVM.Verify.DslPassedTest
open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.DslBoundCpiExt LeanSVM.Verify.DslPdaExt
open LeanSVM.Verify.DslMultiWrite

/-- Account 1 is the address of the record (account 0): seeds "vult" and the record's key. -/
def authority : PdaCheck (Fin 4) where
  tag     := 0x746c7576
  seed1   := .account 0
  account := 1

/-- The number 7 and the amount, to account 3, with the address signing and up to 16 further accounts. -/
def forward : BoundCpiSpecExt (Fin 4) UInt64 Unit :=
  { BoundCpiSpecExt.unsigned (.account 3) 3 1376 16
      (fun amount _ _ => IxBytes.u8 7 (IxBytes.u64 amount IxBytes.nil))
      (fun _ _ _ => BoundEntries.cons 1 false true (BoundEntries.cons 3 false false BoundEntries.nil))
    with passed := some 16 }

/-- Write the amount into the record. -/
@[inline] def record (_now : UInt64) : VerifiedHandlerN 1 (Fin 4) 8 UInt64 Unit where
  targets := fun _ => 0
  specs := [(0, { writable := true, owner := .program, minSize := 32 })]
  errAlias := Err.invalidAccountData
  read := Query.arg 0
  compute := fun _ _ => Pure.pure ()
  fields := fun _ amount _ _ => Writes.put 0 amount Writes.nil
  event := fun _ _ _ => ⟨1, 0, 0, 0, 0⟩

/-- Write, make the call, then close the record into account 2. -/
def entry (input : Ptr) : SolanaM Unit :=
  unroll_entry (withPrefixTrailing 4 input Err.invalidAccountData fun cur =>
    runWithSigner authority.gate (fun signer p => Handler.slotNow >>= fun now =>
      (({ record now with after := fun a slot b q => forward.toAfterSigned signer a slot b q } :
          Handler 1 (Fin 4) 8 UInt64 Unit).closes 0 2).run (pure now) p) cur rfl)

#eval show Lean.Elab.Command.CommandElabM Unit from do
  match LeanSVM.Compiler.compileEntrypointCertifiedStrict (← Lean.getEnv) ``entry with
  | .ok res =>
    if !res.lowerValid || res.heapBytes != 0 then throwError "{res.lowerValid} {res.heapBytes}"
    IO.println s!"[STRICT-CERT OK] passed + signed + close: insns={res.insnCount} stack={res.stackBytes}"
  | .error err => throwError "does not certify: {err}"

end LeanSVM.Verify.DslPassedTest
