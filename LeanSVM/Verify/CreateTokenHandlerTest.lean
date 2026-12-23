import LeanSVM.Verify.CreateHandlerForm
import LeanSVM.Verify.TransactionHandlerSignedTest

/-!
# A pool and its vault (`lean-svm#185`)
-/
set_option autoImplicit false

namespace LeanSVM.Verify.CreateTokenHandlerTest
open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.DslPdaExt LeanSVM.Verify.DslMultiWrite
open LeanSVM.Verify.VerifiedHandler

/-- Accounts: pool 0, vault 1, admin 2, System program 3, token program 4, mint 5. -/
@[inline] def vaultAccount : CreateTokenCall (Fin 6) where
  address := { tag := 0x746c7576, seed1 := .account 0, account := 1 }
  payer := 2
  system := 3
  tokenProgram := 4
  mint := 5
  authority := 1

/-- Write the bump of the vault into the pool. -/
@[inline] def initPool (signer : PdaSigner (Fin 6)) (_now : UInt64) : VerifiedHandlerN 1 (Fin 6) 1 Unit Unit where
  targets := fun _ => 0
  specs := []
  errAlias := Err.invalidAccountData
  read := Query.pure ()
  compute := fun _ _ => Pure.pure ()
  fields := fun _ _ _ _ => Writes.put 8 signer.bump.toUInt64 Writes.nil
  event := fun _ slot _ => ⟨9, slot, 0, 0, 0⟩

def initPoolEntry (input : Ptr) : SolanaM Unit :=
  unroll_entry (Handler.createAccountEntry (.token vaultAccount) initPool (input := input))

#eval show Lean.Elab.Command.CommandElabM Unit from do
  match LeanSVM.Compiler.compileEntrypointCertifiedStrict (← Lean.getEnv) ``initPoolEntry with
  | .ok res =>
    if !res.lowerValid || res.heapBytes != 0 then throwError "initPoolEntry: {res.lowerValid} {res.heapBytes}"
    IO.println s!"[STRICT-CERT OK] initPoolEntry: insns={res.insnCount}"
  | .error err => throwError "initPoolEntry does not certify: {err}"

end LeanSVM.Verify.CreateTokenHandlerTest
