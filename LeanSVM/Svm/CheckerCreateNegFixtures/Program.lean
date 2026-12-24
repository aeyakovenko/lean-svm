import LeanSVM.Verify.CreateHandlerForm
import LeanSVM.Verify.DslCreateRecordRun
import LeanSVM.Verify.DslGenericEntry

/-!
# LeanSVM.Svm.CheckerCreateNegFixtures.Program

Programs that call the parts of an account creation themselves, so that nothing checked the address of the new account.
`CheckerCreateTest` shows that `#audit_check` refuses each.
-/

set_option autoImplicit false

namespace LeanSVM.Svm.CheckerCreateNegFixtures.Program

open LeanSVM LeanSVM.Verify LeanSVM.Verify.DslCreateRecord LeanSVM.Verify.Query LeanSVM.Verify.DslPdaExt

/-- Accounts: the new one, the payer, the System program. -/
def fundsUnchecked (input : Ptr) : SolanaM Unit := withPrefixTrailing 3 input Err.invalidAccountData fun p =>
  allocateRentExempt (p.slot 2) (p.slot 1) (p.slot 0) p.pid 8 (by decide) 0

def createsUnchecked (input : Ptr) : SolanaM Unit := withPrefixTrailing 3 input Err.invalidAccountData fun p =>
  createRecord (p.slot 2) (p.slot 1) (p.slot 0) p.pid 1000000 8 0 .nil

/-- The address of the new account is made from account 1. -/
def newAccount : CreateCall (Fin 4) Unit Unit where
  address := { tag := 1, seed1 := .account 1, seed2 := .account 1, account := 0 }
  payer := 1
  system := 2
  size := 8
  contents := fun _ _ _ _ => .nil

/-- The check is about account 3, so nothing says that account 0 is at its address. -/
def signsForAnother (input : Ptr) : SolanaM Unit :=
  withPrefixTrailing 4 input Err.invalidAccountData fun p =>
    runWithSigner (ι := Fin 4) (PdaCheck.gate { tag := 2, seed1 := .account 1, seed2 := .account 1, account := 3 })
      (fun signer p => newAccount.run signer () 0 () p) p

end LeanSVM.Svm.CheckerCreateNegFixtures.Program
