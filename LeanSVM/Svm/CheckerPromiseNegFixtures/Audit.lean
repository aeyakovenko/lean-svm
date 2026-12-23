import LeanSVM.Verify.PromiseHistory
import LeanSVM.Verify.TransactionKept

/-!
# LeanSVM.Svm.CheckerPromiseNegFixtures.Audit

Refused: a promise that names `EntryKeeps`. It takes the program as an argument, so such a sentence hides the program
in proof machinery that no auditor counts.
-/

set_option autoImplicit false

namespace LeanSVM.Svm.CheckerPromiseNegFixtures.Audit

open LeanSVM LeanSVM.Verify

def Keeps (pid key : Pubkey) (run : Ptr → SolanaM Unit) : Prop := EntryKeeps pid key 0 (fun _ _ => True) run

def AllPromises : Prop := ∀ (pid key : Pubkey) (run : Ptr → SolanaM Unit), Keeps pid key run

end LeanSVM.Svm.CheckerPromiseNegFixtures.Audit
