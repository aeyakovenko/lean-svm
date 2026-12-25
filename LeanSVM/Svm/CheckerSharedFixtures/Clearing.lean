import LeanSVM.Program

/-! For `CheckerImplTest`: a module that several programs use, with a step that no field of a handler shows. -/
set_option autoImplicit false

namespace LeanSVM.Svm.CheckerSharedFixtures.Clearing
open LeanSVM LeanSVM.Verify

def clear (p : Ptr) : SolanaM Unit := storePubkeyAt p 8 Pubkey.zero

end LeanSVM.Svm.CheckerSharedFixtures.Clearing
