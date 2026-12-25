import LeanSVM.Svm.CheckerCreateFixtures.Impl
import LeanSVM.Verify.DispatchRows

/-!
# LeanSVM.Svm.CheckerCreateFixtures.Program

Deployed program of the fixture: one instruction, chosen by the first data byte.
-/

set_option autoImplicit false

namespace LeanSVM.Svm.CheckerCreateFixtures.Program

open LeanSVM LeanSVM.Verify LeanSVM.Verify.CheckedDispatch LeanSVM.Verify.Query LeanSVM.Svm.CheckerCreateFixtures.Impl

def signEntry (input : Ptr) : SolanaM Unit :=
  unroll_entry (Handler.createEntry guestEntry sign Err.invalidAccountData input)

def rows : OpcodeRows := [(0, signEntry)]

def entry (input : Ptr) : SolanaM Unit := unroll_entry (dispatchRows rows Err.invalidInstructionData input)

end LeanSVM.Svm.CheckerCreateFixtures.Program
