import LeanSVM.Svm.CheckerWalkFixtures.Impl
import LeanSVM.Verify.DispatchRows
import LeanSVM.Verify.PassedWalkCommand

/-!
# LeanSVM.Svm.CheckerWalkFixtures.Program

Deployed program of the fixture: opcode 0 runs the walk.
-/

set_option autoImplicit false

namespace LeanSVM.Svm.CheckerWalkFixtures.Program

open LeanSVM LeanSVM.Verify LeanSVM.Verify.CheckedDispatch LeanSVM.Svm.CheckerWalkFixtures.Impl

svm_passed_walk collect := LeanSVM.Svm.CheckerWalkFixtures.Impl.walk

def rows : OpcodeRows := [(0, collect.entry)]

def entry (input : Ptr) : SolanaM Unit := unroll_entry (dispatchRows rows Err.invalidInstructionData input)

end LeanSVM.Svm.CheckerWalkFixtures.Program
