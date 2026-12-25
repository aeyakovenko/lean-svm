import LeanSVM.Svm.CheckerCreateFixtures.Impl
import LeanSVM.Verify.DispatchRows

/-!
# LeanSVM.Svm.CheckerCreateFixtures.Program

Deployed program of the fixture: its handler, and one instruction, chosen by the first data byte.
-/

set_option autoImplicit false

namespace LeanSVM.Svm.CheckerCreateFixtures.Program

open LeanSVM LeanSVM.Verify LeanSVM.Verify.CheckedDispatch LeanSVM.Verify.Query LeanSVM.Svm.CheckerCreateFixtures.Impl

/-- Count the guest. Then the entry point creates `guestEntry`. -/
@[inline] def sign (_now : UInt64) : Handler 1 (Fin Sign.count) 1 UInt64 UInt64 where
  targets := fun _ => Sign.book
  specs := [(Sign.book, Book.account { writable := true })]
  errAlias := Err.invalidAccountData
  read := Book.q.guests Sign.book
  compute := fun guests _ => .add guests 1
  fields := fun _ _ _ number => Book.set [.guests number]
  event := fun _ slot number => ⟨1, slot, number, 0, 0⟩

def signEntry (input : Ptr) : SolanaM Unit :=
  unroll_entry (Handler.createEntry guestEntry sign Err.invalidAccountData input)

def rows : OpcodeRows := [(0, signEntry)]

def entry (input : Ptr) : SolanaM Unit := unroll_entry (dispatchRows rows Err.invalidInstructionData input)

end LeanSVM.Svm.CheckerCreateFixtures.Program
