import LeanSVM.Svm.CheckerPdaFixtures.Impl

/-!
# LeanSVM.Svm.CheckerPdaFixtures.Program

Deployed program of the fixture: the entry points, each with its address check in front.
-/

set_option autoImplicit false

namespace LeanSVM.Svm.CheckerPdaFixtures.Program

open LeanSVM LeanSVM.Verify LeanSVM.Verify.VerifiedHandler LeanSVM.Svm.DeclExt LeanSVM.Svm.CheckerPdaFixtures.Impl

def voteEntry (input : Ptr) : SolanaM Unit :=
  unroll_entry (entryWithPda 3 voteRecord (fun bump => (castVote bump).run noClock) input)

def changeVoteEntry (input : Ptr) : SolanaM Unit :=
  unroll_entry (entryWithPda 3 (voteRecord.storedBump (holder := 1) (off := 8)) (fun _ => changeVote.run noClock) input)

def payEntry (input : Ptr) : SolanaM Unit := unroll_entry (pay.entry noClock input)

/-- The entry points are the check in front of the handler. `SignedCpiHandler.entry` has the check of its authority. -/
def EntriesCheckFirst : Prop :=
  (∀ input, voteEntry input = entryWithPda 3 voteRecord (fun bump => (castVote bump).run noClock) input) ∧
  (∀ input, changeVoteEntry input =
    entryWithPda 3 (voteRecord.storedBump (holder := 1) (off := 8)) (fun _ => changeVote.run noClock) input) ∧
  ∀ input, payEntry input = pay.entry noClock input

end LeanSVM.Svm.CheckerPdaFixtures.Program
