import LeanSVM.Svm.CheckerPdaFixtures.Impl
import LeanSVM.Verify.SignedClosesForm
import LeanSVM.Verify.Transaction

/-!
# LeanSVM.Svm.CheckerPdaFixtures.Program

Deployed program of the fixture: the entry points, each with its address check in front.
-/

set_option autoImplicit false

namespace LeanSVM.Svm.CheckerPdaFixtures.Program

open LeanSVM LeanSVM.Verify LeanSVM.Verify.VerifiedHandler LeanSVM.Svm.DeclExt LeanSVM.Svm.CheckerPdaFixtures.Impl

def voteEntry (input : Ptr) : SolanaM Unit :=
  unroll_entry (Handler.entryPda voteRecord (fun check _ => { castVote check.bump with }) (input := input))

def changeVoteEntry (input : Ptr) : SolanaM Unit :=
  unroll_entry (Handler.entryPda (voteRecord.storedBump (holder := 1) (off := 8)) (fun _ _ => { changeVote with })
    (input := input))

def giveEntry (input : Ptr) : SolanaM Unit :=
  unroll_entry (Handler.signedEntry treasury give giveOne (input := input))

/-- Pay, then close the record. -/
def settleEntry (input : Ptr) : SolanaM Unit :=
  unroll_entry (Handler.signedClosesEntry payer settle 0 5 payOne (input := input))

def openEntry (input : Ptr) : SolanaM Unit :=
  unroll_entry (Handler.entryPda voteRecord (fun check now => { openVote check now with }) (input := input))

/-- `voteEntry` as the program `pid`. Anyone may sign, but nobody has a private key for `record`. -/
def voteProgram (pid record : Pubkey) : Deployment :=
  .anyone pid voteEntry (fun k => k = record) (fun k => k = record)

/-- `changeVoteEntry` as the program `pid`, in the same way. -/
def changeVoteProgram (pid record : Pubkey) : Deployment :=
  .anyone pid changeVoteEntry (fun k => k = record) (fun k => k = record)

/-- The entry points are the check in front of the handler. -/
def EntriesCheckFirst : Prop :=
  (∀ input, voteEntry input =
    Handler.entryPda voteRecord (fun check _ => { castVote check.bump with }) (input := input)) ∧
  (∀ input, changeVoteEntry input =
    Handler.entryPda (voteRecord.storedBump (holder := 1) (off := 8)) (fun _ _ => { changeVote with })
      (input := input)) ∧
  (∀ input, giveEntry input = Handler.signedEntry treasury give giveOne (input := input)) ∧
  (∀ input, settleEntry input = Handler.signedClosesEntry payer settle 0 5 payOne (input := input)) ∧
  ∀ input, openEntry input = Handler.entryPda voteRecord (fun check now => { openVote check now with }) (input := input)

end LeanSVM.Svm.CheckerPdaFixtures.Program
