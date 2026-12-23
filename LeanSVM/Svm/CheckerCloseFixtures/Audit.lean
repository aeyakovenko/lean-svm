import LeanSVM.Svm.CheckerCloseFixtures.Impl
import LeanSVM.Verify.Transaction

/-!
# LeanSVM.Svm.CheckerCloseFixtures.Audit

Promise half of the fixture, stated on what an instruction does to the accounts.
-/

set_option autoImplicit false

namespace LeanSVM.Svm.CheckerCloseFixtures.Audit

open LeanSVM LeanSVM.Verify LeanSVM.Svm.CheckerCloseFixtures.Impl

def deployment (programId : Pubkey) (isOffCurve : IsOffCurvePda) (isProgPda : Pubkey → Prop) : Deployment :=
  .anyone programId (closeRecord.entryNoClock Err.invalidAccountData) isOffCurve isProgPda

/-- No instruction, of this program or of another one, leaves a part of a record behind: afterwards it either has its
    owner, its data and at least its lamports, or its balance was 0 and nothing at all is left at its address. This
    holds right after the instruction, before the transaction ends. -/
def KeptOrGone : Prop :=
  ∀ programId isOffCurve isProgPda c c' entry key,
    EntryStep (deployment programId isOffCurve isProgPda) c entry c' →
    (c.acctOrEmpty key).owner = programId → c.accts key ≠ none →
    ((c'.acctOrEmpty key).owner = programId ∧ (c'.acctOrEmpty key).data = (c.acctOrEmpty key).data ∧
        (c.acctOrEmpty key).lamports.toNat ≤ (c'.acctOrEmpty key).lamports.toNat) ∨
      (byteArrayReadU64 (c.acctOrEmpty key).data 8 = 0 ∧ (c'.acctOrEmpty key).lamports = 0 ∧
        (c'.acctOrEmpty key).owner = Pubkey.zero ∧ (c'.acctOrEmpty key).data = ByteArray.empty)

/-- Some instruction takes a record with data away. -/
def KeptOrGoneNV : Prop :=
  ∃ programId c c' entry key,
    EntryStep (deployment programId (fun _ => False) (fun _ => False)) c entry c' ∧
      (c.acctOrEmpty key).owner = programId ∧ (c.acctOrEmpty key).data.size = 16 ∧ programId ≠ Pubkey.zero ∧
      (c'.acctOrEmpty key).owner = Pubkey.zero

def AllPromises : Prop := KeptOrGone ∧ KeptOrGoneNV

end LeanSVM.Svm.CheckerCloseFixtures.Audit
