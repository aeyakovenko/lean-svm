import LeanSVM.Svm.CheckerPdaFixtures.Program

/-!
# LeanSVM.Svm.CheckerPdaFixtures.Audit

Promise half of the fixture:
- Both entry points check the address first, and a proposal and a voter have one record.
- The two handlers store only the bump that the search found.
- If a record holds the found bump, the hot path accepts it only at the one address.

The third promise has a condition, and the second does not discharge it for every transaction: it speaks about a
record together with the proposal and voter that it was made for.
-/

set_option autoImplicit false

namespace LeanSVM.Svm.CheckerPdaFixtures.Audit

open LeanSVM LeanSVM.Verify LeanSVM.Verify.HandlerContract LeanSVM.Svm.DeclExt
open LeanSVM.Svm.CheckerPdaFixtures LeanSVM.Svm.CheckerPdaFixtures.Impl

/-- What the canonical check gives, the one of `voteEntry`. The hot path has its own promise, `HotPathSameRecord`.
    The entry points check the address first. Two accounts that pass as the vote record for the same proposal, voter
    and program are the same account. -/
def OneRecordPerVoter : Prop :=
  Program.EntriesCheckFirst ∧
  ∀ x y : Query.Inputs (Fin 3), x.key 0 = y.key 0 → x.key 2 = y.key 2 → x.pid = y.pid →
    voteRecord.matchesPda x = true → voteRecord.matchesPda y = true → x.key 1 = y.key 1

/-- Some account passes as a vote record. -/
def OneRecordPerVoterNV : Prop :=
  ∃ x : Query.Inputs (Fin 3), x.key 0 ≠ x.key 2 ∧ voteRecord.matchesPda x = true

/-- `record` holds the bump that the search finds for the proposal and voter of `x`. -/
def HoldsFoundBump (x : Query.Inputs (Fin 3)) (record : ChainAcct) : Prop :=
  (voteRecord.canonical x).map Prod.snd = some (byteArrayRead record.data 8)

/-- The program stores only the bump that the search found: a vote stores it, and a changed vote does not touch it.
    `db` is the state of the accounts before the transaction. -/
def StoresOnlyFoundBump : Prop :=
  (∀ pda scope x slot db, voteRecord.matchesPda x = true →
    ((castVote (voteRecord.bump x)).model x slot).Enabled pda scope db →
    HoldsFoundBump x (((castVote (voteRecord.bump x)).model x slot).apply db (x.key 1))) ∧
  ∀ x slot db, HoldsFoundBump x (db (x.key 1)) → HoldsFoundBump x ((changeVote.model x slot).apply db (x.key 1))

/-- One instruction of `program`, which calls no other program, changes the choice in the record of `x` from `old` to
    `new`. After it the record holds the found bump. The record belongs to the program, so nothing else can change its
    data. -/
def Changes (program : Pubkey → Pubkey → Deployment) (x : Query.Inputs (Fin 3)) (before : ChainAcct → Prop)
    (old new : UInt64) : Prop :=
  ∃ c c' accounts signers data a a',
    Transactions (program x.pid (x.key 1)) c c' [[.ours accounts signers data []]] ∧
    c.accts (x.key 1) = some a ∧ a.owner = x.pid ∧ before a ∧ byteArrayReadU64 a.data 0 = old ∧
    c'.accts (x.key 1) = some a' ∧ HoldsFoundBump x a' ∧ byteArrayReadU64 a'.data 0 = new

/-- A vote succeeds on a new record and stores the found bump. A changed vote succeeds on a record that holds it. -/
def StoresOnlyFoundBumpNV : Prop :=
  ∃ x : Query.Inputs (Fin 3), voteRecord.matchesPda x = true ∧
    Changes Program.voteProgram x (fun a => ¬ HoldsFoundBump x a) 0 7 ∧
    Changes Program.changeVoteProgram x (HoldsFoundBump x) 7 9

/-- If the record holds the bump that the search finds for this proposal and voter, and the hot path accepts it, then
    it is the one record. This does not say that every record presented on the hot path holds that bump. -/
def HotPathSameRecord : Prop :=
  ∀ x : Query.Inputs (Fin 3), HoldsFoundBump x (x.acct 1) →
    (voteRecord.storedBump (holder := 1) (off := 8)).matchesPda x = true → voteRecord.matchesPda x = true

/-- Some record holds the found bump and passes on the hot path. -/
def HotPathSameRecordNV : Prop :=
  ∃ x : Query.Inputs (Fin 3), HoldsFoundBump x (x.acct 1) ∧
    (voteRecord.storedBump (holder := 1) (off := 8)).matchesPda x = true

def AllPromises : Prop :=
  OneRecordPerVoter ∧ OneRecordPerVoterNV ∧ StoresOnlyFoundBump ∧ StoresOnlyFoundBumpNV ∧
    HotPathSameRecord ∧ HotPathSameRecordNV

end LeanSVM.Svm.CheckerPdaFixtures.Audit
