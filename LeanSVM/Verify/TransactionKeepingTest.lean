import LeanSVM.Verify.TransactionBallotTest

/-!
The assumption of `TransactionsKeeping` on concrete accounts. A proposal of another program holds the slot at which
its vote ends. The assumption is that the program never moves it. In one history the program runs, changes the
proposal and keeps that. In another it moves the end of the vote: the assumption is false there, and so is the
conclusion that the end stays.
-/
set_option autoImplicit false

namespace LeanSVM.Verify.TransactionKeepingTest

open LeanSVM LeanSVM.Verify LeanSVM.Verify.DslLiveness

private def governance : Pubkey := ⟨2, 0, 0, 0⟩
private def proposal : Pubkey := ⟨3, 0, 0, 0⟩

/-- A program that never succeeds: the histories below hold instructions of `governance` only. -/
def deployment : Deployment :=
  Deployment.anyone ⟨1, 0, 0, 0⟩ (fun _ => SolanaM.fail 1) (fun _ => False) (fun _ => False)

/-- The end of the vote, in word 0. -/
def EndsAt (e : UInt64) : Nat → ByteArray → Prop := fun _ data => byteArrayReadU64 data 0 = e

private def account (words : List UInt64) : ChainAcct :=
  { key := proposal, owner := governance, lamports := 1, data := ByteArray.mk (words.flatMap u64ToLeBytes).toArray,
    executable := false }

private def chain (words : List UInt64) : Chain :=
  { accts := fun k => if k = proposal then some (account words) else none
    keysConsistent := fun k a h => by
      split at h
      · cases h
        simp [account, *]
      · cases h }

/-- `governance` may rewrite the data of its own account. -/
private theorem rewrites (old new : List UInt64) :
    EntryStep deployment (chain old) (.other governance) (chain new) := by
  refine .other (by decide) ?_ rfl
  refine ⟨Nat.le_refl _, fun k a get notIt => ?_, fun target k a' _ fresh get' owned i inside => ?_,
    fun spl => absurd spl (by decide)⟩
  · simp only [chain] at get
    split at get
    · cases get
      exact absurd rfl notIt
    · cases get
  · simp only [chain] at get' fresh
    split at get'
    · rename_i here
      cases get'
      rcases fresh with none | ⟨a, got, notOwner⟩
      · simp [here] at none
      · simp only [here, ↓reduceIte, Option.some.injEq] at got
        subst got
        exact absurd owned notOwner
    · cases get'

private theorem history (old new : List UInt64) :
    Transactions deployment (chain old) (reapZeroLamportAccounts (chain new)) [[.other governance]] :=
  .cons (.transaction (.cons (rewrites old new) (.nil _))) (.nil _)

private theorem record (words : List UInt64) (e : UInt64) (size : 16 = (account words).data.size)
    (word : byteArrayReadU64 (account words).data 0 = e) :
    Record governance proposal 16 (EndsAt e) (chain words) :=
  ⟨account words, by simp [chain], rfl, size.symm, by simp [account], word⟩

/-- The program runs and changes the second word: the assumption holds. -/
theorem holds : TransactionsKeeping deployment governance (KeepsRecord governance proposal 16 (EndsAt 100))
    (chain [100, 0]) (reapZeroLamportAccounts (chain [100, 1])) [[.other governance]] :=
  .cons (.transaction (.cons ⟨rewrites [100, 0] [100, 1], fun _ _ => record _ _ (by decide) (by decide)⟩ (.nil _)))
    (.nil _)

/-- The program moves the end of the vote. `Transactions` allows it, the assumption does not. -/
theorem moved : Transactions deployment (chain [100, 0]) (reapZeroLamportAccounts (chain [200, 0]))
      [[.other governance]] ∧
    Record governance proposal 16 (EndsAt 100) (chain [100, 0]) ∧
    ¬ Record governance proposal 16 (EndsAt 100) (reapZeroLamportAccounts (chain [200, 0])) := by
  refine ⟨history _ _, record _ _ (by decide) (by decide), fun ⟨a, get, _, _, _, ends⟩ => ?_⟩
  have found := (reapZeroLamportAccounts_accts_some.mp get).1
  simp only [chain, ↓reduceIte, Option.some.injEq] at found
  subst found
  exact absurd (show byteArrayReadU64 (account [200, 0]).data 0 = 100 from ends) (by decide)

/-- With the assumption the end of the vote stays, over any history. -/
theorem stays (c c' : Chain) (entries : List (List TxEntry))
    (run : TransactionsKeeping deployment governance (KeepsRecord governance proposal 16 (EndsAt 100)) c c' entries)
    (start : Record governance proposal 16 (EndsAt 100) c) :
    Record governance proposal 16 (EndsAt 100) c' := by
  have kept : KeptKeeping deployment governance (KeepsRecord governance proposal 16 (EndsAt 100))
      (fun _ _ _ => True) (fun c => True ∧ Record governance proposal 16 (EndsAt 100) c) := by
    refine KeptKeeping.other_record (Given := fun _ => True) ⟨fun _ _ _ _ _ _ => trivial, fun _ _ => trivial,
      fun _ _ _ _ _ => trivial⟩ (by decide) (fun _ _ _ _ h => h) (fun _ _ h => h) (fun _ _ _ _ _ _ _ _ _ step => ?_)
    cases step with
    | ours _ _ _ _ ran _ => cases ran
  exact (kept.over run (fun e _ => TxEntry.all_allowed e) ⟨trivial, start⟩).2

/-- So the history that moved the end of the vote is not one that satisfies the assumption. -/
theorem refused : ¬ TransactionsKeeping deployment governance (KeepsRecord governance proposal 16 (EndsAt 100))
    (chain [100, 0]) (reapZeroLamportAccounts (chain [200, 0])) [[.other governance]] :=
  fun run => moved.2.2 (stays _ _ _ run moved.2.1)

/-- The same beside the ballot program, which does succeed: its instructions leave the proposal alone, and nothing
    about them is left to show. -/
theorem stays_beside_ballot (c c' : Chain) (entries : List (List TxEntry))
    (run : TransactionsKeeping TransactionBallotTest.deployment governance
      (KeepsRecord governance proposal 16 (EndsAt 100)) c c' entries)
    (start : Record governance proposal 16 (EndsAt 100) c) :
    Record governance proposal 16 (EndsAt 100) c' := by
  have kept : KeptKeeping TransactionBallotTest.deployment governance
      (KeepsRecord governance proposal 16 (EndsAt 100)) (fun _ _ _ => True)
      (fun c => True ∧ Record governance proposal 16 (EndsAt 100) c) :=
    KeptKeeping.foreign_record (Given := fun _ => True) ⟨fun _ _ _ _ _ _ => trivial, fun _ _ => trivial,
      fun _ _ _ _ _ => trivial⟩ (by decide) (fun _ _ _ _ h => h) (fun _ _ h => h) TransactionBallotTest.foreign
  exact (kept.over run (fun e _ => TxEntry.all_allowed e) ⟨trivial, start⟩).2

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.TransactionKeepingTest."

end LeanSVM.Verify.TransactionKeepingTest
