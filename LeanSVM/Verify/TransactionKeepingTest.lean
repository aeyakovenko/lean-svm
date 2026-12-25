import LeanSVM.Verify.TransactionBallotTest

/-!
The assumption of `TransactionsKeeping` on concrete accounts, beside the ballot program of `TransactionBallotTest`.
A proposal of another program holds the slot at which its vote ends. The assumption is that this program never
moves it. In one history a third program pays lamports into the proposal and then its program changes it and keeps
the assumption. In another its program moves the end of the vote: the assumption is false there, and so is the
conclusion that the end stays.
-/
set_option autoImplicit false

namespace LeanSVM.Verify.TransactionKeepingTest

open LeanSVM LeanSVM.Verify LeanSVM.Verify.DslLiveness

private def governance : Pubkey := ⟨2, 0, 0, 0⟩
private def proposal : Pubkey := ⟨3, 0, 0, 0⟩
private def third : Pubkey := ⟨4, 0, 0, 0⟩

abbrev deployment : Deployment := TransactionBallotTest.deployment

/-- The end of the vote, in word 0. -/
def EndsAt (e : UInt64) : Nat → ByteArray → Prop := fun _ data => byteArrayReadU64 data 0 = e

private def account (words : List UInt64) (lamports : UInt64 := 1) : ChainAcct :=
  { key := proposal, owner := governance, lamports, data := ByteArray.mk (words.flatMap u64ToLeBytes).toArray,
    executable := false }

private def chain (words : List UInt64) (lamports : UInt64 := 1) : Chain :=
  { accts := fun k => if k = proposal then some (account words lamports) else none
    keysConsistent := fun k a h => by
      split at h
      · cases h
        simp [account, *]
      · cases h }

/-- A program may give the account of `governance` new data if it is `governance`, and more lamports either way. -/
private theorem changes (program : Pubkey) (notOurs : program ≠ deployment.progId) (old new : List UInt64)
    (before after : UInt64) (data : governance = program ∨ new = old) (grew : before.toNat ≤ after.toNat)
    (notSpl : program ≠ splTokenProgId) :
    EntryStep deployment (chain old before) (.other program) (chain new after) := by
  refine .other notOurs ?_ rfl
  refine ⟨Nat.le_refl _, fun k a get notIt => ?_, fun target k a' _ fresh get' owned i inside => ?_,
    fun k own changed => ?_, fun spl => ?_⟩
  · simp only [chain] at get ⊢
    split at get
    · next here =>
      cases get
      have same : new = old := data.resolve_left notIt
      exact ⟨after, grew, by simp [here, same, account]⟩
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
  · refine absurd ?_ changed
    by_cases here : k = proposal
    · have governed : ((chain old before).acctOrEmpty k).owner = governance := by
        simp [chain, account, Chain.acctOrEmpty, here]
      exact absurd (governed.symm.trans own) (by decide)
    · simp only [chain, Chain.acctOrEmpty, here, ↓reduceIte] at own ⊢
      exact own
  · exact absurd spl notSpl

private theorem rewrites (old new : List UInt64) (lamports : UInt64) :
    EntryStep deployment (chain old lamports) (.other governance) (chain new lamports) :=
  changes governance (by decide) old new _ _ (.inl rfl) (Nat.le_refl _) (by decide)

private theorem pays (words : List UInt64) : EntryStep deployment (chain words) (.other third) (chain words 2) :=
  changes third (by decide) words words 1 2 (.inr rfl) (by decide) (by decide)

private theorem history (old new : List UInt64) :
    Transactions deployment (chain old) (reapZeroLamportAccounts (chain new)) [[.other governance]] :=
  .cons (.transaction (.cons (rewrites old new 1) (.nil _))) (.nil _)

private theorem record (words : List UInt64) (e lamports : UInt64) (funded : lamports ≠ 0)
    (size : 16 = (account words).data.size) (word : byteArrayReadU64 (account words).data 0 = e) :
    Record governance proposal 16 (EndsAt e) (chain words lamports) :=
  ⟨account words lamports, by simp [chain], rfl, size.symm, funded, word⟩

/-- A third program pays into the proposal, then its program changes the second word: the assumption holds. -/
theorem holds : TransactionsKeeping deployment governance (KeepsRecord governance proposal 16 (EndsAt 100))
    (chain [100, 0]) (reapZeroLamportAccounts (chain [100, 1] 2)) [[.other third, .other governance]] :=
  .cons (.transaction (.cons ⟨pays _, fun same => absurd (TxEntry.other.inj same) (by decide)⟩
    (.cons ⟨rewrites [100, 0] [100, 1] 2, fun _ _ => record _ _ _ (by decide) (by decide) (by decide)⟩ (.nil _))))
    (.nil _)

/-- The program moves the end of the vote. `Transactions` allows it, the assumption does not. -/
theorem moved : Transactions deployment (chain [100, 0]) (reapZeroLamportAccounts (chain [200, 0]))
      [[.other governance]] ∧
    Record governance proposal 16 (EndsAt 100) (chain [100, 0]) ∧
    ¬ Record governance proposal 16 (EndsAt 100) (reapZeroLamportAccounts (chain [200, 0])) := by
  refine ⟨history _ _, record _ _ 1 (by decide) (by decide) (by decide), fun ⟨a, get, _, _, _, ends⟩ => ?_⟩
  have found := (reapZeroLamportAccounts_accts_some.mp get).1
  simp only [chain, ↓reduceIte, Option.some.injEq] at found
  subst found
  exact absurd (show byteArrayReadU64 (account [200, 0]).data 0 = 100 from ends) (by decide)

/-- With the assumption the end of the vote stays, over any history. The instructions of the ballot program leave the
    proposal alone, so nothing about them is left to show. -/
theorem stays (c c' : Chain) (entries : List (List TxEntry))
    (run : TransactionsKeeping deployment governance (KeepsRecord governance proposal 16 (EndsAt 100)) c c' entries)
    (start : Record governance proposal 16 (EndsAt 100) c) :
    Record governance proposal 16 (EndsAt 100) c' := by
  have kept : KeptKeeping deployment governance (KeepsRecord governance proposal 16 (EndsAt 100))
      (fun _ _ _ => True) (fun c => True ∧ Record governance proposal 16 (EndsAt 100) c) :=
    KeptKeeping.foreign_record (Given := fun _ => True) ⟨fun _ _ _ _ _ _ => trivial, fun _ _ => trivial,
      fun _ _ _ _ _ => trivial⟩ (by decide) (fun _ _ _ _ h => h) (fun _ _ h => h) TransactionBallotTest.foreign
  exact (kept.over run (fun e _ => TxEntry.all_allowed e) ⟨trivial, start⟩).2

/-- So the history that moved the end of the vote is not one that satisfies the assumption. -/
theorem refused : ¬ TransactionsKeeping deployment governance (KeepsRecord governance proposal 16 (EndsAt 100))
    (chain [100, 0]) (reapZeroLamportAccounts (chain [200, 0])) [[.other governance]] :=
  fun run => moved.2.2 (stays _ _ _ run moved.2.1)

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.TransactionKeepingTest."

end LeanSVM.Verify.TransactionKeepingTest
