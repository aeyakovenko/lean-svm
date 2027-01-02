import LeanSVM.Verify.CpiSafeTactic
import LeanSVM.Verify.CpiSafeSpl
import LeanSVM.Verify.DslAuto
import LeanSVM.Verify.HandlerClosesTest
import LeanSVM.Verify.TransactionHandlerTransferTest
import LeanSVM.Verify.HandlerReadsTest
import LeanSVM.Verify.DslPdaStoredBumpTest
import LeanSVM.Verify.DslPdaAlsoTest
import LeanSVM.Verify.SignedEntryWithTest
import LeanSVM.Verify.DslPassedTest
import LeanSVM.Verify.PassedWalkTest
import LeanSVM.Svm.CheckerHandlerFixtures.Program
import LeanSVM.Verify.CreateTokenHandlerTest
import LeanSVM.Svm.CheckerCreateFixtures.Proofs
import LeanSVM.Verify.Hygiene

/-!
Entries of the SDK's tests run the same under the guard (`lean-svm#173`), from the entry theorems: a token transfer
under an `if`, the same with two closes behind it and with the clock that keeps the time, a signed entry with a call,
written as `entryPda` and as `signedEntry`, a check with a stored bump, and the two kinds of creation.
-/
set_option autoImplicit false

namespace LeanSVM.Verify.CpiSafeTest

open LeanSVM LeanSVM.Verify LeanSVM.Verify.DslPdaExt LeanSVM.Verify.DslBoundCpiExt
open LeanSVM.Compiler LeanSVM.Compiler.CpiClear LeanSVM.Compiler.CpiSafe LeanSVM.Compiler.CpiContract
open LeanSVM.Compiler.LowerObservation LeanSVM.Compiler.LowerStackCell
open LeanSVM.Verify.CpiSafeEntry LeanSVM.Verify.CpiSafePda LeanSVM.Verify.CpiSafeSpl LeanSVM.Verify.CpiSafeCreate
open LeanSVM.Verify.CpiSafeBound

/-- What the certificate of a calling program asks for. -/
abbrev Clears (entry : Ptr → SolanaM Unit) : Prop := RunsSameGuarded (fun _ => Seen cpiPriv) entry

theorem take_clears : Clears (Handler.entry HandlerClosesTest.take getClockSlot 1) :=
  entry_runsSame (fun _ => Seen cpiPriv) HandlerClosesTest.take (by decide) HandlerClosesTest.take_safe
    HandlerClosesTest.take_bounded
    (fun _ _ now a slot new p => by
      unfold HandlerClosesTest.take
      dsimp only
      split
      · exact spl_guarded (fun _ _ h => h) HandlerClosesTest.payOut (by decide) (by decide) a new p
      · exact guardedAfter_pure) 1

/-- The transfer, then the two records are closed: `closeTo` behind the call. -/
private theorem redeem_after [GuardCode] {top : Ptr} (cell : top.toNat ≤ stackCell.toNat)
    (stack : AllocBound.frameTop callDepthCpi + splNeed ≤ top.toNat) (now a slot : UInt64) (new : Unit)
    (p : Query.Cursor (Fin 8)) :
    GuardedAfter (Seen cpiPriv) top p ((HandlerClosesTest.redeem now).after a slot new p) := by
  unfold HandlerClosesTest.redeem HandlerClosesTest.take Handler.closes
  dsimp only
  refine guardedAfter_then (guardedAfter_then ?_ (closeTo_blind _ _)) (closeTo_blind _ _)
  split
  · exact spl_guarded (fun _ _ h => h) HandlerClosesTest.payOut cell stack a new p
  · exact guardedAfter_pure

theorem redeem_clears : Clears (Handler.entry HandlerClosesTest.redeem getClockSlot 1) :=
  entry_runsSame (fun _ => Seen cpiPriv) HandlerClosesTest.redeem (by decide) HandlerClosesTest.take_safe
    HandlerClosesTest.take_bounded
    (fun _ _ now a slot new p => redeem_after (by decide) (by decide) now a slot new p) 1

theorem redeemTimed_clears :
    Clears (Handler.entryTimed (fun now => HandlerClosesTest.redeem now.slot) Handler.getClockNow 1) :=
  entryTimed_runsSame (fun _ => Seen cpiPriv) (fun now => HandlerClosesTest.redeem now.slot) (by decide) (fun now => HandlerClosesTest.take_safe now.slot)
    (fun now => HandlerClosesTest.take_bounded now.slot)
    (fun _ _ now a slot new p => redeem_after (by decide) (by decide) now.slot a slot new p) 1

/-- A signed entry whose call is under an `if`: `Declares` takes it by cases. -/
theorem startEpoch_clears : Clears (Handler.entryPda TransactionHandlerSignedTest.authority
    HandlerReadsTest.startEpochRun) :=
  bound_entryPda_runsSame _ (fun _ _ _ h => h) _ (gateSafe_check _) _ TransactionHandlerSignedTest.sendRewards
    (fun signer now a slot new p => by
      change (if a != 0 then _ else _) = _ ∨ (if a != 0 then _ else _) = _ ∨
        ∃ s, some signer = some s ∧ (if a != 0 then _ else _) = _
      split
      · exact .inr (.inr ⟨signer, rfl, rfl⟩)
      · exact .inl rfl)
    (fun _ _ _ => ⟨by decide, Nat.le_of_ble_eq_true rfl, by decide, by show 40 + 72 * 3 ≤ 256; decide⟩)
    (fun _ _ _ _ => trivial) (by decide) (by decide)
    (fun _ now => TransactionHandlerSignedTest.safe now) (fun _ now => TransactionHandlerSignedTest.bounded now) _ _

theorem changeVote_clears : Clears (Handler.entryPda (DslPdaCanonicalTest.voteRecord.storedBump (holder := 1) (off := 8))
    (fun _ => DslPdaStoredBumpTest.changeVote)) :=
  entryPda_runsSame _ _ (gateSafe_storedBump _ 1 8) _ (by decide)
    (fun _ now => by dsl_safe DslPdaStoredBumpTest.changeVote now)
    (fun _ now => by dsl_bounded DslPdaStoredBumpTest.changeVote now)
    (fun _ _ _ _ _ _ _ _ _ => guardedAfter_pure) _ _

/-! The entry that asks another program, and a walk over the accounts, which makes no call. -/

open LeanSVM.Svm.CheckerHandlerFixtures.Program in
example : Clears askEntry := by calls_clear

/-- `ask` with one byte less than its data in the buffer. -/
def tightAsk (now : UInt64) : AskHandler 0 1 (Fin 3) 1 Unit Unit UInt64 Unit :=
  { LeanSVM.Svm.CheckerHandlerFixtures.Program.ask now with
    call := { (LeanSVM.Svm.CheckerHandlerFixtures.Program.ask 0).call with ixReserve := 0 } }

/-- error: certify: the size of the call of `LeanSVM.Verify.CpiSafeTest.tightAsk` is not proved: -/
#guard_msgs (substring := true) in
example : Clears (AskHandler.entry tightAsk getClockSlot) := by calls_clear

example : Clears (PassedWalk.Test.sum.entry getClockSlot) := by calls_clear

open LeanSVM.Svm.CheckerCreateFixtures.Impl LeanSVM.Svm.CheckerCreateFixtures.Program in
theorem guestBook_clears : Clears (Handler.createEntry guestEntry sign Err.invalidAccountData) :=
  createEntry_runsSame _ (fun _ _ _ h => h) _ _ (by decide) (fun now => by dsl_safe sign now)
    (fun now => by dsl_bounded sign now) (fun _ _ _ _ _ => rfl) _

open CreateTokenHandlerTest in
theorem initPool_clears : Clears (Handler.createAccountEntry (.token vaultAccount) initPool) :=
  createAccountEntry_runsSame _ (fun _ _ _ h => h) _ initPool (by decide)
    (fun signer now => by dsl_safe initPool signer now) (fun signer now => by dsl_bounded initPool signer now)
    (fun _ _ _ _ _ _ => rfl) _

/-! ### The same entries, with no hint -/

example : Clears (Handler.entry HandlerClosesTest.redeem getClockSlot 1) := by calls_clear
example : Clears (Handler.entryTimed (fun now => HandlerClosesTest.redeem now.slot) Handler.getClockNow 1) := by
  calls_clear
example : Clears (Handler.entryPda TransactionHandlerSignedTest.authority HandlerReadsTest.startEpochRun) := by
  calls_clear
example : Clears (Handler.entryPda (DslPdaCanonicalTest.voteRecord.storedBump (holder := 1) (off := 8))
    (fun _ => DslPdaStoredBumpTest.changeVote)) := by calls_clear

open TransactionHandlerSignedTest in
example : Clears (Handler.signedEntry authority startEpoch sendRewards (fun due _ _ => due != 0)) := by calls_clear
open TransactionHandlerSignedTest in
example : Clears (Handler.signedEntry (authority.storedBump 0 24) startEpoch sendRewards (dupErr := 7)) := by
  calls_clear
-- the entries as a program declares them
example : Clears TransactionHandlerSignedTest.startEpochEntry := by calls_clear
example : Clears TransactionHandlerSignedTest.storedBumpEntry := by calls_clear
example : Clears TransactionHandlerSignedTest.lastEpochEntry := by calls_clear
example : Clears SignedEntryWithTest.storeBumpEntry := by calls_clear
-- two addresses in front, in both orders, and with a close behind the call
example : Clears DslPdaAlsoTest.payOutEntry := by calls_clear
example : Clears DslPdaAlsoTest.marketSignsEntry := by calls_clear
example : Clears DslPdaAlsoTest.lastPayOutEntry := by calls_clear

/-- `sendRewards` with one byte less than its data in the buffer. -/
def tightRewards : BoundCpiSpecExt (Fin 5) UInt64 Unit :=
  { TransactionHandlerSignedTest.sendRewards with ixReserve := 8 }

/-- error: certify: the size of the call `LeanSVM.Verify.CpiSafeTest.tightRewards` is not proved: -/
#guard_msgs (substring := true) in
open TransactionHandlerSignedTest in
example : Clears (Handler.signedEntry authority startEpoch tightRewards) := by calls_clear

/-- error: certify: the size of the call `LeanSVM.Verify.CpiSafeTest.tightRewards` is not proved: -/
#guard_msgs (substring := true) in
open TransactionHandlerSignedTest in
example : Clears (Handler.signedClosesEntry authority startEpoch 0 3 tightRewards) := by calls_clear

/-! A call that hands on the accounts after the declared ones: unsigned, signed, behind a row that takes them, and with
the close of a record after it. -/

example : Clears DslPassedTest.unsignedEntry := by calls_clear
example : Clears DslPassedTest.signedForward := by calls_clear
example : Clears DslPassedTest.signedUpTo := by calls_clear
example : Clears DslPassedTest.entry := by calls_clear
example : Clears DslPassedTest.signedClosesUpTo := by calls_clear

/-- `forward` with a table for 18 accounts in all, and up to 17 further ones declared. -/
def forward17 : BoundCpiSpecExt (Fin 4) UInt64 Unit := { DslPassedTest.forward with passed := some 17 }

/-- error: certify: the size of the call `LeanSVM.Verify.CpiSafeTest.forward17` is not proved: -/
#guard_msgs (substring := true) in
open DslPassedTest in
example : Clears (Handler.signedEntry authority.gate record forward17) := by calls_clear

open LeanSVM.Svm.CheckerCreateFixtures.Impl LeanSVM.Svm.CheckerCreateFixtures.Program in
example : Clears (Handler.createEntry guestEntry sign Err.invalidAccountData) := by calls_clear
open CreateTokenHandlerTest in
example : Clears (Handler.createAccountEntry (.token vaultAccount) initPool) := by calls_clear

/-! Writing to the log, as an event does. -/

example : CpiSafeCalm.Calm (fun s => SvmStep.ok () { s with logs := s.logs ++ ["a"] }) := by calm
example : CpiInvokeClear.Blind (fun s => SvmStep.ok () { s with logs := s.logs ++ ["a"] }) := by calm

end LeanSVM.Verify.CpiSafeTest

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.CpiSafeTest."
