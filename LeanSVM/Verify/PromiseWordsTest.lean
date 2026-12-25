import LeanSVM.Svm.CheckerPromiseFixtures.Proofs
import LeanSVM.Compiler.CertifyDriver
import LeanSVM.Verify.PromiseHistory

/-!
# Checks of the words of `PromiseWords` (`lean-svm#192`)

1. A sentence about the record cannot be true of a record that disappears. `loose` writes into any writable account.
   On an account of the program without lamports the call succeeds, the account is gone afterwards, and the sentences
   "the record holds the slot" and "only its data changes" are both false.
2. `Closed` is not met by a program that only takes the lamports, although the account is gone in `d.after`; it is met
   by one that also empties the data and gives the account back.
3. `svm_call` with a binder: the sentence about the number of accounts speaks of every value of it.
4. `passed`: the accounts after the declared ones, under the name `svm_call` gives them.
5. A program that succeeds but gives away an account that still has data: Solana refuses the instruction, so the call
   is not `ok` and `after` is the chain before.
-/

set_option autoImplicit false

namespace LeanSVM.Verify.PromiseWordsTest

open LeanSVM LeanSVM.Verify ConstructiveChainAuto
open LeanSVM.Verify.Query LeanSVM.Verify.DslGenericEntry
open LeanSVM.Svm.CheckerPromiseFixtures.Impl LeanSVM.Svm.CheckerPromiseFixtures.Program

/-! ### An account without lamports -/

/-- `stamp` without its requirement on the record's owner, which also asks for lamports. -/
@[inline] def loose (now : UInt64) : Handler 1 (Fin Stamp.count) 1 Unit Unit where
  targets := fun _ => Stamp.record
  specs := [(Stamp.record, { writable := true, owner := .any, minSize := 8 })]
  errAlias := Err.invalidAccountData
  read := Pure.pure ()
  compute := fun _ _ => Pure.pure ()
  fields := fun _ _ _ _ => Writes.put 0 now Writes.nil
  event := fun _ slot _ => ⟨1, slot, 0, 0, 0⟩

def looseEntry (input : Ptr) : SolanaM Unit := dsl_entry loose getClockSlot Err.invalidAccountData input

svm_call Loose accounts Stamp entry looseEntry opcode 0 records record : Mark

private def programId : Pubkey := ⟨1, 0, 0, 0⟩
private def record : Pubkey := ⟨13, 0, 0, 0⟩
private def owner : Pubkey := ⟨3, 0, 0, 0⟩

/-- A record of the program that has no lamports. -/
private def emptied : ChainAcct :=
  { key := record, owner := programId, lamports := 0, data := ByteArray.mk (List.replicate 8 0).toArray }

private def chain : Chain :=
  { slot := 100
    accts := fun k => [emptied].find? (·.key == k)
    keysConsistent := fun k a found => by
      have := List.find?_some found
      exact beq_iff_eq.mp this }

private def metas : List TxAccMeta := [⟨record, true⟩, ⟨owner, false⟩]
private def data : ByteArray := ⟨#[0]⟩

private theorem bounds : AgaveTxBounds chain metas [] data := by
  refine ⟨by decide, fun m member => ?_, by decide +kernel⟩
  simp only [metas, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl <;> decide +kernel

private def call : Loose :=
  { c := chain, pid := programId, sg := [], ix := data, metas, cpi := defaultCpiHandler, linked := [],
    returns := fun _ _ => none, enough := by decide, fits := bounds, opcode := by decide,
    policy := defaultCpiHandler_satisfies_cpiPolicyNested programId, unlinked := unlinked_nil }

/-- The call succeeds, and the write is in the chain before the account is removed. Afterwards nothing is there, so
    neither sentence holds. -/
theorem vanishes : call.ok ∧ byteArrayReadU64 (call.committed.acctOrEmpty record).data 0 = 100 ∧
    ¬ call.record.Survives ∧ call.record.after ≠ { call.record.before with slot := call.c.slot } ∧
    ¬ call.record.OnlyDataChanges := by
  refine ⟨call.ok_of_check (by decide +kernel), by decide +kernel, ?_, ?_, fun only => only.1 (by decide +kernel)⟩
  · change ¬ (call.after.acctOrEmpty record).lamports ≠ 0
    decide +kernel
  · intro same
    have slots := congrArg Mark.slot same
    change byteArrayReadU64 (call.after.acctOrEmpty record).data 0 = 100 at slots
    revert slots
    decide +kernel

/-! ### Closing -/

/-- Move the record's lamports to the owner. With `whole`, also empty its data and give it to the System program. -/
@[inline] def takeOut (whole : Bool) (record owner : AccountView) : SolanaM Unit := do
  let lamports ← AccountView.lamports record
  let held ← AccountView.lamports owner
  AccountView.setLamports owner (held + lamports)
  AccountView.setLamports record 0
  if whole then
    rawStoreU64 (record + ABI.accDataLenOffset) 0
    rawStoreU64 (record + ABI.accOwnerOffset) 0
    rawStoreU64 (record + ABI.accOwnerOffset + 8) 0
    rawStoreU64 (record + ABI.accOwnerOffset + 16) 0
    rawStoreU64 (record + ABI.accOwnerOffset + 24) 0

@[inline] def draining (whole : Bool) (now : UInt64) : Handler 1 (Fin Stamp.count) 1 Unit Unit :=
  { loose now with
    specs := [(Stamp.record, { writable := true, owner := .program, minSize := 8 }),
      (Stamp.owner, { writable := true })]
    after := fun _ _ _ p => takeOut whole (p.slot Stamp.record) (p.slot Stamp.owner) }

def drainEntry (input : Ptr) : SolanaM Unit :=
  dsl_entry (draining false) getClockSlot Err.invalidAccountData input

def closeEntry (input : Ptr) : SolanaM Unit :=
  dsl_entry (draining true) getClockSlot Err.invalidAccountData input

svm_call Drain accounts Stamp entry drainEntry opcode 0
svm_call Shut accounts Stamp entry closeEntry opcode 0

private def funded : Chain :=
  { slot := 100
    accts := fun k => [{ emptied with lamports := 5 }, { emptied with key := owner, owner := Pubkey.zero }].find?
      (·.key == k)
    keysConsistent := fun k a found => by
      have := List.find?_some found
      exact beq_iff_eq.mp this }

private theorem fundedBounds : AgaveTxBounds funded [⟨record, true⟩, ⟨owner, true⟩] [] data := by
  refine ⟨by decide, fun m member => ?_, by decide +kernel⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl <;> decide +kernel

private def onFunded (entry : Ptr → SolanaM Unit) : Attempt entry 0 Stamp.count :=
  { c := funded, pid := programId, sg := [], ix := data, metas := [⟨record, true⟩, ⟨owner, true⟩],
    cpi := defaultCpiHandler, linked := [], returns := fun _ _ => none, enough := by decide, fits := fundedBounds,
    opcode := by decide, policy := defaultCpiHandler_satisfies_cpiPolicyNested programId, unlinked := unlinked_nil }

/-- Taking only the lamports: the account is gone in `after`, but its data and owner are still there right after the
    instruction, so it is not closed. -/
theorem drainedNotClosed : Drain.record (onFunded drainEntry) |>.Closed → False := by
  intro closed
  have size := closed.2.1
  change ((onFunded drainEntry).committed.acctOrEmpty record).data.size = 0 at size
  revert size
  decide +kernel

theorem drains : (onFunded drainEntry).ok ∧ (onFunded drainEntry).after.accts record = none :=
  ⟨Attempt.ok_of_check _ (by decide +kernel), by decide +kernel⟩

theorem closes : (onFunded closeEntry).ok ∧ (Shut.record (onFunded closeEntry)).Closed := by
  refine ⟨Attempt.ok_of_check _ (by decide +kernel), ?_⟩
  change ((onFunded closeEntry).committed.acctOrEmpty record).lamports = 0 ∧
    ((onFunded closeEntry).committed.acctOrEmpty record).data.size = 0 ∧
    ((onFunded closeEntry).committed.acctOrEmpty record).owner = systemProgId
  decide +kernel

/-! ### The accounts after the declared ones -/

svm_call Longer accounts Stamp entry looseEntry opcode 0 records record : Mark passed others : Mark

private def other : Pubkey := ⟨4, 0, 0, 0⟩

private theorem longerBounds : AgaveTxBounds funded [⟨record, true⟩, ⟨owner, false⟩, ⟨other, true⟩] [] data := by
  refine ⟨by decide, fun m member => ?_, by decide +kernel⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl <;> decide +kernel

private def longer : Longer :=
  { c := funded, pid := programId, sg := [], ix := data,
    metas := [⟨record, true⟩, ⟨owner, false⟩, ⟨other, true⟩], cpi := defaultCpiHandler, linked := [],
    returns := fun _ _ => none, enough := by decide, fits := longerBounds, opcode := by decide,
    policy := defaultCpiHandler_satisfies_cpiPolicyNested programId, unlinked := unlinked_nil }

/-- The call succeeds with one account more, and that account keeps its owner. -/
theorem passedKeepOwner : longer.ok ∧ longer.others.map (·.key) = [other] ∧
    ∀ a ∈ longer.others, a.new.owner = a.old.owner := by
  refine ⟨longer.ok_of_check (by decide +kernel), rfl, fun a member => ?_⟩
  · change a ∈ [longer.accountAt ⟨other, true⟩ Mark.readBytes] at member
    rw [List.mem_singleton.mp member]
    change (longer.after.acctOrEmpty other).owner = (funded.acctOrEmpty other).owner
    decide +kernel

/-! ### A binder -/

inductive Kind where
  | stamp | pay

def Kind.op : Kind → UInt8
  | .stamp => 0
  | .pay => 1

svm_call Either (kind : Kind) accounts Stamp entry LeanSVM.Svm.CheckerPromiseFixtures.Program.entry opcode kind.op

open LeanSVM.Svm.CheckerPromiseFixtures.Proofs in
/-- Both instructions refuse fewer than the two accounts of `Stamp`. -/
theorem atLeastTwo : Either.AtLeastThisManyAccounts := by
  intro kind d h
  cases kind with
  | stamp => exact Nat.le_of_eq (stampRan d h).1.symm
  | pay =>
    obtain ⟨count, _⟩ := Handler.ran pay (pay_safe _) (pay_bounded _) d.fits (payRan d h)
      (show Pay.count < 2 ^ 64 by decide)
    exact Nat.le_trans (by decide : Stamp.count ≤ Pay.count) count

/-! ### An account with data is given away -/

/-- Writes a new owner into the first account and returns success. -/
def giveAwayEntry (input : Ptr) : SolanaM Unit := storeU64 (input + 8) ABI.accOwnerOffset 7

private def filled : ChainAcct :=
  { emptied with lamports := 1000000000, data := ByteArray.mk (List.replicate 8 1).toArray }

private def holding : Chain :=
  { slot := 100
    accts := fun k => [filled].find? (·.key == k)
    keysConsistent := fun k a found => by
      have := List.find?_some found
      exact beq_iff_eq.mp this }

private def givenAway : Attempt giveAwayEntry 0 1 :=
  { c := holding, pid := programId, sg := [], ix := data, metas := [⟨record, true⟩], cpi := defaultCpiHandler,
    linked := [], returns := fun _ _ => none, enough := by decide,
    fits := by
      refine ⟨by decide, fun m member => ?_, by decide +kernel⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at member
      subst member
      decide +kernel
    opcode := by decide, policy := defaultCpiHandler_satisfies_cpiPolicyNested programId, unlinked := unlinked_nil }

#guard match giveAwayEntry ACC_MEM_LO givenAway.start with | .ok _ _ => true | .err _ _ => false
#guard givenAway.result.isNone

theorem givenAway_refused : ¬ givenAway.ok ∧ givenAway.after = givenAway.c := by
  have refused : givenAway.result = none := Option.isNone_iff_eq_none.mp (by decide +kernel)
  refine ⟨fun ok => ?_, by unfold Attempt.after; rw [refused]⟩
  obtain ⟨post, is⟩ := (givenAway.ok_iff_result).mp ok
  cases refused.symm.trans is

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.PromiseWordsTest."

/-! ### The words about creating records and about histories -/

example : SystemRuns defaultCpiHandler := fun _ _ _ => rfl

/-- An account without lamports is no record, whatever it holds. -/
example (a : ChainAcct) (empty : a.lamports = 0) (pid : Pubkey) (size : UInt64) (tag : UInt32) :
    ¬ IsRecord a pid size tag := fun record => record.1 empty

example (entry : Ptr → SolanaM Unit) (dep : Deployment) (c : Chain) :
    InRow dep c ([] : List (Attempt entry 0 0)) c := ⟨[], .nil c⟩

end LeanSVM.Verify.PromiseWordsTest
