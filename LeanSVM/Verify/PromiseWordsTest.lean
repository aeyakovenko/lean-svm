import LeanSVM.Svm.CheckerPromiseFixtures.Proofs
import LeanSVM.Compiler.CertifyDriver

/-!
# Two checks of the words of `PromiseWords` (`lean-svm#192`)

1. A sentence about the record cannot be true of a record that disappears. `loose` writes into any writable account.
   On an account of the program without lamports the call succeeds, the account is gone afterwards, and the sentences
   "the record holds the slot" and "only its data changes" are both false.
2. `svm_call` with a binder: the sentence about the number of accounts speaks of every value of it.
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

private theorem succeeds : (match looseEntry ACC_MEM_LO call.start with | .ok _ _ => true | .err _ _ => false) =
    true := by
  decide +kernel

/-- The call succeeds, and the write is in the chain before the account is removed. Afterwards nothing is there, so
    neither sentence holds. -/
theorem vanishes : call.ok ∧ byteArrayReadU64 (call.committed.acctOrEmpty record).data 0 = 100 ∧
    ¬ call.record.Survives ∧ call.record.after ≠ { call.record.before with slot := call.c.slot } ∧
    ¬ call.record.OnlyDataChanges := by
  refine ⟨?_, by decide +kernel, ?_, ?_, fun only => only.1 (by decide +kernel)⟩
  · have h := succeeds
    split at h
    · next post run => exact ⟨post, run⟩
    · cases h
  · change ¬ (call.after.acctOrEmpty record).lamports ≠ 0
    decide +kernel
  · intro same
    have slots := congrArg Mark.slot same
    change byteArrayReadU64 (call.after.acctOrEmpty record).data 0 = 100 at slots
    revert slots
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
theorem atLeastTwo : Either.AtLeastTheseAccounts := by
  intro kind d h
  cases kind with
  | stamp => exact Nat.le_of_eq (stampRan d h).1.symm
  | pay =>
    obtain ⟨count, _⟩ := Handler.ran pay (pay_safe _) (pay_bounded _) d.fits (payRan d h)
      (show Pay.count < 2 ^ 64 by decide)
    exact Nat.le_trans (by decide : Stamp.count ≤ Pay.count) count

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.PromiseWordsTest."

end LeanSVM.Verify.PromiseWordsTest
