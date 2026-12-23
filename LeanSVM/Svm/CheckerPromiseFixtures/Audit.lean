import LeanSVM.Svm.CheckerPromiseFixtures.Program
import LeanSVM.Verify.PromiseSyntax
import LeanSVM.Verify.TokenWords

/-!
# LeanSVM.Svm.CheckerPromiseFixtures.Audit

Promises of the two instructions, with the words of `PromiseWords`.
-/

set_option autoImplicit false

namespace LeanSVM.Svm.CheckerPromiseFixtures.Audit

open LeanSVM LeanSVM.Verify LeanSVM.Svm.CheckerPromiseFixtures.Impl

svm_call Stamp accounts Impl.Stamp entry Program.entry opcode 0 records record : Mark

/-- Only an owner who signed gets a stamp. -/
def Stamp.OwnerSigned : Prop := ∀ d : Stamp, d.ok → d.owner.signed
/-- The record holds the slot of the call. -/
def Stamp.SetsSlot : Prop := ∀ d : Stamp, d.ok → d.record.after = { d.record.before with slot := d.c.slot }
/-- Only the record changes, and only its data. -/
def Stamp.NothingElse : Prop := ∀ d : Stamp, d.ok → d.OnlyChanges [d.record.key] ∧ d.record.OnlyDataChanges

svm_call Pay accounts Impl.Pay entry Program.entry opcode 1 records record : Mark

/-- Only an owner who signed can pay. -/
def Pay.OwnerSigned : Prop := ∀ d : Pay, d.ok → d.owner.signed
/-- The amount in the data leaves the vault and arrives, unless it is 0. -/
def Pay.Moves : Prop := ∀ d : Pay, d.ok → byteArrayReadU64 d.ix 1 ≠ 0 →
  FundedTransfer d.vault.old d.receiver.old (byteArrayReadU64 d.ix 1) →
  Transferred d.c d.after d.mint.key d.vault.key d.receiver.key d.authority.key (byteArrayReadU64 d.ix 1)
/-- Unless the amount is 0, one call was made: `TransferChecked`, signed for the vault's address. -/
def Pay.OneCall : Prop := ∀ d : Pay, d.ok → byteArrayReadU64 d.ix 1 ≠ 0 → ∃ made, d.calls = [made] ∧
  made.Is d.tokProg.key [(d.vault.key, true, false), (d.mint.key, false, false), (d.receiver.key, true, false),
    (d.authority.key, false, true)] (12 :: u64ToLeBytes (byteArrayReadU64 d.ix 1) ++ [6])
/-- Only the record, the vault and the receiver change. -/
def Pay.NothingElse : Prop := ∀ d : Pay, d.ok → d.OnlyChanges [d.record.key, d.vault.key, d.receiver.key]

/-! For each promise a call that succeeds. -/

def Stamp.ExactlyThisManyAccountsNV : Prop := ∃ d : Stamp, d.ok
def Stamp.OwnerSignedNV : Prop := ∃ d : Stamp, d.ok ∧ d.owner.signed
def Stamp.SetsSlotNV : Prop := ∃ d : Stamp, d.ok ∧ d.record.before.slot ≠ d.c.slot
def Stamp.NothingElseNV : Prop := ∃ d : Stamp, d.ok ∧ d.record.key ≠ d.owner.key
def Pay.AtLeastThisManyAccountsNV : Prop := ∃ d : Pay, d.ok
def Pay.OwnerSignedNV : Prop := ∃ d : Pay, d.ok ∧ d.owner.signed
def Pay.MovesNV : Prop := ∃ d : Pay, d.ok ∧ byteArrayReadU64 d.ix 1 ≠ 0 ∧
  FundedTransfer d.vault.old d.receiver.old (byteArrayReadU64 d.ix 1)
def Pay.OneCallNV : Prop := ∃ d : Pay, d.ok ∧ byteArrayReadU64 d.ix 1 ≠ 0
def Pay.NothingElseNV : Prop := ∃ d : Pay, d.ok ∧ d.record.key ≠ d.vault.key

def AllPromises : Prop :=
  Stamp.ExactlyThisManyAccounts ∧ Stamp.ExactlyThisManyAccountsNV ∧ Stamp.OwnerSigned ∧ Stamp.OwnerSignedNV ∧
  Stamp.SetsSlot ∧ Stamp.SetsSlotNV ∧ Stamp.NothingElse ∧ Stamp.NothingElseNV ∧
  Pay.AtLeastThisManyAccounts ∧ Pay.AtLeastThisManyAccountsNV ∧ Pay.OwnerSigned ∧ Pay.OwnerSignedNV ∧
  Pay.Moves ∧ Pay.MovesNV ∧ Pay.OneCall ∧ Pay.OneCallNV ∧
  Pay.NothingElse ∧ Pay.NothingElseNV

end LeanSVM.Svm.CheckerPromiseFixtures.Audit
