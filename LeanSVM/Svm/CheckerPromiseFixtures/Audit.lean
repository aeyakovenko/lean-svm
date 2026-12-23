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
/-- The amount in the data leaves the vault and arrives, unless it is 0 or one of the two token accounts is left
without lamports. -/
def Pay.Moves : Prop := ∀ d : Pay, d.ok → byteArrayReadU64 d.ix 1 ≠ 0 → d.vault.Survives → d.receiver.Survives →
  Transferred d.c d.after d.mint.key d.vault.key d.receiver.key d.authority.key (byteArrayReadU64 d.ix 1)
/-- Only the record, the vault and the receiver change. -/
def Pay.NothingElse : Prop := ∀ d : Pay, d.ok → d.OnlyChanges [d.record.key, d.vault.key, d.receiver.key]

/-! For each promise a call that succeeds. -/

def Stamp.ExactlyTheseAccountsNV : Prop := ∃ d : Stamp, d.ok
def Stamp.OwnerSignedNV : Prop := ∃ d : Stamp, d.ok ∧ d.owner.signed
def Stamp.SetsSlotNV : Prop := ∃ d : Stamp, d.ok ∧ d.record.before.slot ≠ d.c.slot
def Stamp.NothingElseNV : Prop := ∃ d : Stamp, d.ok ∧ d.record.key ≠ d.owner.key
def Pay.AtLeastTheseAccountsNV : Prop := ∃ d : Pay, d.ok
def Pay.OwnerSignedNV : Prop := ∃ d : Pay, d.ok ∧ d.owner.signed
def Pay.MovesNV : Prop := ∃ d : Pay, d.ok ∧ byteArrayReadU64 d.ix 1 ≠ 0
def Pay.NothingElseNV : Prop := ∃ d : Pay, d.ok ∧ d.record.key ≠ d.vault.key

def AllPromises : Prop :=
  Stamp.ExactlyTheseAccounts ∧ Stamp.ExactlyTheseAccountsNV ∧ Stamp.OwnerSigned ∧ Stamp.OwnerSignedNV ∧
  Stamp.SetsSlot ∧ Stamp.SetsSlotNV ∧ Stamp.NothingElse ∧ Stamp.NothingElseNV ∧
  Pay.AtLeastTheseAccounts ∧ Pay.AtLeastTheseAccountsNV ∧ Pay.OwnerSigned ∧ Pay.OwnerSignedNV ∧
  Pay.Moves ∧ Pay.MovesNV ∧ Pay.NothingElse ∧ Pay.NothingElseNV

end LeanSVM.Svm.CheckerPromiseFixtures.Audit
