import LeanSVM.Svm.CheckerRecordFixtures.Program

/-!
# LeanSVM.Svm.CheckerRecordFixtures.Audit

The promise of the fixture.
-/

set_option autoImplicit false

namespace LeanSVM.Svm.CheckerRecordFixtures.Audit

open LeanSVM LeanSVM.Verify LeanSVM.Svm.CheckerRecordFixtures.Program

/-- A successful instruction was signed by one of its accounts. -/
def SomeoneSigned : Prop := ∀ (c c' : Chain) (ms : List TxAccMeta) (sg : List Pubkey) (ix : ByteArray)
  (calls : List CpiCall), EntryStep deployment c (.ours ms sg ix calls) c' → ∃ m ∈ ms, m.key ∈ sg

/-- Some instruction succeeds. -/
def SomeoneSignedNV : Prop := ∃ (c c' : Chain) (ms : List TxAccMeta) (sg : List Pubkey) (ix : ByteArray)
  (calls : List CpiCall), EntryStep deployment c (.ours ms sg ix calls) c'

/-- After a successful instruction, some account it was given holds a `Stamp` with the slot of the chain. -/
def SlotStamped : Prop := ∀ (c c' : Chain) (ms : List TxAccMeta) (sg : List Pubkey) (ix : ByteArray)
  (calls : List CpiCall), EntryStep deployment c (.ours ms sg ix calls) c' →
    ∃ m ∈ ms, (Stamp.readBytes (c'.acctOrEmpty m.key).data).slot = c.slot

/-- `SlotStamped` is about a step that exists, at a slot other than zero. -/
def SlotStampedNV : Prop := ∃ (c c' : Chain) (ms : List TxAccMeta) (sg : List Pubkey) (ix : ByteArray)
  (calls : List CpiCall), c.slot ≠ 0 ∧ EntryStep deployment c (.ours ms sg ix calls) c'

def AllPromises : Prop := SomeoneSigned ∧ SlotStamped ∧ SomeoneSignedNV ∧ SlotStampedNV

end LeanSVM.Svm.CheckerRecordFixtures.Audit
