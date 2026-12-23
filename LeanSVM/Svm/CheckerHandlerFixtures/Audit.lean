import LeanSVM.Svm.CheckerHandlerFixtures.Program

/-!
# LeanSVM.Svm.CheckerHandlerFixtures.Audit

The promise of the fixture.
-/

set_option autoImplicit false

namespace LeanSVM.Svm.CheckerHandlerFixtures.Audit

open LeanSVM LeanSVM.Verify LeanSVM.Svm.CheckerHandlerFixtures.Program

/-- A successful instruction was signed by one of its accounts. -/
def SomeoneSigned : Prop := ∀ (c c' : Chain) (ms : List TxAccMeta) (sg : List Pubkey) (ix : ByteArray)
  (calls : List CpiCall), EntryStep deployment c (.ours ms sg ix calls) c' → ∃ m ∈ ms, m.key ∈ sg

/-- Some instruction succeeds. -/
def SomeoneSignedNV : Prop := ∃ (c c' : Chain) (ms : List TxAccMeta) (sg : List Pubkey) (ix : ByteArray)
  (calls : List CpiCall), EntryStep deployment c (.ours ms sg ix calls) c'

def AllPromises : Prop := SomeoneSigned ∧ SomeoneSignedNV

end LeanSVM.Svm.CheckerHandlerFixtures.Audit
