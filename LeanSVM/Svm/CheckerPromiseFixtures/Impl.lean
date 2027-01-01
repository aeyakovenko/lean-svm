import LeanSVM.Program

/-!
# LeanSVM.Svm.CheckerPromiseFixtures.Impl

The record, the account names and the arguments of a small program for `CheckerPromiseTest`. The handlers are
in `Program`.
-/

set_option autoImplicit false

namespace LeanSVM.Svm.CheckerPromiseFixtures.Impl

open LeanSVM LeanSVM.Verify

/-- What a record holds: the slot of its last change. -/
structure Mark where
  slot : UInt64

def Mark.readBytes (data : ByteArray) : Mark := ⟨byteArrayReadU64 data 0⟩

accounts Stamp := record, owner

accounts Pay := receiver, vault, authority, mint, tokProg, owner, record

arguments PayArgs := amount : u64

end LeanSVM.Svm.CheckerPromiseFixtures.Impl
