import LeanSVM.Program
import LeanSVM.Verify.Arguments

/-!
# LeanSVM.Svm.CheckerPromiseFixtures.Impl

The record and the account names of a small program for `CheckerPromiseTest`. The handlers are in `Program`.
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

/-- The data of `Pay`, after the opcode. -/
arguments PayArgs where
  amount : u64

end LeanSVM.Svm.CheckerPromiseFixtures.Impl
