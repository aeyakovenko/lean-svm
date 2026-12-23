import LeanSVM.Svm.Decl

/-!
# LeanSVM.Svm.CheckerCloseFixtures.Impl

Implementation half of a small program whose only instruction closes a record. `LeanSVM.Svm.CheckerCloseTest` runs
`#audit_check` on it.
-/

set_option autoImplicit false

namespace LeanSVM.Svm.CheckerCloseFixtures.Impl

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.VerifiedCpiHandler

def ERR_NONZERO : UInt64 := 1

/-- Close the record in slot 0 in favour of the signer in slot 1, if its balance word is 0. -/
def closeRecord : VerifiedCloseHandler (Fin 2) 0 UInt64 Unit where
  target   := 0
  dest     := 1
  specs    := [(0, { writable := true, owner := .program, minSize := 16 }), (1, { writable := true, signer := true })]
  distinct := [(0, 1)]
  read     := Query.word 0 8
  compute  := fun balance _ => Scalar.require (balance == 0) ERR_NONZERO
  event    := fun _ _ _ lam => ⟨7, lam, 0, 0, 0⟩

end LeanSVM.Svm.CheckerCloseFixtures.Impl
