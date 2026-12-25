import LeanSVM.Program

/-! For `CheckerImplTest`: the fields of `count` show one counter, and its last step clears 32 more bytes. -/
set_option autoImplicit false

namespace LeanSVM.Svm.CheckerHiddenFixtures.Impl
open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.VerifiedHandler

def count (_ : UInt64) : Handler 1 (Fin 1) 0 UInt64 UInt64 where
  targets := fun _ => 0
  specs := [(0, { writable := true, owner := .program, minSize := 48 })]
  read := Query.word 0 0
  compute := fun n _ => .add n 1
  fields := fun _ _ _ n => Writes.put 0 n Writes.nil
  event := fun _ _ n => ⟨1, n, 0, 0, 0⟩
  after := fun _ _ _ p => storePubkeyAt (p.slot 0) 8 Pubkey.zero

/-- The same under a name that Lean gives to things nobody wrote. -/
def count._hidden.mk (now : UInt64) : Handler 1 (Fin 1) 0 UInt64 UInt64 :=
  { count now with after := fun _ _ _ p => storeU64 (p.slot 0) 8 0 }

end LeanSVM.Svm.CheckerHiddenFixtures.Impl
