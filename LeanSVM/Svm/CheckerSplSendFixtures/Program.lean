import LeanSVM.Verify.Arguments
import LeanSVM.Verify.HandlerForm
import LeanSVM.Verify.VerifiedCpiHandler

/-!
# LeanSVM.Svm.CheckerSplSendFixtures.Program

The same token transfer twice: once through `run`, which checks the token program, and once through `send`, which does
not. `CheckerSplSendTest` shows that `#audit_check` refuses only the second.
-/

set_option autoImplicit false

namespace LeanSVM.Svm.CheckerSplSendFixtures.Program

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.VerifiedCpiHandler

def transfer : SplTransferCall (Fin 5) UInt64 Unit where
  tokProg := 0
  src := 1
  mint := 2
  dst := 3
  auth := .signer 4
  amount := fun amount _ => amount
  decimals := fun _ => 6

arguments SendArgs where
  amount : u64 @ 0

@[inline] def checked (_now : UInt64) : Handler 0 (Fin 5) 8 UInt64 Unit where
  targets := fun i => i.elim0
  specs := [(4, { signer := true })]
  read := SendArgs.arg.amount
  compute := fun _ _ => Pure.pure ()
  fields := fun i => i.elim0
  event := fun amount _ _ => ⟨1, amount, 0, 0, 0⟩
  after := fun amount _ b p => transfer.run amount b p

@[inline] def unchecked (now : UInt64) : Handler 0 (Fin 5) 8 UInt64 Unit :=
  { checked now with after := fun amount _ b p => transfer.send amount b p }

end LeanSVM.Svm.CheckerSplSendFixtures.Program
