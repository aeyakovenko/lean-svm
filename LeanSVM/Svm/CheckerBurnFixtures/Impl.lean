import LeanSVM.Svm.Decl
import LeanSVM.Verify.DslCpiBurnSigned

/-!
# LeanSVM.Svm.CheckerBurnFixtures.Impl

Implementation half of a small downstream program that writes an `SplBurnSignedCall` descriptor and uses
it in a `VerifiedCpiEffectHandler`. `LeanSVM.Svm.CheckerBurnTest` runs `#audit_check` on it.
-/

set_option autoImplicit false

namespace LeanSVM.Svm.CheckerBurnFixtures.Impl

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.DslCpiEffect LeanSVM.Verify.DslCpiMintBurn

/-- Burn the requested amount from an escrow owned by the address of `[tag, key(slot 0), 254]`. -/
abbrev burnCall : SplBurnSignedCall (Fin 6) UInt64 where
  tokProg  := 5
  account  := 3
  mint     := 2
  auth     := 4
  tag      := 0x52574442
  seedAcct := 0
  bump     := fun _ => 254
  amount   := id

abbrev amountQ : Query (Fin 6) 8 UInt64 := Query.arg 0

/-- Counts the burned amount in slots 0 and 1, then burns it unless it is zero. -/
def burnHandler : VerifiedCpiEffectHandler (Fin 6) 8 UInt64 UInt64 where
  first := 0
  second := 1
  specs := []
  distinct := [(0, 1)]
  read := amountQ
  compute := fun a _ => Scalar.pure a
  fields₁ := fun a _ _ => Writes.put 0 a Writes.nil
  fields₂ := fun a _ _ => Writes.put 0 a Writes.nil
  effect := burnCall.toCpiEffectWhenNonZero amountQ

end LeanSVM.Svm.CheckerBurnFixtures.Impl
