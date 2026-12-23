import LeanSVM.Verify.OfferCallSend
import LeanSVM.Verify.OfferCallTest

/-! The premises of `send_ran` and `send_runs` about the handler, on the basket order. -/
set_option autoImplicit false

namespace LeanSVM.Verify.OfferCall.SendTest
open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.OfferCall.Example LeanSVM.Verify.OfferCall.Test

/-- The call as `entry` writes it is the call of the quoter. -/
example : Send.CallIs basket 112 (fun slot data len => callQuoter (slot 2) (slot 3) data len) := fun _ _ _ => rfl

example : ((112 : UInt64) + 7) &&& 0xfffffffffffffff8 = 112 ∧
    40 + 72 * basket.asks.accounts.length ≤ (112 : UInt64).toNat := by decide

example : (basket.asks.accounts.map Prod.fst).Nodup := by decide

end LeanSVM.Verify.OfferCall.SendTest
