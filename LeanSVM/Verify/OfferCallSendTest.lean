import LeanSVM.Verify.OfferCallSend
import LeanSVM.Verify.OfferCallTest

/-! The premises of `send_ran` and `send_runs` about the handler and the start, on the basket order. -/
set_option autoImplicit false

namespace LeanSVM.Verify.OfferCall.SendTest
open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.VerifiedHandler
open LeanSVM.Verify.OfferCall.Example LeanSVM.Verify.OfferCall.Test

/-- The call as `entry` writes it is the call of the quoter. -/
example : Send.CallIs basket 112 (fun slot data len => callQuoter (slot 2) (slot 3) data len) := fun _ _ _ => rfl

example : ((112 : UInt64) + 7) &&& 0xfffffffffffffff8 = 112 ∧
    40 + 72 * basket.asks.accounts.length ≤ (112 : UInt64).toNat := by decide

/-- `Fits.answerBounded`: the specs that are checked first make the answer account long enough. -/
example (a : Read) (y : Query.Inputs (Fin 5)) (_ : (0 : UInt64).toNat ≤ y.ix.size) :
    (guardedRead basket.asks.answerSpecs Err.invalidAccountData [] (basket.asks.answer a)).bounded y := by
  refine guardedRead_bounded _ _ _ _ (by decide) (fun x _ sat _ => ?_) y (Nat.zero_le _)
  have held := (sat (3, { writable := true, minSize := 72 }) List.mem_cons_self).minSize (by decide)
  have fit : Query.Fits x 3 0 8 := Nat.le_trans (by decide) (UInt64.le_iff_toNat_le.mp held)
  exact ⟨⟨trivial, trivial⟩, fun _ _ => ⟨trivial, fun _ _ => ⟨fit, fun _ _ => trivial⟩⟩⟩

/-- `Start` just after `main` made its frame, `size` bytes below the top of the stack. -/
example {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} (bounds : AgaveTxBounds c ms sg ix)
    (pid : Pubkey) (cpi : VerifyCpiHandler) (run : Ptr) (room : STACK_MEM_LO.toNat + 112 ≤ run.toNat) :
    Send.Start bounds pid 112 run { serializeTxWithCpi c ms sg ix pid cpi with stackSp := run } :=
  ⟨fun _ _ => rfl, rfl, rfl, rfl, room, Nat.le_refl _⟩

end LeanSVM.Verify.OfferCall.SendTest
