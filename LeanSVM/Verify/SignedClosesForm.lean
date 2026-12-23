import LeanSVM.Verify.SignedHandlerForm
import LeanSVM.Verify.HandlerClosesForm

/-!
# A signed call, then the close of a record

`Handler.signedClosesEntry` is `Handler.signedEntry` with `Handler.closes target dest` after the call: check the address,
write the records, make the signed call, then move all lamports of the written account `target` to `dest` and give
`target` back to the System program. The call still sees the record, and may sign with a seed read from it.

This module holds only what such a program runs. The theorems are in `SignedCloses`.
-/
set_option autoImplicit false

namespace LeanSVM.Verify.Handler
open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.DslMultiWrite
open LeanSVM.Verify.DslBoundCpiExt LeanSVM.Verify.DslPdaExt

/-- `signedEntry`, then the close of the written account `target`, whose lamports go to `dest`. The arguments are those
of `signedEntry`, with `target` (an index into `h`'s `targets`) and `dest` (an account) after `h`. -/
@[inline, dsl_unroll] def signedClosesEntry {k n : Nat} {len : UInt64} {α β : Type} (authority : PdaGate (Fin n))
    (h : UInt64 → VerifiedHandlerN k (Fin n) len α β) (target : Fin k) (dest : Fin n)
    (call : BoundCpiSpecExt (Fin n) α β) (when_ : α → UInt64 → β → Bool := fun _ _ _ => true)
    (dupErr : UInt64 := Err.invalidAccountData) (_owned : authority.seeds.prog = .program := by rfl)
    (_unsigned : ∀ a slot b, call.signer a slot b = none := by exact fun _ _ _ => rfl) (input : Ptr) : SolanaM Unit :=
  withPrefixTrailing n input dupErr fun cur => runWithSigner authority (fun signer p => slotNow >>= fun now =>
    (({ h now with
        after := fun a slot b p => if when_ a slot b then call.toAfterSigned signer a slot b p else pure () } :
      Handler k (Fin n) len α β).closes target dest).run (pure now) p) cur _owned

end LeanSVM.Verify.Handler
