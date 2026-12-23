import LeanSVM.Verify.HandlerForm
import LeanSVM.Verify.DslBoundCpiExt
import LeanSVM.Verify.DslPdaSigner

/-!
# A handler whose call is signed by an address of the program (`lean-svm#137`)

`Handler.signedEntry` is `Handler.entry` for a handler that makes one call, `call`, signed with the seeds of the account
`authority`: a vault that pays out, a mint authority, a new account at an address of the program. The address check is
part of the entry, and the signer for the call comes from it. A handler cannot sign for an address it did not check.
What a successful instruction did: `Handler.ran_signed`.
-/
set_option autoImplicit false

namespace LeanSVM.Verify.Handler
open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.DslMultiWrite
open LeanSVM.Verify.DslBoundCpiExt LeanSVM.Verify.DslPdaExt

/-- The slot of the clock, as the `clock` of a `signedEntry`. It is a function of its own in the compiled program: the
clock read next to an address check does not certify when it is inlined (`lean-svm#198`). -/
@[noinline] def slotNow : SolanaM UInt64 := getClockSlot

/-- Parse `n` accounts, check that `authority` is at the address of its seeds, read the clock, run `h` at that slot.
After the writes, make `call`, signed for `authority`, if `when_` holds. The address is checked in either case.

`authority` is a `PdaCheck` (the one address of the seeds, found by search) or `check.storedBump holder off` (a valid
address for the seeds and the stored bump, without the search). The seeds must be for the running program (`_owned`),
and `call` names no signer itself (`_unsigned`). Accounts after the `n` can only be read. -/
@[inline, dsl_unroll] def signedEntry {k n : Nat} {len : UInt64} {α β : Type} (authority : PdaGate (Fin n))
    (h : UInt64 → VerifiedHandlerN k (Fin n) len α β) (call : BoundCpiSpecExt (Fin n) α β) (clock : SolanaM UInt64)
    (when_ : α → UInt64 → β → Bool := fun _ _ _ => true) (dupErr : UInt64 := Err.invalidAccountData)
    (_owned : authority.seeds.prog = .program := by rfl)
    (_unsigned : ∀ a slot b, call.signer a slot b = none := by exact fun _ _ _ => rfl) (input : Ptr) : SolanaM Unit :=
  withPrefixTrailing n input dupErr fun cur => runWithSigner authority (fun signer p => clock >>= fun now =>
    ({ h now with
        after := fun a slot b p => if when_ a slot b then call.toAfterSigned signer a slot b p else pure () } :
      Handler k (Fin n) len α β).run (pure now) p) cur _owned

end LeanSVM.Verify.Handler
