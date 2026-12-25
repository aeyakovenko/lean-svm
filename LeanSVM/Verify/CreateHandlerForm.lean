import LeanSVM.Verify.DslCreateStep

/-!
# A handler that creates an account (`lean-svm#140`)

`Handler.createEntry` is `Handler.entry` for an instruction that creates one account, `create`, and may write others.
The address check is part of the entry, and the creation signs with the seeds of that check. So a program cannot create
an account at an address that it did not check. What a successful instruction did: `Handler.ran_create`.

The order: the reads and checks of the handler, its writes, the creation, then its `after` if it declares one, then the
log. A handler without an `after` does nothing after the creation. `ran_create` and `works_create` are for such
handlers.
-/
set_option autoImplicit false

namespace LeanSVM.Verify.Handler
open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.DslMultiWrite
open LeanSVM.Verify.DslPdaExt

/-- `h`, with `step` after its writes and before its own `after`. -/
@[inline, dsl_unroll] def withStep {k : Nat} {ι α β : Type} {len : UInt64} (h : Handler k ι len α β)
    (step : α → UInt64 → β → Query.Cursor ι → SolanaM Unit) : Handler k ι len α β :=
  { h with after := fun v slot new p => step v slot new p >>= fun _ => h.after v slot new p }

/-- Parse `n` accounts, check that the new account is at its address, read the clock, run `h` at that slot. After the
writes of `h`, create the account, then run the `after` of `h`, if it has one. Accounts after the `n` can only be
read. -/
@[inline, dsl_unroll] def createEntry {k n : Nat} {len : UInt64} {α β : Type} (create : CreateCall (Fin n) α β)
    (h : UInt64 → Handler k (Fin n) len α β) (dupErr : UInt64 := Err.invalidAccountData)
    (input : Ptr) : SolanaM Unit :=
  withPrefixTrailing n input dupErr fun cur =>
    runWithSigner create.address.gate (fun signer p => slotNow >>= fun now =>
    ((h now).withStep (create.run signer)).run (pure now) p) cur create.owned

/-- `createEntry` for any new account, a token account included. `h` gets the signer of the new address, so that it can
store the bump. -/
@[inline, dsl_unroll] def createAccountEntry {k n : Nat} {len : UInt64} {α β : Type} (new : NewAccount (Fin n) α β)
    (h : PdaSigner (Fin n) → UInt64 → Handler k (Fin n) len α β) (dupErr : UInt64 := Err.invalidAccountData)
    (input : Ptr) : SolanaM Unit :=
  withPrefixTrailing n input dupErr fun cur =>
    runWithSigner new.address.gate (fun signer p => slotNow >>= fun now =>
    ((h signer now).withStep (new.run signer)).run (pure now) p) cur new.owned

theorem createEntry_eq {k n : Nat} {len : UInt64} {α β : Type} (create : CreateCall (Fin n) α β)
    (h : UInt64 → Handler k (Fin n) len α β) (dupErr input : Ptr) :
    createEntry create h dupErr input = createAccountEntry (.record create) (fun _ => h) dupErr input := rfl

end LeanSVM.Verify.Handler
