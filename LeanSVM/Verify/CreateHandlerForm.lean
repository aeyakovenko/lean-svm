import LeanSVM.Verify.DslCreateStep

/-!
# A handler that creates an account (`lean-svm#140`)

`Handler.createEntry` is `Handler.entry` for an instruction that creates one account, `create`, and may write others.
The address check is part of the entry, and the creation signs with the seeds of that check. So a program cannot create
an account at an address that it did not check. What a successful instruction did: `Handler.ran_create`.
-/
set_option autoImplicit false

namespace LeanSVM.Verify.Handler
open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.DslMultiWrite
open LeanSVM.Verify.DslPdaExt

/-- Parse `n` accounts, check that the new account is at its address, read the clock, run `h` at that slot. After the
writes, create the account. Accounts after the `n` can only be read. -/
@[inline, dsl_unroll] def createEntry {k n : Nat} {len : UInt64} {α β : Type} (create : CreateCall (Fin n) α β)
    (h : UInt64 → VerifiedHandlerN k (Fin n) len α β) (dupErr : UInt64 := Err.invalidAccountData)
    (input : Ptr) : SolanaM Unit :=
  withPrefixTrailing n input dupErr fun cur =>
    runWithSigner create.address.gate (fun signer p => slotNow >>= fun now =>
    ({ h now with after := create.run signer } : Handler k (Fin n) len α β).run (pure now) p) cur create.owned

/-- `createEntry` for any new account, a token account included. `h` gets the signer of the new address, so that it can
store the bump. -/
@[inline, dsl_unroll] def createAccountEntry {k n : Nat} {len : UInt64} {α β : Type} (new : NewAccount (Fin n) α β)
    (h : PdaSigner (Fin n) → UInt64 → VerifiedHandlerN k (Fin n) len α β) (dupErr : UInt64 := Err.invalidAccountData)
    (input : Ptr) : SolanaM Unit :=
  withPrefixTrailing n input dupErr fun cur =>
    runWithSigner new.address.gate (fun signer p => slotNow >>= fun now =>
    ({ h signer now with after := new.run signer } : Handler k (Fin n) len α β).run (pure now) p) cur new.owned

theorem createEntry_eq {k n : Nat} {len : UInt64} {α β : Type} (create : CreateCall (Fin n) α β)
    (h : UInt64 → VerifiedHandlerN k (Fin n) len α β) (dupErr input : Ptr) :
    createEntry create h dupErr input = createAccountEntry (.record create) (fun _ => h) dupErr input := rfl

end LeanSVM.Verify.Handler
