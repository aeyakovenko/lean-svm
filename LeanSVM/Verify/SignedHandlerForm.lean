import LeanSVM.Verify.HandlerForm
import LeanSVM.Verify.DslBoundCpiExt
import LeanSVM.Verify.DslPdaSigner

/-!
# A handler behind the check of an address of the program (`lean-svm#137`)

`Handler.entryPda` is `Handler.entry` with an address check in front: to create a record at its one address, or to store
the bump. `Handler.signedEntry` also makes one call, signed with the seeds of the checked account: a vault that pays
out, a mint authority. The signer comes from the check, so a handler cannot sign for an address it did not check.
-/
set_option autoImplicit false

namespace LeanSVM.Verify.Handler
open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.DslMultiWrite
open LeanSVM.Verify.DslBoundCpiExt LeanSVM.Verify.DslPdaExt

/-- Parse `n` accounts, check that the account of `check` is at the address of its seeds, read the clock, and run `h` at
that slot. The handler gets the signer of the check: `signer.bump` is the bump that the check found, to store it in a
record, and `signer.write` signs a call for the address.

`check` is a `PdaCheck` (the one address of the seeds, found by search), `check.also other` (two such addresses, and the
signer is for the first) or `check.storedBump holder off` (a valid address for the seeds and the stored bump, without
the search). The seeds must be for the running program (`_owned`).
Accounts after the `n` can only be read. What a successful instruction did: `Handler.ran_pda_no_call`, `ran_pda_call`.
-/
@[inline, dsl_unroll] def entryPda {k n : Nat} {len : UInt64} {α β : Type} (check : PdaGate (Fin n))
    (h : PdaSigner (Fin n) → UInt64 → Handler k (Fin n) len α β)
    (dupErr : UInt64 := Err.invalidAccountData) (_owned : check.seeds.prog = .program := by rfl) (input : Ptr) :
    SolanaM Unit :=
  withPrefixTrailing n input dupErr fun cur => runWithSigner check (fun signer p => slotNow >>= fun now =>
    (h signer now).run (pure now) p) cur _owned

/-- `signedEntry` for a handler that gets the signer: it can store `signer.bump` in a record, and the call is signed
for the same address. `signedEntry` is the case in which the handler does not look (`signedEntry_with`). What a
successful instruction did: `Handler.ran_signed_with`. -/
@[inline, dsl_unroll] def signedEntryWith {k n : Nat} {len : UInt64} {α β : Type} (authority : PdaGate (Fin n))
    (h : PdaSigner (Fin n) → UInt64 → VerifiedHandlerN k (Fin n) len α β) (call : BoundCpiSpecExt (Fin n) α β)
    (when_ : α → UInt64 → β → Bool := fun _ _ _ => true) (dupErr : UInt64 := Err.invalidAccountData)
    (_owned : authority.seeds.prog = .program := by rfl)
    (_unsigned : ∀ a slot b, call.signer a slot b = none := by exact fun _ _ _ => rfl) (input : Ptr) : SolanaM Unit :=
  entryPda authority (fun signer now =>
    { h signer now with
      after := fun a slot b p => if when_ a slot b then call.toAfterSigned signer a slot b p else pure () })
    dupErr _owned input

/-- `entryPda` for a handler that makes one call, `call`, signed for the checked account `authority`. The call comes
after the writes, and only if `when_` holds. The address is checked in either case. `call` names no signer itself
(`_unsigned`). What a successful instruction did: `Handler.ran_signed`. -/
@[inline, dsl_unroll] def signedEntry {k n : Nat} {len : UInt64} {α β : Type} (authority : PdaGate (Fin n))
    (h : UInt64 → VerifiedHandlerN k (Fin n) len α β) (call : BoundCpiSpecExt (Fin n) α β)
    (when_ : α → UInt64 → β → Bool := fun _ _ _ => true) (dupErr : UInt64 := Err.invalidAccountData)
    (_owned : authority.seeds.prog = .program := by rfl)
    (_unsigned : ∀ a slot b, call.signer a slot b = none := by exact fun _ _ _ => rfl) (input : Ptr) : SolanaM Unit :=
  entryPda authority (fun signer now =>
    { h now with
      after := fun a slot b p => if when_ a slot b then call.toAfterSigned signer a slot b p else pure () })
    dupErr _owned input

theorem signedEntry_with {k n : Nat} {len : UInt64} {α β : Type} (authority : PdaGate (Fin n))
    (h : UInt64 → VerifiedHandlerN k (Fin n) len α β) (call : BoundCpiSpecExt (Fin n) α β)
    (when_ : α → UInt64 → β → Bool) (dupErr : UInt64) (owned : authority.seeds.prog = .program)
    (unsigned : ∀ a slot b, call.signer a slot b = none) :
    signedEntry authority h call when_ dupErr owned unsigned =
      signedEntryWith authority (fun _ => h) call when_ dupErr owned unsigned := rfl

end LeanSVM.Verify.Handler
