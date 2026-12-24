import LeanSVM.Verify.CheckedDispatch
import LeanSVM.Verify.CreateHandlerForm
import LeanSVM.Verify.PassedWalk
import LeanSVM.Verify.OfferCallProof

/-!
# No check reads past the end of an account

In the model a read past the end of an account's data gives 0; on Solana it fails (lean-svm#136). `ChecksInside run`
says that this cannot make a difference to what an instruction decides: every field that its checks read lies inside
its account or the instruction, for all accounts and all instruction data.

Not in this statement: the address checks, which run before them and test the lengths themselves; what runs after the
checks (loops over passed accounts, matcher quotes, calls); and the compiled program.

It is about the program as a function. A read past the end whose result changes nothing would not show, because the
model gives 0 there.
-/
set_option autoImplicit false

namespace LeanSVM.Verify
open LeanSVM LeanSVM.Input LeanSVM.Verify.VerifiedHandler
open LeanSVM.Verify.DslPdaExt LeanSVM.Verify.DslBoundCpiExt LeanSVM.Verify.DslMultiWrite

/-- A dispatch on the second byte of the instruction, as the oracles write it. -/
def bySecondByte (rows : CheckedDispatch.OpcodeRows) (short bad : UInt64) (input : Ptr) : SolanaM Unit := do
  let (_, _, ix, _) ← parseIxOnly input
  SolanaM.require (ix.len >= 2) short
  let kind ← loadU8 ix.ptr 1
  CheckedDispatch.selectOp rows bad kind input

/-- What a program does keeps its checks inside the accounts. `Bounded` is lean-svm's statement that every field
that a handler reads fits (`Query.bounded`). -/
inductive ChecksInside : (Ptr → SolanaM Unit) → Prop
  /-- A table on the first byte: every row. -/
  | table (rows : CheckedDispatch.OpcodeRows) (bad : UInt64) (all : ∀ r ∈ rows, ChecksInside r.2) :
      ChecksInside (CheckedDispatch.dispatchRows rows bad)
  /-- A table on the second byte: every row. -/
  | second (rows : CheckedDispatch.OpcodeRows) (short bad : UInt64) (all : ∀ r ∈ rows, ChecksInside r.2) :
      ChecksInside (bySecondByte rows short bad)
  /-- Any other number of accounts than `n` is refused. -/
  | exactly {run : Ptr → SolanaM Unit} (n : Nat) (tooMany : UInt64) (inside : ChecksInside run) :
      ChecksInside (CheckedDispatch.exactly n run tooMany)
  /-- A declared handler. -/
  | handler {k n : Nat} {len : UInt64} {α β : Type} (h : UInt64 → Handler k (Fin n) len α β) (dupErr : UInt64)
      (bounded : ∀ slot, (h slot).toUpdateN.Bounded) : ChecksInside (Handler.entry h getClockSlot dupErr)
  /-- A declared handler that sees the time. -/
  | timed {k n : Nat} {len : UInt64} {α β : Type} (h : Handler.ClockNow → Handler k (Fin n) len α β) (dupErr : UInt64)
      (bounded : ∀ now, (h now).toUpdateN.Bounded) :
      ChecksInside (Handler.entryTimed h Handler.getClockNow dupErr)
  /-- A declared handler behind an address check: signed calls, and account creation. -/
  | signed {k n : Nat} {len : UInt64} {α β : Type} (check : DslPdaExt.PdaGate (Fin n))
      (h : DslPdaExt.PdaSigner (Fin n) → UInt64 → Handler k (Fin n) len α β) (dupErr : UInt64)
      (owned : check.seeds.prog = .program) (bounded : ∀ signer slot, (h signer slot).toUpdateN.Bounded) :
      ChecksInside (Handler.entryPda check h dupErr owned)
  /-- A walk over passed accounts: its checks before the loops. -/
  | walk {n : Nat} {len : UInt64} {la lr : Nat} {α γ δ ρ : Type} (w : PassedWalk.Walk n len la lr α γ δ ρ)
      (bounded : w.ReadBounded) : ChecksInside (w.entry getClockSlot)
  /-- A batch of trades (`Trade`, `TradeWithMatcher`, `Takeover`): the checks before its loops, and of the quoter's
  answer. -/
  | offers {n : Nat} {len : UInt64} {la lr lm ll : Nat} {α M P L A γ σ o ρ τ φ π μ κ : Type}
      [InMemory α] [InMemory σ] [InMemory γ] (h : OfferCall.OfferCall n len la lr lm ll α M P L A γ σ o ρ τ φ π μ κ)
      (ask step top : UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → SolanaM Unit)
      (reply : α → Query.Cursor (Fin n) → UInt64 → Ptr → SolanaM Unit) (room : Nat)
      (bounded : ∀ x : Query.Inputs (Fin n), len.toNat ≤ x.ix.size →
        (guardedRead h.reads.specs Err.invalidAccountData h.reads.distinct h.reads.read).bounded x)
      (answer : ∀ a (x : Query.Inputs (Fin n)), len.toNat ≤ x.ix.size →
        (guardedRead h.asks.answerSpecs Err.invalidAccountData [] (h.asks.answer a)).bounded x) :
      ChecksInside (OfferCall.mainWith h ask step top reply room getClockSlot)

/-! ## Entries that create an account or sign a call

Both are `Handler.entryPda` with a handler that checks and writes as the declared one. -/

theorem ChecksInside.create {k n : Nat} {len : UInt64} {α β : Type} (new : CreateCall (Fin n) α β)
    (h : UInt64 → VerifiedHandlerN k (Fin n) len α β) (dupErr : UInt64)
    (bounded : ∀ slot, (h slot).toUpdateN.Bounded) : ChecksInside (Handler.createEntry new h dupErr) :=
  .signed new.address.gate (fun signer now => { h now with after := new.run signer }) dupErr new.owned
    fun _ now => bounded now

theorem ChecksInside.signedCall {k n : Nat} {len : UInt64} {α β : Type} (authority : PdaGate (Fin n))
    (h : UInt64 → VerifiedHandlerN k (Fin n) len α β) (call : BoundCpiSpecExt (Fin n) α β)
    (when_ : α → UInt64 → β → Bool) (dupErr : UInt64) (owned : authority.seeds.prog = .program)
    (unsigned : ∀ a slot b, call.signer a slot b = none) (bounded : ∀ slot, (h slot).toUpdateN.Bounded) :
    ChecksInside (Handler.signedEntry authority h call when_ dupErr owned unsigned) :=
  .signed authority (fun signer now =>
    { h now with
      after := fun a slot b p => if when_ a slot b then call.toAfterSigned signer a slot b p else pure () })
    dupErr owned fun _ now => bounded now

end LeanSVM.Verify
