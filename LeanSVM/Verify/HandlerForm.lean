import LeanSVM.Verify.DslMultiWrite
import LeanSVM.Verify.QueryTrailing

/-!
# One handler form (`lean-svm#188`)

`k` written accounts, accounts after the declared ones that are only read, the clock read before the checks, any one
step after the writes (`after`, such as a call), then a log line. An instruction runs in this order: the reads and
checks, then the writes, then `after`, then the log. So a call sees the new values.

This module holds only what a program written with `Handler` runs, so that it is small to audit. The theorems are in
`TransactionHandler`.
-/
set_option autoImplicit false

namespace LeanSVM.Verify
open LeanSVM LeanSVM.Verify ConstructiveChainAuto
open LeanSVM.Verify.Query LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.DslMultiWrite

/-- `VerifiedHandlerN`, and a step that runs after the writes and before the event is logged. -/
structure Handler (k : Nat) (ι : Type) (len : UInt64) (α β : Type) extends VerifiedHandlerN k ι len α β where
  after : α → UInt64 → β → Query.Cursor ι → SolanaM Unit := fun _ _ _ _ => pure ()

namespace Handler

@[inline, dsl_unroll] def run {k : Nat} {ι α β : Type} {len : UInt64} (h : Handler k ι len α β)
    (clock : SolanaM UInt64) (p : Query.Cursor ι) : SolanaM Unit := do
  SolanaM.require (p.ix.len >= len) Err.invalidInstructionData
  let a ← h.toUpdateN.read.run p
  let slot ← clock
  let b ← (h.compute a slot).run
  emitTargets k h.targets (fun i => h.fields i a slot b) p
    (h.after a slot b p >>= fun _ => (h.event a slot b).emit)

/-- Parse `n` accounts, read the clock, then run `h` at that slot. Accounts after the `n` can only be read. -/
@[inline, dsl_unroll] def entry {k n : Nat} {len : UInt64} {α β : Type} (h : UInt64 → Handler k (Fin n) len α β)
    (clock : SolanaM UInt64) (dupErr : UInt64 := Err.invalidAccountData) (input : Ptr) : SolanaM Unit :=
  withPrefixTrailing n input dupErr fun cur => clock >>= fun now => (h now).run (pure now) cur

/-- What a handler that needs the time of day sees of the clock: the slot, and the unix time in seconds. On the chain
    the time is an `i64`; here it is its bits as a `UInt64`, so a negative time, such as a bad publish time of a
    price, reads as a huge one. Check the order of two times before taking their difference. -/
structure ClockNow where
  slot : UInt64
  unixTime : UInt64

/-- `getClockSlot`, keeping the unix time too. -/
@[inline] def getClockNow : SolanaM ClockNow := do
  let buf ← stackAlloc 40
  let rc ← getClock buf
  SolanaM.require (rc == 0) Err.unsupportedSysvar
  let slot ← rawLoadU64 buf
  let unixTime ← rawLoadU64 (buf + 32)
  pure ⟨slot, unixTime⟩

/-- The slot of the clock, for the entries that check an address (`signedEntry`, `createEntry`). It is a function of its
own in the compiled program: the clock read next to an address check does not certify when it is inlined
(`lean-svm#198`). -/
@[noinline] def slotNow : SolanaM UInt64 := getClockSlot

/-- `entry` for a handler whose checks need the unix time, such as the age of a price. Declare it with
    `dsl_entry h getClockNow dupErr input`. For theorems, `untimed` turns it into `entry`. -/
@[inline, dsl_unroll] def entryTimed {k n : Nat} {len : UInt64} {α β : Type} (h : ClockNow → Handler k (Fin n) len α β)
    (clock : SolanaM ClockNow) (dupErr : UInt64 := Err.invalidAccountData) (input : Ptr) : SolanaM Unit :=
  withPrefixTrailing n input dupErr fun cur => clock >>= fun now => (h now).run (pure now.slot) cur

end Handler
end LeanSVM.Verify
