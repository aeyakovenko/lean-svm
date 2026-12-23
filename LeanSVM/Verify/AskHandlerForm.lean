import LeanSVM.Verify.HandlerForm
import LeanSVM.Verify.DslBoundCpiExt

/-!
# The form of a handler that calls, reads the answer, checks it and then writes (`lean-svm#191`)

An instruction runs in this order:
1. reads and checks, then writes (often none),
2. one declared call,
3. checks of the accounts that hold the answer, then the answer is read, with checks and arithmetic on it,
4. writes and a log line.

A call to this program itself is refused. This module holds only what such a program runs. What a successful
instruction did is `AskHandler.Did` in `AskHandler`.
-/
set_option autoImplicit false

namespace LeanSVM.Verify
open LeanSVM LeanSVM.Verify
open LeanSVM.Verify.Query LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.DslMultiWrite LeanSVM.Verify.DslBoundCpiExt

/-- `k` accounts written before the call, `m` after it. -/
structure AskHandler (k m : Nat) (ι : Type) (len : UInt64) (α β γ δ : Type) where
  targets : Fin k → ι
  specs : List (ι × AccountSpec ι)
  distinct : List (ι × ι) := []
  errAlias : UInt64 := Err.invalidAccountData
  read : Query ι len.toNat α
  compute : α → UInt64 → Scalar β
  fields : Fin k → α → UInt64 → β → LeanSVM.Writes
  call : BoundCpiSpecExt ι α β
  /-- What the accounts must still satisfy after the call: the called program may have changed their owner or size. -/
  answerSpecs : List (ι × AccountSpec ι)
  /-- Reads the accounts as the called program left them. -/
  answer : α → β → Query ι len.toNat γ
  settle : α → UInt64 → β → γ → Scalar δ
  replyTargets : Fin m → ι
  replies : Fin m → α → UInt64 → β → γ → δ → LeanSVM.Writes
  event : α → UInt64 → β → γ → δ → Event

namespace AskHandler
variable {k m : Nat} {ι α β γ δ : Type} {len : UInt64}

@[inline, dsl_unroll] def run (h : AskHandler k m ι len α β γ δ) (clock : SolanaM UInt64) (p : Query.Cursor ι) :
    SolanaM Unit := do
  SolanaM.require (p.ix.len >= len) Err.invalidInstructionData
  let a ← (VerifiedHandler.guardedRead h.specs h.errAlias h.distinct h.read).run p
  let slot ← clock
  let b ← (h.compute a slot).run
  emitTargets k h.targets (fun i => h.fields i a slot b) p (do
    let self ← pubkeyEq (AccountView.keyPtr (p.slot h.call.progSlot)) p.pid
    SolanaM.require (!self) Err.incorrectProgramId
    h.call.toAfter a slot b p
    let g ← (VerifiedHandler.guardedRead h.answerSpecs h.errAlias [] (h.answer a b)).run p
    let d ← (h.settle a slot b g).run
    emitTargets m h.replyTargets (fun i => h.replies i a slot b g d) p (h.event a slot b g d).emit)

@[inline, dsl_unroll] def entry {n : Nat} (h : UInt64 → AskHandler k m (Fin n) len α β γ δ)
    (clock : SolanaM UInt64) (dupErr : UInt64 := Err.invalidAccountData) (input : Ptr) : SolanaM Unit :=
  withPrefixTrailing n input dupErr fun cur => clock >>= fun now => (h now).run (pure now) cur

end AskHandler
end LeanSVM.Verify
