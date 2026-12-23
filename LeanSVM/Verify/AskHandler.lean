import LeanSVM.Verify.TransactionHandlerAccepted

/-!
# A handler that calls, reads the answer, checks it and then writes (`lean-svm#191`): STATEMENT DRAFT

An instruction runs in this order: reads and checks; writes (often none); one declared call; the accounts that the
answer is read from are checked again; the answer is read; checks and arithmetic on it; writes; a log line.
A call to this program itself is refused. `Statement` below is what is to be proved. Nothing is proved yet.
-/
set_option autoImplicit false

namespace LeanSVM.Verify
open LeanSVM LeanSVM.Verify ConstructiveChainAuto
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

/-- What a successful instruction did. No assumption about the called program beyond the runtime's rules on calls
(inside `RanCalling`). `c₁` is the chain at the time of the call, `c₂` after it; `x` and `y` are what the handler
reads of them. -/
def Statement {n : Nat} (h : UInt64 → AskHandler k m (Fin n) len α β γ δ) : Prop :=
  ∀ (c c' : Chain) (ms : List TxAccMeta) (sg : List Pubkey) (ix : ByteArray) (pid : Pubkey) (dupErr : UInt64)
    (calls : List CpiCall) (cpi : VerifyCpiHandler), AgaveTxBounds c ms sg ix → n < 2 ^ 64 →
    RanWith cpi (entry h getClockSlot dupErr) c ms sg ix pid c' calls →
    ∃ count : n ≤ ms.length,
      let x := trailingInputs c ms sg ix pid (prefixIndex n count) n
      let H := h c.slot
      ∃ (v : α) (new : β) (c₁ c₂ : Chain) (g : γ) (d : δ) (mem : UInt64 → UInt8) (inv : CpiInvocation)
        (mem' : UInt64 → UInt8),
        let y := trailingInputs c₂ ms sg ix pid (prefixIndex n count) n
        let program := x.key H.call.progSlot
        let accounts := (H.call.entries v c.slot new).list.map fun e => (x.key e.1, e.2)
        let passed := Handler.passedTo x (some H.call) v c.slot new
        -- what was checked and computed before the call
        (∀ p ∈ H.specs, p.2.Sat x p.1) ∧ H.read.eval x = .ok v ∧ (H.compute v c.slot).eval = .ok new ∧
        -- the writes before the call, and the call
        Wrote c c₁ pid (List.ofFn fun i => (x.key (H.targets i), (H.fields i v c.slot new).words)) ∧
        Handler.Called x (some H.call) v c.slot new calls ∧ program ≠ pid ∧
        Presents mem inv program (H.call.data v c.slot new).toBytes accounts c₁ ∧ cpi mem inv = (0, mem') ∧
        -- what the call may have changed
        (∀ key, key ∉ passed → c₂.accts key = c₁.accts key) ∧
        (∀ key a, c₁.accts key = some a → a.owner = pid →
          ∃ lamports, a.lamports ≤ lamports ∧ c₂.accts key = some { a with lamports := lamports }) ∧
        Answered mem' inv program accounts c₁ c₂ ∧
        -- what was checked and computed on the answer, and the writes after it
        (∀ p ∈ H.answerSpecs, p.2.Sat y p.1) ∧ (H.answer v new).eval y = .ok g ∧
        (H.settle v c.slot new g).eval = .ok d ∧
        Wrote c₂ c' pid (List.ofFn fun i => (y.key (H.replyTargets i), (H.replies i v c.slot new g d).words))

end AskHandler
end LeanSVM.Verify
