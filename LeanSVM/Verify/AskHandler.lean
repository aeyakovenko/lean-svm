import LeanSVM.Verify.TransactionHandlerAccepted

/-!
# A handler that calls, reads the answer, checks it and then writes (`lean-svm#191`)

An instruction runs in this order: reads and checks; writes (often none); one declared call; the accounts that the
answer is read from are checked again; the answer is read; checks and arithmetic on it; writes; a log line.
A call to this program itself is refused. `Statement` below says what a successful instruction did; it is proved in
`AskHandlerRan` (`ran`). What makes an instruction succeed is not stated yet.
-/
set_option autoImplicit false

namespace LeanSVM.Verify
open LeanSVM LeanSVM.Verify ConstructiveChainAuto HandlerContract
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

/-- The part up to the call as a `Handler`, for its `Safe` and `Bounded`. -/
def toHandler (h : AskHandler k m ι len α β γ δ) : Handler k ι len α β :=
  { targets := h.targets, specs := h.specs, distinct := h.distinct, errAlias := h.errAlias, read := h.read,
    compute := h.compute, fields := h.fields, event := fun _ _ _ => ⟨0, 0, 0, 0, 0⟩ }

/-- What the writes after the call need, in any accounts `y` that the answer is read from: distinct writable accounts
of this program, of the size they had before the call (`x`), with room for the words. -/
def ReplySafe (h : AskHandler k m ι len α β γ δ) (slot : UInt64) : Prop :=
  ∀ (x y : Query.Inputs ι) (v : α) (new : β) (g : γ) (d : δ), y.key = x.key → y.writable = x.writable →
    y.pid = x.pid → (∀ p ∈ h.specs, p.2.Sat x p.1) → (∀ p ∈ h.distinct, x.key p.1 ≠ x.key p.2) →
    (∀ p ∈ h.answerSpecs, p.2.Sat y p.1) → (h.answer v new).eval y = .ok g → (h.settle v slot new g).eval = .ok d →
    (∀ i j, i ≠ j → y.key (h.replyTargets i) ≠ y.key (h.replyTargets j)) ∧
    ∀ i, y.writable (h.replyTargets i) = true ∧ (y.acct (h.replyTargets i)).owner = y.pid ∧
      (y.acct (h.replyTargets i)).data.size = (x.acct (h.replyTargets i)).data.size ∧
      Contract.Fits (y.acct (h.replyTargets i)).data.size (h.replies i v slot new g d).words

/-- What the author of a handler shows about it. -/
structure Checked {n : Nat} (h : AskHandler k m (Fin n) len α β γ δ) (slot : UInt64) : Prop where
  safe : h.toHandler.toUpdateN.Safe
  bounded : h.toHandler.toUpdateN.Bounded
  sized : Handler.WellSized h.call
  /-- The program does not sign the call. -/
  unsigned : ∀ a slot new, h.call.signer a slot new = none
  answerBounded : ∀ v new (y : Query.Inputs (Fin n)), len.toNat ≤ y.ix.size →
    (VerifiedHandler.guardedRead h.answerSpecs h.errAlias [] (h.answer v new)).bounded y
  replySafe : h.ReplySafe slot

/-- The writes after the call, on the chain `c₂` as the call left it. `c` is the chain before the instruction. -/
structure Replied (c c₂ c' : Chain) (pid : Pubkey) (writes : List (Pubkey × Contract.Words)) : Prop where
  owned : ∀ p ∈ writes, (c₂.acctOrEmpty p.1).owner = pid
  written : ∀ p ∈ writes, ∀ a, c₂.accts p.1 = some a → c'.accts p.1 = some { a with data := afterWrites a p.2 }
  /-- Every other account is as the call left it, unless the call made it longer than the runtime allows. -/
  others : ∀ key, key ∉ writes.map Prod.fst →
    (c₂.acctOrEmpty key).data.size ≤ (c.acctOrEmpty key).data.size + 10240 → c'.acctOrEmpty key = c₂.acctOrEmpty key
  slot : c'.slot = c.slot

/-- What a successful instruction did. No assumption about the called program beyond the runtime's rules on calls
(inside `RanWith`). `c₁` is the chain at the time of the call, `c₂` after it; `x` and `y` are what the handler
reads of them. -/
def Statement {n : Nat} (h : UInt64 → AskHandler k m (Fin n) len α β γ δ) : Prop :=
  ∀ (c c' : Chain) (ms : List TxAccMeta) (sg : List Pubkey) (ix : ByteArray) (pid : Pubkey) (dupErr : UInt64)
    (calls : List CpiCall) (cpi : VerifyCpiHandler), AgaveTxBounds c ms sg ix → n < 2 ^ 64 →
    (h c.slot).Checked c.slot → RanWith cpi (entry h getClockSlot dupErr) c ms sg ix pid c' calls →
    ∃ count : n ≤ ms.length,
      let x := trailingInputs c ms sg ix pid (prefixIndex n count) n
      let H := h c.slot
      ∃ (v : α) (new : β) (c₁ c₂ : Chain) (g : γ) (d : δ) (mem : UInt64 → UInt8) (inv : CpiInvocation)
        (mem' : UInt64 → UInt8),
        let y := trailingInputs c₂ ms sg ix pid (prefixIndex n count) n
        let program := x.key H.call.progSlot
        let accounts := Handler.calledWith x H.call v c.slot new
        let passed := Handler.passedTo x (some H.call) v c.slot new
        -- what was checked and computed before the call
        (∀ p ∈ H.specs, p.2.Sat x p.1) ∧ H.read.eval x = .ok v ∧ (H.compute v c.slot).eval = .ok new ∧
        -- the writes before the call, and the call
        Wrote c c₁ pid (List.ofFn fun i => (x.key (H.targets i), (H.fields i v c.slot new).words)) ∧
        Handler.Called x (some H.call) v c.slot new calls ∧ program ≠ pid ∧
        Presents mem inv program (H.call.data v c.slot new).toBytes accounts c₁ ∧ cpi mem inv = (0, mem') ∧
        -- what the call may have changed
        (∀ key, key ∉ passed → c₂.accts key = c₁.accts key) ∧
        Answered mem' inv program accounts c₁ c₂ ∧
        -- what was checked and computed on the answer, and the writes after it
        (∀ p ∈ H.answerSpecs, p.2.Sat y p.1) ∧ (H.answer v new).eval y = .ok g ∧
        (H.settle v c.slot new g).eval = .ok d ∧
        Replied c c₂ c' pid (List.ofFn fun i => (y.key (H.replyTargets i), (H.replies i v c.slot new g d).words))

end AskHandler
end LeanSVM.Verify
