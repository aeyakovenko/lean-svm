import LeanSVM.Verify.AskHandlerForm
import LeanSVM.Verify.TransactionHandlerAccepted

/-!
# What an instruction of an `AskHandler` did (`lean-svm#191`)

`AskHandler.Did` says what a successful instruction did. The proof is `ran`, or for an attempt `Attempt.met_ask`. When
an instruction succeeds is `Attempt.meets_ask`.
-/
set_option autoImplicit false

namespace LeanSVM.Verify
open LeanSVM LeanSVM.Verify ConstructiveChainAuto HandlerContract
open LeanSVM.Verify.Query LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.DslMultiWrite LeanSVM.Verify.DslBoundCpiExt

namespace AskHandler
variable {k m : Nat} {ι α β γ δ : Type} {len : UInt64}

/-- The part up to the call as a `Handler`, for its `Safe` and `Bounded`. -/
def toHandler (h : AskHandler k m ι len α β γ δ) : Handler k ι len α β :=
  { targets := h.targets, specs := h.specs, distinct := h.distinct, errAlias := h.errAlias, read := h.read,
    compute := h.compute, fields := h.fields, event := fun _ _ _ => ⟨0, 0, 0, 0, 0⟩ }

/-- What the writes after the call need. `x` is what is read before the call, `y` after it. The written accounts are
distinct, writable, of this program and long enough before the call, and the call does not pass them writable. So the
called program cannot change them, and the handler need not check them again. The entry refuses a repeated account, so
the declared accounts are known to be distinct. A handler cannot write an account after the call that it passed to the
call writable. -/
def ReplySafe (h : AskHandler k m ι len α β γ δ) (slot : UInt64) : Prop :=
  ∀ (x y : Query.Inputs ι) (v : α) (new : β) (g : γ) (d : δ), y.key = x.key → y.writable = x.writable →
    y.pid = x.pid → (∀ i j, i ≠ j → x.key i ≠ x.key j) →
    (∀ p ∈ h.specs, p.2.Sat x p.1) → (∀ p ∈ h.distinct, x.key p.1 ≠ x.key p.2) →
    h.read.eval x = .ok v → (h.compute v slot).eval = .ok new →
    (∀ p ∈ h.answerSpecs, p.2.Sat y p.1) → (h.answer v new).eval y = .ok g → (h.settle v slot new g).eval = .ok d →
    (∀ i j, i ≠ j → x.key (h.replyTargets i) ≠ x.key (h.replyTargets j)) ∧
    ∀ i, x.writable (h.replyTargets i) = true ∧ (x.acct (h.replyTargets i)).owner = x.pid ∧
      Contract.Fits (x.acct (h.replyTargets i)).data.size (h.replies i v slot new g d).words ∧
      ∀ signer, (x.key (h.replyTargets i), true, signer) ∉ Handler.calledWith x h.call v slot new

/-- What the author of a handler shows about it. -/
structure Checked {n : Nat} (h : AskHandler k m (Fin n) len α β γ δ) (slot : UInt64) : Prop where
  safe : h.toHandler.toUpdateN.Safe
  bounded : h.toHandler.toUpdateN.Bounded
  sized : Handler.WellSized h.call
  /-- If the called program is one that an account names, the name lies inside that account. -/
  inside : ∀ x : Query.Inputs (Fin n), (∀ p ∈ h.specs, p.2.Sat x p.1) → h.call.target.fits x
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

/-- What a successful instruction did, from the chain `c` to `c'`. `c₁` is the chain at the time of the call, `c₂` after
it: `AfterCall` says what the call may have changed. `at_ c` is what the handler reads when the accounts are as in `c`,
so `x` is what it read before the call and `y` what it read after it. -/
def Did (h : AskHandler k m ι len α β γ δ) (cpi : VerifyCpiHandler) (c c' : Chain) (pid : Pubkey) (calls : List CpiCall)
    (at_ : Chain → Query.Inputs ι) : Prop :=
  let x := at_ c
  ∃ (v : α) (new : β) (c₁ c₂ : Chain) (g : γ) (d : δ),
    let y := at_ c₂
    let program := x.key h.call.progSlot
    -- what was checked and computed before the call
    len.toNat ≤ x.ix.size ∧ (∀ p ∈ h.specs, p.2.Sat x p.1) ∧ h.read.eval x = .ok v ∧
    (h.compute v c.slot).eval = .ok new ∧
    -- the writes before the call, and the call
    Wrote c c₁ pid (List.ofFn fun i => (x.key (h.targets i), (h.fields i v c.slot new).words)) ∧
    Handler.Called x (some h.call) v c.slot new calls ∧
    program = h.call.target.eval (at_ c₁) ∧ program ≠ pid ∧
    (∀ i signer, (x.key i, true, signer) ∈ Handler.calledWith x h.call v c.slot new →
      x.writable i = true ∧ (x.acct i).executable = false) ∧
    AfterCall cpi program (h.call.data v c.slot new).toBytes (Handler.calledWith x h.call v c.slot new) c₁ c₂ ∧
    -- what was checked and computed on the answer, and the writes after it
    (∀ p ∈ h.answerSpecs, p.2.Sat y p.1) ∧ (∀ i, (y.acct i).data.size < 2 ^ 64) ∧
    (h.answer v new).eval y = .ok g ∧ (h.settle v c.slot new g).eval = .ok d ∧
    Replied c c₂ c' pid (List.ofFn fun i => (y.key (h.replyTargets i), (h.replies i v c.slot new g d).words))

/-- What a successful instruction did. No assumption about the called program beyond the runtime's rules on calls
(inside `RanWith`). -/
def Statement {n : Nat} (h : UInt64 → AskHandler k m (Fin n) len α β γ δ) : Prop :=
  ∀ (c c' : Chain) (ms : List TxAccMeta) (sg : List Pubkey) (ix : ByteArray) (pid : Pubkey) (dupErr : UInt64)
    (calls : List CpiCall) (cpi : VerifyCpiHandler), AgaveTxBounds c ms sg ix → n < 2 ^ 64 →
    (h c.slot).Checked c.slot → RanWith cpi (entry h getClockSlot dupErr) c ms sg ix pid c' calls →
    ∃ count : n ≤ ms.length, (h c.slot).Did cpi c c' pid calls fun now =>
      trailingInputs now ms sg ix pid (prefixIndex n count) n

end AskHandler
end LeanSVM.Verify
