import LeanSVM.Verify.OfferCallSendRep
import LeanSVM.Verify.PassedWalkPass

/-!
# The one call of an `OfferCall` (part C, `lean-svm#188`)

`send` writes the head in front of the offers, makes the call and reads the header of the answer.

`send_ran`: if it returned, the quoter was asked exactly `callData`, `answer` accepted what the quoter left, and the
memory holds the model state in which the pass over the answers starts: the tables and the markets as before the call,
the answer account as the quoter left it.

`send_runs`: it returns if the quoter accepts the call and leaves an answer that `answer` accepts.
-/
set_option autoImplicit false

namespace LeanSVM.Verify.OfferCall.Send

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.HandlerContract LeanSVM.Verify.VerifiedHandler
open LeanSVM.Verify.ConstructiveChainAuto LeanSVM.Verify.VerifiedCpiHandler
open LeanSVM.Verify.PassedWalk (Window)
open LeanSVM.Verify.FrameCall (frameCall Ready)
open LeanSVM.Verify.OfferCall.OfferCall LeanSVM.Verify.OfferCall.Rep

variable {n : Nat} {len : UInt64} {la lr lm ll : Nat} {α M P L A γ σ o ρ τ φ π μ κ : Type}
  [InMemory α] [InMemory σ] [InMemory γ]
  (h : OfferCall n len la lr lm ll α M P L A γ σ o ρ τ φ π μ κ)

section
variable {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}

/-- `send`, and then what `main` does next: it sets the count of used answers to 0. -/
def sendThenReset (call : (Fin n → AccountView) → UInt64 → UInt64 → SolanaM Unit) (slot : UInt64) (a : α)
    (cur : Query.Cursor (Fin n)) (run : UInt64) : SolanaM Unit := do
  send h call slot a cur run
  storeU64 run 32 0

variable {bounds : AgaveTxBounds c ms sg ix} {count : n ≤ ms.length} {run : Ptr} {reserve : UInt64} {room : Nat}
  {call : (Fin n → AccountView) → UInt64 → UInt64 → SolanaM Unit}

private theorem program_read {base s : SvmState} {a : Ask α σ} (unique : ((ms.take n).map TxAccMeta.key).Nodup)
    (long : len.toNat ≤ ix.size) (fits : Fits h room) (start : Start bounds pid reserve run base)
    (asked : AskRep h (ctx bounds pid count run) room base s a) (asking : Asking h (ctx bounds pid count run) s a)
    (slot : UInt64) :
    let p := trailingCursor (canonical (ix := ix) (sg := sg) bounds pid) (prefixIndex n count) n
    readPubkey (headed h run slot a s) (AccountView.keyPtr (p.slot h.asks.program)) =
      (trailingInputs c ms sg ix pid (prefixIndex n count) n).key h.asks.program ∧
    readPubkey (headed h run slot a s) p.pid = pid := by
  intro p
  have isReady := ready h fits start asked asking slot
  have decodes := decodeTrailing (l := len.toNat) (canonical (ix := ix) (sg := sg) bounds pid) (prefixIndex n count)
    (fun j => (⟨bounds, unique⟩ : StrictInput.Prefix n c ms sg ix pid).full _ j.isLt)
    (t := headed h run slot a s) (fun y out => isReady.inputs y (Nat.le_of_not_lt fun small => out (Or.inl small)))
    long n count
  exact ⟨decodes.key (.account h.asks.program) trivial, decodes.key .program trivial⟩

/-- If `send` returned: what was asked, what the quoter did, and what the memory holds then. -/
theorem send_ran (unique : ((ms.take n).map TxAccMeta.key).Nodup) (long : len.toNat ≤ ix.size)
    (aligned : ((reserve + 7) &&& 0xfffffffffffffff8) = reserve)
    (sized : 40 + 72 * h.asks.accounts.length ≤ reserve.toNat) (is : CallIs h reserve call) (fits : Fits h room)
    {base s post : SvmState} {a : Ask α σ}
    (start : Start bounds pid reserve run base) (asked : AskRep h (ctx bounds pid count run) room base s a)
    (asking : Asking h (ctx bounds pid count run) s a) (slot : UInt64)
    (done : sendThenReset h call slot a.asked.read
      (trailingCursor (canonical (ix := ix) (sg := sg) bounds pid) (prefixIndex n count) n) run s = .ok () post) :
    let x := trailingInputs c ms sg ix pid (prefixIndex n count) n
    let data := (h.callData a.asked slot).data.toList
    ∃ (after : SvmState) (g : γ),
      let c₂ := commitIx c ms sg after
      let y := trailingInputs c₂ ms sg ix pid (prefixIndex n count) n
      -- the one call
      x.key h.asks.program ≠ pid ∧
      AfterCall base.cpiHandler (x.key h.asks.program) data (h.callAccounts x) c c₂ ∧
      (∀ key acct, c.accts key = some acct → (∀ signer, (key, true, signer) ∉ h.callAccounts x) →
        c₂.accts key = some acct) ∧
      (∃ made : CpiCall, post.cpiCalls = base.cpiCalls ++ [made] ∧
        made.Is (x.key h.asks.program) (h.callAccounts x) data) ∧
      (∀ key, (c.acctOrEmpty key).owner = x.key h.asks.program →
        (c₂.acctOrEmpty key).data.size ≤ (c.acctOrEmpty key).data.size + 10240) ∧
      -- the header of the answer
      (∀ p ∈ h.asks.answerSpecs, p.2.Sat y p.1) ∧ (h.asks.answer a.asked.read).eval y = .ok g ∧
      -- what the pass over the answers starts from
      Rep h (ctx bounds pid count run) room y after post a.asked.read g
        ⟨(x.acct h.reads.taker.acc).data, (x.acct h.reads.maker.acc).data, [], 0, a.asked.state⟩ ∧
      (∀ p : Ptr, STACK_MEM_HI.toNat ≤ p.toNat → post.mem p = after.mem p) ∧
      (base.cpiCalls = [] → Synced c ms sg post ∧ SlotsHeld (canonical bounds pid) post) := by
  intro x data
  have few : a.asked.offers.length ≤ 8 := asked.few
  have size := offers_len h fits few
  have used : s.readU64 (run + 32) = UInt64.ofNat a.asked.offers.length := asked.used
  obtain ⟨programKey, pidKey⟩ := program_read h unique long fits start asked asking slot
  have isReady := ready h fits start asked asking slot
  have same := headed_only h asked slot
  have cpi : (headed h run slot a s).cpiHandler = base.cpiHandler := by rw [same]
  have before_ : (headed h run slot a s).cpiCalls = base.cpiCalls := by rw [same]
  have held : memReadBytes (headed h run slot a s).mem (run + 384) (UInt64.ofNat h.asks.headSize +
      UInt64.ofNat a.asked.offers.length * UInt64.ofNat h.asks.offerSize).toNat = data := by
    rw [size]
    exact headed_data h fits asked slot
  obtain ⟨_, s₂, sent, last⟩ := (bind_ok_iff ..).mp done
  cases last
  unfold send at sent
  obtain ⟨offers, _, loaded, sent1⟩ := (bind_ok_iff ..).mp sent
  cases loaded
  rw [used] at sent1
  obtain ⟨_, _, checked, sent2⟩ := (bind_ok_iff ..).mp sent1
  obtain ⟨-, rfl⟩ := (require_ok_iff ..).mp checked
  obtain ⟨_, s₁, wrote, sent3⟩ := (bind_ok_iff ..).mp sent2
  rw [PassedWalk.emit_run] at wrote
  cases wrote
  obtain ⟨equal, _, compared, sent4⟩ := (bind_ok_iff ..).mp sent3
  obtain ⟨rfl, rfl⟩ := (pubkeyEq_ok_iff ..).mp compared
  obtain ⟨_, _, other, sent5⟩ := (bind_ok_iff ..).mp sent4
  obtain ⟨differ, rfl⟩ := (require_ok_iff ..).mp other
  obtain ⟨_, after, called, sent6⟩ := (bind_ok_iff ..).mp sent5
  rw [is] at called
  obtain ⟨g, t, read, stored⟩ := (bind_ok_iff ..).mp sent6
  rw [InMemory.store_eq] at stored
  cases stored
  obtain ⟨left, stay, ⟨made, recorded, isMade⟩, -, readable, -⟩ :=
    FrameCall.ran bounds count unique aligned sized isReady called
  obtain ⟨rfl, sat, good⟩ := (FrameCall.answer_read bounds count unique long h.asks.answerSpecs _
    (h.asks.answer a.asked.read) readable (fits.answerBounded _ _ long) g).mp read
  rw [held] at left isMade
  rw [cpi] at left
  refine ⟨t, g, ?_, left, stay, ⟨made, ?_, isMade⟩,
    FrameCall.sizes bounds count unique aligned sized isReady called, sat, good, ?_,
    kept_high h fits asked.fixed.onStack g t, fun none => FrameCall.synced bounds count unique aligned sized isReady
      (before_.trans none) called (kept_high h fits asked.fixed.onStack g t)
      ((congrArg SvmState.cpiCalls (InMemory.frame t (run + 288) g)).trans rfl)⟩
  · rw [programKey, pidKey] at differ
    simpa using differ
  · have stored := InMemory.frame t (run + 288) g
    change (InMemory.write t (run + 288) g).cpiCalls = _
    rw [stored]
    exact recorded.trans (by rw [before_])
  · exact rep_after h unique long aligned sized fits start asked asking slot called g

/-- `send` returns if the quoter accepts the call and leaves an answer that `answer` accepts. What it did then is
`send_ran`. -/
theorem send_runs (unique : ((ms.take n).map TxAccMeta.key).Nodup) (long : len.toNat ≤ ix.size)
    (aligned : ((reserve + 7) &&& 0xfffffffffffffff8) = reserve)
    (sized : 40 + 72 * h.asks.accounts.length ≤ reserve.toNat) (is : CallIs h reserve call) (fits : Fits h room)
    {base s : SvmState} {a : Ask α σ}
    (start : Start bounds pid reserve run base) (allocated : base.txDataAllocated = 0)
    (baseline : base.cpiBaselineMem = none) (asked : AskRep h (ctx bounds pid count run) room base s a)
    (asking : Asking h (ctx bounds pid count run) s a) (slot : UInt64) :
    let x := trailingInputs c ms sg ix pid (prefixIndex n count) n
    let y := fun c₂ => trailingInputs c₂ ms sg ix pid (prefixIndex n count) n
    let data := (h.callData a.asked slot).data.toList
    x.key h.asks.program ≠ pid →
    (∀ p ∈ h.asks.accounts, p.2 = true → x.writable p.1 = true ∧ (x.acct p.1).executable = false) →
    Accepts base.cpiHandler (x.key h.asks.program) data (h.callAccounts x) c →
    (∀ c₂, AfterCall base.cpiHandler (x.key h.asks.program) data (h.callAccounts x) c c₂ →
      (∀ p ∈ h.asks.answerSpecs, p.2.Sat (y c₂) p.1) ∧ ∃ g, (h.asks.answer a.asked.read).eval (y c₂) = .ok g) →
    ∃ post, sendThenReset h call slot a.asked.read
      (trailingCursor (canonical (ix := ix) (sg := sg) bounds pid) (prefixIndex n count) n) run s = .ok () post := by
  intro x y data notSelf allowed accepts good
  have few : a.asked.offers.length ≤ 8 := asked.few
  have size := offers_len h fits few
  have used : s.readU64 (run + 32) = UInt64.ofNat a.asked.offers.length := asked.used
  obtain ⟨programKey, pidKey⟩ := program_read h unique long fits start asked asking slot
  have isReady := ready h fits start asked asking slot
  have same := headed_only h asked slot
  have cpi : (headed h run slot a s).cpiHandler = base.cpiHandler := by rw [same]
  have held : memReadBytes (headed h run slot a s).mem (run + 384) (UInt64.ofNat h.asks.headSize +
      UInt64.ofNat a.asked.offers.length * UInt64.ofNat h.asks.offerSize).toNat = data := by
    rw [size]
    exact headed_data h fits asked slot
  obtain ⟨after, g, called, read, -⟩ := FrameCall.taken bounds count unique long aligned sized fits.listed
    h.asks.answerSpecs Err.invalidAccountData (h.asks.answer a.asked.read) (fits.answerBounded _) isReady
    (by
      rw [same]
      exact allocated) (by
      rw [same]
      exact baseline) allowed
    (by
      rw [held, cpi]
      exact accepts) (by
      rw [held, cpi]
      exact good)
  refine ⟨_, (bind_ok_iff ..).mpr ⟨(), InMemory.write after (run + 288) g, ?_, rfl⟩⟩
  unfold send
  refine (bind_ok_iff ..).mpr ⟨_, s, rfl, ?_⟩
  rw [used]
  refine (bind_ok_iff ..).mpr ⟨(), s, (require_ok_iff ..).mpr ⟨?_, rfl⟩, ?_⟩
  · refine decide_eq_true (UInt64.le_iff_toNat_le.mpr ?_)
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    exact few
  refine (bind_ok_iff ..).mpr ⟨(), _, PassedWalk.emit_run .., ?_⟩
  refine (bind_ok_iff ..).mpr ⟨_, _, (pubkeyEq_ok_iff ..).mpr ⟨rfl, rfl⟩, ?_⟩
  refine (bind_ok_iff ..).mpr ⟨(), _, (require_ok_iff ..).mpr ⟨?_, rfl⟩, ?_⟩
  · rw [programKey, pidKey]
    simpa using notSelf
  refine (bind_ok_iff ..).mpr ⟨(), after, ?_, (bind_ok_iff ..).mpr ⟨g, after, read, InMemory.store_eq ..⟩⟩
  rw [is]
  exact called

end
end LeanSVM.Verify.OfferCall.Send

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.OfferCall.Send."
