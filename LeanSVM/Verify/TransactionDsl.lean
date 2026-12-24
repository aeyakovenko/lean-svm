import LeanSVM.Verify.CallRecordAccounts
import LeanSVM.Verify.DslPostStage
import LeanSVM.Verify.Transaction
import LeanSVM.Verify.TxForward
import LeanSVM.Verify.DslMultiWrite
import LeanSVM.Verify.DslEvent
import LeanSVM.Verify.VerifiedCpiHandler
import LeanSVM.Verify.VerifiedHandler
import LeanSVM.Verify.Specs

/-!
# DSL handlers without calls inside `Transactions` (`lean-svm#196`)
-/

set_option autoImplicit false

namespace LeanSVM.Verify
open LeanSVM LeanSVM.Verify ConstructiveChainAuto HandlerContract TxForward TxCommitFrame
open LeanSVM.Verify.Query LeanSVM.Verify.VerifiedHandler

variable {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}
  {ι α β : Type} {len : UInt64}

/-! ### The accounts after one entry, before any 0-lamport account is removed -/

private theorem commitIxAcctsGo_at (all : List TxAccMeta) (specs : List SerializedAccSpec) (post : SvmState)
    (k : Pubkey) (writable : metaIsWritable all k = true) :
    ∀ (ms : List TxAccMeta) (idx : Nat) (ss : List SerializedAccSpec) (acc : Pubkey → Option ChainAcct) (j : Nat)
      (hj : j < ms.length) (len : ms.length = ss.length), (ms[j]'hj).key = k → (ss[j]'(len ▸ hj)).isDup = false →
      (∀ (i : Nat) (hi : i < ms.length), i ≠ j → (ms[i]'hi).key = k → (ss[i]'(len ▸ hi)).isDup = true) →
      commitIxAcctsGo all specs post idx ms ss acc k = some (readChainAcctFromSlot post k
        (accPtr ACC_MEM_LO specs (idx + j)) ((ss[j]'(len ▸ hj)).isExecutable != 0)) := by
  intro ms
  induction ms with
  | nil =>
    intro _ _ _ j hj
    exact absurd hj (Nat.not_lt_zero _)
  | cons m rest ih =>
    intro idx ss acc j hj len key first others
    cases ss with
    | nil => simp at len
    | cons sp ss =>
      have len' : rest.length = ss.length := by simpa using len
      unfold commitIxAcctsGo
      dsimp only
      cases j with
      | zero =>
        simp only [List.getElem_cons_zero] at key first ⊢
        subst key
        simp only [writable, first, Bool.not_false, Bool.and_self, ↓reduceIte, Nat.add_zero]
        rcases commitIxAcctsGo_lookup all specs post (idx + 1) rest ss _ m.key with
          same | ⟨i, hi, hi', ikey, _, inodup, _⟩
        · rw [same]
          simp only [BEq.rfl, ↓reduceIte]
        · have dup := others (i + 1) (Nat.succ_lt_succ hi) (Nat.succ_ne_zero i) ikey
          simp only [List.getElem_cons_succ] at dup
          rw [dup] at inodup
          cases inodup
      | succ j =>
        have shift : idx + (j + 1) = idx + 1 + j := by omega
        rw [shift]
        exact ih (idx + 1) ss _ j (Nat.lt_of_succ_lt_succ hj) len' key first
          (fun i hi ne ikey => others (i + 1) (Nat.succ_lt_succ hi) (fun h => ne (Nat.succ.inj h)) ikey)

/-- A writable key holds afterwards what its one serialized slot held at the end. -/
theorem commitIx_slot {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} (t : SvmState) (k : Pubkey)
    (writable : metaIsWritable ms k = true) (v : ChainAcct)
    (read : ∀ j (hj : j < ms.length), (ms[j]'hj).key = k →
      ((txAccSpecs c ms sg)[j]'(txAccSpecs_length c ms sg ▸ hj)).isDup = false →
      readChainAcctFromSlot t k (accPtr ACC_MEM_LO (txAccSpecs c ms sg) j) (c.acctOrEmpty k).executable = v) :
    (commitIx c ms sg t).accts k = some v := by
  obtain ⟨j, hj, key, nodup, _⟩ := commitTx_writable_slot c ms sg t writable
  have len := (txAccSpecs_length c ms sg).symm
  have others : ∀ (i : Nat) (hi : i < ms.length), i ≠ j → (ms[i]'hi).key = k →
      ((txAccSpecs c ms sg)[i]'(len ▸ hi)).isDup = true := fun i hi ne ikey => by
    cases dup : ((txAccSpecs c ms sg)[i]'(len ▸ hi)).isDup with
    | true => rfl
    | false => exact absurd (ikey.trans key.symm) (txAccSpecs_nonDup_key_ne c ms sg hi hj ne dup nodup)
  have exec : (((txAccSpecs c ms sg)[j]'(len ▸ hj)).isExecutable != 0) = (c.acctOrEmpty k).executable := by
    have h := (txAccSpecs_nonDup_fields c ms sg hj nodup).2.2.2.2.2.1
    rw [key] at h
    rw [h]
    cases (c.acctOrEmpty k).executable
    all_goals rfl
  have written := commitIxAcctsGo_at ms (txAccSpecs c ms sg) t k writable ms 0 _ c.accts j hj len key nodup others
  rw [Nat.zero_add, exec] at written
  exact written.trans (congrArg some (read j hj key nodup))

/-- `commitIx` writes the working accounts that `Encodes` names into every writable key. -/
theorem commitIx_of_encodes {c : Chain} {scope : Scope} {db : AccountDb} {t : SvmState}
    (bytes : Contract.Encodes c scope db t) (k : Pubkey) :
    (commitIx c scope.metas scope.signers t).accts k =
      if metaIsWritable scope.metas k then some (db k) else c.accts k := by
  cases writable : metaIsWritable scope.metas k with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    rcases commitIx_accts_cases c scope.metas scope.signers t k with same | ⟨_, _, _, w, _⟩
    · exact same
    · rw [writable] at w
      cases w
  | true =>
    simp only [↓reduceIte]
    refine commitIx_slot t k writable _ fun j hj key nodup => ?_
    have slot := bytes j hj (key ▸ writable) nodup
    rw [key] at slot
    exact slot

/-- An entry that parses its first `n` accounts strictly and succeeds got `n` distinct accounts. -/
private theorem prefix_of_ok {n : Nat} {α' : Type} (dupErr : UInt64) (bounds : AgaveTxBounds c ms sg ix)
    {st post : SvmState} (same : st.mem = (serializeTx c ms sg ix pid).mem) (fits : n < 2 ^ 64) {value : α'}
    {rest : Query.Cursor (Fin n) → SolanaM α'}
    (run : (parsePrefixStrict n ACC_MEM_LO dupErr >>= rest) st = .ok value post) :
    ∃ _ : n ≤ ms.length, StrictInput.Prefix n c ms sg ix pid := by
  have valid : ValidSerializedInput st ACC_MEM_LO (txAccSpecs c ms sg) (UInt64.ofNat ix.size) :=
    validSerializedInput_of_mem_eq same (serializeTx_valid_input_of_bounds c ms sg ix pid bounds)
  have count : n ≤ ms.length := by
    refine Classical.byContradiction fun few => ?_
    have small : decide (st.readU64 ACC_MEM_LO ≥ UInt64.ofNat n) = false := by
      refine decide_eq_false fun enough => ?_
      have le := UInt64.le_iff_toNat_le.mp enough
      have length := bounds.1
      rw [valid.numAccsEq, txAccSpecs_length, UInt64.toNat_ofNat', UInt64.toNat_ofNat',
        Nat.mod_eq_of_lt fits, Nat.mod_eq_of_lt (by omega)] at le
      exact few le
    unfold parsePrefixStrict Input.numAccounts rawLoadU64 at run
    simp only [Bind.bind, SolanaM.bind, SolanaM.require, small, Bool.false_eq_true, ↓reduceIte] at run
    cases run
  have unique : ((ms.take n).map TxAccMeta.key).Nodup := by
    refine Classical.byContradiction fun alias => ?_
    have reject := parsePrefixStrict_reject_alias n dupErr valid alias count
    simp only [Bind.bind, SolanaM.bind, reject] at run
    cases run
  exact ⟨count, bounds, unique⟩

/-- Reading the clock at the start of an entry succeeds and returns the slot. -/
theorem fwd_getClockSlot_at_entry (st : SvmState) (stack : st.stackSp = STACK_MEM_HI) :
    ∃ value w, TxExecState (fun _ => False) getClockSlot st value w ∧ value = st.slot := by
  have room : MathSpecs.StackRoom st 41 := by
    unfold MathSpecs.StackRoom
    rw [stack]
    decide
  have align : st.stackSp.toNat % 8 = 0 := by
    rw [stack]
    decide
  obtain ⟨value, w, clock, now, _⟩ := TxForward.fwd_getClockSlot st room align
  exact ⟨value, w, clock, now⟩

/-- Reading the clock changes only memory and the stack pointer. -/
theorem getClockSlot_frame {st w : SvmState} {v : UInt64} (run : getClockSlot st = .ok v w) :
    w = { st with mem := w.mem, stackSp := st.stackSp - 40 } := by
  have size : (40 + 7 &&& 0xfffffffffffffff8 : UInt64) = 40 := by decide
  obtain ⟨buf, s1, alloc, rest⟩ := (bind_ok_iff ..).mp run
  obtain ⟨rc, s2, clock, rest⟩ := (bind_ok_iff ..).mp rest
  obtain ⟨_, s3, check, read⟩ := (bind_ok_iff ..).mp rest
  obtain ⟨_, same⟩ := (require_ok_iff ..).mp check
  cases same
  cases alloc
  cases read
  unfold getClock sysGetClock at clock
  split at clock
  · simp only [SvmStep.ok.injEq] at clock
    rw [← clock.2, size]
  · split at clock
    · cases clock
    · simp only [SvmStep.ok.injEq] at clock
      rw [← clock.2, size]
      simp only [SvmState.writeU64, SvmState.writeU32, SvmState.writeU16, SvmState.writeU8]

/-! ### What a successful entry of a handler means -/

namespace VerifiedHandler.VerifiedHandler

/-- A handler without calls that succeeds as an entry of `progId` had its first `n` accounts distinct, was
    enabled by its model, and changed the accounts as the model says. Accounts with 0 lamports are still there.
    `st` is any state with the serialized memory: in particular the state of `EntryStep`. -/
theorem holds_of_ok {n : Nat} (h : VerifiedHandler (Fin n) len α β) (safe : h.toUpdate.Safe)
    (bound : h.toUpdate.Bounded) (dupErr : UInt64) (bounds : AgaveTxBounds c ms sg ix) {st post : SvmState}
    (same : st.mem = (serializeTx c ms sg ix pid).mem) (stack : st.stackSp = STACK_MEM_HI) (now : st.slot = c.slot)
    (run : h.entry getClockSlot dupErr ACC_MEM_LO st = .ok () post) (fits : n < 2 ^ 64 := by decide) :
    ∃ count : n ≤ ms.length,
      let x := Query.inputs c ms sg ix pid (prefixIndex n count)
      (h.model x c.slot).Enabled (fun _ _ => False) ⟨pid, ms, sg⟩ c.acctOrEmpty ∧
      ∀ k, (commitIx c ms sg post).accts k =
        if metaIsWritable ms k then some ((h.model x c.slot).apply c.acctOrEmpty k) else c.accts k := by
  obtain ⟨count, distinct⟩ := prefix_of_ok dupErr bounds same fits run
  obtain ⟨value, w, clock, rfl⟩ := fwd_getClockSlot_at_entry st stack
  have verified := h.toUpdate.verifyAt safe bound distinct.slots (prefixIndex n count) (fun j => distinct.full _ j.isLt)
    st same st.slot (prog := h.entry getClockSlot dupErr ACC_MEM_LO) clock (by
      unfold VerifiedHandler.entry
      rw [CheckedDispatch.bind_ok (parsePrefixStrict_valid_mem n dupErr distinct.slots count (fun j =>
        distinct.full _ j.isLt) same)]
      rfl)
  have valid' := verified.valid
  rw [run, now] at valid'
  cases valid' with
  | ok enabled bytes => exact ⟨count, enabled, fun k => commitIx_of_encodes bytes k⟩

/-- `holds_of_ok` on the state of `EntryStep.ours`: pass it the `bounds` and `ok` of the step. -/
theorem holds_of_entry {n : Nat} (h : VerifiedHandler (Fin n) len α β) (safe : h.toUpdate.Safe)
    (bound : h.toUpdate.Bounded) (dupErr : UInt64) (bounds : AgaveTxBounds c ms sg ix)
    {cpi : VerifyCpiHandler} {linked : List (List UInt8)}
    {returns : (UInt64 → UInt8) → CpiInvocation → Option (List UInt8 × List UInt8)} {post : SvmState}
    (ok : h.entry getClockSlot dupErr ACC_MEM_LO { serializeTxWithCpi c ms sg ix pid cpi with
      linkedCalleeProgs := linked, cpiReturnDataHandler := returns } = .ok () post)
    (fits : n < 2 ^ 64 := by decide) :
    ∃ count : n ≤ ms.length,
      let x := Query.inputs c ms sg ix pid (prefixIndex n count)
      (h.model x c.slot).Enabled (fun _ _ => False) ⟨pid, ms, sg⟩ c.acctOrEmpty ∧
      ∀ k, (commitIx c ms sg post).accts k =
        if metaIsWritable ms k then some ((h.model x c.slot).apply c.acctOrEmpty k) else c.accts k :=
  holds_of_ok h safe bound dupErr bounds (run := ok) (fits := fits) (same := by exact rfl) (stack := by exact rfl)
    (now := by exact rfl)

end VerifiedHandler.VerifiedHandler

namespace VerifiedHandler.VerifiedHandler2

/-- As `VerifiedHandler.holds_of_ok`, for a handler with two writable accounts. -/
theorem holds_of_ok {n : Nat} (h : VerifiedHandler2 (Fin n) len α β) (safe : h.toUpdate2.Safe)
    (bound : h.toUpdate2.Bounded) (dupErr : UInt64) (bounds : AgaveTxBounds c ms sg ix) {st post : SvmState}
    (same : st.mem = (serializeTx c ms sg ix pid).mem) (stack : st.stackSp = STACK_MEM_HI) (now : st.slot = c.slot)
    (run : h.entry getClockSlot dupErr ACC_MEM_LO st = .ok () post) (fits : n < 2 ^ 64 := by decide) :
    ∃ count : n ≤ ms.length,
      let x := Query.inputs c ms sg ix pid (prefixIndex n count)
      (h.model x c.slot).Enabled (fun _ _ => False) ⟨pid, ms, sg⟩ c.acctOrEmpty ∧
      ∀ k, (commitIx c ms sg post).accts k =
        if metaIsWritable ms k then some ((h.model x c.slot).apply c.acctOrEmpty k) else c.accts k := by
  obtain ⟨count, distinct⟩ := prefix_of_ok dupErr bounds same fits run
  obtain ⟨value, w, clock, rfl⟩ := fwd_getClockSlot_at_entry st stack
  have verified := h.toUpdate2.verifyAt safe bound distinct.slots (prefixIndex n count)
    (fun j => distinct.full _ j.isLt) st same st.slot (prog := h.entry getClockSlot dupErr ACC_MEM_LO) clock (by
      unfold VerifiedHandler2.entry
      rw [CheckedDispatch.bind_ok (parsePrefixStrict_valid_mem n dupErr distinct.slots count (fun j =>
        distinct.full _ j.isLt) same)]
      rfl)
  have valid' := verified.valid
  rw [run, now] at valid'
  cases valid' with
  | ok enabled bytes => exact ⟨count, enabled, fun k => commitIx_of_encodes bytes k⟩

/-- `holds_of_ok` on the state of `EntryStep.ours`: pass it the `bounds` and `ok` of the step. -/
theorem holds_of_entry {n : Nat} (h : VerifiedHandler2 (Fin n) len α β) (safe : h.toUpdate2.Safe)
    (bound : h.toUpdate2.Bounded) (dupErr : UInt64) (bounds : AgaveTxBounds c ms sg ix)
    {cpi : VerifyCpiHandler} {linked : List (List UInt8)}
    {returns : (UInt64 → UInt8) → CpiInvocation → Option (List UInt8 × List UInt8)} {post : SvmState}
    (ok : h.entry getClockSlot dupErr ACC_MEM_LO { serializeTxWithCpi c ms sg ix pid cpi with
      linkedCalleeProgs := linked, cpiReturnDataHandler := returns } = .ok () post)
    (fits : n < 2 ^ 64 := by decide) :
    ∃ count : n ≤ ms.length,
      let x := Query.inputs c ms sg ix pid (prefixIndex n count)
      (h.model x c.slot).Enabled (fun _ _ => False) ⟨pid, ms, sg⟩ c.acctOrEmpty ∧
      ∀ k, (commitIx c ms sg post).accts k =
        if metaIsWritable ms k then some ((h.model x c.slot).apply c.acctOrEmpty k) else c.accts k :=
  holds_of_ok h safe bound dupErr bounds (run := ok) (fits := fits) (same := by exact rfl) (stack := by exact rfl)
    (now := by exact rfl)

end VerifiedHandler.VerifiedHandler2

namespace DslMultiWrite.VerifiedHandlerN

/-- As `VerifiedHandler.holds_of_ok`, for a handler with `k` writable accounts. -/
theorem holds_of_ok {k n : Nat} (h : VerifiedHandlerN k (Fin n) len α β) (safe : h.toUpdateN.Safe)
    (bound : h.toUpdateN.Bounded) (dupErr : UInt64) (bounds : AgaveTxBounds c ms sg ix) {st post : SvmState}
    (same : st.mem = (serializeTx c ms sg ix pid).mem) (stack : st.stackSp = STACK_MEM_HI) (now : st.slot = c.slot)
    (run : h.entry getClockSlot dupErr ACC_MEM_LO st = .ok () post) (fits : n < 2 ^ 64 := by decide) :
    ∃ count : n ≤ ms.length,
      let x := Query.inputs c ms sg ix pid (prefixIndex n count)
      (h.model x c.slot).Enabled (fun _ _ => False) ⟨pid, ms, sg⟩ c.acctOrEmpty ∧
      ∀ k, (commitIx c ms sg post).accts k =
        if metaIsWritable ms k then some ((h.model x c.slot).apply c.acctOrEmpty k) else c.accts k := by
  obtain ⟨count, distinct⟩ := prefix_of_ok dupErr bounds same fits run
  obtain ⟨value, w, clock, rfl⟩ := fwd_getClockSlot_at_entry st stack
  have verified := h.toUpdateN.verifyAt safe bound distinct.slots (prefixIndex n count)
    (fun j => distinct.full _ j.isLt) st same st.slot (prog := h.entry getClockSlot dupErr ACC_MEM_LO) clock (by
      unfold VerifiedHandlerN.entry
      rw [CheckedDispatch.bind_ok (parsePrefixStrict_valid_mem n dupErr distinct.slots count (fun j =>
        distinct.full _ j.isLt) same)]
      rfl)
  have valid' := verified.valid
  rw [run, now] at valid'
  cases valid' with
  | ok enabled bytes => exact ⟨count, enabled, fun k => commitIx_of_encodes bytes k⟩

/-- `holds_of_ok` on the state of `EntryStep.ours`: pass it the `bounds` and `ok` of the step. -/
theorem holds_of_entry {k n : Nat} (h : VerifiedHandlerN k (Fin n) len α β) (safe : h.toUpdateN.Safe)
    (bound : h.toUpdateN.Bounded) (dupErr : UInt64) (bounds : AgaveTxBounds c ms sg ix)
    {cpi : VerifyCpiHandler} {linked : List (List UInt8)}
    {returns : (UInt64 → UInt8) → CpiInvocation → Option (List UInt8 × List UInt8)} {post : SvmState}
    (ok : h.entry getClockSlot dupErr ACC_MEM_LO { serializeTxWithCpi c ms sg ix pid cpi with
      linkedCalleeProgs := linked, cpiReturnDataHandler := returns } = .ok () post)
    (fits : n < 2 ^ 64 := by decide) :
    ∃ count : n ≤ ms.length,
      let x := Query.inputs c ms sg ix pid (prefixIndex n count)
      (h.model x c.slot).Enabled (fun _ _ => False) ⟨pid, ms, sg⟩ c.acctOrEmpty ∧
      ∀ k, (commitIx c ms sg post).accts k =
        if metaIsWritable ms k then some ((h.model x c.slot).apply c.acctOrEmpty k) else c.accts k :=
  holds_of_ok h safe bound dupErr bounds (run := ok) (fits := fits) (same := by exact rfl) (stack := by exact rfl)
    (now := by exact rfl)

end DslMultiWrite.VerifiedHandlerN

/-- Another program's entry can only add lamports to an account of this program. This does not speak of a closed
    account: it belongs to the System program. -/
theorem EntryStep.other_keeps_owned {d : Deployment} {c c' : Chain} {p key : Pubkey} {a : ChainAcct}
    (step : EntryStep d c (.other p) c') (get : c.accts key = some a) (own : a.owner = d.progId) :
    ∃ lamports, a.lamports.toNat ≤ lamports.toNat ∧ c'.accts key = some { a with lamports } := by
  cases step with
  | other notOurs rules _ =>
    exact rules.ownerRule key a get (by
      rw [own]
      exact fun h => notOurs h.symm)

end LeanSVM.Verify
