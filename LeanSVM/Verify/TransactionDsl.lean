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

/-- What closing the account `t` in favour of `dst` leaves right AFTER the instruction (`lean-svm#199`): the address
    `t` holds nothing, `dst` has exactly the lamports of `t` more, and every other account is as before.

    The address is free again. A record that must be unique for good must not be closed. At an ordinary address
    (not a PDA) the holder of its key can use it again, starting without data. -/
structure ClosedAfter (c c' : Chain) (pid t dst : Pubkey) : Prop where
  distinct : t ≠ dst
  owned : (c.acctOrEmpty t).owner = pid
  closed : c'.accts t = some { key := t, owner := Pubkey.zero, lamports := 0, data := ByteArray.empty,
                                executable := (c.acctOrEmpty t).executable }
  paid : c'.accts dst =
    some { c.acctOrEmpty dst with lamports := (c.acctOrEmpty dst).lamports + (c.acctOrEmpty t).lamports }
  noOverflow : (c.acctOrEmpty dst).lamports.toNat + (c.acctOrEmpty t).lamports.toNat < 2 ^ 64
  others : ∀ k, k ≠ t → k ≠ dst → c'.acctOrEmpty k = c.acctOrEmpty k

/-- The closed address looks like one that was never used. Only the executable flag is outside of what a handler can
    write, and a program's data accounts never have it. -/
theorem ClosedAfter.empty {c c' : Chain} {pid t dst : Pubkey} (closed : ClosedAfter c c' pid t dst)
    (ordinary : (c.acctOrEmpty t).executable = false) :
    c'.acctOrEmpty t = { key := t, owner := Pubkey.zero, lamports := 0, data := ByteArray.empty } := by
  unfold Chain.acctOrEmpty
  rw [closed.closed]
  simp only [ordinary]

/-- If the transaction ends right after the close, the account is gone. -/
theorem ClosedAfter.gone {c c' : Chain} {pid t dst : Pubkey}
    (closed : ClosedAfter c c' pid t dst) : (reapZeroLamportAccounts c').accts t = none :=
  reapZeroLamportAccounts_accts_none_of_zero closed.closed rfl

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

namespace VerifiedCpiHandler.VerifiedCpiHandler2

/-- A handler with one continuation `after` (the place of its call) that succeeds as an entry of `progId` had its
    first `n` accounts distinct, met its specs, and read and computed from the serialized accounts. `after` ran, with
    success, from the memory `w` with the two targets written: `h.PostSpec`. `w` is `st` but for the stack, which
    holds the 40 bytes of the clock, so it has no call in its record that `st` does not have. Nothing is said about
    what `after` did: that is read from `post`, for a call from `post.cpiCalls`. -/
theorem holds_of_ok {n : Nat} (h : VerifiedCpiHandler.VerifiedCpiHandler2 (Fin n) len α β)
    (bound : h.toCpiUpdate2.Bounded) (dupErr : UInt64) (bounds : AgaveTxBounds c ms sg ix) {st post : SvmState}
    (same : st.mem = (serializeTx c ms sg ix pid).mem) (stack : st.stackSp = STACK_MEM_HI) (now : st.slot = c.slot)
    (run : h.entry getClockSlot dupErr ACC_MEM_LO st = .ok () post) (fits : n < 2 ^ 64 := by decide) :
    ∃ (b : TxSlotBundle c ms sg ix pid ms.length) (count : n ≤ ms.length) (w : SvmState),
      (∀ j, b.nonDup (prefixIndex n count j) = true) ∧ w = { st with mem := w.mem, stackSp := STACK_MEM_HI - 40 } ∧
      MemStackOr st w (fun _ => False) ∧
      h.PostSpec (Query.inputs c ms sg ix pid (prefixIndex n count)) c.slot
        (Query.slotCursor b (prefixIndex n count)) w post := by
  obtain ⟨count, distinct⟩ := prefix_of_ok dupErr bounds same fits run
  obtain ⟨value, w, clock, rfl⟩ := fwd_getClockSlot_at_entry st stack
  have spec := h.backward_ok_prefix bound distinct.slots same dupErr count (fun j => distinct.full _ j.isLt)
    clock.run run
  exact ⟨distinct.slots, count, w, fun j => distinct.full _ j.isLt, stack ▸ getClockSlot_frame clock.run, clock.mem,
    now ▸ spec⟩

/-- `holds_of_ok` on the state of `EntryStep.ours`: pass it the `bounds` and `ok` of the step. -/
theorem holds_of_entry {n : Nat} (h : VerifiedCpiHandler.VerifiedCpiHandler2 (Fin n) len α β)
    (bound : h.toCpiUpdate2.Bounded) (dupErr : UInt64) (bounds : AgaveTxBounds c ms sg ix)
    {cpi : VerifyCpiHandler} {linked : List (List UInt8)}
    {returns : (UInt64 → UInt8) → CpiInvocation → Option (List UInt8 × List UInt8)} {post : SvmState}
    (ok : h.entry getClockSlot dupErr ACC_MEM_LO { serializeTxWithCpi c ms sg ix pid cpi with
      linkedCalleeProgs := linked, cpiReturnDataHandler := returns } = .ok () post)
    (fits : n < 2 ^ 64 := by decide) :
    let st := { serializeTxWithCpi c ms sg ix pid cpi with
      linkedCalleeProgs := linked, cpiReturnDataHandler := returns }
    ∃ (b : TxSlotBundle c ms sg ix pid ms.length) (count : n ≤ ms.length) (w : SvmState),
      (∀ j, b.nonDup (prefixIndex n count j) = true) ∧ w = { st with mem := w.mem, stackSp := STACK_MEM_HI - 40 } ∧
      MemStackOr st w (fun _ => False) ∧
      h.PostSpec (Query.inputs c ms sg ix pid (prefixIndex n count)) c.slot
        (Query.slotCursor b (prefixIndex n count)) w post :=
  holds_of_ok h bound dupErr bounds (run := ok) (fits := fits) (same := by exact rfl) (stack := by exact rfl)
    (now := by exact rfl)

open CallRecord DslBoundCpiExt HandlerContract in
/-- The one call of a handler that ends in `spec.toAfter`, as it stands in the history: `post.cpiCalls` of an
    `EntryStep.ours` is this call, with the program, the accounts and the data that `spec` names, at the addresses the
    instruction gave. What follows the call in `after` must add no call (`rest`, `quiet`). -/
theorem call_of_entry {n : Nat} {len : UInt64} {α β : Type} {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} (h : VerifiedCpiHandler.VerifiedCpiHandler2 (Fin n) len α β)
    {spec : BoundCpiSpecExt (Fin n) α β} {rest : α → UInt64 → β → SolanaM Unit}
    (calls : ∀ a slot r p, h.after a slot r p = spec.toAfter a slot r p >>= fun _ => rest a slot r)
    (quiet : ∀ a slot r, KeepsCalls (rest a slot r))
    (bound : h.toCpiUpdate2.Bounded) (safe : h.toCpiUpdate2.Safe)
    (ixAligned : ((spec.ixReserve + 7) &&& 0xfffffffffffffff8) = spec.ixReserve)
    (ixFits : ∀ a slot r, (spec.data a slot r).byteLen ≤ spec.ixReserve.toNat)
    (aligned : ((spec.reserve + 7) &&& 0xfffffffffffffff8) = spec.reserve)
    (sized : ∀ a slot r, 40 + 72 * (spec.entries a slot r).list.length ≤ spec.reserve.toNat)
    (room : ∀ a slot r, STACK_MEM_LO.toNat + spec.ixReserve.toNat + (PdaSpecN.optReserve (spec.signer a slot r)).toNat +
      spec.reserve.toNat ≤ (STACK_MEM_HI - 40).toNat)
    (dupErr : UInt64) (bounds : AgaveTxBounds c ms sg ix) {cpi : VerifyCpiHandler} {linked : List (List UInt8)}
    {returns : (UInt64 → UInt8) → CpiInvocation → Option (List UInt8 × List UInt8)} {post : SvmState}
    (ok : h.entry getClockSlot dupErr ACC_MEM_LO { serializeTxWithCpi c ms sg ix pid cpi with
      linkedCalleeProgs := linked, cpiReturnDataHandler := returns } = .ok () post)
    (fits : n < 2 ^ 64 := by decide) (plain : spec.passed = none := by rfl) :
    ∃ (count : n ≤ ms.length) (a : α) (r : β) (made : CpiCall),
      let x := Query.inputs c ms sg ix pid (prefixIndex n count)
      (∀ q ∈ h.specs, q.2.Sat x q.1) ∧
      h.read.eval x = .ok a ∧ (h.compute a c.slot).eval = .ok r ∧ post.cpiCalls = [made] ∧
      made.Is (x.key spec.progSlot) ((spec.entries a c.slot r).list.map fun e => (x.key e.1, e.2))
        (spec.data a c.slot r).toBytes := by
  obtain ⟨b, count, w, full, shape, kept, packet, sat, distinct, ran⟩ :=
    holds_of_entry h bound dupErr bounds ok fits
  split at ran
  · exact ran.elim
  rename_i a read
  split at ran
  · exact ran.elim
  rename_i r computed
  obtain ⟨_, _, _, fit₁, _, _, fit₂⟩ := safe _ c.slot a r _ _ ((Query.CpiUpdate2.eval_ok ..).mpr
    ⟨packet, (guardedRead_eval_ok_iff ..).mpr ⟨sat, distinct, read⟩, computed, rfl, rfl⟩)
  rw [calls] at ran
  obtain ⟨⟨⟩, sent, ran, last⟩ := (LeanSVM.Verify.bind_ok_iff ..).mp ran
  let mid₁ := Contract.writeWords (b.dataPtr (prefixIndex n count h.first)) w (h.fields₁ a c.slot r).words
  have wrote₁ := DslPostStage.writeWords_memStackOr (b := b) w (full h.first) fit₁
  have wrote₂ := DslPostStage.writeWords_memStackOr (b := b) mid₁ (full h.second) fit₂
  have start : MemStackOr b.sPre w (TxCommitFrame.dirtyData b []) := kept.weaken fun _ none => none.elim
  obtain ⟨made, grown, is⟩ := call_of_after full ixAligned (ixFits a c.slot r) aligned (sized a c.slot r)
    (room a c.slot r)
    (DslPostStage.memStackOr_dirty_append (DslPostStage.memStackOr_dirty_append start wrote₁) wrote₂) (by
      rw [(DslPostStage.writeWords_metaEq ..).stackSp, (DslPostStage.writeWords_metaEq ..).stackSp, shape]) ran plain
  refine ⟨count, a, r, made, sat, read, computed, (quiet _ _ _ _ _ _ last).trans (grown.trans ?_), is⟩
  rw [writeWords_cpiCalls, writeWords_cpiCalls, shape]
  rfl

end VerifiedCpiHandler.VerifiedCpiHandler2

namespace VerifiedCpiHandler.VerifiedCloseHandler

/-- As `VerifiedHandler.holds_of_ok`, for a handler that closes an account. `clock` is `getClockSlot` or
    `noClock`. `h.after` is the state right after the instruction, in which the closed address holds nothing. -/
theorem holds_of_ok {n : Nat} (h : VerifiedCpiHandler.VerifiedCloseHandler (Fin n) len α β) (safe : h.toClose.Safe)
    (bound : h.toClose.Bounded) (dupErr : UInt64) (bounds : AgaveTxBounds c ms sg ix) {st w post : SvmState}
    (same : st.mem = (serializeTx c ms sg ix pid).mem) {clock : SolanaM UInt64} {slot : UInt64}
    (time : TxExecState (fun _ => False) clock st slot w)
    (run : h.entry clock dupErr ACC_MEM_LO st = .ok () post) (fits : n < 2 ^ 64 := by decide) :
    ∃ count : n ≤ ms.length,
      let x := Query.inputs c ms sg ix pid (prefixIndex n count)
      (h.model x slot).Enabled (fun _ _ => False) ⟨pid, ms, sg⟩ c.acctOrEmpty ∧
      ∀ k, (commitIx c ms sg post).accts k =
        if metaIsWritable ms k then some (h.after x slot c.acctOrEmpty k) else c.accts k := by
  obtain ⟨count, distinct⟩ := prefix_of_ok dupErr bounds same fits run
  have verified := h.toClose.verifyAt safe bound distinct.slots (prefixIndex n count)
    (fun j => distinct.full _ j.isLt) st same slot (prog := h.entry clock dupErr ACC_MEM_LO) time (by
      unfold VerifiedCpiHandler.VerifiedCloseHandler.entry
      rw [CheckedDispatch.bind_ok (parsePrefixStrict_valid_mem n dupErr distinct.slots count (fun j =>
        distinct.full _ j.isLt) same)]
      rfl)
  have valid' := verified.valid
  rw [run] at valid'
  cases valid' with
  | ok enabled bytes => exact ⟨count, enabled, fun k => commitIx_of_encodes bytes k⟩

/-- `holds_of_ok` for `entry getClockSlot` on the state of `EntryStep.ours`. -/
theorem holds_of_entry {n : Nat} (h : VerifiedCpiHandler.VerifiedCloseHandler (Fin n) len α β)
    (safe : h.toClose.Safe) (bound : h.toClose.Bounded) (dupErr : UInt64) (bounds : AgaveTxBounds c ms sg ix)
    {cpi : VerifyCpiHandler} {linked : List (List UInt8)}
    {returns : (UInt64 → UInt8) → CpiInvocation → Option (List UInt8 × List UInt8)} {post : SvmState}
    (ok : h.entry getClockSlot dupErr ACC_MEM_LO { serializeTxWithCpi c ms sg ix pid cpi with
      linkedCalleeProgs := linked, cpiReturnDataHandler := returns } = .ok () post)
    (fits : n < 2 ^ 64 := by decide) :
    ∃ count : n ≤ ms.length,
      let x := Query.inputs c ms sg ix pid (prefixIndex n count)
      (h.model x c.slot).Enabled (fun _ _ => False) ⟨pid, ms, sg⟩ c.acctOrEmpty ∧
      ∀ k, (commitIx c ms sg post).accts k =
        if metaIsWritable ms k then some (h.after x c.slot c.acctOrEmpty k) else c.accts k := by
  let st : SvmState := { serializeTxWithCpi c ms sg ix pid cpi with
    linkedCalleeProgs := linked, cpiReturnDataHandler := returns }
  obtain ⟨value, w, time, now⟩ := fwd_getClockSlot_at_entry st (show st.stackSp = STACK_MEM_HI from rfl)
  obtain rfl : value = c.slot := now.trans (show st.slot = c.slot from rfl)
  exact holds_of_ok h safe bound dupErr bounds (time := time) (run := ok) (fits := fits)
    (same := show st.mem = _ from rfl)

/-- `holds_of_ok` for `entryNoClock` on the state of `EntryStep.ours`. -/
theorem holds_of_entryNoClock {n : Nat} (h : VerifiedCpiHandler.VerifiedCloseHandler (Fin n) len α β)
    (safe : h.toClose.Safe) (bound : h.toClose.Bounded) (dupErr : UInt64) (bounds : AgaveTxBounds c ms sg ix)
    {cpi : VerifyCpiHandler} {linked : List (List UInt8)}
    {returns : (UInt64 → UInt8) → CpiInvocation → Option (List UInt8 × List UInt8)} {post : SvmState}
    (ok : h.entryNoClock dupErr ACC_MEM_LO { serializeTxWithCpi c ms sg ix pid cpi with
      linkedCalleeProgs := linked, cpiReturnDataHandler := returns } = .ok () post)
    (fits : n < 2 ^ 64 := by decide) :
    ∃ count : n ≤ ms.length,
      let x := Query.inputs c ms sg ix pid (prefixIndex n count)
      (h.model x 0).Enabled (fun _ _ => False) ⟨pid, ms, sg⟩ c.acctOrEmpty ∧
      ∀ k, (commitIx c ms sg post).accts k =
        if metaIsWritable ms k then some (h.after x 0 c.acctOrEmpty k) else c.accts k :=
  holds_of_ok h safe bound dupErr bounds (time := fwd_pure _ 0) (run := ok) (fits := fits) (same := by exact rfl)

/-- `ClosedAfter` from what `holds_of_ok` gives, for any clock. -/
theorem closed_of_model {n : Nat} (h : VerifiedCpiHandler.VerifiedCloseHandler (Fin n) len α β)
    (safe : h.toClose.Safe) {slot : UInt64} {c' : Chain} (count : n ≤ ms.length)
    (enabled : (h.model (Query.inputs c ms sg ix pid (prefixIndex n count)) slot).Enabled (fun _ _ => False)
      ⟨pid, ms, sg⟩ c.acctOrEmpty)
    (accts : ∀ k, c'.accts k = if metaIsWritable ms k then
      some (h.after (Query.inputs c ms sg ix pid (prefixIndex n count)) slot c.acctOrEmpty k)
      else c.accts k) :
    let x := Query.inputs c ms sg ix pid (prefixIndex n count)
    h.eval x slot = .ok () ∧ ClosedAfter c c' pid (x.key h.target) (x.key h.dest) := by
  intro x
  have look : ∀ i, x.acct i = c.acctOrEmpty (x.key i) := fun _ => rfl
  have eq : h.toClose.eval x slot = .ok () := (h.toClose.enabled safe (prefixIndex n count) slot).mp enabled
  obtain ⟨ne, writeT, writeD, own⟩ := safe x slot eq
  have sum := ((h.toClose.eval_ok x slot).mp eq).2.1
  change x.key h.target ≠ x.key h.dest at ne
  change (c.acctOrEmpty (x.key h.dest)).lamports.toNat + (c.acctOrEmpty (x.key h.target)).lamports.toNat
    < 2 ^ 64 at sum
  have target := h.after_target c.acctOrEmpty eq (look h.target)
  have other : ∀ k, k ≠ x.key h.target → h.after x slot c.acctOrEmpty k =
      if k = x.key h.dest then
        { c.acctOrEmpty k with lamports := (c.acctOrEmpty k).lamports + (c.acctOrEmpty (x.key h.target)).lamports }
      else c.acctOrEmpty k := fun k notT => by
    unfold after Query.Close.after Query.Close.model
    rw [eq]
    exact (HandlerContract.Contract.released_other _ notT).trans (ite_eq_right notT)
  have key : (c.acctOrEmpty (x.key h.target)).key = x.key h.target := by
    unfold Chain.acctOrEmpty
    split
    · exact c.keysConsistent _ _ ‹_›
    · rfl
  refine ⟨eq, ne, own, ?_, ?_, sum, fun k notT notD => ?_⟩
  · rw [accts, show metaIsWritable ms (x.key h.target) = true from writeT, target]
    simp only [↓reduceIte, key]
  · rw [accts, show metaIsWritable ms (x.key h.dest) = true from writeD, other _ ne.symm]
    simp only [↓reduceIte]
  · cases writable : metaIsWritable ms k
    · have old : c'.accts k = c.accts k := by
        rw [accts, writable]
        rfl
      simp only [Chain.acctOrEmpty, old]
    · have new : c'.accts k = some (c.acctOrEmpty k) := by
        rw [accts, writable, other _ notT, ite_eq_right notD]
        rfl
      unfold Chain.acctOrEmpty
      rw [new]
      rfl

/-- `holds_of_entry` in words for a closing handler: who is closed, who is paid, and what stays. See
    `ClosedAfter`. -/
theorem closed_of_entry {n : Nat} (h : VerifiedCpiHandler.VerifiedCloseHandler (Fin n) len α β)
    (safe : h.toClose.Safe) (bound : h.toClose.Bounded) (dupErr : UInt64) (bounds : AgaveTxBounds c ms sg ix)
    {cpi : VerifyCpiHandler} {linked : List (List UInt8)}
    {returns : (UInt64 → UInt8) → CpiInvocation → Option (List UInt8 × List UInt8)} {post : SvmState}
    (ok : h.entry getClockSlot dupErr ACC_MEM_LO { serializeTxWithCpi c ms sg ix pid cpi with
      linkedCalleeProgs := linked, cpiReturnDataHandler := returns } = .ok () post)
    (fits : n < 2 ^ 64 := by decide) :
    ∃ count : n ≤ ms.length,
      let x := Query.inputs c ms sg ix pid (prefixIndex n count)
      h.eval x c.slot = .ok () ∧
        ClosedAfter c (commitIx c ms sg post) pid (x.key h.target) (x.key h.dest) := by
  obtain ⟨count, enabled, accts⟩ := h.holds_of_entry safe bound dupErr bounds ok fits
  exact ⟨count, h.closed_of_model safe count enabled accts⟩

/-- `closed_of_entry` for `entryNoClock`. -/
theorem closed_of_entryNoClock {n : Nat} (h : VerifiedCpiHandler.VerifiedCloseHandler (Fin n) len α β)
    (safe : h.toClose.Safe) (bound : h.toClose.Bounded) (dupErr : UInt64) (bounds : AgaveTxBounds c ms sg ix)
    {cpi : VerifyCpiHandler} {linked : List (List UInt8)}
    {returns : (UInt64 → UInt8) → CpiInvocation → Option (List UInt8 × List UInt8)} {post : SvmState}
    (ok : h.entryNoClock dupErr ACC_MEM_LO { serializeTxWithCpi c ms sg ix pid cpi with
      linkedCalleeProgs := linked, cpiReturnDataHandler := returns } = .ok () post)
    (fits : n < 2 ^ 64 := by decide) :
    ∃ count : n ≤ ms.length,
      let x := Query.inputs c ms sg ix pid (prefixIndex n count)
      h.eval x 0 = .ok () ∧
        ClosedAfter c (commitIx c ms sg post) pid (x.key h.target) (x.key h.dest) := by
  obtain ⟨count, enabled, accts⟩ := h.holds_of_entryNoClock safe bound dupErr bounds ok fits
  exact ⟨count, h.closed_of_model safe count enabled accts⟩

end VerifiedCpiHandler.VerifiedCloseHandler

namespace DslMultiWrite.VerifiedHandlerNEv

/-- As `VerifiedHandler.holds_of_ok`, for a handler with `k` writable accounts and an event. -/
theorem holds_of_ok {k n : Nat} (h : VerifiedHandlerNEv k (Fin n) len α β) (safe : h.toUpdateNEv.Safe)
    (bound : h.toUpdateNEv.Bounded) (dupErr : UInt64) (bounds : AgaveTxBounds c ms sg ix) {st post : SvmState}
    (same : st.mem = (serializeTx c ms sg ix pid).mem) (stack : st.stackSp = STACK_MEM_HI) (now : st.slot = c.slot)
    (run : h.entry getClockSlot dupErr ACC_MEM_LO st = .ok () post) (fits : n < 2 ^ 64 := by decide) :
    ∃ count : n ≤ ms.length,
      let x := Query.inputs c ms sg ix pid (prefixIndex n count)
      (h.model x c.slot).Enabled (fun _ _ => False) ⟨pid, ms, sg⟩ c.acctOrEmpty ∧
      ∀ k, (commitIx c ms sg post).accts k =
        if metaIsWritable ms k then some ((h.model x c.slot).apply c.acctOrEmpty k) else c.accts k := by
  obtain ⟨count, distinct⟩ := prefix_of_ok dupErr bounds same fits run
  obtain ⟨value, w, clock, rfl⟩ := fwd_getClockSlot_at_entry st stack
  have verified := h.toUpdateNEv.verifyAt safe bound distinct.slots (prefixIndex n count)
    (fun j => distinct.full _ j.isLt) st same st.slot (prog := h.entry getClockSlot dupErr ACC_MEM_LO) clock (by
      unfold VerifiedHandlerNEv.entry
      rw [CheckedDispatch.bind_ok (parsePrefixStrict_valid_mem n dupErr distinct.slots count (fun j =>
        distinct.full _ j.isLt) same)]
      rfl)
  have valid' := verified.valid
  rw [run, now] at valid'
  cases valid' with
  | ok enabled bytes => exact ⟨count, enabled, fun k => commitIx_of_encodes bytes k⟩

/-- `holds_of_ok` on the state of `EntryStep.ours`: pass it the `bounds` and `ok` of the step. -/
theorem holds_of_entry {k n : Nat} (h : VerifiedHandlerNEv k (Fin n) len α β) (safe : h.toUpdateNEv.Safe)
    (bound : h.toUpdateNEv.Bounded) (dupErr : UInt64) (bounds : AgaveTxBounds c ms sg ix)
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

end DslMultiWrite.VerifiedHandlerNEv

namespace DslEvent.VerifiedHandlerEv

/-- As `VerifiedHandler.holds_of_ok`, for a handler with an event. -/
theorem holds_of_ok {n : Nat} (h : VerifiedHandlerEv (Fin n) len α β) (safe : h.toUpdateEv.Safe)
    (bound : h.toUpdateEv.Bounded) (dupErr : UInt64) (bounds : AgaveTxBounds c ms sg ix) {st post : SvmState}
    (same : st.mem = (serializeTx c ms sg ix pid).mem) (stack : st.stackSp = STACK_MEM_HI) (now : st.slot = c.slot)
    (run : h.entry getClockSlot dupErr ACC_MEM_LO st = .ok () post) (fits : n < 2 ^ 64 := by decide) :
    ∃ count : n ≤ ms.length,
      let x := Query.inputs c ms sg ix pid (prefixIndex n count)
      (h.model x c.slot).Enabled (fun _ _ => False) ⟨pid, ms, sg⟩ c.acctOrEmpty ∧
      ∀ k, (commitIx c ms sg post).accts k =
        if metaIsWritable ms k then some ((h.model x c.slot).apply c.acctOrEmpty k) else c.accts k := by
  obtain ⟨count, distinct⟩ := prefix_of_ok dupErr bounds same fits run
  obtain ⟨value, w, clock, rfl⟩ := fwd_getClockSlot_at_entry st stack
  have verified := h.toUpdateEv.verifyAt safe bound distinct.slots (prefixIndex n count)
    (fun j => distinct.full _ j.isLt) st same st.slot (prog := h.entry getClockSlot dupErr ACC_MEM_LO) clock (by
      unfold VerifiedHandlerEv.entry
      rw [CheckedDispatch.bind_ok (parsePrefixStrict_valid_mem n dupErr distinct.slots count (fun j =>
        distinct.full _ j.isLt) same)]
      rfl)
  have valid' := verified.valid
  rw [run, now] at valid'
  cases valid' with
  | ok enabled bytes => exact ⟨count, enabled, fun k => commitIx_of_encodes bytes k⟩

/-- `holds_of_ok` on the state of `EntryStep.ours`: pass it the `bounds` and `ok` of the step. -/
theorem holds_of_entry {n : Nat} (h : VerifiedHandlerEv (Fin n) len α β) (safe : h.toUpdateEv.Safe)
    (bound : h.toUpdateEv.Bounded) (dupErr : UInt64) (bounds : AgaveTxBounds c ms sg ix)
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

end DslEvent.VerifiedHandlerEv

end LeanSVM.Verify
