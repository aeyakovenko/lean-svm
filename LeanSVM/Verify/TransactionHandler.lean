import LeanSVM.Verify.HandlerForm
import LeanSVM.Verify.TransactionStepCpi
import LeanSVM.Verify.TransactionTrailing

/-!
# One handler form (`lean-svm#188`)

`k` written accounts, accounts after the declared ones that are only read, the clock read before the checks, any one
step after the writes (`after`, such as a call), then a log line. An instruction runs in this order: the reads and
checks, then the writes, then `after`, then the log. So a call sees the new values. `Handler.ran` says what a
successful instruction did up to `after`, and hands over the states before and after it.
-/
set_option autoImplicit false

namespace LeanSVM.Verify
open LeanSVM LeanSVM.Verify ConstructiveChainAuto HandlerContract TxForward TxCommitFrame
open LeanSVM.Verify.Query LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.DslMultiWrite LeanSVM.Verify.CallRecord
open LeanSVM.Verify.DslBoundCpiExt LeanSVM.Verify.CpiInvokeAuto

namespace Handler

theorem getClockNow_of {s w : SvmState} {v : UInt64} (stack : s.stackSp = STACK_MEM_HI)
    (run : getClockSlot s = .ok v w) : getClockNow s = .ok ⟨v, s.unixTimestamp⟩ w := by
  have alloc : stackAlloc 40 s = .ok (STACK_MEM_HI - 40) { s with stackSp := STACK_MEM_HI - 40 } := by
    rw [DslBoundCpiExt.stackAlloc_ok_ext s 40 (by decide), stack]
  obtain ⟨t, call, -, -, -, -, time⟩ := (sysGetClock_spec (STACK_MEM_HI - 40)
    { s with stackSp := STACK_MEM_HI - 40 }).2 (by decide) (by decide) (by decide)
  have short : getClockSlot s = .ok (t.readU64 (STACK_MEM_HI - 40)) t := by
    unfold getClockSlot getClock
    rw [CheckedDispatch.bind_ok alloc, CheckedDispatch.bind_ok call]
    rfl
  have long : getClockNow s =
      .ok ⟨t.readU64 (STACK_MEM_HI - 40), t.readU64 (STACK_MEM_HI - 40 + 32)⟩ t := by
    unfold getClockNow getClock
    rw [CheckedDispatch.bind_ok alloc, CheckedDispatch.bind_ok call]
    rfl
  rw [short] at run
  cases run
  rw [long, time]

/-- Logs are not part of what an instruction leaves on the chain. -/
theorem commitIxAcctsGo_logs (all : List TxAccMeta) (specs : List SerializedAccSpec) (s : SvmState)
    (l : List String) (i : Nat) (ms : List TxAccMeta) (ss : List SerializedAccSpec)
    (acc : Pubkey → Option ChainAcct) :
    commitIxAcctsGo all specs { s with logs := l } i ms ss acc = commitIxAcctsGo all specs s i ms ss acc := by
  induction ms generalizing i ss acc with
  | nil => rfl
  | cons m rest ih =>
    cases ss with
    | nil => rfl
    | cons spec ss =>
      simp only [commitIxAcctsGo]
      exact ih _ _ _

/-- Writing words changes only the memory. -/
private theorem writeWords_only_mem (p : Ptr) (fs : Contract.Words) (s : SvmState) :
    Contract.writeWords p s fs = { s with mem := (Contract.writeWords p s fs).mem } := by
  induction fs generalizing s with
  | nil => rfl
  | cons f rest ih => exact ih (s.writeU64 (p + f.1) f.2)

private theorem writeWordsN_only_mem (s : SvmState) : ∀ (k : Nat) (ps : Fin k → Ptr) (fs : Fin k → Contract.Words),
    writeWordsN k ps fs s = { s with mem := (writeWordsN k ps fs s).mem }
  | 0, _, _ => rfl
  | k + 1, ps, fs => by
    dsimp only [writeWordsN]
    rw [writeWords_only_mem (ps 0) (fs 0) s]
    exact writeWordsN_only_mem _ k _ _

variable {c c' : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}

/-- A successful run of a timed handler on a transaction's input is one of `entry`, for the handler at the unix time
in the state. -/
theorem untimed_run {k n : Nat} {len : UInt64} {α β : Type} (h : ClockNow → Handler k (Fin n) len α β)
    {dupErr : UInt64} (bounds : AgaveTxBounds c ms sg ix) {st post : SvmState} {time : UInt64}
    (same : st.mem = (serializeTx c ms sg ix pid).mem) (stack : st.stackSp = STACK_MEM_HI)
    (at_ : st.unixTimestamp = time) (run : entryTimed h getClockNow dupErr ACC_MEM_LO st = .ok () post)
    (fits : n < 2 ^ 64 := by decide) :
    entry (fun slot => h ⟨slot, time⟩) getClockSlot dupErr ACC_MEM_LO st = .ok () post := by
  obtain ⟨count, distinct⟩ := StrictInput.Prefix.of_ok dupErr bounds same fits run
  have valid : ValidSerializedInput st ACC_MEM_LO distinct.slots.specs (UInt64.ofNat ix.size) := by
    have v := validSerializedInput_of_mem_eq same (serializeTx_valid_input_of_bounds c ms sg ix pid bounds)
    rwa [TxSlotBundle.specs]
  have full : ∀ j : Fin n, distinct.slots.nonDup (prefixIndex n count j) = true := fun j => distinct.full _ j.isLt
  obtain ⟨value, w, clock, -⟩ := fwd_getClockSlot_at_entry st stack
  unfold entryTimed at run
  unfold entry
  rw [withPrefixTrailing_run n dupErr _ distinct.slots valid count full] at run ⊢
  rw [CheckedDispatch.bind_ok (getClockNow_of stack clock.run), at_] at run
  rw [CheckedDispatch.bind_ok clock.run]
  exact run

/-- A successful instruction of a timed handler is one of `entry`, for the handler at the chain's unix time: `ran`,
    `ran_call` and the other theorems about `entry` apply to it. -/
theorem untimed {k n : Nat} {len : UInt64} {α β : Type} (h : ClockNow → Handler k (Fin n) len α β)
    {dupErr : UInt64} {calls : List CpiCall} (bounds : AgaveTxBounds c ms sg ix)
    (ran : RanCalling (entryTimed h getClockNow dupErr) c ms sg ix pid c' calls) (fits : n < 2 ^ 64 := by decide) :
    RanCalling (entry (fun slot => h ⟨slot, c.unixTimestamp⟩) getClockSlot dupErr) c ms sg ix pid c' calls := by
  obtain ⟨st, post, same, stack, now, time, none, caller, privileges, lens, rent, policy, unlinked, run, done,
    recorded⟩ := ran
  exact ⟨st, post, same, stack, now, time, none, caller, privileges, lens, rent, policy, unlinked,
    untimed_run h bounds same stack time run fits, done, recorded⟩

/-- A run of `h` after the accounts are parsed and the clock is read, from any stack position. `w` is the state in
which it starts: the accounts are as the transaction gave them. `before` and `done` are the states before and after
`after`. -/
theorem ran_parsed {k n : Nat} {len : UInt64} {α β : Type} (h : Handler k (Fin n) len α β)
    (safe : h.toUpdateN.Safe) (bound : h.toUpdateN.Bounded) (b : TxSlotBundle c ms sg ix pid ms.length)
    (count : n ≤ ms.length) (full : ∀ j : Fin n, b.nonDup (prefixIndex n count j) = true) {w post : SvmState}
    (frame : MemStackOr b.sPre w (fun _ => False))
    (run : h.run (pure c.slot) (trailingCursor b (prefixIndex n count) n) w = .ok () post) :
    let x := trailingInputs c ms sg ix pid (prefixIndex n count) n
    ∃ (v : α) (new : β) (before done : SvmState), len.toNat ≤ ix.size ∧ Saw x c ms sg ix pid ∧
      (∀ p ∈ h.specs, p.2.Sat x p.1) ∧ h.read.eval x = .ok v ∧ (h.compute v c.slot).eval = .ok new ∧
      (∀ i j, i ≠ j → x.key (h.targets i) ≠ x.key (h.targets j)) ∧
      (∀ i, Contract.Fits (x.acct (h.targets i)).data.size (h.fields i v c.slot new).words) ∧
      before = writeWordsN k (fun i => b.dataPtr (prefixIndex n count (h.targets i)))
        (fun i => (h.fields i v c.slot new).words) w ∧
      before = { w with mem := before.mem } ∧
      MemStackOr b.sPre before (dirtyData b (slotsListN k fun i => prefixIndex n count (h.targets i))) ∧
      Wrote c (commitIx c ms sg before) pid
        (List.ofFn fun i => (x.key (h.targets i), (h.fields i v c.slot new).words)) ∧
      h.after v c.slot new (trailingCursor b (prefixIndex n count) n) before = .ok () done ∧
      (∀ q, (commitIx c ms sg post).accts q = (commitIx c ms sg done).accts q) ∧ post.cpiCalls = done.cpiCalls ∧
      (∀ i, x.writable (h.targets i) = true) ∧ post.mem = done.mem := by
  let cursor : Query.Cursor (Fin n) := trailingCursor b (prefixIndex n count) n
  let x := trailingInputs c ms sg ix pid (prefixIndex n count) n
  have saw : Saw x c ms sg ix pid := by
    have s := Saw.of_inputs (c := c) (sg := sg) (ix := ix) (pid := pid) count
    exact ⟨s.keys, s.acct, s.writable, s.signer, s.data, s.program⟩
  unfold Handler.run at run
  obtain ⟨_, s1, enough, run⟩ := (LeanSVM.Verify.bind_ok_iff ..).mp run
  obtain ⟨check, same1⟩ := (require_ok_iff ..).mp enough
  rw [same1] at run
  have long : len.toNat ≤ ix.size := by
    have le := of_decide_eq_true check
    rw [ge_iff_le, UInt64.le_iff_toNat_le] at le
    exact b.ixSlice_len_toNat ▸ le
  have decodes := decodeTrailing (l := len.toNat) b (prefixIndex n count) full (t := w) frame long n count
  obtain ⟨v, s2, readRun, run⟩ := (LeanSVM.Verify.bind_ok_iff ..).mp run
  rw [h.toUpdateN.read.valid decodes (bound x long)] at readRun
  change Query.result w (h.toUpdateN.read.eval x) = .ok v s2 at readRun
  cases read : h.toUpdateN.read.eval x with
  | error e =>
    rw [read] at readRun
    cases readRun
  | ok a =>
    rw [read] at readRun
    cases readRun
    obtain ⟨slot, s3, pureRun, run⟩ := (LeanSVM.Verify.bind_ok_iff ..).mp run
    cases pureRun
    obtain ⟨new, s4, computeRun, run⟩ := (LeanSVM.Verify.bind_ok_iff ..).mp run
    rw [Scalar.valid] at computeRun
    cases computed : (h.compute v c.slot).eval with
    | error e =>
      rw [computed] at computeRun
      cases computeRun
    | ok made =>
      rw [computed] at computeRun
      cases computeRun
      have evaluated : h.toUpdateN.eval x c.slot =
          .ok (fun i => (h.fields i v c.slot new).words) :=
        (h.toUpdateN.eval_ok x c.slot _).mpr ⟨long, v, read, new, computed, rfl⟩
      obtain ⟨apart, each⟩ := safe x c.slot _ evaluated
      rw [emitTargets_valid] at run
      have stored := wordStoresN_ok_tail run
      let idx := fun i => prefixIndex n count (h.targets i)
      let before := writeWordsN k (fun i => b.dataPtr (idx i)) (fun i => (h.fields i v c.slot new).words) w
      change SolanaM.bind (h.after v c.slot new cursor) (fun _ => (h.event v c.slot new).emit)
        before = .ok () post at stored
      obtain ⟨_, done, stepped, logged⟩ := (LeanSVM.Verify.bind_ok_iff ..).mp stored
      have sameCalls := (KeepsAccounts.log64 _ _ _ _ _ _ _ _ logged).1
      have acct (i : Fin n) : b.acct (prefixIndex n count i) = x.acct i := rfl
      have nd : ∀ i, b.nonDup (idx i) = true := fun i => full _
      have keys : ∀ i j : Fin k, i ≠ j → b.key (idx i) ≠ b.key (idx j) := apart
      have fit : ∀ i, Contract.Fits (b.acct (idx i)).data.size (h.fields i v c.slot new).words :=
        fun i => (each i).2.2
      have meta_ := DslPostStage.writeWordsN_metaEq k (fun i => b.dataPtr (idx i))
        (fun i => (h.fields i v c.slot new).words) w
      have wrote := DslPostStage.writeWordsN_memStackOr (b := b) idx _ w nd fit
      have bytes := encode_wordsN (s := ⟨pid, ms, sg⟩) (b := b) (post := before) nd keys fit frame rfl
      have accts := fun q => commitIx_of_encodes bytes q
      have logs : ∃ l, post = { done with logs := l } := by
        cases logged
        exact ⟨_, rfl⟩
      have agree : ∀ q, (commitIx c ms sg post).accts q = (commitIx c ms sg done).accts q := by
        obtain ⟨l, rfl⟩ := logs
        exact fun q => congrFun (commitIxAcctsGo_logs ms (txAccSpecs c ms sg) done l 0 ms _ _) q
      obtain ⟨sat, _, inner⟩ := (guardedRead_eval_ok_iff _ _ _ _ x v).mp read
      refine ⟨v, new, before, done, long, saw, sat, inner, computed, apart, fit, rfl, writeWordsN_only_mem w _ _ _,
        ?_, ?_, stepped, agree, sameCalls, fun i => (each i).1, by
          obtain ⟨l, rfl⟩ := logs
          rfl⟩
      · have start : MemStackOr b.sPre w (dirtyData b []) := frame.weaken fun _ none => False.elim none
        exact DslPostStage.memStackOr_dirty_append start wrote
      · exact Wrote.of_many apart (fun i => saw.writable _ ▸ (each i).1)
          (fun i => saw.acct _ ▸ saw.program ▸ (each i).2.1) accts rfl rfl

/-- `ran` for a run from any state `st` that holds the serialized instruction, whatever its call handler does: `after`
starts with the call handler, the linked programs, the caller and its privileges of `st`. -/
theorem ran_from {k n : Nat} {len : UInt64} {α β : Type} (h : UInt64 → Handler k (Fin n) len α β)
    (safe : (h c.slot).toUpdateN.Safe) (bound : (h c.slot).toUpdateN.Bounded) {dupErr : UInt64} {st post : SvmState}
    (bounds : AgaveTxBounds c ms sg ix) (same : st.mem = (serializeTx c ms sg ix pid).mem)
    (stack : st.stackSp = STACK_MEM_HI) (now : st.slot = c.slot) (none : st.cpiCalls = [])
    (run : entry h getClockSlot dupErr ACC_MEM_LO st = .ok () post) (fits : n < 2 ^ 64 := by decide) :
    ∃ count : n ≤ ms.length,
      let x := trailingInputs c ms sg ix pid (prefixIndex n count) n
      ∃ (v : α) (new : β) (b : TxSlotBundle c ms sg ix pid ms.length) (before done : SvmState),
        len.toNat ≤ ix.size ∧ Saw x c ms sg ix pid ∧ (∀ p ∈ (h c.slot).specs, p.2.Sat x p.1) ∧
        (h c.slot).read.eval x = .ok v ∧ ((h c.slot).compute v c.slot).eval = .ok new ∧
        (∀ i j, i ≠ j → x.key ((h c.slot).targets i) ≠ x.key ((h c.slot).targets j)) ∧
        (∀ i, b.nonDup (prefixIndex n count i) = true ∧ b.key (prefixIndex n count i) = x.key i) ∧
        MemStackOr b.sPre before (dirtyData b (slotsListN k fun i => prefixIndex n count ((h c.slot).targets i))) ∧
        before.stackSp = STACK_MEM_HI - 40 ∧ before.slot = c.slot ∧ before.cpiCalls = [] ∧
        before.cpiHandler = st.cpiHandler ∧ before.linkedCalleeProgs = st.linkedCalleeProgs ∧
        before.callerProgramId = st.callerProgramId ∧ before.callerSlotPrivileges = st.callerSlotPrivileges ∧
        (∀ j : Fin ms.length, ((txAccSpecs c ms sg)[j.val]'((txAccSpecs_length c ms sg).symm ▸ j.isLt)).isDup = false →
          b.nonDup j = true ∧ b.acct j = c.acctOrEmpty (ms[j.val]).key) ∧
        Wrote c (commitIx c ms sg before) pid
          (List.ofFn fun i => (x.key ((h c.slot).targets i), ((h c.slot).fields i v c.slot new).words)) ∧
        (h c.slot).after v c.slot new (trailingCursor b (prefixIndex n count) n) before = .ok () done ∧
        (∀ q, (commitIx c ms sg post).accts q = (commitIx c ms sg done).accts q) ∧ post.cpiCalls = done.cpiCalls ∧
        (∀ i, x.writable ((h c.slot).targets i) = true) ∧
        before.callerSlots = st.callerSlots ∧ b = canonical bounds pid ∧
        ((ms.take n).map TxAccMeta.key).Nodup ∧ post.mem = done.mem ∧ before.sysvars = st.sysvars := by
  obtain ⟨count, distinct⟩ := StrictInput.Prefix.of_ok dupErr bounds same fits run
  have valid : ValidSerializedInput st ACC_MEM_LO distinct.slots.specs (UInt64.ofNat ix.size) := by
    have v := validSerializedInput_of_mem_eq same (serializeTx_valid_input_of_bounds c ms sg ix pid bounds)
    rwa [TxSlotBundle.specs]
  have full : ∀ j : Fin n, distinct.slots.nonDup (prefixIndex n count j) = true := fun j => distinct.full _ j.isLt
  obtain ⟨value, w, clock, rfl⟩ := fwd_getClockSlot_at_entry st stack
  have shape := getClockSlot_frame clock.run
  let b := distinct.slots
  let cursor : Query.Cursor (Fin n) := trailingCursor b (prefixIndex n count) n
  have route : entry h getClockSlot dupErr ACC_MEM_LO st = (h st.slot).run (pure st.slot) cursor w := by
    unfold entry
    rw [withPrefixTrailing_run n dupErr _ distinct.slots valid count full]
    exact CheckedDispatch.bind_ok clock.run
  rw [route] at run
  have frame : MemStackOr b.sPre w (fun _ => False) := fun a ha => (clock.mem a ha).trans (congrFun same a)
  rw [now] at run
  obtain ⟨v, new, before, done, long, saw, sat, read, computed, apart, -, -, only, memory, wrote, stepped, agree,
    made, writes_, sameMem⟩ :=
    ran_parsed (h c.slot) safe bound b count full frame run
  refine ⟨count, v, new, b, before, done, long, saw, sat, read, computed, apart, fun i => ⟨full i, rfl⟩, memory, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, wrote, stepped, agree, made, ?_, ?_, ?_, ?_⟩
  · rw [only, shape, stack]
  · rw [only, shape]
    exact now
  · rw [only, shape]
    exact none
  · rw [only, shape]
  · rw [only, shape]
  · rw [only, shape]
  · rw [only, shape]
  · intro j nodup
    exact ⟨by simp only [b, canonical, nodup, Bool.not_false], rfl⟩
  · exact writes_
  · rw [only, shape]
  · rfl
  · exact ⟨distinct.unique, sameMem, by rw [only, shape]; rfl⟩

/-- `ran`, saying also that `after` runs with the handler of the calls that the instruction started with. -/
theorem ran_with {k n : Nat} {len : UInt64} {α β : Type} (h : UInt64 → Handler k (Fin n) len α β)
    (safe : (h c.slot).toUpdateN.Safe) (bound : (h c.slot).toUpdateN.Bounded) {dupErr : UInt64}
    {calls : List CpiCall} {cpi : VerifyCpiHandler} (bounds : AgaveTxBounds c ms sg ix)
    (ran : RanWith cpi (entry h getClockSlot dupErr) c ms sg ix pid c' calls) (fits : n < 2 ^ 64 := by decide) :
    ∃ count : n ≤ ms.length,
      let x := trailingInputs c ms sg ix pid (prefixIndex n count) n
      ∃ (v : α) (new : β) (b : TxSlotBundle c ms sg ix pid ms.length) (before done : SvmState),
        Saw x c ms sg ix pid ∧ (∀ p ∈ (h c.slot).specs, p.2.Sat x p.1) ∧ (h c.slot).read.eval x = .ok v ∧
        ((h c.slot).compute v c.slot).eval = .ok new ∧
        (∀ i j, i ≠ j → x.key ((h c.slot).targets i) ≠ x.key ((h c.slot).targets j)) ∧
        (∀ i, b.nonDup (prefixIndex n count i) = true ∧ b.key (prefixIndex n count i) = x.key i) ∧
        MemStackOr b.sPre before (dirtyData b (slotsListN k fun i => prefixIndex n count ((h c.slot).targets i))) ∧
        before.stackSp = STACK_MEM_HI - 40 ∧ before.slot = c.slot ∧ before.cpiCalls = [] ∧
        CpiPolicyNested pid before.cpiHandler ∧ PinnedUnlinked before.linkedCalleeProgs ∧
        before.callerProgramId = pubkeyToBytes pid ∧ before.callerSlotPrivileges = b.sPre.callerSlotPrivileges ∧
        (∀ j : Fin ms.length, ((txAccSpecs c ms sg)[j.val]'((txAccSpecs_length c ms sg).symm ▸ j.isLt)).isDup = false →
          b.nonDup j = true ∧ b.acct j = c.acctOrEmpty (ms[j.val]).key) ∧
        Wrote c (commitIx c ms sg before) pid
          (List.ofFn fun i => (x.key ((h c.slot).targets i), ((h c.slot).fields i v c.slot new).words)) ∧
        (h c.slot).after v c.slot new (trailingCursor b (prefixIndex n count) n) before = .ok () done ∧
        (∀ q, c'.accts q = (commitIx c ms sg done).accts q) ∧ c'.slot = c.slot ∧ calls = done.cpiCalls ∧
        before.cpiHandler = cpi ∧ (∀ i, x.writable ((h c.slot).targets i) = true) ∧
        before.callerSlots = b.sPre.callerSlots ∧ b = canonical bounds pid ∧
        ((ms.take n).map TxAccMeta.key).Nodup ∧ before.sysvars = c.sysvars := by
  obtain ⟨st, post, own, same, stack, now, unix, none, caller, privileges, lens, rent, policy, unlinked, run, rfl,
    recorded⟩ := ran
  obtain ⟨count, v, new, b, before, done, -, saw, sat, read, computed, apart, at_, memory, low, slot, silent, handler,
    linked, by_, passed, slots, wrote, stepped, agree, made, writes_, held, is, unique, -, sys⟩ :=
    ran_from h safe bound bounds same stack now none run fits
  exact ⟨count, v, new, b, before, done, saw, sat, read, computed, apart, at_, memory, low, slot, silent,
    handler ▸ policy, linked ▸ unlinked, by_.trans caller, passed.trans privileges, slots, wrote, stepped, agree, rfl,
    recorded.symm.trans made, handler.trans own, writes_, held.trans (is ▸ lens), is, unique,
      sys.trans (by simp only [SvmState.sysvars, Chain.sysvars, now, unix, rent])⟩

/-- What one successful instruction did. `before` is the state in which `after` started: the writes are in its
memory and no call has been made. `done` is the state `after` left; only the log line follows. This is for proving
a new kind of `after`; authors of handlers use `ran_call`, or the theorem for their kind. -/
theorem ran {k n : Nat} {len : UInt64} {α β : Type} (h : UInt64 → Handler k (Fin n) len α β)
    (safe : (h c.slot).toUpdateN.Safe) (bound : (h c.slot).toUpdateN.Bounded) {dupErr : UInt64}
    {calls : List CpiCall} (bounds : AgaveTxBounds c ms sg ix)
    (ran : RanCalling (entry h getClockSlot dupErr) c ms sg ix pid c' calls) (fits : n < 2 ^ 64 := by decide) :
    ∃ count : n ≤ ms.length,
      let x := trailingInputs c ms sg ix pid (prefixIndex n count) n
      ∃ (v : α) (new : β) (b : TxSlotBundle c ms sg ix pid ms.length) (before done : SvmState),
        Saw x c ms sg ix pid ∧ (∀ p ∈ (h c.slot).specs, p.2.Sat x p.1) ∧ (h c.slot).read.eval x = .ok v ∧
        ((h c.slot).compute v c.slot).eval = .ok new ∧
        (∀ i j, i ≠ j → x.key ((h c.slot).targets i) ≠ x.key ((h c.slot).targets j)) ∧
        (∀ i, b.nonDup (prefixIndex n count i) = true ∧ b.key (prefixIndex n count i) = x.key i) ∧
        MemStackOr b.sPre before (dirtyData b (slotsListN k fun i => prefixIndex n count ((h c.slot).targets i))) ∧
        before.stackSp = STACK_MEM_HI - 40 ∧ before.slot = c.slot ∧ before.cpiCalls = [] ∧
        CpiPolicyNested pid before.cpiHandler ∧ PinnedUnlinked before.linkedCalleeProgs ∧
        before.callerProgramId = pubkeyToBytes pid ∧ before.callerSlotPrivileges = b.sPre.callerSlotPrivileges ∧
        (∀ j : Fin ms.length, ((txAccSpecs c ms sg)[j.val]'((txAccSpecs_length c ms sg).symm ▸ j.isLt)).isDup = false →
          b.nonDup j = true ∧ b.acct j = c.acctOrEmpty (ms[j.val]).key) ∧
        Wrote c (commitIx c ms sg before) pid
          (List.ofFn fun i => (x.key ((h c.slot).targets i), ((h c.slot).fields i v c.slot new).words)) ∧
        (h c.slot).after v c.slot new (trailingCursor b (prefixIndex n count) n) before = .ok () done ∧
        (∀ q, c'.accts q = (commitIx c ms sg done).accts q) ∧ c'.slot = c.slot ∧ calls = done.cpiCalls  := by
  obtain ⟨st, post, rest⟩ := ran
  obtain ⟨count, v, new, b, before, done, saw, sat, read, computed, apart, at_, memory, low, now, silent, policy,
    unlinked, caller, privileges, slots, wrote, stepped, agree, slotKept, made, _⟩ :=
    ran_with h safe bound bounds ⟨st, post, rfl, rest⟩ fits
  exact ⟨count, v, new, b, before, done, saw, sat, read, computed, apart, at_, memory, low, now, silent, policy,
    unlinked, caller, privileges, slots, wrote, stepped, agree, slotKept, made⟩

/-- What a successful instruction of a handler that makes no call did: `after` does nothing. -/
theorem ran_no_call {k n : Nat} {len : UInt64} {α β : Type} (h : UInt64 → Handler k (Fin n) len α β)
    (safe : (h c.slot).toUpdateN.Safe) (bound : (h c.slot).toUpdateN.Bounded) {dupErr : UInt64}
    (quiet : ∀ v new p, (h c.slot).after v c.slot new p = Pure.pure ()) {st post : SvmState}
    (bounds : AgaveTxBounds c ms sg ix) (same : st.mem = (serializeTx c ms sg ix pid).mem)
    (stack : st.stackSp = STACK_MEM_HI) (now : st.slot = c.slot) (none : st.cpiCalls = [])
    (run : entry h getClockSlot dupErr ACC_MEM_LO st = .ok () post) (fits : n < 2 ^ 64 := by decide) :
    ∃ count : n ≤ ms.length,
      let x := trailingInputs c ms sg ix pid (prefixIndex n count) n
      ∃ (v : α) (new : β), len.toNat ≤ ix.size ∧ Saw x c ms sg ix pid ∧ (∀ p ∈ (h c.slot).specs, p.2.Sat x p.1) ∧
        (h c.slot).read.eval x = .ok v ∧ ((h c.slot).compute v c.slot).eval = .ok new ∧ post.cpiCalls = [] ∧
        Wrote c (commitIx c ms sg post) pid
          (List.ofFn fun i => (x.key ((h c.slot).targets i), ((h c.slot).fields i v c.slot new).words)) := by
  obtain ⟨count, v, new, b, before, done, long, saw, sat, read, computed, _, _, _, _, _, silent, _, _, _, _, _, wrote,
    stepped, agree, made, -⟩ := ran_from h safe bound bounds same stack now none run fits
  rw [quiet] at stepped
  cases stepped
  refine ⟨count, v, new, long, saw, sat, read, computed, made.trans silent, wrote.owned,
    fun p listed a get => (agree _).trans (wrote.written p listed a get),
    fun q a get out => (agree _).trans (wrote.kept q a get out), fun q out => ?_, rfl, rfl⟩
  refine Eq.trans ?_ (wrote.others q out)
  unfold Chain.acctOrEmpty
  rw [agree q]

/-! ### `after` is one declared call -/

/-- The sizes of a call's instruction and account list fit what it reserves on the stack. -/
structure WellSized {ι α β : Type} (spec : BoundCpiSpecExt ι α β) : Prop where
  ixAligned : ((spec.ixReserve + 7) &&& 0xfffffffffffffff8) = spec.ixReserve
  ixFits : ∀ a slot b, (spec.data a slot b).byteLen ≤ spec.ixReserve.toNat
  aligned : ((spec.reserve + 7) &&& 0xfffffffffffffff8) = spec.reserve
  sized : ∀ a slot b, 40 + 72 * (spec.entries a slot b).list.length ≤ spec.reserve.toNat
  room : ∀ a slot b, STACK_MEM_LO.toNat + spec.ixReserve.toNat +
    (PdaSpecN.optReserve (spec.signer a slot b)).toNat + spec.reserve.toNat ≤ (STACK_MEM_HI - 40).toNat
  /-- A call that passes accounts on has room for as many as it allows. -/
  passedFits : ∀ max, spec.passed = some max → ∀ a slot b,
    40 + 72 * ((spec.entries a slot b).list.length + max) ≤ spec.reserve.toNat := by intro _ h; cases h

/-- A call declared with `BoundCpiSpecExt.call` has the sizes it needs. -/
theorem call_sized {ι α β : Type} {target : TargetKey ι} {progSlot : ι} {data : α → UInt64 → β → IxBytes}
    {entries : α → UInt64 → β → BoundEntries ι} {signer : α → UInt64 → β → Option (PdaSpecN ι)} {err : UInt64}
    {passed : Option Nat} {sizes : CallSizes data entries passed} :
    WellSized (.call target progSlot data entries signer err passed sizes) where
  ixAligned := sizes.ixAligned
  ixFits := sizes.ixFits
  aligned := sizes.aligned
  sized a slot b := Nat.le_trans (by dsimp only [BoundCpiSpecExt.call]; omega) (sizes.fits a slot b)
  room a slot b := by
    have room := sizes.room
    have signed : (PdaSpecN.optReserve (signer a slot b)).toNat ≤ 160 := by
      cases signer a slot b with
      | none => exact Nat.zero_le _
      | some pda =>
        simp only [PdaSpecN.optReserve, PdaSpecN.reserve]
        split <;> decide
    change STACK_MEM_LO.toNat + sizes.ixReserve.toNat + (PdaSpecN.optReserve (signer a slot b)).toNat +
      sizes.reserve.toNat ≤ _
    omega
  passedFits max some a slot b := by
    have fits := sizes.fits a slot b
    change passed = _ at some
    subst some
    exact fits

/-- A call reads only the declared accounts, so the accounts after them make no difference to it. -/
theorem invoke_trailing {ι : Type} (target : TargetKey ι) (reserve ixReserve : UInt64) (program : AccountView)
    (data : IxBytes) (entries : BoundEntries ι) (signer : Option (CallSigner ι)) (p : Query.Cursor ι)
    (rest : Query.Trailing) (err : UInt64) :
    invokeBoundExt target reserve ixReserve program data entries signer { p with rest := rest } err =
      invokeBoundExt target reserve ixReserve program data entries signer p err := by
  unfold invokeBoundExt
  have body : ∀ (ixBuf ixLen : UInt64) (groups count : Ptr) (q : Query.Cursor ι),
      (stackAlloc reserve >>= fun buf =>
        let infos := buf + entries.infosOff
        entries.emitInfos q infos (entries.emitMetas q (buf + 40) (
          CPI.writeInstruction buf (AccountView.keyPtr program) (buf + 40) entries.num ixBuf ixLen >>= fun _ =>
          sysInvokeSignedC buf infos entries.num groups count >>= fun rc =>
          SolanaM.require (rc == 0) rc))) =
      invokeSigned reserve program ⟨ixBuf, ixLen⟩ (toMetaEntries q entries.list) (toAccountViews q entries.list)
        groups count := fun ixBuf ixLen groups count q => invokeBody_eq_invokeSigned _ _ _ _ _ _ _ _
  simp only [body]
  rfl

/-- What a call with `passed := some max` asks of the instruction: at most `max` accounts after the handler's, and
never more than `maxPassed`, and none of them repeats an earlier account of the instruction. A call without `passed`
asks nothing. -/
def PassedFits {ι α β : Type} (x : Query.Inputs ι) (spec : BoundCpiSpecExt ι α β) : Prop :=
  ∀ max, spec.passed = some max → x.rest.length ≤ min max maxPassed ∧ ∀ e ∈ x.rest, e.dup = false

/-- The accounts and flags that a call of `spec` names: the declared ones, and if `spec` passes accounts on, every
account after the handler's, read-only and not a signer. -/
def calledWith {ι α β : Type} (x : Query.Inputs ι) (spec : BoundCpiSpecExt ι α β) (v : α) (slot : UInt64) (new : β) :
    List (Pubkey × Bool × Bool) :=
  match spec.passed with
  | none => (spec.entries v slot new).list.map fun e => (x.key e.1, e.2)
  | some _ => (spec.entries v slot new).list.map (fun e => (x.key e.1, e.2)) ++
      x.rest.map fun e => (e.key, false, false)

/-- The calls a run made: none, or the declared one with these accounts and data. -/
def Called {ι α β : Type} (x : Query.Inputs ι) (spec : Option (BoundCpiSpecExt ι α β)) (v : α) (slot : UInt64)
    (new : β) (calls : List CpiCall) : Prop :=
  match spec with
  | none => calls = []
  | some spec => ∃ made, calls = [made] ∧
      made.Is (x.key spec.progSlot) (calledWith x spec v slot new) (spec.data v slot new).toBytes

/-- The keys the call was passed writable. -/
def passedTo {ι α β : Type} (x : Query.Inputs ι) (spec : Option (BoundCpiSpecExt ι α β)) (v : α) (slot : UInt64)
    (new : β) : List Pubkey :=
  match spec with
  | none => []
  | some spec => ((spec.entries v slot new).list.filter fun e => e.2.1).map fun e => x.key e.1

/-- A call that passes accounts on ran only with at most as many further accounts as it allows. -/
private theorem passed_count {ι : Type} {target : TargetKey ι} {reserve ixReserve : UInt64} {program : AccountView}
    {data : IxBytes} {entries : BoundEntries ι} {signer : Option (CallSigner ι)} {p : Query.Cursor ι} {max : Nat}
    {err : UInt64} {mid post : SvmState}
    (run : invokeBoundPassed target reserve ixReserve program data entries signer p max err mid = .ok () post) :
    p.rest.count.toNat ≤ min max maxPassed := by
  unfold invokeBoundPassed at run
  obtain ⟨⟨⟩, _, pin, run1⟩ := (bind_ok_iff ..).mp run
  rw [((requireProgTarget_ok_iff ..).mp pin).1] at run1
  obtain ⟨⟨⟩, _, counted, -⟩ := (bind_ok_iff ..).mp run1
  have bound := UInt64.le_iff_toNat_le.mp (of_decide_eq_true ((require_ok_iff ..).mp counted).1)
  rw [UInt64.toNat_ofNat'] at bound
  exact Nat.le_trans bound (Nat.mod_le _ _)

/-- The call that `after` made, and the accounts it did not change: for any signer, from any stack position. -/
theorem called_from {k n : Nat} {α β : Type} (spec : BoundCpiSpecExt (Fin n) α β)
    (ixAligned : ((spec.ixReserve + 7) &&& 0xfffffffffffffff8) = spec.ixReserve)
    (aligned : ((spec.reserve + 7) &&& 0xfffffffffffffff8) = spec.reserve)
    {v : α} {new : β} (ixFits : (spec.data v c.slot new).byteLen ≤ spec.ixReserve.toNat)
    (sized : 40 + 72 * (spec.entries v c.slot new).list.length ≤ spec.reserve.toNat)
    (passedFits : ∀ max, spec.passed = some max →
      40 + 72 * ((spec.entries v c.slot new).list.length + max) ≤ spec.reserve.toNat)
    {signer : Option (CallSigner (Fin n))} (b : TxSlotBundle c ms sg ix pid ms.length) (count : n ≤ ms.length)
    (full : ∀ j : Fin n, b.nonDup (prefixIndex n count j) = true) {before done : SvmState}
    {targets : Fin k → Fin ms.length} {writes : List (Pubkey × Contract.Words)}
    (room : STACK_MEM_LO.toNat + spec.ixReserve.toNat + (CallSigner.optReserve signer).toNat + spec.reserve.toNat ≤
      before.stackSp.toNat ∧ before.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (memory : MemStackOr b.sPre before (dirtyData b (slotsListN k targets))) (bounds : AgaveTxBounds c ms sg ix)
    (wrote : Wrote c (commitIx c ms sg before) pid writes) (silent : before.cpiCalls = [])
    (agree : ∀ q, c'.accts q = (commitIx c ms sg done).accts q) (slotKept : c'.slot = c.slot)
    (stepped : (match spec.passed with
      | none => invokeBoundExt spec.target spec.reserve spec.ixReserve
          ((Query.slotCursor b (prefixIndex n count)).slot spec.progSlot) (spec.data v c.slot new)
          (spec.entries v c.slot new) signer (trailingCursor b (prefixIndex n count) n) spec.err
      | some max => invokeBoundPassed spec.target spec.reserve spec.ixReserve
          ((Query.slotCursor b (prefixIndex n count)).slot spec.progSlot) (spec.data v c.slot new)
          (spec.entries v c.slot new) signer (trailingCursor b (prefixIndex n count) n) max spec.err) before =
        .ok () done) :
    let x := trailingInputs c ms sg ix pid (prefixIndex n count) n
    Called x (some spec) v c.slot new done.cpiCalls ∧
      WroteBut c c' pid writes (passedTo x (some spec) v c.slot new) ∧
      (∀ key, spec.target = .const key → x.key spec.progSlot = key) ∧ PassedFits x spec := by
  have held (key : Pubkey) (fixed : spec.target = .const key)
      (same : accKey before (b.slotPtr (prefixIndex n count spec.progSlot).val) =
        spec.target.read before (trailingCursor b (prefixIndex n count) n)) :
      (trailingInputs c ms sg ix pid (prefixIndex n count) n).key spec.progSlot = key := by
    rw [fixed] at same
    exact ((b.slot_hdr_info_of_unchanged (full spec.progSlot)
      (b.hdr_unchanged_of_inDirtyDataSlots memory (full spec.progSlot))).1.symm.trans same :)
  have above : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  cases passing : spec.passed with
  | none =>
    simp only [passing] at stepped
    replace stepped := (congrFun (invoke_trailing spec.target spec.reserve spec.ixReserve _ (spec.data v c.slot new)
      (spec.entries v c.slot new) signer (Query.slotCursor b (prefixIndex n count))
      ⟨b.slotPtr n, UInt64.ofNat (ms.length - n)⟩ spec.err) before).symm.trans stepped
    have declared : ∀ key, spec.target = .const key →
        (trailingInputs c ms sg ix pid (prefixIndex n count) n).key spec.progSlot = key := fun key fixed => by
      obtain ⟨⟨⟩, after, check, -⟩ := (bind_ok_iff ..).mp stepped
      exact held key fixed ((requireProgTarget_ok_iff ..).mp check).2
    obtain ⟨call, grown, is⟩ := call_of_invoke full ixAligned ixFits aligned sized room memory stepped
    refine ⟨⟨call, by simp only [grown, silent, List.nil_append], by simp only [calledWith, passing]; exact is⟩,
      WroteBut.of_agree wrote (fun q free => ?_) slotKept, declared,
      fun _ passes => nomatch passing.symm.trans passes⟩
    refine (agree q).trans (commitIx_agree bounds (fun j hj key nodup y lo hi => ?_) (fun j hj key nodup => ?_))
    · have passed : ∀ e ∈ (spec.entries v c.slot new).list, e.2.1 = true → b.key (prefixIndex n count e.1) ≠ q :=
        fun e listed writable same =>
          free (List.mem_map.mpr ⟨e, List.mem_filter.mpr ⟨listed, writable⟩, same⟩)
      exact slot_kept full ixAligned ixFits aligned sized room memory stepped passed hj key nodup bounds y lo hi
    · exact (len_after_writes b memory hj nodup).trans (by rw [key])
  | some max =>
    simp only [passing] at stepped
    have lenOk : ms.length < 2 ^ 64 := by
      have := bounds.1
      omega
    obtain ⟨keyEq, dups, call, w, u, low, kept, wire, signed, step, infosHi, -, sent, -⟩ :=
      PassedCall.invokeBoundPassed_tables (dirty := slotsListN k targets) full lenOk ixAligned ixFits aligned
        (passedFits max passing) room memory stepped
    have declared : ∀ key, spec.target = .const key →
        (trailingInputs c ms sg ix pid (prefixIndex n count) n).key spec.progSlot = key :=
      fun key fixed => held key fixed keyEq
    have top : w.stackSp.toNat ≤ STACK_MEM_HI.toNat := Nat.le_trans low room.2
    have framed : MemStackOr b.sPre w (dirtyData b (slotsListN k targets)) := fun y outside =>
      (kept y (Nat.le_trans room.2 (Nat.le_of_not_lt fun small => outside (Or.inl small)))).trans (memory y outside)
    have wider := PassedCall.every_frame framed
    have nd := PassedCall.every_all (entries := spec.entries v c.slot new) full dups
    have named (e) (listed : e ∈ PassedCall.allEntries (prefixIndex n count) n (spec.entries v c.slot new)) :
        accKey w (b.slotPtr e.1.val) = b.key e.1 ∧ ACC_MEM_LO.toNat ≤ (b.slotPtr e.1.val).toNat ∧
          (b.slotPtr e.1.val).toNat + 88 < 2 ^ 64 := by
      have facts := (PassedCall.every b).slot_hdr_info_of_unchanged (nd e listed)
        ((PassedCall.every b).hdr_unchanged_of_inDirtyDataSlots wider (nd e listed))
      refine ⟨facts.1, facts.2.2.2.1, ?_⟩
      have := facts.2.2.2.2
      exact Nat.lt_of_le_of_lt (Nat.le_add_right _ _) this
    have program : accKey w (b.slotPtr (prefixIndex n count spec.progSlot).val) =
          b.key (prefixIndex n count spec.progSlot) ∧
        ACC_MEM_LO.toNat ≤ (b.slotPtr (prefixIndex n count spec.progSlot).val).toNat ∧
        (b.slotPtr (prefixIndex n count spec.progSlot).val).toNat + 88 < 2 ^ 64 := by
      have facts := b.slot_hdr_info_of_unchanged (full spec.progSlot)
        (b.hdr_unchanged_of_inDirtyDataSlots framed (full spec.progSlot))
      exact ⟨facts.1, facts.2.2.2.1, Nat.lt_of_le_of_lt (Nat.le_add_right _ _) facts.2.2.2.2⟩
    have keyAt : (AccountView.keyPtr (b.slotPtr (prefixIndex n count spec.progSlot).val)).toNat =
        (b.slotPtr (prefixIndex n count spec.progSlot).val).toNat + 8 := keyPtr_toNat_of_lt (by omega)
    obtain ⟨made, sentTo, is, -⟩ := recorded_of_step wire step sent (by
        have := program.2
        change w.stackSp.toNat ≤ (AccountView.keyPtr (b.slotPtr (prefixIndex n count spec.progSlot).val)).toNat ∧
          (AccountView.keyPtr (b.slotPtr (prefixIndex n count spec.progSlot).val)).toNat + 32 ≤ 2 ^ 64
        omega) (fun a member => by
        obtain ⟨e, listed, rfl⟩ := List.mem_map.mp member
        have := named e listed
        change w.stackSp.toNat ≤ (b.slotPtr e.1.val).toNat ∧ (b.slotPtr e.1.val).toNat + 40 ≤ 2 ^ 64
        omega)
    obtain ⟨one, grown⟩ := PassedCall.one_invokeBoundPassed _ _ _ _ _ _ _ _ _ _ _ _ _ stepped
    obtain ⟨-, single⟩ := List.append_inj' (grown.symm.trans sentTo) rfl
    have recorded : done.cpiCalls = [made] := by rw [grown, silent, List.nil_append, single]
    have listed : ((PassedCall.allEntries (prefixIndex n count) n (spec.entries v c.slot new)).map fun e =>
          (b.slotPtr e.1.val, (if e.2.1 then 1 else 0 : UInt8), (if e.2.2 then 1 else 0 : UInt8))).map
          (fun e => (accKey w e.1, e.2.1 != 0, e.2.2 != 0)) =
        calledWith (trailingInputs c ms sg ix pid (prefixIndex n count) n) spec v c.slot new := by
      have flag (f : Bool) : ((if f then 1 else 0 : UInt8) != 0) = f := by cases f <;> rfl
      have rest : (trailingInputs c ms sg ix pid (prefixIndex n count) n).rest =
          (PassedCall.tail ms n).map (trailingEntry c ms sg) := rfl
      rw [List.map_map]
      simp only [calledWith, passing, rest, PassedCall.allEntries, List.map_append, List.map_map]
      refine congr (congrArg _ (List.map_congr_left fun d member => ?_)) (List.map_congr_left fun j member => ?_)
      · have at_ := (named (prefixIndex n count d.1, d.2) (List.mem_append_left _
          (List.mem_map.mpr ⟨d, member, rfl⟩))).1
        simp only [Function.comp_apply, flag, at_]
        rfl
      · have at_ := (named (j, false, false) (List.mem_append_right _
          (List.mem_map.mpr ⟨j, member, rfl⟩))).1
        simp only [Function.comp_apply, flag, at_]
        rfl
    rw [listed, program.1] at is
    have fits : PassedFits (trailingInputs c ms sg ix pid (prefixIndex n count) n) spec := by
      intro max' passes
      obtain rfl : max = max' := Option.some.inj (passing.symm.trans passes)
      have few := passed_count stepped
      have small : (trailingCursor b (prefixIndex n count) n).rest.count.toNat = ms.length - n := by
        change (UInt64.ofNat (ms.length - n)).toNat = ms.length - n
        rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
      refine ⟨?_, fun e member => ?_⟩
      · change ((PassedCall.tail ms n).map (trailingEntry c ms sg)).length ≤ _
        rw [List.length_map]
        rw [small] at few
        exact Nat.le_trans (Nat.le_of_eq (by simp [PassedCall.tail])) few
      · obtain ⟨j, listed_, rfl⟩ := List.mem_map.mp member
        exact dups j listed_
    refine ⟨⟨made, recorded, is⟩, WroteBut.of_agree wrote (fun q free => ?_) slotKept, declared, fits⟩
    refine (agree q).trans (commitIx_agree bounds (fun j hj key nodup y lo hi => ?_) (fun j hj key nodup => ?_))
    · have mine : ACC_MEM_LO.toNat ≤ (accPtr ACC_MEM_LO (txAccSpecs c ms sg) j).toNat :=
        (serializeTx_slot_info c ms sg ix pid bounds hj nodup).1
      refine (slot_kept_of_tables (b := PassedCall.every b) wire signed nd wider top
        (Nat.le_trans infosHi room.2) (k := q)
        (fun e member writable same => ?_) hj key nodup bounds y lo hi).trans (kept y (by omega))
      rcases List.mem_append.mp member with first | later
      · obtain ⟨d, inList, rfl⟩ := List.mem_map.mp first
        exact free (List.mem_map.mpr ⟨d, List.mem_filter.mpr ⟨inList, writable⟩, same⟩)
      · obtain ⟨i, -, rfl⟩ := List.mem_map.mp later
        cases writable
    · exact (len_after_writes b memory hj nodup).trans (by rw [key])

/-- A handler whose `after` is `spec`, made only when `when` holds: the call, the writes on every account that
was not passed writable to it, and, for a fixed `spec.target`, that the program account passed is that one. -/
theorem ran_call {k n : Nat} {len : UInt64} {α β : Type} (h : UInt64 → Handler k (Fin n) len α β)
    (safe : (h c.slot).toUpdateN.Safe) (bound : (h c.slot).toUpdateN.Bounded)
    {spec : BoundCpiSpecExt (Fin n) α β} {when_ : α → UInt64 → β → Bool} (sized : WellSized spec)
    (declared : ∀ a slot new p,
      (h c.slot).after a slot new p = if when_ a slot new then spec.toAfter a slot new p else Pure.pure ())
    {dupErr : UInt64} {calls : List CpiCall} (bounds : AgaveTxBounds c ms sg ix)
    (success : RanCalling (entry h getClockSlot dupErr) c ms sg ix pid c' calls) (fits : n < 2 ^ 64 := by decide) :
    ∃ count : n ≤ ms.length,
      let x := trailingInputs c ms sg ix pid (prefixIndex n count) n
      ∃ (v : α) (new : β), Saw x c ms sg ix pid ∧ (∀ p ∈ (h c.slot).specs, p.2.Sat x p.1) ∧
        (h c.slot).read.eval x = .ok v ∧ ((h c.slot).compute v c.slot).eval = .ok new ∧
        (∀ i j, i ≠ j → x.key ((h c.slot).targets i) ≠ x.key ((h c.slot).targets j)) ∧
        Called x (if when_ v c.slot new then some spec else none) v c.slot new calls ∧
        WroteBut c c' pid
          (List.ofFn fun i => (x.key ((h c.slot).targets i), ((h c.slot).fields i v c.slot new).words))
          (passedTo x (if when_ v c.slot new then some spec else none) v c.slot new) ∧
        (when_ v c.slot new = true → ∀ key, spec.target = .const key → x.key spec.progSlot = key) ∧
        (when_ v c.slot new = true → PassedFits x spec) := by
  obtain ⟨count, v, new, b, before, done, saw, sat, read, computed, apart, at_, memory, low, _, silent, _, _,
    _, _, slots, wrote, stepped, agree, slotKept, made⟩ := Handler.ran h safe bound bounds success fits
  refine ⟨count, v, new, saw, sat, read, computed, apart, ?_⟩
  rw [declared] at stepped
  split at stepped
  · next yes =>
    simp only [yes, ↓reduceIte]
    rw [made]
    obtain ⟨called, others, declared, further⟩ := called_from spec sized.ixAligned sized.aligned
      (sized.ixFits v c.slot new)
      (sized.sized v c.slot new) (fun max is => sized.passedFits max is v c.slot new) b count (fun i => (at_ i).1)
      (by
        rw [low, CallSigner.optReserve_ofSeeds]
        exact ⟨sized.room v c.slot new, by decide⟩) memory bounds wrote silent agree slotKept stepped
    exact ⟨called, others, fun _ => declared, fun _ => further⟩
  · next no =>
    cases stepped
    have off : when_ v c.slot new = false := by simpa using no
    simp only [off, Bool.false_eq_true, ↓reduceIte, Called, passedTo]
    exact ⟨by rw [made, silent], WroteBut.of_agree wrote (fun q _ => agree q) slotKept, fun yes => (nomatch yes),
      fun yes => (nomatch yes)⟩

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.Handler."

end Handler
end LeanSVM.Verify
