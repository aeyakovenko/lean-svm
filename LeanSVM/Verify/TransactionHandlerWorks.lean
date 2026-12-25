import LeanSVM.Verify.EndAcceptedHandler
import LeanSVM.Verify.TransactionHandlerTransfer
import LeanSVM.Verify.DslSplForwardCall
import LeanSVM.Verify.TransactionKept

/-!
# When a `Handler` instruction succeeds (`lean-svm#188`, `#206`)

`Handler.works`: with the declared accounts, the specs, `read` and `compute` satisfied, and `after` succeeding in
the state with the writes (`AtCall`), the instruction is a step of the transaction model, and its effect is that of
`after` from that state.

`cpi`, `linked` and `returns` say how the called programs behave, with the generality of `EntryStep.ours`: any `cpi`
with `CpiPolicyNested`. The theorems hold for each such behaviour for which their premises hold.

The entry point is asked to run the handler on this instruction only (`entryIs`, in the state `start`), so a program
with several instructions is covered: `dispatchRows_run` gives it for the row that the first data byte selects, and a
program with one handler has it by `rfl`. What the instruction did follows from `Handler.ran` or `Handler.ran_call`,
applied to the `RanCalling` that `works` returns.

Two corollaries: `Handler.works_no_call` for an `after` that does nothing, and `Handler.works_transfer` for a declared
transfer, where `SplTransferFacts` on the accounts as they were replace the premise about `after`. For a call into
another program `Handler.works_of_call_step` is a building block: its premise is the success of the whole call step.
-/
set_option autoImplicit false

namespace LeanSVM.Verify
open LeanSVM LeanSVM.Verify ConstructiveChainAuto HandlerContract TxForward TxCommitFrame
open LeanSVM.Verify.Query LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.VerifiedCpiHandler
open LeanSVM.Verify.CallRecord LeanSVM.Verify.DslMultiWrite LeanSVM.Verify.DslSplForward LeanSVM.Verify.Token2022Cpi
open LeanSVM.Verify.DslBoundCpiExt

namespace Handler

variable {c c' : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}

theorem wordStores_run (p : Ptr) (fs : Contract.Words) (done : SolanaM Unit) (s : SvmState) :
    wordStores p fs done s = done (Contract.writeWords p s fs) := by
  induction fs generalizing s with
  | nil => rfl
  | cons f rest ih => exact ih (s.writeU64 (p + f.1) f.2)

theorem wordStoresN_run (done : SolanaM Unit) (s : SvmState) :
    ∀ (k : Nat) (ps : Fin k → Ptr) (fs : Fin k → Contract.Words),
      wordStoresN k ps fs done s = done (writeWordsN k ps fs s)
  | 0, _, _ => rfl
  | k + 1, ps, fs => by
    dsimp only [wordStoresN, writeWordsN]
    rw [wordStores_run]
    exact wordStoresN_run done _ k _ _

theorem writeWords_mem_only (p : Ptr) (fs : Contract.Words) (s : SvmState) :
    Contract.writeWords p s fs = { s with mem := (Contract.writeWords p s fs).mem } := by
  induction fs generalizing s with
  | nil => rfl
  | cons f rest ih => exact ih (s.writeU64 (p + f.1) f.2)

theorem writeWordsN_mem_only (s : SvmState) : ∀ (k : Nat) (ps : Fin k → Ptr) (fs : Fin k → Contract.Words),
    writeWordsN k ps fs s = { s with mem := (writeWordsN k ps fs s).mem }
  | 0, _, _ => rfl
  | k + 1, ps, fs => by
    dsimp only [writeWordsN]
    rw [writeWords_mem_only (ps 0) (fs 0) s]
    exact writeWordsN_mem_only _ k _ _

/-- What a callee leaves as return data. -/
abbrev ReturnData := (UInt64 → UInt8) → CpiInvocation → Option (List UInt8 × List UInt8)

/-- The state in which `works` runs the program, as in `EntryStep.ours`: the serialized transaction, with `cpi` for
what called programs do, `linked` for the callees that are linked and `returns` for their return data. -/
def start (c : Chain) (ms : List TxAccMeta) (sg : List Pubkey) (ix : ByteArray) (pid : Pubkey)
    (cpi : VerifyCpiHandler) (linked : List (List UInt8)) (returns : ReturnData) : SvmState :=
  { serializeTxWithCpi c ms sg ix pid cpi with linkedCalleeProgs := linked, cpiReturnDataHandler := returns }

/-- A program declared with `entryTimed` runs, in a transaction on `c`, as `entry` of its handler at the unix time of
`c`. With this as `entryIs`, `works` and its corollaries hold for it. -/
theorem entryTimed_start {k n : Nat} {len : UInt64} {α β : Type} (h : ClockNow → Handler k (Fin n) len α β)
    (dupErr : UInt64) (cpi : VerifyCpiHandler) (linked : List (List UInt8)) (returns : ReturnData)
    (bounds : AgaveTxBounds c ms sg ix) (count : n ≤ ms.length)
    (unique : ((ms.take n).map TxAccMeta.key).Nodup) :
    entryTimed h getClockNow dupErr ACC_MEM_LO (start c ms sg ix pid cpi linked returns) =
      entry (fun slot => h ⟨slot, c.unixTimestamp⟩) getClockSlot dupErr ACC_MEM_LO
        (start c ms sg ix pid cpi linked returns) := by
  let b : TxSlotBundle c ms sg ix pid ms.length := canonical bounds pid
  have S : StrictInput.Prefix n c ms sg ix pid := ⟨bounds, unique⟩
  have full : ∀ j : Fin n, b.nonDup (prefixIndex n count j) = true := fun j => S.full _ j.isLt
  let st : SvmState := start c ms sg ix pid cpi linked returns
  have same : st.mem = b.sPre.mem := rfl
  have stack : st.stackSp = STACK_MEM_HI := rfl
  have time : st.unixTimestamp = c.unixTimestamp := rfl
  have valid : ValidSerializedInput st ACC_MEM_LO b.specs (UInt64.ofNat ix.size) := by
    have v := validSerializedInput_of_mem_eq same (serializeTx_valid_input_of_bounds c ms sg ix pid bounds)
    rwa [TxSlotBundle.specs]
  obtain ⟨value, w, clock, -⟩ := fwd_getClockSlot_at_entry st stack
  change entryTimed h getClockNow dupErr ACC_MEM_LO st =
    entry (fun slot => h ⟨slot, c.unixTimestamp⟩) getClockSlot dupErr ACC_MEM_LO st
  unfold entryTimed entry
  rw [withPrefixTrailing_run n dupErr _ b valid count full, withPrefixTrailing_run n dupErr _ b valid count full,
    CheckedDispatch.bind_ok (getClockNow_of stack clock.run), CheckedDispatch.bind_ok clock.run, time]

/-- What a program that routes on the first data byte reads at the start: the parse succeeds, the data is not empty and
its first byte is that of the instruction. A dispatcher written by hand proves its route with this and
`CheckedDispatch.opcode_prefix_ok`. -/
theorem opcodeInput_at {st : SvmState} (bounds : AgaveTxBounds c ms sg ix)
    (same : st.mem = (serializeTx c ms sg ix pid).mem) (nonEmpty : 0 < ix.size) :
    CheckedDispatch.OpcodeInput (byteArrayRead ix 0) ACC_MEM_LO st := by
  have valid : ValidSerializedInput st ACC_MEM_LO (txAccSpecs c ms sg)
      (UInt64.ofNat ix.size) :=
    validSerializedInput_of_mem_eq same (serializeTx_valid_input_of_bounds c ms sg ix pid bounds)
  have short := bounds.2.2
  have byte : st.readU8 (afterAccsPtr ACC_MEM_LO (txAccSpecs c ms sg) + 8) =
      byteArrayRead ix 0 := by
    have h := serializeTx_ix_byte c ms sg ix pid short nonEmpty
    rw [show (UInt64.ofNat 0 : UInt64) = 0 from rfl, u64_add_0] at h
    exact (congrFun same _).trans h
  have long : 1 ≤ (UInt64.ofNat ix.size).toNat := by
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    exact nonEmpty
  exact ⟨_, _, _, _, valid.parseIxOnly_valid, long, byte⟩

/-- The forward twin of `RanCalling.row`: a program that routes on the first data byte runs the row of that byte, in
any state whose memory is the serialised instruction. -/
theorem dispatchRows_run_at {rows : CheckedDispatch.OpcodeRows} {bad : UInt64} {handler : Ptr → SolanaM Unit}
    {st : SvmState} (bounds : AgaveTxBounds c ms sg ix) (same : st.mem = (serializeTx c ms sg ix pid).mem)
    (nonEmpty : 0 < ix.size) (member : (byteArrayRead ix 0, handler) ∈ rows)
    (unique : (rows.map Prod.fst).Nodup := by decide) :
    CheckedDispatch.dispatchRows rows bad ACC_MEM_LO st = handler ACC_MEM_LO st := by
  rw [CheckedDispatch.dispatchRows_eq rows bad (opcodeInput_at bounds same nonEmpty)]
  induction rows with
  | nil => exact absurd member List.not_mem_nil
  | cons row rows ih =>
    obtain ⟨tag, f⟩ := row
    rw [List.map_cons, List.nodup_cons] at unique
    rcases List.mem_cons.mp member with found | later
    · cases found
      simp only [CheckedDispatch.selectOp, beq_self_eq_true, ↓reduceIte]
    · have other : byteArrayRead ix 0 ≠ tag := fun eq =>
        unique.1 (eq ▸ List.mem_map.mpr ⟨_, later, rfl⟩)
      simp only [CheckedDispatch.selectOp, beq_eq_false_iff_ne.mpr other, Bool.false_eq_true, ↓reduceIte]
      exact ih later unique.2

/-- `dispatchRows_run_at` in the state in which the program starts. -/
theorem dispatchRows_run {rows : CheckedDispatch.OpcodeRows} {bad : UInt64} {handler : Ptr → SolanaM Unit}
    {cpi : VerifyCpiHandler} {linked : List (List UInt8)} {returns : ReturnData}
    (bounds : AgaveTxBounds c ms sg ix) (nonEmpty : 0 < ix.size) (member : (byteArrayRead ix 0, handler) ∈ rows)
    (unique : (rows.map Prod.fst).Nodup := by decide) :
    CheckedDispatch.dispatchRows rows bad ACC_MEM_LO (start c ms sg ix pid cpi linked returns) =
      handler ACC_MEM_LO (start c ms sg ix pid cpi linked returns) :=
  dispatchRows_run_at bounds rfl nonEmpty member unique

/-- The state in which `after` starts: the declared accounts are written (`wrote`), and the rest is as the
transaction started, except for the 40 bytes of stack the clock took. -/
structure AtCall {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}
    (b : TxSlotBundle c ms sg ix pid ms.length) (dirty : List (Fin ms.length))
    (writes : List (Pubkey × Contract.Words)) (cpi : VerifyCpiHandler) (linked : List (List UInt8))
    (returns : ReturnData) (s : SvmState) : Prop where
  memory : MemStackOr b.sPre s (dirtyData b dirty)
  wrote : Wrote c (commitIx c ms sg s) pid writes
  stack : s.stackSp = STACK_MEM_HI - 40
  slot : s.slot = c.slot
  calls : s.cpiCalls = []
  handler : s.cpiHandler = cpi
  caller : s.callerProgramId = pubkeyToBytes pid
  privileges : s.callerSlotPrivileges = b.sPre.callerSlotPrivileges
  lens : s.callerSlotOrigDataLens = b.sPre.callerSlotOrigDataLens
  allocated : s.txDataAllocated = 0
  baseline : s.cpiBaselineMem = none
  linked : s.linkedCalleeProgs = linked
  returned : s.cpiReturnDataHandler = returns
  rent : s.rent = c.rent
  /-- Slot, unix time and rent are the chain's: what a call hands to the called program. -/
  clock : s.sysvars = c.sysvars

/-- After the writes, every owner and length is as Solana last saw it. -/
theorem AtCall.synced {b : TxSlotBundle c ms sg ix pid ms.length} {dirty : List (Fin ms.length)}
    {writes : List (Pubkey × Contract.Words)} {cpi : VerifyCpiHandler} {linked : List (List UInt8)}
    {returns : ReturnData} {s : SvmState} (at_ : AtCall b dirty writes cpi linked returns s) :
    Synced c ms sg s ∧ SlotsHeld b s :=
  ⟨Synced.of_data_writes at_.memory at_.calls, SlotsHeld.of_data_writes at_.memory⟩

/-- The declared call keeps owners and lengths so, whoever signs it: `toAfter` and `toAfterSigned` are this with
their own `signer`. -/
theorem synced_declared_call {n : Nat} {α β : Type} {spec : BoundCpiSpecExt (Fin n) α β} (sized : WellSized spec)
    {b : TxSlotBundle c ms sg ix pid ms.length} {dirty : List (Fin ms.length)} {s t : SvmState}
    (synced : Synced c ms sg s) (held : SlotsHeld b s)
    (lens : s.callerSlotOrigDataLens = b.sPre.callerSlotOrigDataLens)
    (memory : MemStackOr b.sPre s (dirtyData b dirty)) (bounds : AgaveTxBounds c ms sg ix)
    {idx : Fin n → Fin ms.length} (full : ∀ i, b.nonDup (idx i) = true) {a : α} {slot : UInt64} {new : β}
    {signer : Option (CallSigner (Fin n))}
    (room : STACK_MEM_LO.toNat + spec.ixReserve.toNat + (CallSigner.optReserve signer).toNat + spec.reserve.toNat ≤
      s.stackSp.toNat ∧ s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (run : (match spec.passed with
      | none => invokeBoundExt spec.target spec.reserve spec.ixReserve ((trailingCursor b idx n).slot spec.progSlot)
          (spec.data a slot new) (spec.entries a slot new) signer (trailingCursor b idx n) spec.err
      | some max => invokeBoundPassed spec.target spec.reserve spec.ixReserve
          ((trailingCursor b idx n).slot spec.progSlot) (spec.data a slot new) (spec.entries a slot new) signer
          (trailingCursor b idx n) max spec.err) s = .ok () t) :
    Synced c ms sg t ∧ SlotsHeld b t := by
  cases passing : spec.passed with
  | none =>
    simp only [passing] at run
    exact synced.of_invokeBoundExt held (fun e _ => ⟨idx e.1, PassedCall.every_full (full e.1), rfl⟩) lens
      sized.ixAligned (sized.ixFits a slot new) sized.aligned (sized.sized a slot new) room run
  | some max =>
    simp only [passing] at run
    have lenOk : ms.length < 2 ^ 64 := by
      have := bounds.1
      omega
    exact synced.of_invokeBoundPassed held full lenOk lens sized.ixAligned (sized.ixFits a slot new) sized.aligned
      (sized.passedFits max passing a slot new) room memory run

/-- A declared call made from there keeps them so. -/
theorem AtCall.synced_call {n : Nat} {α β : Type} {spec : BoundCpiSpecExt (Fin n) α β} (sized : WellSized spec)
    {b : TxSlotBundle c ms sg ix pid ms.length} {dirty : List (Fin ms.length)}
    {writes : List (Pubkey × Contract.Words)} {cpi : VerifyCpiHandler} {linked : List (List UInt8)}
    {returns : ReturnData} {s t : SvmState} (at_ : AtCall b dirty writes cpi linked returns s)
    (bounds : AgaveTxBounds c ms sg ix) {idx : Fin n → Fin ms.length} (full : ∀ i, b.nonDup (idx i) = true)
    {a : α} {slot : UInt64} {new : β} (run : spec.toAfter a slot new (trailingCursor b idx n) s = .ok () t) :
    Synced c ms sg t ∧ SlotsHeld b t := by
  have seeds : CallSigner.optReserve (CallSigner.ofSeeds (spec.signer a slot new)) =
      PdaSpecN.optReserve (spec.signer a slot new) := by cases spec.signer a slot new <;> rfl
  have low : (STACK_MEM_HI - 40).toNat ≤ STACK_MEM_HI.toNat := by decide
  refine synced_declared_call sized at_.synced.1 at_.synced.2 at_.lens at_.memory bounds full
    (signer := CallSigner.ofSeeds (spec.signer a slot new)) ?_ run
  rw [seeds, at_.stack]
  exact ⟨sized.room a slot new, low⟩

/-- So does a token transfer made there, as a handler's `after` makes it. -/
theorem AtCall.synced_transfer {n : Nat} {α β : Type} (spl : SplTransferCall (Fin n) α β)
    {b : TxSlotBundle c ms sg ix pid ms.length} {dirty : List (Fin ms.length)}
    {writes : List (Pubkey × Contract.Words)} {cpi : VerifyCpiHandler} {linked : List (List UInt8)}
    {returns : ReturnData} {s t : SvmState} (at_ : AtCall b dirty writes cpi linked returns s)
    {idx : Fin n → Fin ms.length} (full : ∀ i, b.nonDup (idx i) = true) {a : α} {new : β}
    (run : spl.run a new (trailingCursor b idx n) s = .ok () t) : Synced c ms sg t ∧ SlotsHeld b t := by
  have minimum : spl.auth.minStack + 1 ≤ (STACK_MEM_HI - 40).toNat := by
    have : 450 ≤ (STACK_MEM_HI - 40).toNat := by decide
    have : spl.auth.minStack ≤ 449 := by
      unfold SplAuthKind.minStack
      split
      all_goals decide
    omega
  have top : s.stackSp.toNat ≤ STACK_MEM_HI.toNat := by
    rw [at_.stack]
    decide
  obtain ⟨made, one, -, -, wired⟩ := spl.recorded b idx full (by rw [at_.stack]; omega) top run
  refine at_.synced.1.of_wired at_.synced.2 wired one (fun a member => ?_) top at_.lens (spl.lens_run run)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl
  all_goals exact ⟨_, PassedCall.every_full (full _), rfl⟩

/-- `run` of a handler, from a state `w` in which the accounts are as the transaction passed them: it stores the
declared words, runs `after` from that state `before`, and emits the event. So it succeeds when `after` does. -/
theorem run_from {k n : Nat} {len : UInt64} {α β : Type} (h : Handler k (Fin n) len α β)
    (safe : h.toUpdateN.Safe) (bound : h.toUpdateN.Bounded) (bounds : AgaveTxBounds c ms sg ix) {pid : Pubkey}
    (count : n ≤ ms.length) (full : ∀ j : Fin n, (canonical (ix := ix) (sg := sg) bounds pid).nonDup
      (prefixIndex n count j) = true) (long : len.toNat ≤ ix.size) {v : α} {new : β}
    (sat : ∀ p ∈ h.specs, p.2.Sat (trailingInputs c ms sg ix pid (prefixIndex n count) n) p.1)
    (apart : ∀ p ∈ h.distinct, (trailingInputs c ms sg ix pid (prefixIndex n count) n).key p.1 ≠
      (trailingInputs c ms sg ix pid (prefixIndex n count) n).key p.2)
    (read : h.read.eval (trailingInputs c ms sg ix pid (prefixIndex n count) n) = .ok v)
    (computed : (h.compute v c.slot).eval = .ok new) {w : SvmState}
    (frame : MemStackOr (canonical (ix := ix) (sg := sg) bounds pid).sPre w (fun _ => False)) :
    ∃ before : SvmState, before = { w with mem := before.mem } ∧
      MemStackOr (canonical bounds pid).sPre before
        (dirtyData (canonical (ix := ix) (sg := sg) bounds pid) (slotsListN k fun i => prefixIndex n count (h.targets i))) ∧
      before = writeWordsN k (fun i => (canonical (ix := ix) (sg := sg) bounds pid).dataPtr
        (prefixIndex n count (h.targets i))) (fun i => (h.fields i v c.slot new).words) w ∧
      (∀ i, Contract.Fits ((canonical (ix := ix) (sg := sg) bounds pid).acct (prefixIndex n count (h.targets i))).data.size
        (h.fields i v c.slot new).words) ∧
      Wrote c (commitIx c ms sg before) pid
        (List.ofFn fun i => ((trailingInputs c ms sg ix pid (prefixIndex n count) n).key (h.targets i),
          (h.fields i v c.slot new).words)) ∧
      ∀ done : SvmState, h.after v c.slot new
          (trailingCursor (canonical bounds pid) (prefixIndex n count) n) before = .ok () done →
        ∃ last : SvmState, h.run (pure c.slot) (trailingCursor (canonical bounds pid) (prefixIndex n count) n) w =
            .ok () last ∧
          last.cpiCalls = done.cpiCalls ∧ (∀ q, (commitIx c ms sg last).accts q = (commitIx c ms sg done).accts q) ∧
          ∃ logs, last = { done with logs := logs } := by
  let b : TxSlotBundle c ms sg ix pid ms.length := canonical bounds pid
  let idx := prefixIndex n count
  let x := trailingInputs c ms sg ix pid idx n
  have decodes := decodeTrailing (l := len.toNat) b idx full (t := w) frame long n count
  have readRun : h.toUpdateN.read.run (trailingCursor b idx n) w = .ok v w := by
    rw [h.toUpdateN.read.valid decodes (bound x long)]
    change Query.result w (h.toUpdateN.read.eval x) = .ok v w
    have passes : h.toUpdateN.read.eval x = .ok v := (guardedRead_eval_ok_iff _ _ _ _ x v).mpr ⟨sat, apart, read⟩
    rw [passes]
    rfl
  have evaluated : h.toUpdateN.eval x c.slot = .ok (fun i => (h.fields i v c.slot new).words) :=
    (h.toUpdateN.eval_ok x c.slot _).mpr
      ⟨long, v, (guardedRead_eval_ok_iff _ _ _ _ x v).mpr ⟨sat, apart, read⟩, new, computed, rfl⟩
  obtain ⟨keys, each⟩ := safe x c.slot _ evaluated
  let dirty := fun i => idx (h.targets i)
  let before := writeWordsN k (fun i => b.dataPtr (dirty i)) (fun i => (h.fields i v c.slot new).words) w
  have only : before = { w with mem := before.mem } := writeWordsN_mem_only w _ _ _
  have fit : ∀ i, Contract.Fits (b.acct (dirty i)).data.size (h.fields i v c.slot new).words :=
    fun i => (each i).2.2
  have wrote := DslPostStage.writeWordsN_memStackOr (b := b) dirty _ w (fun _ => full _) fit
  have saw : Saw x c ms sg ix pid := by
    have s := Saw.of_inputs (c := c) (sg := sg) (ix := ix) (pid := pid) count
    exact ⟨s.keys, s.acct, s.writable, s.signer, s.data, s.program⟩
  have bytes := encode_wordsN (s := ⟨pid, ms, sg⟩) (b := b) (post := before) (fun i => full _) keys fit frame rfl
  have written : Wrote c (commitIx c ms sg before) pid
      (List.ofFn fun i => (x.key (h.targets i), (h.fields i v c.slot new).words)) :=
    Wrote.of_many keys (fun i => saw.writable _ ▸ (each i).1)
      (fun i => saw.acct _ ▸ saw.program ▸ (each i).2.1) (fun q => commitIx_of_encodes bytes q) rfl rfl
  have begun : MemStackOr b.sPre w (dirtyData b []) := frame.weaken fun _ none => False.elim none
  refine ⟨before, only, DslPostStage.memStackOr_dirty_append begun wrote, rfl, fit, written, fun done stepped => ?_⟩
  have logged := Contract.logged (h.event v c.slot new).id (h.event v c.slot new).a
    (h.event v c.slot new).b (h.event v c.slot new).c (h.event v c.slot new).d done
  obtain ⟨last, log, -⟩ := logged
  have run : h.run (pure c.slot) (trailingCursor b idx n) w = .ok () last := by
    have length : (trailingCursor b idx n).ix.len >= len := by
      rw [ge_iff_le, UInt64.le_iff_toNat_le]
      exact b.ixSlice_len_toNat.symm ▸ long
    unfold Handler.run
    have enough : SolanaM.require (decide ((trailingCursor b idx n).ix.len >= len)) Err.invalidInstructionData w =
        .ok () w := (require_ok_iff ..).mpr ⟨decide_eq_true length, rfl⟩
    refine (CheckedDispatch.bind_ok enough).trans ?_
    refine (CheckedDispatch.bind_ok readRun).trans ?_
    refine (CheckedDispatch.bind_ok (show (pure c.slot : SolanaM UInt64) w = .ok c.slot w from rfl)).trans ?_
    refine (CheckedDispatch.bind_ok (show (h.compute v c.slot).run w = .ok new w by
      rw [Scalar.valid, computed]
      rfl)).trans ?_
    rw [emitTargets_valid, wordStoresN_run]
    change SolanaM.bind (h.after v c.slot new (trailingCursor b idx n))
      (fun _ => (h.event v c.slot new).emit) before = .ok () last
    exact (CheckedDispatch.bind_ok stepped).trans log.run
  have sameCalls := (KeepsAccounts.log64 _ _ _ _ _ _ _ _ log.run).1
  have logs : ∃ l, last = { done with logs := l } := by
    have r := log.run
    cases r
    exact ⟨_, rfl⟩
  obtain ⟨l, same⟩ := logs
  refine ⟨last, run, sameCalls, ?_, l, same⟩
  rw [same]
  exact fun q => congrFun (commitIxAcctsGo_logs ms (txAccSpecs c ms sg) done l 0 ms _ _) q

/-- The run behind `works_stored`: what `after` started from and what it left, and that the program ends there, with
only the logs added. -/
private theorem stored_run {k n : Nat} {len : UInt64} {α β : Type} (h : UInt64 → Handler k (Fin n) len α β)
    (safe : (h c.slot).toUpdateN.Safe) (bound : (h c.slot).toUpdateN.Bounded) {dupErr : UInt64} {pid : Pubkey}
    {cpi : VerifyCpiHandler} {linked : List (List UInt8)} {returns : ReturnData}
    (bounds : AgaveTxBounds c ms sg ix)
    (count : n ≤ ms.length) (unique : ((ms.take n).map TxAccMeta.key).Nodup) (long : len.toNat ≤ ix.size)
    {v : α} {new : β}
    (sat : ∀ p ∈ (h c.slot).specs, p.2.Sat (trailingInputs c ms sg ix pid (prefixIndex n count) n) p.1)
    (apart : ∀ p ∈ (h c.slot).distinct, (trailingInputs c ms sg ix pid (prefixIndex n count) n).key p.1 ≠
      (trailingInputs c ms sg ix pid (prefixIndex n count) n).key p.2)
    (read : (h c.slot).read.eval (trailingInputs c ms sg ix pid (prefixIndex n count) n) = .ok v)
    (computed : ((h c.slot).compute v c.slot).eval = .ok new)
    (after : ∀ w : SvmState, MemStackOr (canonical (ix := ix) (sg := sg) bounds pid).sPre w (fun _ => False) →
      let before := writeWordsN k (fun i => (canonical (ix := ix) (sg := sg) bounds pid).dataPtr
        (prefixIndex n count ((h c.slot).targets i))) (fun i => ((h c.slot).fields i v c.slot new).words) w
      AtCall (canonical bounds pid)
        (slotsListN k fun i => prefixIndex n count ((h c.slot).targets i))
        (List.ofFn fun i => ((trailingInputs c ms sg ix pid (prefixIndex n count) n).key ((h c.slot).targets i),
          ((h c.slot).fields i v c.slot new).words)) cpi linked returns before →
      ∃ done, (h c.slot).after v c.slot new
        (trailingCursor (canonical bounds pid) (prefixIndex n count) n) before = .ok () done ∧
        EndAccepted c ms sg pid done) :
    ∃ before done last,
      AtCall (canonical bounds pid) (slotsListN k fun i => prefixIndex n count ((h c.slot).targets i))
        (List.ofFn fun i => ((trailingInputs c ms sg ix pid (prefixIndex n count) n).key ((h c.slot).targets i),
          ((h c.slot).fields i v c.slot new).words)) cpi linked returns before ∧
      (h c.slot).after v c.slot new (trailingCursor (canonical bounds pid) (prefixIndex n count) n) before =
        .ok () done ∧
      entry h getClockSlot dupErr ACC_MEM_LO (start c ms sg ix pid cpi linked returns) = .ok () last ∧
      EndAccepted c ms sg pid done ∧ last.cpiCalls = done.cpiCalls ∧
      (∀ q, (commitIx c ms sg last).accts q = (commitIx c ms sg done).accts q) ∧
      ∃ logs, last = { done with logs := logs } := by
  let S : StrictInput.Prefix n c ms sg ix pid := ⟨bounds, unique⟩
  let b : TxSlotBundle c ms sg ix pid ms.length := canonical bounds pid
  let idx := prefixIndex n count
  have full : ∀ j : Fin n, b.nonDup (idx j) = true := fun j => S.full _ j.isLt
  let st : SvmState := start c ms sg ix pid cpi linked returns
  have same : st.mem = b.sPre.mem := rfl
  have stack : st.stackSp = STACK_MEM_HI := rfl
  obtain ⟨value, w, clock, rfl⟩ := fwd_getClockSlot_at_entry st stack
  have shape := getClockSlot_frame clock.run
  have valid : ValidSerializedInput st ACC_MEM_LO b.specs (UInt64.ofNat ix.size) := by
    have v' := validSerializedInput_of_mem_eq same (serializeTx_valid_input_of_bounds c ms sg ix pid bounds)
    rwa [TxSlotBundle.specs]
  have frame : MemStackOr b.sPre w (fun _ => False) := fun a ha => (clock.mem a ha).trans (congrFun same a)
  obtain ⟨before, only, memory, stores, -, written, finish⟩ := run_from (h c.slot) safe bound bounds count full long
    sat apart read computed frame
  have atCall : AtCall b (slotsListN k fun i => idx ((h c.slot).targets i))
      (List.ofFn fun i => ((trailingInputs c ms sg ix pid idx n).key ((h c.slot).targets i),
        ((h c.slot).fields i v c.slot new).words))
      cpi linked returns before := by
    refine ⟨memory, written, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals rw [only, shape]
    all_goals rfl
  obtain ⟨done, stepped, accepted⟩ : ∃ done,
      (h c.slot).after v c.slot new (trailingCursor b idx n) before = .ok () done ∧
        EndAccepted c ms sg pid done := by
    rw [stores] at atCall ⊢
    exact after w frame atCall
  obtain ⟨last, ran_, sameCalls, agree, shape_⟩ := finish done stepped
  have run : entry h getClockSlot dupErr ACC_MEM_LO st = .ok () last := by
    have route : entry h getClockSlot dupErr ACC_MEM_LO st =
        (h st.slot).run (pure st.slot) (trailingCursor b idx n) w := by
      unfold entry
      rw [withPrefixTrailing_run n dupErr _ b valid count full]
      exact CheckedDispatch.bind_ok clock.run
    rw [route]
    exact ran_
  exact ⟨before, done, last, atCall, stepped, run, accepted, sameCalls, agree, shape_⟩

/-- `works` for an `after` that needs to know which writes came before it: it is asked for in the state with exactly
the declared words stored over the memory `w` in which the handler read them. -/
theorem works_stored {k n : Nat} {len : UInt64} {α β : Type} (h : UInt64 → Handler k (Fin n) len α β)
    (safe : (h c.slot).toUpdateN.Safe) (bound : (h c.slot).toUpdateN.Bounded) {dupErr : UInt64} (d : Deployment)
    {cpi : VerifyCpiHandler} {linked : List (List UInt8)} {returns : ReturnData}
    (policy : CpiPolicyNested d.progId cpi) (unlinked : PinnedUnlinked linked)
    (entryIs : d.entrypoint ACC_MEM_LO (start c ms sg ix d.progId cpi linked returns) =
      entry h getClockSlot dupErr ACC_MEM_LO (start c ms sg ix d.progId cpi linked returns))
    (signed : ExtendedSignerOk d.isOffCurve d.userSigns d.pdaSigns sg) (bounds : AgaveTxBounds c ms sg ix)
    (count : n ≤ ms.length) (unique : ((ms.take n).map TxAccMeta.key).Nodup) (long : len.toNat ≤ ix.size)
    {v : α} {new : β}
    (sat : ∀ p ∈ (h c.slot).specs, p.2.Sat (trailingInputs c ms sg ix d.progId (prefixIndex n count) n) p.1)
    (apart : ∀ p ∈ (h c.slot).distinct, (trailingInputs c ms sg ix d.progId (prefixIndex n count) n).key p.1 ≠
      (trailingInputs c ms sg ix d.progId (prefixIndex n count) n).key p.2)
    (read : (h c.slot).read.eval (trailingInputs c ms sg ix d.progId (prefixIndex n count) n) = .ok v)
    (computed : ((h c.slot).compute v c.slot).eval = .ok new)
    (after : ∀ w : SvmState, MemStackOr (canonical (ix := ix) (sg := sg) bounds d.progId).sPre w (fun _ => False) →
      let before := writeWordsN k (fun i => (canonical (ix := ix) (sg := sg) bounds d.progId).dataPtr
        (prefixIndex n count ((h c.slot).targets i))) (fun i => ((h c.slot).fields i v c.slot new).words) w
      AtCall (canonical bounds d.progId)
        (slotsListN k fun i => prefixIndex n count ((h c.slot).targets i))
        (List.ofFn fun i => ((trailingInputs c ms sg ix d.progId (prefixIndex n count) n).key ((h c.slot).targets i),
          ((h c.slot).fields i v c.slot new).words)) cpi linked returns before →
      ∃ done, (h c.slot).after v c.slot new
        (trailingCursor (canonical bounds d.progId) (prefixIndex n count) n) before = .ok () done ∧
        EndAccepted c ms sg d.progId done) :
    ∃ before done c' post,
      AtCall (canonical bounds d.progId) (slotsListN k fun i => prefixIndex n count ((h c.slot).targets i))
        (List.ofFn fun i => ((trailingInputs c ms sg ix d.progId (prefixIndex n count) n).key ((h c.slot).targets i),
          ((h c.slot).fields i v c.slot new).words)) cpi linked returns before ∧
      (h c.slot).after v c.slot new (trailingCursor (canonical bounds d.progId) (prefixIndex n count) n) before =
        .ok () done ∧
      EntryStep d c (.ours ms sg ix done.cpiCalls) c' ∧
      entry h getClockSlot dupErr ACC_MEM_LO (start c ms sg ix d.progId cpi linked returns) = .ok () post ∧
      c' = commitIx c ms sg post ∧
      RanCalling (entry h getClockSlot dupErr) c ms sg ix d.progId c' done.cpiCalls ∧
      (∀ q, c'.accts q = (commitIx c ms sg done).accts q) ∧ c'.slot = c.slot ∧
      post.cpiCalls = done.cpiCalls ∧ EndAccepted c ms sg d.progId post := by
  obtain ⟨before, done, last, atCall, stepped, run, accepted, sameCalls, agree, logs, shape⟩ :=
    stored_run h safe bound bounds count unique long sat apart read computed (dupErr := dupErr) (cpi := cpi)
      (linked := linked) (returns := returns) after
  have acceptedLast : EndAccepted c ms sg d.progId last := shape ▸ accepted
  have ran : RanCalling (entry h getClockSlot dupErr) c ms sg ix d.progId (commitIx c ms sg last) done.cpiCalls :=
    ⟨start c ms sg ix d.progId cpi linked returns, last, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, policy, unlinked,
      run, rfl, sameCalls⟩
  refine ⟨before, done, commitIx c ms sg last, last, atCall, stepped, ?_, run, rfl, ran, agree, rfl, sameCalls,
    acceptedLast⟩
  rw [← sameCalls]
  exact .ours (cpi := cpi) (linked := linked) (returns := returns) policy signed bounds unlinked (entryIs.trans run)
    rfl (acceptedLast)

/-- A transaction instruction of a handler succeeds when its `after` does, and does what `after` does from the state
with the writes. The accounts and data meet the specs as they are on the chain, `read` and `compute` succeed, and
`safe` says that the written accounts are then distinct, writable and the program's. `after` is asked for in any
state described by `AtCall`. When it calls another program, that the call succeeds is for the author to show.

What the instruction did follows from `Handler.ran` or `Handler.ran_call`, applied to the returned `RanCalling`. -/
theorem works {k n : Nat} {len : UInt64} {α β : Type} (h : UInt64 → Handler k (Fin n) len α β)
    (safe : (h c.slot).toUpdateN.Safe) (bound : (h c.slot).toUpdateN.Bounded) {dupErr : UInt64} (d : Deployment)
    {cpi : VerifyCpiHandler} {linked : List (List UInt8)} {returns : ReturnData}
    (policy : CpiPolicyNested d.progId cpi) (unlinked : PinnedUnlinked linked)
    (entryIs : d.entrypoint ACC_MEM_LO (start c ms sg ix d.progId cpi linked returns) =
      entry h getClockSlot dupErr ACC_MEM_LO (start c ms sg ix d.progId cpi linked returns))
    (signed : ExtendedSignerOk d.isOffCurve d.userSigns d.pdaSigns sg) (bounds : AgaveTxBounds c ms sg ix)
    (count : n ≤ ms.length) (unique : ((ms.take n).map TxAccMeta.key).Nodup) (long : len.toNat ≤ ix.size)
    {v : α} {new : β}
    (sat : ∀ p ∈ (h c.slot).specs, p.2.Sat (trailingInputs c ms sg ix d.progId (prefixIndex n count) n) p.1)
    (apart : ∀ p ∈ (h c.slot).distinct, (trailingInputs c ms sg ix d.progId (prefixIndex n count) n).key p.1 ≠
      (trailingInputs c ms sg ix d.progId (prefixIndex n count) n).key p.2)
    (read : (h c.slot).read.eval (trailingInputs c ms sg ix d.progId (prefixIndex n count) n) = .ok v)
    (computed : ((h c.slot).compute v c.slot).eval = .ok new)
    (after : ∀ s, AtCall (canonical bounds d.progId)
        (slotsListN k fun i => prefixIndex n count ((h c.slot).targets i))
        (List.ofFn fun i => ((trailingInputs c ms sg ix d.progId (prefixIndex n count) n).key ((h c.slot).targets i),
          ((h c.slot).fields i v c.slot new).words)) cpi linked returns s →
      ∃ done, (h c.slot).after v c.slot new
        (trailingCursor (canonical bounds d.progId) (prefixIndex n count) n) s = .ok () done ∧
        EndAccepted c ms sg d.progId done) :
    ∃ before done c' post,
      AtCall (canonical bounds d.progId) (slotsListN k fun i => prefixIndex n count ((h c.slot).targets i))
        (List.ofFn fun i => ((trailingInputs c ms sg ix d.progId (prefixIndex n count) n).key ((h c.slot).targets i),
          ((h c.slot).fields i v c.slot new).words)) cpi linked returns before ∧
      (h c.slot).after v c.slot new (trailingCursor (canonical bounds d.progId) (prefixIndex n count) n) before =
        .ok () done ∧
      EntryStep d c (.ours ms sg ix done.cpiCalls) c' ∧
      entry h getClockSlot dupErr ACC_MEM_LO (start c ms sg ix d.progId cpi linked returns) = .ok () post ∧
      c' = commitIx c ms sg post ∧
      RanCalling (entry h getClockSlot dupErr) c ms sg ix d.progId c' done.cpiCalls ∧
      (∀ q, c'.accts q = (commitIx c ms sg done).accts q) ∧ c'.slot = c.slot ∧
      post.cpiCalls = done.cpiCalls ∧ EndAccepted c ms sg d.progId post :=
  works_stored h safe bound d policy unlinked entryIs signed bounds count unique long sat apart read computed
    (dupErr := dupErr) (fun _ _ at_ => after _ at_)

/-- An `after` that does nothing: the instruction succeeds, makes no call, and wrote exactly the declared words. -/
theorem works_no_call {k n : Nat} {len : UInt64} {α β : Type} (h : UInt64 → Handler k (Fin n) len α β)
    (safe : (h c.slot).toUpdateN.Safe) (bound : (h c.slot).toUpdateN.Bounded) {dupErr : UInt64} (d : Deployment)
    {cpi : VerifyCpiHandler} {linked : List (List UInt8)} {returns : ReturnData}
    (policy : CpiPolicyNested d.progId cpi) (unlinked : PinnedUnlinked linked)
    (entryIs : d.entrypoint ACC_MEM_LO (start c ms sg ix d.progId cpi linked returns) =
      entry h getClockSlot dupErr ACC_MEM_LO (start c ms sg ix d.progId cpi linked returns))
    (signed : ExtendedSignerOk d.isOffCurve d.userSigns d.pdaSigns sg) (bounds : AgaveTxBounds c ms sg ix)
    (count : n ≤ ms.length) (unique : ((ms.take n).map TxAccMeta.key).Nodup) (long : len.toNat ≤ ix.size)
    {v : α} {new : β}
    (sat : ∀ p ∈ (h c.slot).specs, p.2.Sat (trailingInputs c ms sg ix d.progId (prefixIndex n count) n) p.1)
    (apart : ∀ p ∈ (h c.slot).distinct, (trailingInputs c ms sg ix d.progId (prefixIndex n count) n).key p.1 ≠
      (trailingInputs c ms sg ix d.progId (prefixIndex n count) n).key p.2)
    (read : (h c.slot).read.eval (trailingInputs c ms sg ix d.progId (prefixIndex n count) n) = .ok v)
    (computed : ((h c.slot).compute v c.slot).eval = .ok new)
    (quiet : ∀ p, (h c.slot).after v c.slot new p = Pure.pure ()) :
    ∃ c', EntryStep d c (.ours ms sg ix []) c' ∧
      Wrote c c' d.progId (List.ofFn fun i =>
        ((trailingInputs c ms sg ix d.progId (prefixIndex n count) n).key ((h c.slot).targets i),
          ((h c.slot).fields i v c.slot new).words)) ∧
      ∃ post, entry h getClockSlot dupErr ACC_MEM_LO (start c ms sg ix d.progId cpi linked returns) = .ok () post ∧
        post.cpiCalls = [] ∧ c' = commitIx c ms sg post ∧ EndAccepted c ms sg d.progId post := by
  obtain ⟨before, done, c', last, at_, stepped, step, run, commit, _, agree, now, sameCalls, accepted⟩ :=
    works h safe bound d policy unlinked entryIs signed bounds count unique long sat apart read computed
      (dupErr := dupErr)
      (fun s at_ => ⟨s, by
        rw [quiet]
        rfl, at_.synced.1.endAccepted⟩)
  rw [quiet] at stepped
  cases stepped
  rw [at_.calls] at step
  refine ⟨c', step, ⟨at_.wrote.owned, fun p member a found => (agree _).trans (at_.wrote.written p member a found),
    fun q a found free => (agree _).trans (at_.wrote.kept q a found free),
    fun q free => (show c'.acctOrEmpty q = (commitIx c ms sg before).acctOrEmpty q by
      unfold Chain.acctOrEmpty
      rw [agree q]).trans (at_.wrote.others q free), now, commit ▸ rfl⟩, last, run, sameCalls.trans at_.calls, commit,
    accepted⟩

/-- What the declared transfer needs, on the accounts as the instruction was given them: SPL Token in the token slot,
`SplTransferFacts`, the authority signed or is the program's address for these seeds, source and destination passed
writable, and an authority account of a possible size.

`SplTransferFacts` asks for the authority to be the owner of the source. A transfer signed by a delegate is not
covered: it may well succeed, but `works_transfer` does not say so. The source may have another delegate. -/
structure CanSend {ι α β : Type} (spl : SplTransferCall ι α β) (x : Query.Inputs ι) (sg : List Pubkey) (v : α)
    (new : β) : Prop where
  token : x.key spl.tokProg = splTokenProgId
  facts : SplTransferFacts (x.acct spl.src) (x.acct spl.mint) (x.acct spl.dst) (x.key spl.mint)
    (x.key spl.authAcct) (spl.amount v new) (spl.decimals v)
  signs : match spl.auth with
    | .signer k => x.key k ∈ sg
    | .pda k tag seedAcct bump =>
      pdaDerive (pda3SeedsBytes tag (x.key seedAcct) (bump v)) (pubkeyToBytes x.pid) = pubkeyToBytes (x.key k) ∧
        ConcreteIsOffCurvePda (x.key k)
  sourceWritable : x.writable spl.src = true
  destinationWritable : x.writable spl.dst = true
  authoritySize : (x.acct spl.authAcct).data.size ≤ MAX_ACCOUNT_DATA_LEN.toNat

/-- `works` for a handler whose `after` is the declared transfer `spl`, made only when `when_` holds: with the specs,
`read`, `compute` and, if there is a transfer, `CanSend`, the instruction is a step of the transaction model, and it
did this. Source, mint, destination and authority are four different declared accounts, and the handler writes none of
the first three. Classic SPL Token, and not a transfer signed by a delegate (`CanSend`). The run ends `Synced`, so the
runtime accepts it, and `works_closes` can close a record of it. -/
theorem works_transfer {k n : Nat} {len : UInt64} {α β : Type} (h : UInt64 → Handler k (Fin n) len α β)
    (safe : (h c.slot).toUpdateN.Safe) (bound : (h c.slot).toUpdateN.Bounded)
    {spl : SplTransferCall (Fin n) α β} {when_ : α → UInt64 → β → Bool}
    (declared : ∀ a slot new p, (h c.slot).after a slot new p = if when_ a slot new then spl.run a new p
      else Pure.pure ())
    {dupErr : UInt64} (d : Deployment)
    {cpi : VerifyCpiHandler} {linked : List (List UInt8)} {returns : ReturnData}
    (policy : CpiPolicyNested d.progId cpi) (unlinked : PinnedUnlinked linked)
    (entryIs : d.entrypoint ACC_MEM_LO (start c ms sg ix d.progId cpi linked returns) =
      entry h getClockSlot dupErr ACC_MEM_LO (start c ms sg ix d.progId cpi linked returns))
    (signed : ExtendedSignerOk d.isOffCurve d.userSigns d.pdaSigns sg) (bounds : AgaveTxBounds c ms sg ix)
    (count : n ≤ ms.length) (unique : ((ms.take n).map TxAccMeta.key).Nodup) (long : len.toNat ≤ ix.size)
    {v : α} {new : β}
    (sat : ∀ p ∈ (h c.slot).specs, p.2.Sat (trailingInputs c ms sg ix d.progId (prefixIndex n count) n) p.1)
    (apart : ∀ p ∈ (h c.slot).distinct, (trailingInputs c ms sg ix d.progId (prefixIndex n count) n).key p.1 ≠
      (trailingInputs c ms sg ix d.progId (prefixIndex n count) n).key p.2)
    (read : (h c.slot).read.eval (trailingInputs c ms sg ix d.progId (prefixIndex n count) n) = .ok v)
    (computed : ((h c.slot).compute v c.slot).eval = .ok new)
    (four : [spl.src, spl.mint, spl.dst, spl.authAcct].Nodup)
    (clean : ∀ i, (h c.slot).targets i ≠ spl.src ∧ (h c.slot).targets i ≠ spl.mint ∧ (h c.slot).targets i ≠ spl.dst)
    (can : when_ v c.slot new = true →
      CanSend spl (trailingInputs c ms sg ix d.progId (prefixIndex n count) n) sg v new)
    (fits : n < 2 ^ 64 := by decide) :
    let x := trailingInputs c ms sg ix d.progId (prefixIndex n count) n
    let writes := List.ofFn fun i => (x.key ((h c.slot).targets i), ((h c.slot).fields i v c.slot new).words)
    ∃ calls c', EntryStep d c (.ours ms sg ix calls) c' ∧
      (if when_ v c.slot new then
        (∃ made, calls = [made] ∧ made.Is (x.key spl.tokProg)
          [(x.key spl.src, true, false), (x.key spl.mint, false, false), (x.key spl.dst, true, false),
            (x.key spl.authAcct, false, true)] (transferCheckedData (spl.amount v new) (spl.decimals v))) ∧
        Transferred c c' (x.key spl.mint) (x.key spl.src) (x.key spl.dst) (x.key spl.authAcct) (spl.amount v new) ∧
        WroteBut c c' d.progId writes [x.key spl.src, x.key spl.dst]
      else calls = [] ∧ WroteBut c c' d.progId writes []) ∧
      ∃ post, entry h getClockSlot dupErr ACC_MEM_LO (start c ms sg ix d.progId cpi linked returns) = .ok () post ∧
        post.cpiCalls = calls ∧ c' = commitIx c ms sg post ∧ Synced c ms sg post ∧
        SlotsHeld (canonical (ix := ix) (sg := sg) bounds d.progId) post := by
  intro x writes
  have succeeds : ∀ s, AtCall (canonical bounds d.progId)
      (slotsListN k fun i => prefixIndex n count ((h c.slot).targets i)) writes cpi linked returns s →
      ∃ done, (h c.slot).after v c.slot new (trailingCursor (canonical bounds d.progId) (prefixIndex n count) n) s =
        .ok () done ∧ EndAccepted c ms sg d.progId done := by
    intro s at_
    rw [declared]
    cases yes : when_ v c.slot new with
    | false => exact ⟨s, rfl, at_.synced.1.endAccepted⟩
    | true =>
      have ok := can yes
      let b : TxSlotBundle c ms sg ix d.progId ms.length := canonical bounds d.progId
      let idx := prefixIndex n count
      have S : StrictInput.Prefix n c ms sg ix d.progId := ⟨bounds, unique⟩
      have full : ∀ j : Fin n, b.nonDup (idx j) = true := fun j => S.full _ j.isLt
      have inj : ∀ i j, idx i = idx j → i = j := fun i j same => Fin.ext (by
        have := congrArg Fin.val same
        exact this)
      have outside (i : Fin n) (free : ∀ j, (h c.slot).targets j ≠ i) :
          idx i ∉ slotsListN k fun j => idx ((h c.slot).targets j) := fun member => by
        obtain ⟨j, same⟩ := (DslLedgerExt.mem_slotsListN_iff ..).mp member
        exact free j (inj _ _ same)
      have minimum : spl.auth.minStack + 1 ≤ (STACK_MEM_HI - 40).toNat := by
        have : 450 ≤ (STACK_MEM_HI - 40).toNat := by decide
        have : spl.auth.minStack ≤ 449 := by
          unfold SplAuthKind.minStack
          split
          all_goals decide
        omega
      have low : (STACK_MEM_HI - 40).toNat ≤ STACK_MEM_HI.toNat := by decide
      have distinct : [idx spl.src, idx spl.mint, idx spl.dst, idx spl.authAcct].Nodup := by
        have mapped : ([spl.src, spl.mint, spl.dst, spl.authAcct].map idx).Nodup :=
          List.Pairwise.map idx (fun i j ne same => ne (inj i j same)) four
        exact mapped
      obtain ⟨done, -, ran, -⟩ := splCall_run_fwd_v1_of_facts spl b idx (mid := s) (v := v) (res := new)
        (fun mem inv known => by
          rw [at_.handler]
          exact policy.1 mem inv known) at_.memory at_.caller at_.privileges at_.lens
        (by
          rw [at_.allocated]
          decide)
        at_.baseline
        (by
          rw [at_.linked]
          exact unlinked.1)
        (at_.stack.symm ▸ minimum) (at_.stack.symm ▸ low) full distinct
        (outside _ fun j => (clean j).1) (outside _ fun j => (clean j).2.2) (outside _ fun j => (clean j).2.1)
        ok.sourceWritable ok.destinationWritable ok.token ok.facts ok.authoritySize
        (by
          have signs := ok.signs
          cases auth : spl.auth with
          | signer _ => trivial
          | pda _ _ _ _ =>
            rw [auth] at signs
            exact signs)
        (by
          have signs := ok.signs
          cases auth : spl.auth with
          | signer a =>
            rw [auth] at signs
            exact signs
          | pda _ _ _ _ => trivial)
      exact ⟨done, ran, (at_.synced_transfer spl full ran).1.endAccepted⟩
  have done := works h safe bound d policy unlinked entryIs signed bounds count unique long sat apart read computed
    (dupErr := dupErr) succeeds
  obtain ⟨_, last, c', post, _, _, step, run, commit, success, _, _, sameCalls, -⟩ := done
  have shown : Synced c ms sg post ∧ SlotsHeld (canonical (ix := ix) (sg := sg) bounds d.progId) post := by
    obtain ⟨before, done, last, at_, ran, run', -, -, -, logs, shape⟩ :=
      stored_run h safe bound bounds count unique long sat apart read computed (dupErr := dupErr) (cpi := cpi)
        (linked := linked) (returns := returns) (fun _ _ at_ => succeeds _ at_)
    obtain rfl : post = last := (SvmStep.ok.inj (run.symm.trans run')).2
    have finished : Synced c ms sg done ∧ SlotsHeld (canonical (ix := ix) (sg := sg) bounds d.progId) done := by
      rw [declared] at ran
      split at ran
      · exact at_.synced_transfer spl (fun j => (StrictInput.Prefix.mk bounds unique).full _ j.isLt) ran
      · cases ran
        exact at_.synced
    rw [shape]
    exact finished
  refine ⟨last.cpiCalls, c', step, ?_, post, run, sameCalls, commit, shown⟩
  have ne : spl.src ≠ spl.dst := by
    simp only [List.nodup_cons, List.mem_cons, not_or] at four
    exact four.1.2.1
  obtain ⟨count', v', new', _, _, read', computed', _, did⟩ := ran_transfer h safe bound declared bounds success ne
    (fun i => ⟨(clean i).1, (clean i).2.2⟩) fits
  have value : v' = v := Except.ok.inj (read'.symm.trans read)
  subst value
  have result : new' = new := Except.ok.inj (computed'.symm.trans computed)
  subst result
  dsimp only at did
  split
  · next yes =>
    rw [ite_eq_left yes] at did
    obtain ⟨-, call, token⟩ := did
    obtain ⟨-, moved, wrote⟩ := token (can yes).token
    exact ⟨call, moved, wrote⟩
  · next no =>
    rw [ite_eq_right no] at did
    exact did

/-- A building block, not an "it works" theorem: the premise `callSucceeds` covers the whole call step, including the
program in its slot and the accounts and privileges as passed on. A program that passes wrong privileges never satisfies
it, so this theorem alone must not be what promises that an instruction works.

For a handler whose `after` is the declared call `spec`, made only when `when_` holds: the instruction is a step of the
transaction model, it made that call, and it wrote the declared words on every account that was not passed writable to
the callee. -/
theorem works_of_call_step {k n : Nat} {len : UInt64} {α β : Type} (h : UInt64 → Handler k (Fin n) len α β)
    (safe : (h c.slot).toUpdateN.Safe) (bound : (h c.slot).toUpdateN.Bounded)
    {spec : BoundCpiSpecExt (Fin n) α β} {when_ : α → UInt64 → β → Bool} (sized : WellSized spec)
    (declared : ∀ a slot new p,
      (h c.slot).after a slot new p = if when_ a slot new then spec.toAfter a slot new p else Pure.pure ())
    {dupErr : UInt64} (d : Deployment)
    {cpi : VerifyCpiHandler} {linked : List (List UInt8)} {returns : ReturnData}
    (policy : CpiPolicyNested d.progId cpi) (unlinked : PinnedUnlinked linked)
    (entryIs : d.entrypoint ACC_MEM_LO (start c ms sg ix d.progId cpi linked returns) =
      entry h getClockSlot dupErr ACC_MEM_LO (start c ms sg ix d.progId cpi linked returns))
    (signed : ExtendedSignerOk d.isOffCurve d.userSigns d.pdaSigns sg) (bounds : AgaveTxBounds c ms sg ix)
    (count : n ≤ ms.length) (unique : ((ms.take n).map TxAccMeta.key).Nodup) (long : len.toNat ≤ ix.size)
    {v : α} {new : β}
    (sat : ∀ p ∈ (h c.slot).specs, p.2.Sat (trailingInputs c ms sg ix d.progId (prefixIndex n count) n) p.1)
    (apart : ∀ p ∈ (h c.slot).distinct, (trailingInputs c ms sg ix d.progId (prefixIndex n count) n).key p.1 ≠
      (trailingInputs c ms sg ix d.progId (prefixIndex n count) n).key p.2)
    (read : (h c.slot).read.eval (trailingInputs c ms sg ix d.progId (prefixIndex n count) n) = .ok v)
    (computed : ((h c.slot).compute v c.slot).eval = .ok new)
    (callSucceeds : when_ v c.slot new = true → ∀ s, AtCall (canonical bounds d.progId)
        (slotsListN k fun i => prefixIndex n count ((h c.slot).targets i))
        (List.ofFn fun i => ((trailingInputs c ms sg ix d.progId (prefixIndex n count) n).key ((h c.slot).targets i),
          ((h c.slot).fields i v c.slot new).words)) cpi linked returns s →
      ∃ done, spec.toAfter v c.slot new
        (trailingCursor (canonical bounds d.progId) (prefixIndex n count) n) s = .ok () done)
    (fits : n < 2 ^ 64 := by decide) :
    let x := trailingInputs c ms sg ix d.progId (prefixIndex n count) n
    let writes := List.ofFn fun i => (x.key ((h c.slot).targets i), ((h c.slot).fields i v c.slot new).words)
    ∃ calls c', EntryStep d c (.ours ms sg ix calls) c' ∧
      Called x (if when_ v c.slot new then some spec else none) v c.slot new calls ∧
      WroteBut c c' d.progId writes (passedTo x (if when_ v c.slot new then some spec else none) v c.slot new) ∧
      ∃ post, entry h getClockSlot dupErr ACC_MEM_LO (start c ms sg ix d.progId cpi linked returns) = .ok () post ∧
        post.cpiCalls = calls ∧ c' = commitIx c ms sg post ∧ EndAccepted c ms sg d.progId post := by
  intro x writes
  have done := works h safe bound d policy unlinked entryIs signed bounds count unique long sat apart read computed
    (dupErr := dupErr) (fun s at_ => by
      rw [declared]
      cases yes : when_ v c.slot new with
      | false => exact ⟨s, rfl, at_.synced.1.endAccepted⟩
      | true =>
        obtain ⟨done, ran⟩ := callSucceeds yes s at_
        have full : ∀ i, (canonical (ix := ix) (sg := sg) bounds d.progId).nonDup (prefixIndex n count i) = true :=
          fun i => (⟨bounds, unique⟩ : StrictInput.Prefix n c ms sg ix d.progId).full _ i.isLt
        exact ⟨done, ran, (at_.synced_call sized bounds full ran).1.endAccepted⟩)
  obtain ⟨_, last, c', post, _, _, step, run, commit, success, _, _, sameCalls, accepted⟩ := done
  obtain ⟨_, v', new', _, _, read', computed', _, called, wrote, -⟩ :=
    ran_call h safe bound sized declared bounds success fits
  have value : v' = v := by
    have passes : (h c.slot).read.eval x = .ok v := read
    exact Except.ok.inj (read'.symm.trans passes)
  subst value
  have result : new' = new := Except.ok.inj (computed'.symm.trans computed)
  subst result
  exact ⟨last.cpiCalls, c', step, called, wrote, post, run, sameCalls, commit, accepted⟩

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.Handler."

end Handler
end LeanSVM.Verify
