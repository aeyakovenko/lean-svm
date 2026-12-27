import LeanSVM.Verify.StepLoop
import LeanSVM.Verify.StepMemory
import LeanSVM.Verify.TransactionHandlerWorks

/-!
# A handler whose `after` is a loop of steps (lean-svm#188)

The handler checks its accounts and reads as any handler does, stores its header words, and then runs `body` for
`count` steps, all in one account, `table`. What the program promises is `step`: from the instruction data and the
table's bytes, as the steps before left them, to the new bytes, or an error.

An author proves one thing, `Loop.Refines`: in memory, `body` does what `step` says. `ran` and `works` then speak of
the accounts on the chain only.
-/
set_option autoImplicit false

namespace LeanSVM.Verify.StepHandler
open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.ConstructiveChainAuto
open LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.DslMultiWrite LeanSVM.Verify.PassedWalk LeanSVM.Verify.Handler
  LeanSVM.Verify.HandlerContract

/-- What an author writes. `body` is the compiled form of `step`. -/
structure Loop (n : Nat) (α : Type) where
  table : Fin n
  count : α → UInt64
  step : α → ByteArray → Nat → ByteArray → Except UInt64 ByteArray
  /-- One step, given where the table's data and the instruction data are. -/
  body : α → Ptr → Ptr → UInt64 → SolanaM Unit
  /-- What the handler's checks give and the step relies on: sizes, and that `a` was read from `x`. The default
  `True` asks nothing. `Checked` proves it from the specs and the read, so it assumes nothing about the input. -/
  valid : α → Inputs (Fin n) → Prop := fun _ _ => True

variable {n : Nat} {α : Type}

/-- The `after` of the handler. -/
@[inline, dsl_unroll] def Loop.after (l : Loop n α) (a : α) (p : Query.Cursor (Fin n)) : SolanaM Unit :=
  -- the pointers are taken out of the cursor once: the loop itself is not unrolled
  let table := AccountView.dataPtr (p.slot l.table)
  let ix := p.ix.ptr
  StepLoop.steps (l.body a table ix) 0 (l.count a)

/-- Memory `s` shows the instruction data of `x` and, at the table account of `p`, the bytes `table`. -/
structure Ready (x : Inputs (Fin n)) (t : Fin n) (p : Query.Cursor (Fin n)) (table : ByteArray) (s : SvmState) :
    Prop where
  size : table.size = (x.acct t).data.size
  holds : table = readByteArray s (AccountView.dataPtr (p.slot t)) table.size
  room : (AccountView.dataPtr (p.slot t)).toNat + table.size < 2 ^ 64
  ix : x.ix = readByteArray s p.ix.ptr x.ix.size
  ixRoom : p.ix.ptr.toNat + x.ix.size ≤ 2 ^ 64
  len : p.ix.len = UInt64.ofNat x.ix.size

/-- The one thing to prove about `body`: in such a memory, step `j` does what `step` says. -/
def Loop.Refines (l : Loop n α) : Prop :=
  ∀ (a : α) (x : Inputs (Fin n)) (p : Query.Cursor (Fin n)) (j : UInt64), l.valid a x → j < l.count a →
    ∀ (table : ByteArray) (s : SvmState), Ready x l.table p table s →
      StepLoop.Runs (fun new s' => Stepped (AccountView.dataPtr (p.slot l.table)) table new s s')
        (l.body a (AccountView.dataPtr (p.slot l.table)) p.ix.ptr j) s
        ((l.step a x.ix j.toNat table).map (((), ·)))

/-- The table after all the steps. -/
def Loop.result (l : Loop n α) (a : α) (ix table : ByteArray) : Except UInt64 ByteArray :=
  (List.range (l.count a).toNat).foldlM (fun t j => l.step a ix j t) table

/-! ## The two statements

`h` is the handler without its loop: specs, read, the header words (`fields`) and the log line. `withLoop h l` adds the
loop. The one account that the handler writes is the table. -/

variable {len : UInt64} {β : Type}

@[inline, dsl_unroll] def withLoop (h : UInt64 → Handler 1 (Fin n) len α β) (l : Loop n α) :
    UInt64 → Handler 1 (Fin n) len α β :=
  fun slot => { h slot with targets := fun _ => l.table, after := fun a _ _ p => l.after a p }

/-- What the loop starts from: the table with the header words stored. -/
def startTable (h : UInt64 → Handler 1 (Fin n) len α β) (l : Loop n α) (x : Inputs (Fin n)) (a : α) (slot : UInt64)
    (new : β) : ByteArray :=
  DslLifecycle.applyWordsBytes (x.acct l.table).data ((h slot).fields 0 a slot new).words

/-- Only the table account changes, and only its data. -/
def Changes (c c' : Chain) (key : Pubkey) (data : ByteArray) : Prop :=
  c'.acctOrEmpty key = { c.acctOrEmpty key with data := data } ∧
    (∀ q, q ≠ key → c'.acctOrEmpty q = c.acctOrEmpty q) ∧ c'.slot = c.slot

/-- What passed the handler's checks is `valid` for the loop. -/
def Checked (h : UInt64 → Handler 1 (Fin n) len α β) (l : Loop n α) : Prop :=
  ∀ (slot : UInt64) (x : Inputs (Fin n)) (a : α), (∀ p ∈ (h slot).specs, p.2.Sat x p.1) →
    (h slot).read.eval x = .ok a → l.valid a x

/-- Success gives the fold: the checks passed, every step succeeded, and the account holds the last table. -/
def Ran (h : UInt64 → Handler 1 (Fin n) len α β) (l : Loop n α) : Prop :=
  ∀ (c c' : Chain) (ms : List TxAccMeta) (sg : List Pubkey) (ix : ByteArray) (pid : Pubkey) (dupErr : UInt64)
    (calls : List CpiCall), AgaveTxBounds c ms sg ix →
    RanCalling (Handler.entry (withLoop h l) getClockSlot dupErr) c ms sg ix pid c' calls →
    ∃ count : n ≤ ms.length,
      let x := trailingInputs c ms sg ix pid (prefixIndex n count) n
      ∃ (a : α) (new : β) (table : ByteArray),
        (∀ p ∈ (h c.slot).specs, p.2.Sat x p.1) ∧ (h c.slot).read.eval x = .ok a ∧
        ((h c.slot).compute a c.slot).eval = .ok new ∧
        l.result a ix (startTable h l x a c.slot new) = .ok table ∧ calls = [] ∧
        Changes c c' (x.key l.table) table

/-- The fold succeeds, so the call does. `d` is how the program is deployed and run. -/
def Works (h : UInt64 → Handler 1 (Fin n) len α β) (l : Loop n α) : Prop :=
  ∀ (c : Chain) (ms : List TxAccMeta) (sg : List Pubkey) (ix : ByteArray) (dupErr : UInt64) (d : Deployment)
    (cpi : VerifyCpiHandler) (linked : List (List UInt8)) (returns : Handler.ReturnData),
    CpiPolicyNested d.progId cpi → PinnedUnlinked linked →
    d.entrypoint ACC_MEM_LO (Handler.start c ms sg ix d.progId cpi linked returns) =
      Handler.entry (withLoop h l) getClockSlot dupErr ACC_MEM_LO
        (Handler.start c ms sg ix d.progId cpi linked returns) →
    ExtendedSignerOk d.isOffCurve d.userSigns d.pdaSigns sg → AgaveTxBounds c ms sg ix →
    ∀ count : n ≤ ms.length, ((ms.take n).map TxAccMeta.key).Nodup → len.toNat ≤ ix.size →
    let x := trailingInputs c ms sg ix d.progId (prefixIndex n count) n
    ∀ (a : α) (new : β) (table : ByteArray),
      (∀ p ∈ (h c.slot).specs, p.2.Sat x p.1) →
      (∀ p ∈ (h c.slot).distinct, x.key p.1 ≠ x.key p.2) →
      (h c.slot).read.eval x = .ok a → ((h c.slot).compute a c.slot).eval = .ok new →
      l.result a ix (startTable h l x a c.slot new) = .ok table →
      ∃ c', EntryStep d c (.ours ms sg ix []) c' ∧ Changes c c' (x.key l.table) table


/-! ## The handler -/

theorem Runs.imp {σ α : Type} {P Q : σ → SvmState → Prop} {m : SolanaM α} {s : SvmState} {r : Except UInt64 (α × σ)}
    (runs : StepLoop.Runs P m s r) (weaker : ∀ next post, P next post → Q next post) : StepLoop.Runs Q m s r := by
  cases r with
  | error e => exact runs
  | ok v =>
    obtain ⟨post, ran, held⟩ := runs
    exact ⟨post, ran, weaker _ _ held⟩

section handler
variable {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}
  {h : UInt64 → Handler 1 (Fin n) len α β} {l : Loop n α}

/-- The data of the accounts with `table` at the table account `j`. -/
def holding (b : TxSlotBundle c ms sg ix pid ms.length) (j : Fin ms.length) (table : ByteArray) :
    Fin ms.length → ByteArray := fun i => if i = j then table else (b.acct i).data

/-- From the state in which the accounts are as passed, the handler stores its header words and runs the loop. The
account it stores into is passed writable. -/
theorem run_loop (bounds : AgaveTxBounds c ms sg ix) (safe : (withLoop h l c.slot).toUpdateN.Safe)
    (bound : (withLoop h l c.slot).toUpdateN.Bounded) (count : n ≤ ms.length)
    (full : ∀ j : Fin n, (canonical (ix := ix) (sg := sg) bounds pid).nonDup (prefixIndex n count j) = true)
    (long : len.toNat ≤ ix.size) {a : α} {new : β}
    (sat : ∀ p ∈ (h c.slot).specs, p.2.Sat (trailingInputs c ms sg ix pid (prefixIndex n count) n) p.1)
    (apart : ∀ p ∈ (h c.slot).distinct, (trailingInputs c ms sg ix pid (prefixIndex n count) n).key p.1 ≠
      (trailingInputs c ms sg ix pid (prefixIndex n count) n).key p.2)
    (read : (h c.slot).read.eval (trailingInputs c ms sg ix pid (prefixIndex n count) n) = .ok a)
    (computed : ((h c.slot).compute a c.slot).eval = .ok new) {w : SvmState}
    (frame : MemStackOr (canonical (ix := ix) (sg := sg) bounds pid).sPre w (fun _ => False)) :
    let b := canonical (ix := ix) (sg := sg) bounds pid
    let x := trailingInputs c ms sg ix pid (prefixIndex n count) n
    let j := prefixIndex n count l.table
    let cur := trailingCursor b (prefixIndex n count) n
    metaIsWritable ms (b.key j) = true ∧ (b.acct j).owner = pid ∧
      ∃ before : SvmState, Mem b (holding b j (startTable h l x a c.slot new)) before ∧
        (startTable h l x a c.slot new).size = (b.acct j).data.size ∧ before.cpiCalls = w.cpiCalls ∧
        (withLoop h l c.slot).run (pure c.slot) cur w =
          (l.after a cur >>= fun _ => ((h c.slot).event a c.slot new).emit) before := by
  intro b x j cur
  have decodes := decodeTrailing (l := len.toNat) b (prefixIndex n count) full (t := w) frame long n count
  have passes : (withLoop h l c.slot).toUpdateN.read.eval x = .ok a :=
    (guardedRead_eval_ok_iff _ _ _ _ x a).mpr ⟨sat, apart, read⟩
  have readRun : (withLoop h l c.slot).toUpdateN.read.run cur w = .ok a w := by
    rw [(withLoop h l c.slot).toUpdateN.read.valid decodes (bound x long)]
    change Query.result w ((withLoop h l c.slot).toUpdateN.read.eval x) = .ok a w
    rw [passes]
    rfl
  have evaluated : (withLoop h l c.slot).toUpdateN.eval x c.slot =
      .ok (fun _ => ((h c.slot).fields 0 a c.slot new).words) :=
    ((withLoop h l c.slot).toUpdateN.eval_ok x c.slot _).mpr
      ⟨long, a, passes, new, computed, by
        funext i
        rw [Subsingleton.elim i 0]
        rfl⟩
  obtain ⟨-, each⟩ := safe x c.slot _ evaluated
  obtain ⟨writable, owned, fit⟩ := each 0
  have saw : Saw x c ms sg ix pid := by
    have s := Saw.of_inputs (c := c) (sg := sg) (ix := ix) (pid := pid) count
    exact ⟨s.keys, s.acct, s.writable, s.signer, s.data, s.program⟩
  have keyIs : x.key l.table = b.key j := rfl
  have dataIs : (x.acct l.table).data = (b.acct j).data := by
    rw [saw.acct l.table]
    rfl
  have fits : Contract.Fits ((fun i => (b.acct i).data) j).size ((h c.slot).fields 0 a c.slot new).words := by
    change Contract.Fits (b.acct j).data.size _
    rw [← dataIs]
    exact fit
  have mem := (Mem.start (b := b) frame).write (full l.table) fits
  have mine : (b.acct j).owner = pid := by
    have at_ : (x.acct l.table).owner = pid := owned.trans saw.program
    rw [saw.acct l.table] at at_
    exact at_
  refine ⟨keyIs ▸ saw.writable l.table ▸ writable, mine,
    Contract.writeWords (b.dataPtr j) w ((h c.slot).fields 0 a c.slot new).words, ?_, ?_, ?_, ?_⟩
  · unfold holding startTable
    rw [dataIs]
    exact mem
  · unfold startTable
    rw [DslLifecycle.applyWordsBytes_size, dataIs]
  · rw [show Contract.writeWords (b.dataPtr j) w ((h c.slot).fields 0 a c.slot new).words =
      writeWordsN 1 (fun _ => b.dataPtr j) (fun _ => ((h c.slot).fields 0 a c.slot new).words) w from rfl,
      writeWordsN_mem_only]
  · have length : cur.ix.len >= len := by
      rw [ge_iff_le, UInt64.le_iff_toNat_le]
      exact b.ixSlice_len_toNat.symm ▸ long
    have enough : SolanaM.require (decide (cur.ix.len >= len)) Err.invalidInstructionData w = .ok () w :=
      (require_ok_iff ..).mpr ⟨decide_eq_true length, rfl⟩
    unfold Handler.run
    refine (CheckedDispatch.bind_ok enough).trans ?_
    refine (CheckedDispatch.bind_ok readRun).trans ?_
    refine (CheckedDispatch.bind_ok (show (pure c.slot : SolanaM UInt64) w = .ok c.slot w from rfl)).trans ?_
    refine (CheckedDispatch.bind_ok (show ((withLoop h l c.slot).compute a c.slot).run w = .ok new w by
      rw [Scalar.valid]
      change result w ((h c.slot).compute a c.slot).eval = _
      rw [computed]
      rfl)).trans ?_
    rw [emitTargets_valid, wordStoresN_run]
    rfl

/-- The loop, from memory that holds `table`. -/
theorem loop_runs (refines : l.Refines) (bounds : AgaveTxBounds c ms sg ix) (count : n ≤ ms.length)
    (full : ∀ j : Fin n, (canonical (ix := ix) (sg := sg) bounds pid).nonDup (prefixIndex n count j) = true)
    (a : α) (valid : l.valid a (trailingInputs c ms sg ix pid (prefixIndex n count) n)) {table : ByteArray}
    {s : SvmState} :
    let b := canonical (ix := ix) (sg := sg) bounds pid
    let j := prefixIndex n count l.table
    Mem b (holding b j table) s → table.size = (b.acct j).data.size → s.cpiCalls = [] →
      StepLoop.Runs (fun new post => Mem b (holding b j new) post ∧ new.size = (b.acct j).data.size ∧
          post.cpiCalls = []) (l.after a (trailingCursor b (prefixIndex n count) n)) s
        ((l.result a ix table).map (((), ·))) := by
  intro b j mem size silent
  refine StepLoop.steps_runs _ _ _ _ (fun k below model t holds => ?_) table s ⟨mem, size, silent⟩
  obtain ⟨mem, size, silent⟩ := holds
  have nodup : b.nonDup j = true := full l.table
  have saw : Saw (trailingInputs c ms sg ix pid (prefixIndex n count) n) c ms sg ix pid := by
    have s := Saw.of_inputs (c := c) (sg := sg) (ix := ix) (pid := pid) count
    exact ⟨s.keys, s.acct, s.writable, s.signer, s.data, s.program⟩
  have here : holding b j model j = model := ite_eq_left rfl
  have held := mem.data j nodup
  rw [here, ← size] at held
  have ready : Ready (trailingInputs c ms sg ix pid (prefixIndex n count) n) l.table
      (trailingCursor b (prefixIndex n count) n) model t := by
    refine ⟨?_, held.symm, ?_, ?_, ?_, ?_⟩
    · rw [size, saw.acct l.table]
      rfl
    · have := (data_bounds nodup).2
      change (b.dataPtr j).toNat + model.size < 2 ^ 64
      omega
    · rw [saw.data]
      exact ix_holds mem
    · rw [saw.data]
      exact ix_room (b := b)
    · rw [saw.data]
      rfl
  have one := refines a _ _ k valid below model t ready
  rw [saw.data] at one
  refine Runs.imp one fun next post step => ?_
  have step' : Stepped (b.dataPtr j) (holding b j model j) next t post := by
    rw [here]
    exact step
  have after := Mem.stepped mem nodup step'
  have same : (fun i => if i = j then next else holding b j model i) = holding b j next := by
    funext i
    unfold holding
    split
    all_goals rfl
  exact ⟨same ▸ after, step.size.trans size, step.calls.trans silent⟩

/-- The accounts on the chain after a run that left `table` in memory. -/
theorem changed (bounds : AgaveTxBounds c ms sg ix) (count : n ≤ ms.length)
    (full : ∀ j : Fin n, (canonical (ix := ix) (sg := sg) bounds pid).nonDup (prefixIndex n count j) = true)
    {table : ByteArray} {done post : SvmState} {logs : List String}
    (writable : metaIsWritable ms
      ((canonical (ix := ix) (sg := sg) bounds pid).key (prefixIndex n count l.table)) = true)
    (mem : Mem (canonical (ix := ix) (sg := sg) bounds pid)
      (holding (canonical bounds pid) (prefixIndex n count l.table) table) done)
    (logged : post = { done with logs := logs }) :
    Changes c (commitIx c ms sg post)
      ((trailingInputs c ms sg ix pid (prefixIndex n count) n).key l.table) table := by
  have encodes := encodes_mem mem (fun i nd => by simp [canonical, nd]) (full l.table)
    (fun i other => ite_eq_right other)
  have accts : ∀ q, (commitIx c ms sg post).accts q = (commitIx c ms sg done).accts q := by
    subst logged
    exact fun q => congrFun (commitIxAcctsGo_logs ms (txAccSpecs c ms sg) done logs 0 ms _ _) q
  have value := fun q => (accts q).trans (commitIx_of_encodes encodes q)
  have held : holding (canonical (ix := ix) (sg := sg) bounds pid) (prefixIndex n count l.table) table
      (prefixIndex n count l.table) = table := ite_eq_left rfl
  have keyIs : (trailingInputs c ms sg ix pid (prefixIndex n count) n).key l.table =
      (canonical (ix := ix) (sg := sg) bounds pid).key (prefixIndex n count l.table) := rfl
  refine ⟨?_, fun q other => ?_, rfl⟩
  · have at_ := value ((canonical (ix := ix) (sg := sg) bounds pid).key (prefixIndex n count l.table))
    simp only [writable, ↓reduceIte, held] at at_
    rw [keyIs]
    unfold Chain.acctOrEmpty
    rw [at_]
    rfl
  · rw [keyIs] at other
    have at_ := value q
    simp only [other, ↓reduceIte] at at_
    change (commitIx c ms sg post).acctOrEmpty q = c.acctOrEmpty q
    by_cases passed : metaIsWritable ms q = true
    · rw [ite_eq_left passed] at at_
      conv => lhs; unfold Chain.acctOrEmpty
      rw [at_]
    · rw [ite_eq_right passed] at at_
      unfold Chain.acctOrEmpty
      rw [at_]

end handler

/-- `ran` from the state the instruction starts in, for any handler of calls: the loop makes none, so no rule about
called programs is needed. -/
theorem ran_at (h : UInt64 → Handler 1 (Fin n) len α β) (l : Loop n α)
    (safe : ∀ slot, (withLoop h l slot).toUpdateN.Safe) (bound : ∀ slot, (withLoop h l slot).toUpdateN.Bounded)
    (refines : l.Refines) (checked : Checked h l) {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} {dupErr : UInt64} {st post : SvmState} (bounds : AgaveTxBounds c ms sg ix)
    (same : st.mem = (serializeTx c ms sg ix pid).mem) (stack : st.stackSp = STACK_MEM_HI) (now : st.slot = c.slot)
    (none : st.cpiCalls = []) (run : Handler.entry (withLoop h l) getClockSlot dupErr ACC_MEM_LO st = .ok () post)
    (fits : n < 2 ^ 64 := by decide) :
    ∃ count : n ≤ ms.length,
      let x := trailingInputs c ms sg ix pid (prefixIndex n count) n
      ∃ (a : α) (new : β) (table : ByteArray),
        (∀ p ∈ (h c.slot).specs, p.2.Sat x p.1) ∧ (h c.slot).read.eval x = .ok a ∧
        ((h c.slot).compute a c.slot).eval = .ok new ∧
        l.result a ix (startTable h l x a c.slot new) = .ok table ∧ post.cpiCalls = [] ∧
        Changes c (commitIx c ms sg post) (x.key l.table) table ∧
        -- and the memory that the run leaves: that table at its account, every other account's data as passed
        let b := canonical (ix := ix) (sg := sg) bounds pid
        let j := prefixIndex n count l.table
        metaIsWritable ms (b.key j) = true ∧ (b.acct j).owner = pid ∧ Mem b (holding b j table) post := by
  obtain ⟨count, distinct⟩ := StrictInput.Prefix.of_ok dupErr bounds same fits run
  have valid : ValidSerializedInput st ACC_MEM_LO distinct.slots.specs (UInt64.ofNat ix.size) := by
    have v := validSerializedInput_of_mem_eq same (serializeTx_valid_input_of_bounds c ms sg ix pid bounds)
    rwa [TxSlotBundle.specs]
  have full : ∀ j : Fin n, distinct.slots.nonDup (prefixIndex n count j) = true := fun j => distinct.full _ j.isLt
  obtain ⟨value, w, clock, rfl⟩ := fwd_getClockSlot_at_entry st stack
  have shape := getClockSlot_frame clock.run
  have route : Handler.entry (withLoop h l) getClockSlot dupErr ACC_MEM_LO st =
      (withLoop h l st.slot).run (pure st.slot) (trailingCursor distinct.slots (prefixIndex n count) n) w := by
    unfold Handler.entry
    rw [withPrefixTrailing_run n dupErr _ distinct.slots valid count full]
    exact CheckedDispatch.bind_ok clock.run
  rw [route, now] at run
  have frame : MemStackOr (canonical (ix := ix) (sg := sg) bounds pid).sPre w (fun _ => False) :=
    fun a ha => (clock.mem a ha).trans (congrFun same a)
  have isCanonical : distinct.slots = canonical bounds pid := rfl
  rw [isCanonical] at run full
  -- the checks that a successful run passed
  have long : len.toNat ≤ ix.size := by
    refine Decidable.byContradiction fun short => ?_
    have failed : ¬ (trailingCursor (canonical (ix := ix) (sg := sg) bounds pid)
        (prefixIndex n count) n).ix.len >= len := by
      rw [ge_iff_le, UInt64.le_iff_toNat_le]
      exact (canonical (ix := ix) (sg := sg) bounds pid).ixSlice_len_toNat.symm ▸ short
    unfold Handler.run at run
    simp only [Bind.bind, SolanaM.bind, SolanaM.require, decide_eq_false failed] at run
    cases run
  let x := trailingInputs c ms sg ix pid (prefixIndex n count) n
  have decodes := decodeTrailing (l := len.toNat) (canonical (ix := ix) (sg := sg) bounds pid) (prefixIndex n count)
    full (t := w) frame long n count
  have readIs : (withLoop h l c.slot).toUpdateN.read.run
      (trailingCursor (canonical bounds pid) (prefixIndex n count) n) w =
        Query.result w ((withLoop h l c.slot).toUpdateN.read.eval x) :=
    (withLoop h l c.slot).toUpdateN.read.valid decodes (bound c.slot x long)
  have enough : SolanaM.require (decide ((trailingCursor (canonical (ix := ix) (sg := sg) bounds pid)
      (prefixIndex n count) n).ix.len >= len)) Err.invalidInstructionData w = .ok () w := by
    refine (require_ok_iff ..).mpr ⟨decide_eq_true ?_, rfl⟩
    rw [ge_iff_le, UInt64.le_iff_toNat_le]
    exact (canonical (ix := ix) (sg := sg) bounds pid).ixSlice_len_toNat.symm ▸ long
  have rest := run
  unfold Handler.run at rest
  replace rest := (CheckedDispatch.bind_ok enough).symm.trans rest
  obtain ⟨a, s1, readRun, rest⟩ := (LeanSVM.Verify.bind_ok_iff ..).mp rest
  rw [readIs] at readRun
  cases passes : (withLoop h l c.slot).toUpdateN.read.eval x with
  | error e =>
    rw [passes] at readRun
    cases readRun
  | ok a' =>
    rw [passes] at readRun
    cases readRun
    obtain ⟨sat, apart, read⟩ := (guardedRead_eval_ok_iff _ _ _ _ x _).mp passes
    obtain ⟨slot, s2, slotRun, rest⟩ := (LeanSVM.Verify.bind_ok_iff ..).mp rest
    cases slotRun
    obtain ⟨new, s3, computeRun, -⟩ := (LeanSVM.Verify.bind_ok_iff ..).mp rest
    rw [Scalar.valid] at computeRun
    change result w ((h c.slot).compute _ c.slot).eval = _ at computeRun
    cases computed : ((h c.slot).compute a c.slot).eval with
    | error e =>
      rw [computed] at computeRun
      cases computeRun
    | ok new' =>
      rw [computed] at computeRun
      cases computeRun
      obtain ⟨writable, mine, before, mem, size, silent, whole⟩ :=
        run_loop bounds (safe c.slot) (bound c.slot) count full long sat apart read computed frame
      rw [whole] at run
      have quiet : before.cpiCalls = [] := by
        rw [silent, shape]
        exact none
      have loops := loop_runs refines bounds count full a (checked _ _ _ sat read) mem size quiet
      cases folded : l.result a ix (startTable h l x a c.slot new) with
      | error e =>
        rw [folded] at loops
        obtain ⟨failed, loop⟩ := loops
        simp only [Bind.bind, SolanaM.bind, loop] at run
        cases run
      | ok table =>
        rw [folded] at loops
        obtain ⟨done, loop, held, -, calls_⟩ := loops
        replace run := (CheckedDispatch.bind_ok loop).symm.trans run
        have logs : ∃ lg, post = { done with logs := lg } := by
          obtain ⟨last, log, -⟩ := Contract.logged ((h c.slot).event a c.slot new).id ((h c.slot).event a c.slot new).a
            ((h c.slot).event a c.slot new).b ((h c.slot).event a c.slot new).c ((h c.slot).event a c.slot new).d done
          have r := log.run
          have same_ : post = last := by
            have both := run.symm.trans r
            cases both
            rfl
          subst same_
          cases r
          exact ⟨_, rfl⟩
        obtain ⟨lg, logged⟩ := logs
        refine ⟨count, a, new, table, sat, read, computed, folded, ?_,
          changed bounds count full writable held logged, writable, mine,
          by rw [logged]; exact ⟨held.size, held.data, held.rest⟩⟩
        rw [logged]
        exact calls_

theorem ran (h : UInt64 → Handler 1 (Fin n) len α β) (l : Loop n α)
    (safe : ∀ slot, (withLoop h l slot).toUpdateN.Safe) (bound : ∀ slot, (withLoop h l slot).toUpdateN.Bounded)
    (refines : l.Refines) (checked : Checked h l) (fits : n < 2 ^ 64 := by decide) : Ran h l := by
  intro c c' ms sg ix pid dupErr calls bounds ran
  obtain ⟨st, post, same, stack, now, -, none, -, -, -, -, -, -, run, rfl, recorded⟩ := ran
  obtain ⟨count, a, new, table, sat, read, computed, folded, silent, changes, -⟩ :=
    ran_at h l safe bound refines checked bounds same stack now none run fits
  exact ⟨count, a, new, table, sat, read, computed, folded, recorded ▸ silent, changes⟩

/-- `works`, with the run itself: what a test of one instruction asks for. -/
theorem works_run (h : UInt64 → Handler 1 (Fin n) len α β) (l : Loop n α)
    (safe : ∀ slot, (withLoop h l slot).toUpdateN.Safe) (bound : ∀ slot, (withLoop h l slot).toUpdateN.Bounded)
    (refines : l.Refines) (checked : Checked h l) (c : Chain) (ms : List TxAccMeta) (sg : List Pubkey)
    (ix : ByteArray) (pid : Pubkey) (dupErr : UInt64) (cpi : VerifyCpiHandler) (linked : List (List UInt8))
    (returns : Handler.ReturnData) (bounds : AgaveTxBounds c ms sg ix) (count : n ≤ ms.length)
    (unique : ((ms.take n).map TxAccMeta.key).Nodup) (long : len.toNat ≤ ix.size) :
    let x := trailingInputs c ms sg ix pid (prefixIndex n count) n
    ∀ (a : α) (new : β) (table : ByteArray),
      (∀ p ∈ (h c.slot).specs, p.2.Sat x p.1) →
      (∀ p ∈ (h c.slot).distinct, x.key p.1 ≠ x.key p.2) →
      (h c.slot).read.eval x = .ok a → ((h c.slot).compute a c.slot).eval = .ok new →
      l.result a ix (startTable h l x a c.slot new) = .ok table →
      ∃ last, Handler.entry (withLoop h l) getClockSlot dupErr ACC_MEM_LO
          (Handler.start c ms sg ix pid cpi linked returns) = .ok () last ∧ last.cpiCalls = [] ∧
        Changes c (commitIx c ms sg last) (x.key l.table) table ∧ EndAccepted c ms sg pid last := by
  intro x a new table sat apart read computed folded
  let S : StrictInput.Prefix n c ms sg ix pid := ⟨bounds, unique⟩
  let b : TxSlotBundle c ms sg ix pid ms.length := canonical bounds pid
  have full : ∀ j : Fin n, b.nonDup (prefixIndex n count j) = true := fun j => S.full _ j.isLt
  let st : SvmState := Handler.start c ms sg ix pid cpi linked returns
  have same : st.mem = b.sPre.mem := rfl
  have stack : st.stackSp = STACK_MEM_HI := rfl
  obtain ⟨value, w, clock, rfl⟩ := fwd_getClockSlot_at_entry st stack
  have shape := getClockSlot_frame clock.run
  have valid : ValidSerializedInput st ACC_MEM_LO b.specs (UInt64.ofNat ix.size) := by
    have v' := validSerializedInput_of_mem_eq same (serializeTx_valid_input_of_bounds c ms sg ix pid bounds)
    rwa [TxSlotBundle.specs]
  have frame : MemStackOr b.sPre w (fun _ => False) := fun a ha => (clock.mem a ha).trans (congrFun same a)
  obtain ⟨writable, -, before, mem, size, silent, whole⟩ :=
    run_loop bounds (safe c.slot) (bound c.slot) count full long sat apart read computed frame
  have quiet : before.cpiCalls = [] := by
    rw [silent, shape]
    rfl
  have loops := loop_runs refines bounds count full a (checked _ _ _ sat read) mem size quiet
  rw [folded] at loops
  obtain ⟨done, loop, held, -, calls_⟩ := loops
  obtain ⟨last, log, -⟩ := Contract.logged ((h c.slot).event a c.slot new).id ((h c.slot).event a c.slot new).a
    ((h c.slot).event a c.slot new).b ((h c.slot).event a c.slot new).c ((h c.slot).event a c.slot new).d done
  have run : Handler.entry (withLoop h l) getClockSlot dupErr ACC_MEM_LO st = .ok () last := by
    have route : Handler.entry (withLoop h l) getClockSlot dupErr ACC_MEM_LO st =
        (withLoop h l st.slot).run (pure st.slot) (trailingCursor b (prefixIndex n count) n) w := by
      unfold Handler.entry
      rw [withPrefixTrailing_run n dupErr _ b valid count full]
      exact CheckedDispatch.bind_ok clock.run
    rw [route]
    exact whole.trans ((CheckedDispatch.bind_ok loop).trans log.run)
  have logs : ∃ lg, last = { done with logs := lg } := by
    have r := log.run
    cases r
    exact ⟨_, rfl⟩
  obtain ⟨lg, logged⟩ := logs
  have none : last.cpiCalls = [] := by
    rw [logged]
    exact calls_
  have synced : Synced c ms sg last := Synced.of_data_region (by rw [logged]; exact held.rest)
    (fun J nd => by
      have whole := (PassedCall.every b).hNonDup J nd
      simp [canonical, whole]) none
  exact ⟨last, run, none, changed bounds count full writable held logged, synced.endAccepted⟩

theorem works (h : UInt64 → Handler 1 (Fin n) len α β) (l : Loop n α)
    (safe : ∀ slot, (withLoop h l slot).toUpdateN.Safe) (bound : ∀ slot, (withLoop h l slot).toUpdateN.Bounded)
    (refines : l.Refines) (checked : Checked h l) : Works h l := by
  intro c ms sg ix dupErr d cpi linked returns policy unlinked entryIs signed bounds count unique long x a new table
    sat apart read computed folded
  obtain ⟨last, run, none, changed, accepted⟩ := works_run h l safe bound refines checked c ms sg ix d.progId dupErr cpi
    linked returns bounds count unique long a new table sat apart read computed folded
  refine ⟨commitIx c ms sg last, ?_, changed⟩
  rw [← none]
  exact .ours (cpi := cpi) (linked := linked) (returns := returns) policy signed bounds unlinked (entryIs.trans run)
    rfl accepted

end LeanSVM.Verify.StepHandler
