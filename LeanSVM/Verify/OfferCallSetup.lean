import LeanSVM.Verify.OfferCallStep
import LeanSVM.Verify.PassedWalkRan

/-!
# The start of `main` of an `OfferCall`, up to the ask loop (part A, first half)

`main_setup`: the checks before the loop succeed in the compiled form exactly if they do in the model, and then `main`
goes on as `afterSetup` from a state with a filled frame.
-/
set_option autoImplicit false
namespace LeanSVM.Verify.OfferCall.Rep
open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.HandlerContract LeanSVM.Verify.VerifiedHandler
open LeanSVM.Verify.DslLifecycle
open LeanSVM.Verify.PassedWalk (Window Table View countUsed layout zeroWords saveKeys)
open LeanSVM.Verify.OfferCall.OfferCall
open ConstructiveChainAuto

variable {n : Nat} {len : UInt64} {la lr lm ll : Nat} {α M P L A γ σ o ρ τ φ π μ κ : Type}
  [InMemory α] [InMemory σ] [InMemory γ]
  (h : OfferCall n len la lr lm ll α M P L A γ σ o ρ τ φ π μ κ)

/-- `main` from the ask loop on. -/
def afterSetup (ask step top : UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → SolanaM Unit)
    (call : (Fin n → AccountView) → UInt64 → UInt64 → SolanaM Unit) (slot : UInt64) (a : α) (cur : Cursor (Fin n))
    (taker maker firstT firstM run : UInt64) : SolanaM Unit := do
  ask cur.rest.start firstT firstM run 0
  if h.reads.takerAll then
    let used ← countUsed firstT h.reads.taker.count
      (layout h.reads.taker.size h.reads.taker.used h.reads.taker.id) 0 0
    SolanaM.require (used == (← loadU64 run 48)) h.reads.err
  if h.reads.makerAll then
    let used ← countUsed firstM h.reads.maker.count
      (layout h.reads.maker.size h.reads.maker.used h.reads.maker.id) 0 0
    SolanaM.require (used == (← loadU64 run 56)) h.reads.err
  send h call slot a cur run
  storeU64 run 32 0
  step cur.rest.start firstT firstM run 0
  let g ← InMemory.load (α := γ) (run + 288)
  let s ← (h.atEnd.settle (← InMemory.load (run + 192)) a g).run
  InMemory.store (run + 192) s
  match h.atEnd.topUp with
  | Option.none => pure ()
  | Option.some _ => top cur.rest.start firstT firstM run 0
  finish h a g taker maker firstT firstM run

/-! ## Words written into the frame -/

/-- The words that hold the keys of `backRefs`. -/
def keyWords (slot : Fin n → AccountView) : List (UInt64 × Fin n) → UInt64 → Contract.Words
  | [], _ => []
  | (_, i) :: rest, at_ => (at_, AccountView.keyPtr (slot i)) :: keyWords slot rest (at_ + 8)

theorem saveKeys_run (slot : Fin n → AccountView) (run : Ptr) : ∀ (refs : List (UInt64 × Fin n)) (at_ : UInt64)
    (s : SvmState), saveKeys slot refs at_ run s = .ok () (Contract.writeWords run s (keyWords slot refs at_))
  | [], _, _ => rfl
  | (_, i) :: rest, at_, s => by
    rw [saveKeys]
    refine (CheckedDispatch.bind_ok (show storeU64 run at_ (AccountView.keyPtr (slot i)) s =
      .ok () (s.writeU64 (run + at_) (AccountView.keyPtr (slot i))) from rfl)).trans ?_
    exact saveKeys_run slot run rest (at_ + 8) _

/-- Zero words leave zeros. -/
theorem zeros_bytes (ba : ByteArray) : ∀ (m : Nat), 8 * m ≤ ba.size → ba.size < 2 ^ 64 → ∀ i, i < 8 * m →
    byteArrayRead (applyWordsBytes ba ((List.range m).map fun k => (UInt64.ofNat (8 * k), 0))) i = 0
  | 0, _, _, i, lt => absurd lt (by omega)
  | m + 1, room, small, i, lt => by
    rw [List.range_succ, List.map_append, applyWordsBytes_append, List.map_cons, List.map_nil,
      TypedRecord.applyWordsBytes_cons, TypedRecord.applyWordsBytes_nil,
      UInt64.toNat_ofNat_of_lt' (show 8 * m < 2 ^ 64 by omega)]
    by_cases here : 8 * m ≤ i
    · rw [TypedRecord.read8_in _ _ _ _ ⟨here, by omega, by rw [applyWordsBytes_size]; omega⟩]
      simp
    · rw [TypedRecord.read8_out _ _ _ _ (by omega)]
      exact zeros_bytes ba m (by omega) small i (by omega)

/-! ## What the passed accounts look like in memory, before the loop -/

variable {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}

/-- At passed account `p`, in every state that differs from the input on the stack only. -/
theorem passed_at {count : n ≤ ms.length} {b : TxSlotBundle c ms sg ix pid ms.length}
    (full : ∀ j : Fin n, b.nonDup (prefixIndex n count j) = true) {t : SvmState}
    (frame : MemStackOr b.sPre t (fun _ => False)) (long : len.toNat ≤ ix.size) {p : Nat}
    (lt : p < (trailingEntries c ms sg n).length) :
    let e := (trailingEntries c ms sg n)[p]
    (∀ err, AccountView.requireNonDup (b.slotPtr (n + p)) err t = if e.dup then .err err t else .ok () t) ∧
      (e.dup = false → ReadsAs t (b.slotPtr (n + p)) e) ∧
      AccountView.nextCursor (b.slotPtr (n + p)) t = .ok (b.slotPtr (n + p + 1)) t := by
  have inMs := PassedWalk.passed_lt lt
  have walks := (decodeTrailing (l := len.toNat) b (prefixIndex n count) full (t := t) frame long (n + p)
    (by omega)).restWalk
  have split : (trailingInputs c ms sg ix pid (prefixIndex n count) (n + p)).rest =
      (trailingEntries c ms sg n)[p] :: trailingEntries c ms sg (n + p + 1) := by
    change trailingEntries c ms sg (n + p) = _
    rw [PassedWalk.passed_get lt]
    unfold trailingEntries
    rw [List.drop_eq_getElem_cons (by simpa using inMs), List.map_cons, List.getElem_finRange]
    rfl
  rw [split] at walks
  obtain ⟨marker, reads, _⟩ := walks
  exact ⟨marker, reads, nextCursor_slot b frame inMs⟩

/-! ## The set-up -/

theorem bind_err {β γ' : Type} {x : SolanaM β} {f : β → SolanaM γ'} {s s' : SvmState} {code : UInt64}
    (first : x s = .err code s') : (x >>= f) s = .err code s' := by
  simp only [Bind.bind, SolanaM.bind, first]

/-- What `main` checks before the ask loop, in its order. -/
def preEval (x : Query.Inputs (Fin n)) : Except UInt64 α :=
  if h.reads.max < x.rest.length then .error h.reads.err
  else if x.ix.size < h.reads.legFirst + x.rest.length * ll then .error Err.invalidInstructionData
  else (guardedRead h.reads.specs Err.invalidAccountData h.reads.distinct h.reads.read).eval x

/-- The frame as the set-up leaves it: below `run + stackSize` what is written here, and zeros everywhere else. -/
def framed (slot : Fin n → AccountView) (cur_pid cur_ix : Ptr) (count : UInt64) (run : Ptr) (s : SvmState) : SvmState :=
  Contract.writeWords run s
    ([(0, cur_pid), (8, AccountView.dataPtr (slot h.asks.answers)), (16, count), (40, cur_ix)] ++
      keyWords slot h.reads.backRefs 64)

theorem writeWords_append (p : Ptr) : ∀ (a b : Contract.Words) (s : SvmState),
    Contract.writeWords p s (a ++ b) = Contract.writeWords p (Contract.writeWords p s a) b
  | [], _, _ => rfl
  | f :: a, b, s => writeWords_append p a b (s.writeU64 (p + f.1) f.2)

variable (ask step top : UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → SolanaM Unit)
  (call : (Fin n → AccountView) → UInt64 → UInt64 → SolanaM Unit) (room : Nat)

/-- The state where the ask loop begins. -/
def loopStart (slot : Fin n → AccountView) (pidPtr ixPtr : Ptr) (count : UInt64) (run : Ptr) (a : α) (time : UInt64)
    (w : SvmState) : SvmState :=
  InMemory.write (InMemory.write
    (framed h slot pidPtr ixPtr count run
      (Contract.writeWords run { w with stackSp := run }
        ((List.range (stackSize h / 8)).map fun k => (UInt64.ofNat (8 * k), 0))))
    (run + 96) a) (run + 192) (h.asks.start a time)

theorem main_setup (bounds : AgaveTxBounds c ms sg ix) (count : n ≤ ms.length)
    (full : ∀ j : Fin n, (canonical (ix := ix) bounds pid).nonDup (prefixIndex n count j) = true)
    (long : len.toNat ≤ ix.size) (small : h.reads.legFirst + 16 * ll < 2 ^ 64) (most : h.reads.max ≤ 16)
    (fits : stackSize h + room ≤ 4096)
    (bounded : ∀ x : Query.Inputs (Fin n), len.toNat ≤ x.ix.size →
      (guardedRead h.reads.specs Err.invalidAccountData h.reads.distinct h.reads.read).bounded x)
    {st : SvmState} (same : st.mem = (serializeTx c ms sg ix pid).mem) (stack : st.stackSp = STACK_MEM_HI) :
    let b := canonical (ix := ix) bounds pid
    let cur : Query.Cursor (Fin n) := trailingCursor b (prefixIndex n count) n
    let x := trailingInputs c ms sg ix pid (prefixIndex n count) n
    let run : Ptr := STACK_MEM_HI - 40 - ((UInt64.ofNat (stackSize h + room) + 7) &&& 0xFFFFFFFFFFFFFFF8)
    let taker := AccountView.dataPtr (cur.slot h.reads.taker.acc)
    let maker := AccountView.dataPtr (cur.slot h.reads.maker.acc)
    ∃ w : SvmState, w = { st with mem := w.mem, stackSp := STACK_MEM_HI - 40 } ∧
      (∀ y : Ptr, STACK_MEM_HI.toNat ≤ y.toNat → w.mem y = b.sPre.mem y) ∧
      match preEval h x with
      | .ok a => main h ask step top call room getClockSlot ACC_MEM_LO st =
          afterSetup h ask step top call st.slot a cur taker maker (taker + h.reads.taker.first)
            (maker + h.reads.maker.first) run
            (loopStart h cur.slot cur.pid cur.ix.ptr cur.rest.count run a st.slot w)
      | .error _ => ∃ code s', main h ask step top call room getClockSlot ACC_MEM_LO st = .err code s' := by
  intro b cur x run taker maker
  obtain ⟨value, w0, clock, slotIs⟩ := fwd_getClockSlot_at_entry st stack
  have shape := getClockSlot_frame clock.run
  rw [stack] at shape
  have frame : MemStackOr b.sPre w0 (fun _ => False) := fun a ha => (clock.mem a ha).trans (congrFun same a)
  have above : ∀ y : Ptr, STACK_MEM_HI.toNat ≤ y.toNat → w0.mem y = b.sPre.mem y := fun y hy =>
    (frame y fun low => Nat.not_le.mpr (show y.toNat < STACK_MEM_HI.toNat from by
      rcases low with low | low
      · exact low
      · exact low.elim) hy)
  refine ⟨w0, shape, above, ?_⟩
  have decodes := decodeTrailing (l := len.toNat) b (prefixIndex n count) full (t := w0) frame long n count
  have countIs : cur.rest.count.toNat = x.rest.length := decodes.restCount
  have ixLen : cur.ix.len.toNat = ix.size := b.ixSlice_len_toNat
  have enough : SolanaM.require (decide (cur.ix.len ≥ len)) Err.invalidInstructionData w0 = .ok () w0 := by
    have ge : decide (cur.ix.len ≥ len) = true :=
      decide_eq_true (UInt64.le_iff_toNat_le.mpr (by omega))
    simp only [SolanaM.require, ge, ite_true]
    rfl
  have start : main h ask step top call room getClockSlot ACC_MEM_LO st =
      ((guardedRead h.reads.specs Err.invalidAccountData h.reads.distinct h.reads.read).run cur >>= fun a => do
        SolanaM.require (cur.rest.count <= UInt64.ofNat h.reads.max) h.reads.err
        SolanaM.require (cur.ix.len >= UInt64.ofNat h.reads.legFirst + cur.rest.count * UInt64.ofNat ll)
          Err.invalidInstructionData
        let run ← stackAlloc (UInt64.ofNat (stackSize h + room))
        zeroWords run 0 (UInt64.ofNat (stackSize h / 8))
        storeU64 run 0 cur.pid
        storeU64 run 8 (AccountView.dataPtr (cur.slot h.asks.answers))
        storeU64 run 16 cur.rest.count
        storeU64 run 40 cur.ix.ptr
        saveKeys cur.slot h.reads.backRefs 64 run
        InMemory.store (run + 96) a
        InMemory.store (run + 192) (h.asks.start a st.slot)
        afterSetup h ask step top call st.slot a cur taker maker (taker + h.reads.taker.first)
          (maker + h.reads.maker.first) run) w0 := by
    unfold main
    rw [withPrefixTrailing_run n h.reads.err _ b (validSerializedInput_of_mem_eq same
      (serializeTx_valid_input_of_bounds c ms sg ix pid bounds)) count full]
    refine (CheckedDispatch.bind_ok clock.run).trans ?_
    rw [slotIs]
    refine (CheckedDispatch.bind_ok enough).trans ?_
    rfl
  rw [start]
  have run_ := (guardedRead h.reads.specs Err.invalidAccountData h.reads.distinct h.reads.read).valid decodes
    (bounded x long)
  change _ = Query.result w0 _ at run_
  have big : x.rest.length < 2 ^ 64 := countIs ▸ cur.rest.count.toNat_lt
  have maxIs : (UInt64.ofNat h.reads.max).toNat = h.reads.max := UInt64.toNat_ofNat_of_lt' (by
    change h.reads.max < 2 ^ 64
    omega)
  have legsIs : h.reads.max ≥ x.rest.length →
      (UInt64.ofNat h.reads.legFirst + cur.rest.count * UInt64.ofNat ll).toNat =
        h.reads.legFirst + x.rest.length * ll := by
    intro le
    have prod : x.rest.length * ll ≤ 16 * ll := Nat.mul_le_mul_right _ (by omega)
    rw [UInt64.toNat_add, UInt64.toNat_mul, UInt64.toNat_ofNat', UInt64.toNat_ofNat', countIs]
    by_cases zero : x.rest.length = 0
    · simp only [zero, Nat.zero_mul, Nat.zero_mod, Nat.add_zero, Nat.mod_mod]
      exact Nat.mod_eq_of_lt (by omega)
    · have one : 1 * ll ≤ x.rest.length * ll := Nat.mul_le_mul_right _ (by omega)
      rw [Nat.mod_eq_of_lt (show h.reads.legFirst < 2 ^ 64 by omega),
        Nat.mod_eq_of_lt (show ll < 2 ^ 64 by omega),
        Nat.mod_eq_of_lt (show x.rest.length * ll < 2 ^ 64 by omega),
        Nat.mod_eq_of_lt (show h.reads.legFirst + x.rest.length * ll < 2 ^ 64 by omega)]
  have xix : x.ix.size = ix.size := rfl
  cases read : (guardedRead h.reads.specs Err.invalidAccountData h.reads.distinct h.reads.read).eval x with
  | error e =>
    rw [read] at run_
    have gone : preEval h x = .error (if h.reads.max < x.rest.length then h.reads.err
        else if x.ix.size < h.reads.legFirst + x.rest.length * ll then Err.invalidInstructionData else e) := by
      unfold preEval
      rw [read]
      repeat' split
      all_goals rfl
    rw [gone]
    exact ⟨_, _, bind_err run_⟩
  | ok a =>
    rw [read] at run_
    rw [CheckedDispatch.bind_ok run_]
    unfold preEval
    rw [read]
    have countLe : decide (cur.rest.count <= UInt64.ofNat h.reads.max) = decide (¬ h.reads.max < x.rest.length) := by
      refine decide_eq_decide.mpr ?_
      rw [UInt64.le_iff_toNat_le, maxIs, countIs]
      omega
    by_cases many : h.reads.max < x.rest.length
    · rw [if_pos many]
      have no : SolanaM.require (decide (cur.rest.count <= UInt64.ofNat h.reads.max)) h.reads.err w0 =
          .err h.reads.err w0 := by
        rw [countLe, decide_eq_false (not_not_intro many)]
        rfl
      exact ⟨_, _, bind_err no⟩
    have yes : SolanaM.require (decide (cur.rest.count <= UInt64.ofNat h.reads.max)) h.reads.err w0 = .ok () w0 := by
      rw [countLe, decide_eq_true many]
      rfl
    rw [if_neg many, CheckedDispatch.bind_ok yes]
    have legsLe : decide (cur.ix.len >= UInt64.ofNat h.reads.legFirst + cur.rest.count * UInt64.ofNat ll) =
        decide (¬ x.ix.size < h.reads.legFirst + x.rest.length * ll) := by
      refine decide_eq_decide.mpr ?_
      rw [ge_iff_le, UInt64.le_iff_toNat_le, legsIs (Nat.le_of_not_lt many), ixLen, xix]
      omega
    by_cases short : x.ix.size < h.reads.legFirst + x.rest.length * ll
    · rw [if_pos short]
      have no : SolanaM.require
          (decide (cur.ix.len >= UInt64.ofNat h.reads.legFirst + cur.rest.count * UInt64.ofNat ll))
          Err.invalidInstructionData w0 = .err Err.invalidInstructionData w0 := by
        rw [legsLe, decide_eq_false (not_not_intro short)]
        rfl
      exact ⟨_, _, bind_err no⟩
    have yes2 : SolanaM.require
        (decide (cur.ix.len >= UInt64.ofNat h.reads.legFirst + cur.rest.count * UInt64.ofNat ll))
        Err.invalidInstructionData w0 = .ok () w0 := by
      rw [legsLe, decide_eq_true short]
      rfl
    rw [if_neg short, CheckedDispatch.bind_ok yes2]
    have alloc : stackAlloc (UInt64.ofNat (stackSize h + room)) w0 = .ok run { w0 with stackSp := run } := by
      refine (stackAlloc_ok_iff ..).mpr ⟨?_, rfl⟩
      rw [show w0.stackSp = STACK_MEM_HI - 40 from by rw [shape]]
    rw [CheckedDispatch.bind_ok alloc, CheckedDispatch.bind_ok (PassedWalk.zeroWords_run run _ _)]
    refine (CheckedDispatch.bind_ok (m := storeU64 run 0 cur.pid) rfl).trans ?_
    refine (CheckedDispatch.bind_ok (m := storeU64 run 8 (AccountView.dataPtr (cur.slot h.asks.answers))) rfl).trans ?_
    refine (CheckedDispatch.bind_ok (m := storeU64 run 16 cur.rest.count) rfl).trans ?_
    refine (CheckedDispatch.bind_ok (m := storeU64 run 40 cur.ix.ptr) rfl).trans ?_
    refine (CheckedDispatch.bind_ok (saveKeys_run cur.slot run _ _ _)).trans ?_
    refine (CheckedDispatch.bind_ok (InMemory.store_eq _ _ _)).trans ?_
    refine (CheckedDispatch.bind_ok (InMemory.store_eq _ _ _)).trans ?_
    have small64 : (UInt64.ofNat (stackSize h / 8)).toNat = stackSize h / 8 :=
      UInt64.toNat_ofNat_of_lt' (by
        change stackSize h / 8 < 2 ^ 64
        omega)
    simp only [loopStart, framed, writeWords_append, small64]
    rfl

/-! ## The facts about that state -/

/-- `run`, as a number. -/
theorem run_toNat {size : Nat} (le : size ≤ 4096) :
    let run : Ptr := STACK_MEM_HI - 40 - ((UInt64.ofNat size + 7) &&& 0xFFFFFFFFFFFFFFF8)
    run.toNat + size + 40 ≤ STACK_MEM_HI.toNat ∧ STACK_MEM_HI.toNat ≤ run.toNat + size + 48 := by
  intro run
  have val : (UInt64.ofNat size).toNat = size := UInt64.toNat_ofNat_of_lt' (by change size < 2 ^ 64; omega)
  have al : ((UInt64.ofNat size + 7) &&& 0xFFFFFFFFFFFFFFF8).toNat = (size + 7) / 8 * 8 := by
    rw [align8Mask_toNat, UInt64.toNat_add, val]
    change (size + 7) % 2 ^ 64 / 8 * 8 = _
    rw [Nat.mod_eq_of_lt (by omega)]
  have hi : STACK_MEM_HI.toNat = 12884901888 := rfl
  have top : (STACK_MEM_HI - 40).toNat = 12884901848 := by decide
  have le' : (UInt64.ofNat size + 7) &&& 0xFFFFFFFFFFFFFFF8 ≤ STACK_MEM_HI - 40 := by
    rw [UInt64.le_iff_toNat_le, al, top]
    omega
  have val' : run.toNat = 12884901848 - (size + 7) / 8 * 8 := by
    rw [UInt64.toNat_sub_of_le _ _ le', top, al]
  omega

theorem zeros_at (k i : Nat) : byteArrayRead (zeros k) i = 0 := by
  unfold byteArrayRead
  split
  · exact Array.getElem_replicate ..
  · rfl

theorem read_zeros {s : SvmState} {p : Ptr} {k : Nat} (fit : p.toNat + k < 2 ^ 64)
    (zero : ∀ i, i < k → s.mem (p + UInt64.ofNat i) = 0) : readByteArray s p k = zeros k := by
  have size : (zeros k).size = k := by simp [zeros, ByteArray.size]
  refine byteArray_ext_of_read_eq (by rw [readByteArray_size, size]) fun i lt => ?_
  rw [readByteArray_size] at lt
  rw [byteArrayRead_readByteArray _ _ _ _ lt, zeros_at]
  exact zero i lt

/-- What the state where the ask loop begins holds on the stack. -/
structure Framed (s : SvmState) (slot : Fin n → AccountView) (pidPtr ixPtr : Ptr) (count : UInt64) (run : Ptr)
    (a : α) (time : UInt64) : Prop where
  pid : s.readU64 (run + 0) = pidPtr
  answers : s.readU64 (run + 8) = AccountView.dataPtr (slot h.asks.answers)
  count : s.readU64 (run + 16) = count
  ix : s.readU64 (run + 40) = ixPtr
  refs : ∀ j (lt : j < h.reads.backRefs.length),
    s.readU64 (run + UInt64.ofNat (64 + 8 * j)) = AccountView.keyPtr (slot h.reads.backRefs[j].2)
  zero : ∀ o k, o + k ≤ stackSize h → (24 ≤ o ∧ o + k ≤ 40) ∨ (48 ≤ o ∧ o + k ≤ 64) ∨ 384 ≤ o →
    readByteArray s (run + UInt64.ofNat o) k = zeros k
  read : InMemory.read s (run + 96) = a
  state : InMemory.read s (run + 192) = h.asks.start a time

omit [InMemory α] [InMemory σ] [InMemory γ] in
theorem stackSize_ge : 384 ≤ stackSize h ∧ stackSize h % 8 = 0 := by
  unfold stackSize zeroAt
  omega

/-- The set-up writes below `run + stackSize h` only, and leaves `Framed`. -/
theorem framed_start (slot : Fin n → AccountView) (pidPtr ixPtr : Ptr) (count : UInt64) (run : Ptr) (a : α)
    (time : UInt64) (w : SvmState) {room : Nat} (fits : Fits h room)
    (top : run.toNat + stackSize h ≤ STACK_MEM_HI.toNat) :
    let s := loopStart h slot pidPtr ixPtr count run a time w
    Changes { w with stackSp := run } s (inSpanNat run (stackSize h)) ∧
      Framed h s slot pidPtr ixPtr count run a time := by
  intro s
  have hi : STACK_MEM_HI.toNat = 12884901888 := rfl
  obtain ⟨big, eight⟩ := stackSize_ge h
  have le4096 : stackSize h ≤ 4096 := Nat.le_trans (Nat.le_add_right _ _) fits.stack
  have fit : run.toNat + stackSize h < 2 ^ 64 := by omega
  have bytesA := fits.read
  have bytesS := fits.state
  have refsFew := fits.backRefs
  have at_ : ∀ o, o ≤ stackSize h → (run + UInt64.ofNat o).toNat = run.toNat + o := fun o le =>
    u64_add_ofNat_toNat_noWrap (by omega)
  have on : PassedWalk.OnStack run := by
    unfold PassedWalk.OnStack
    omega
  let w' : SvmState := { w with stackSp := run }
  let zeroes : Contract.Words := (List.range (stackSize h / 8)).map fun k => (UInt64.ofNat (8 * k), 0)
  let z := Contract.writeWords run w' zeroes
  let hdr : Contract.Words := [(0, pidPtr), (8, AccountView.dataPtr (slot h.asks.answers)), (16, count), (40, ixPtr)]
  let kw := keyWords slot h.reads.backRefs 64
  let k := Contract.writeWords run z (hdr ++ kw)
  have sIs : s = InMemory.write (InMemory.write k (run + 96) a) (run + 192) (h.asks.start a time) := rfl
  have zeroFits : Contract.Fits (stackSize h) zeroes := by
    intro f m
    obtain ⟨q, mq, rfl⟩ := List.mem_map.mp m
    rw [List.mem_range] at mq
    change (UInt64.ofNat (8 * q)).toNat + 8 ≤ stackSize h
    rw [UInt64.toNat_ofNat_of_lt' (show 8 * q < 2 ^ 64 by omega)]
    omega
  have keysAt : ∀ (refs : List (UInt64 × Fin n)) (from_ : Nat), from_ + 8 * refs.length ≤ 96 → 64 ≤ from_ →
      ∀ f ∈ keyWords slot refs (UInt64.ofNat from_), 64 ≤ f.1.toNat ∧ f.1.toNat + 8 ≤ 96 := by
    intro refs
    induction refs with
    | nil => intro _ _ _ f m; cases m
    | cons r rest ih =>
      intro from_ le lo f m
      simp only [List.length_cons] at le
      rcases List.mem_cons.mp m with rfl | m
      · change 64 ≤ (UInt64.ofNat from_).toNat ∧ (UInt64.ofNat from_).toNat + 8 ≤ 96
        rw [UInt64.toNat_ofNat_of_lt' (show from_ < 2 ^ 64 by omega)]
        omega
      · rw [show UInt64.ofNat from_ + 8 = UInt64.ofNat (from_ + 8) from (UInt64.ofNat_add from_ 8).symm] at m
        exact ih (from_ + 8) (by omega) (by omega) f m
  have keysIn := keysAt h.reads.backRefs 64 (by omega) (Nat.le_refl _)
  have hdrAt : ∀ f ∈ hdr ++ kw, (f.1.toNat + 8 ≤ 24 ∨ 40 ≤ f.1.toNat) ∧ (f.1.toNat + 8 ≤ 48 ∨ 64 ≤ f.1.toNat) ∧
      f.1.toNat + 8 ≤ 96 := by
    intro f m
    rcases List.mem_append.mp m with m | m
    · simp only [hdr, List.mem_cons, List.not_mem_nil, or_false] at m
      rcases m with rfl | rfl | rfl | rfl <;> simp
    · have := keysIn f m
      omega
  have hdrFits : Contract.Fits (stackSize h) (hdr ++ kw) := fun f m => by have := hdrAt f m; omega
  have cz := changes_writes run (stackSize h) fit zeroes zeroFits w'
  have ck := changes_writes run (stackSize h) fit (hdr ++ kw) hdrFits z
  -- the two values written by their types
  have val96 : (run + 96).toNat = run.toNat + 96 := at_ 96 (by omega)
  have val192 : (run + 192).toNat = run.toNat + 192 := at_ 192 (by omega)
  have typed : ∀ {τ : Type} [InMemory τ] (o : Nat) (v : τ) (u : SvmState), InMemory.bytes τ ≤ 96 →
      o + 96 ≤ stackSize h →
      Changes u (InMemory.write u (run + UInt64.ofNat o) v)
        (fun x => run.toNat + o ≤ x.toNat ∧ x.toNat < run.toNat + o + InMemory.bytes τ) := by
    intro τ _ o v u bytes le
    have val := at_ o (by omega)
    refine ⟨InMemory.frame _ _ _, fun x out => InMemory.outside _ _ _ _ (by omega) (by omega)⟩
  have c1 := typed 96 a k bytesA (by omega)
  have c2 := typed 192 (h.asks.start a time) (InMemory.write k (run + 96) a) bytesS (by omega)
  change Changes k (InMemory.write k (run + 96) a) _ at c1
  change Changes (InMemory.write k (run + 96) a) s _ at c2
  refine ⟨?_, ?_⟩
  · refine (cz.trans ck).trans ((c1.weaken fun x r => ⟨by omega, by omega⟩).trans
      (c2.weaken fun x r => ⟨by omega, by omega⟩))
  -- the words below 96 are as `k` has them
  have low : ∀ o, o + 8 ≤ 96 → s.readU64 (run + UInt64.ofNat o) = k.readU64 (run + UInt64.ofNat o) := by
    intro o le
    have val := at_ o (by omega)
    refine word_same (by omega) fun x hx => ?_
    unfold inSpanNat at hx
    rw [c2.mem x (by omega), c1.mem x (by omega)]
  obtain ⟨keyWord, keyKept, -⟩ := PassedWalk.saveKeys_ok on slot h.reads.backRefs 64
    (Contract.writeWords run z hdr) k (by omega) (by omega) (by
      rw [saveKeys_run]
      change _ = SvmStep.ok () (Contract.writeWords run z (hdr ++ kw))
      rw [writeWords_append]
      rfl)
  have hdrWord : ∀ o, o + 8 ≤ 64 → s.readU64 (run + UInt64.ofNat o) =
      (Contract.writeWords run z hdr).readU64 (run + UInt64.ofNat o) := fun o le =>
    (low o (by omega)).trans (keyKept o le)
  have e0 : (0 : UInt64) = UInt64.ofNat 0 := rfl
  have e8 : (8 : UInt64) = UInt64.ofNat 8 := rfl
  have e16 : (16 : UInt64) = UInt64.ofNat 16 := rfl
  have e40 : (40 : UInt64) = UInt64.ofNat 40 := rfl
  refine ⟨?_, ?_, ?_, ?_, fun j lt => ?_, fun o m le free => ?_, ?_, ?_⟩
  · rw [e0, hdrWord 0 (by omega)]
    simp only [hdr, Contract.writeWords, e0, e8, e16, e40]
    rw [on.other _ _ (by omega) (by omega) (by omega), on.other _ _ (by omega) (by omega) (by omega),
      on.other _ _ (by omega) (by omega) (by omega), SvmState.readU64_writeU64_same]
  · rw [e8, hdrWord 8 (by omega)]
    simp only [hdr, Contract.writeWords, e0, e8, e16, e40]
    rw [on.other _ _ (by omega) (by omega) (by omega), on.other _ _ (by omega) (by omega) (by omega),
      SvmState.readU64_writeU64_same]
  · rw [e16, hdrWord 16 (by omega)]
    simp only [hdr, Contract.writeWords, e0, e8, e16, e40]
    rw [on.other _ _ (by omega) (by omega) (by omega), SvmState.readU64_writeU64_same]
  · rw [e40, hdrWord 40 (by omega)]
    simp only [hdr, Contract.writeWords, e0, e8, e16, e40]
    rw [SvmState.readU64_writeU64_same]
  · rw [low _ (by omega)]
    exact keyWord j lt
  · have val := at_ o (by omega)
    refine read_zeros (by omega) fun i lt => ?_
    have whole : run + UInt64.ofNat o + UInt64.ofNat i = run + UInt64.ofNat (o + i) := by
      rw [UInt64.add_assoc, ← UInt64.ofNat_add]
    rw [whole]
    have vi := at_ (o + i) (by omega)
    rw [c2.mem _ (by omega), c1.mem _ (by omega)]
    have base : Window w' run (readByteArray w' run (stackSize h)) := window_self _ _ _ fit
    have size : (readByteArray w' run (stackSize h)).size = stackSize h := readByteArray_size ..
    have zWindow : Window z run (applyWordsBytes (readByteArray w' run (stackSize h)) zeroes) := by
      refine ⟨by rw [applyWordsBytes_size, size]; exact fit, ?_⟩
      rw [applyWordsBytes_size]
      exact DslCreateRecord.writeWords_read zeroes w' _ base.fit (by rw [size]; exact zeroFits) base.held
    have kWindow : Window k run (applyWordsBytes (applyWordsBytes (readByteArray w' run (stackSize h)) zeroes)
        (hdr ++ kw)) := by
      refine ⟨by rw [applyWordsBytes_size, applyWordsBytes_size, size]; exact fit, ?_⟩
      rw [applyWordsBytes_size]
      exact DslCreateRecord.writeWords_read (hdr ++ kw) z _ zWindow.fit
        (by rw [applyWordsBytes_size, size]; exact hdrFits) zWindow.held
    rw [kWindow.byte (o + i) (by rw [applyWordsBytes_size, applyWordsBytes_size, size]; omega),
      TypedRecord.read8_miss _ _ _ (fun f m => by have := hdrAt f m; omega)]
    exact zeros_bytes _ (stackSize h / 8) (by rw [size]; omega) (by rw [size]; omega) _ (by omega)
  · refine (InMemory.read_local _ (InMemory.write k (run + 96) a) _ (by omega) fun x lo hi' => ?_).trans
      (InMemory.read_write _ _ _ (by omega))
    exact c2.mem x (by omega)
  · exact InMemory.read_write _ _ _ (by omega)

end LeanSVM.Verify.OfferCall.Rep
