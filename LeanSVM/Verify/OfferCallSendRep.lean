import LeanSVM.Verify.OfferCallData
import LeanSVM.Verify.OfferCallFrame
import LeanSVM.Verify.FrameCall
import LeanSVM.Verify.AskHandlerAccounts
import LeanSVM.Verify.MemBytes

/-!
# The memory around the one call of an `OfferCall` (`lean-svm#188`)

`ready`: when `send` makes the call, no account has been written, and `headed_data`: the memory holds `callData`.
`rep_after`: after the call the memory holds the model state in which the pass over the answers starts.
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

/-- `call` is the call of the quoter with the listed accounts. For a concrete handler this holds by `rfl`. -/
def CallIs (reserve : UInt64) (call : (Fin n → AccountView) → UInt64 → UInt64 → SolanaM Unit) : Prop :=
  ∀ (p : Query.Cursor (Fin n)) (data size : UInt64),
    call p.slot data size = frameCall reserve h.asks.program h.asks.accounts p data size

section
variable {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}

/-- The context of a run whose frame is at `run`. The declared accounts are the first `n` of the transaction. -/
abbrev ctx (bounds : AgaveTxBounds c ms sg ix) (pid : Pubkey) (count : n ≤ ms.length) (run : Ptr) :
    Ctx n c ms sg ix pid where
  b := canonical bounds pid
  x := trailingInputs c ms sg ix pid (prefixIndex n count) n
  run := run
  pidPtr := (trailingCursor (canonical (ix := ix) (sg := sg) bounds pid) (prefixIndex n count) n).pid
  ixPtr := (trailingCursor (canonical (ix := ix) (sg := sg) bounds pid) (prefixIndex n count) n).ix.ptr
  enough := by
    simp only [trailingInputs, trailingEntries, List.length_map, List.length_drop, List.length_finRange]
    omega

/-- `base` is the state in which `main` has just made its frame at `run`: the accounts are as the runtime serialized
them, and the call has room below the frame. -/
structure Start (bounds : AgaveTxBounds c ms sg ix) (pid : Pubkey) (reserve : UInt64) (run : Ptr) (base : SvmState) :
    Prop where
  inputs : ∀ y : Ptr, STACK_MEM_HI.toNat ≤ y.toNat →
    base.mem y = (canonical (ix := ix) (sg := sg) bounds pid).sPre.mem y
  rights : base.callerSlotPrivileges = (canonical (ix := ix) (sg := sg) bounds pid).sPre.callerSlotPrivileges
  lens : base.callerSlotOrigDataLens = (canonical (ix := ix) (sg := sg) bounds pid).sPre.callerSlotOrigDataLens
  room : STACK_MEM_LO.toNat + reserve.toNat ≤ base.stackSp.toNat
  below : base.stackSp.toNat ≤ run.toNat

/-- What the first pass leaves for the call, besides `AskRep`. -/
structure Asking (C : Ctx n c ms sg ix pid) (s : SvmState) (a : Ask α σ) : Prop where
  /-- Every offer lies in its place: it is `offerWords` of something. -/
  placed : ∀ w ∈ a.asked.offers, Rep.Inside w h.asks.offerSize
  /-- The quoter owns the answer account. `read` has to check it before the call: it bounds how long the account can
  be afterwards. -/
  owned : (C.x.acct h.asks.answers).owner = C.x.key h.asks.program
  /-- No market is passed twice, or is a declared account. -/
  fresh : ∀ e ∈ C.x.rest, e.dup = false
  nodup : (C.x.rest.map (·.key)).Nodup
  sized : ∀ e ∈ C.x.rest, h.reads.market.minSize.toNat ≤ e.acct.data.size

/-! ## Memory -/

private theorem bytes_same {s t : SvmState} {p : Ptr} {size : Nat} (fit : p.toNat + size < 2 ^ 64)
    (same : ∀ y : Ptr, p.toNat ≤ y.toNat → y.toNat < p.toNat + size → t.mem y = s.mem y) :
    readByteArray t p size = readByteArray s p size := by
  refine byteArray_ext_of_read_eq (by simp only [readByteArray_size]) fun i lt => ?_
  rw [readByteArray_size] at lt
  rw [byteArrayRead_readByteArray _ _ _ _ lt, byteArrayRead_readByteArray _ _ _ _ lt]
  have at_ := u64_add_ofNat_toNat_noWrap (a := p) (k := i) (by omega)
  exact same _ (by omega) (by omega)

private theorem window_same {s t : SvmState} {p : Ptr} {d : ByteArray} (w : Window s p d)
    (same : ∀ y : Ptr, p.toNat ≤ y.toNat → y.toNat < p.toNat + d.size → t.mem y = s.mem y) : Window t p d :=
  ⟨w.fit, (bytes_same w.fit same).trans w.held⟩

private theorem word_same {s t : SvmState} {p : Ptr} (fit : p.toNat + 8 ≤ 2 ^ 64)
    (same : ∀ y : Ptr, p.toNat ≤ y.toNat → y.toNat < p.toNat + 8 → t.mem y = s.mem y) : t.readU64 p = s.readU64 p :=
  readU64_eq_of_memEqRange fit fun y inside => same y inside.1 inside.2

private theorem key_same {s t : SvmState} {p : Ptr} (fit : p.toNat + 32 ≤ 2 ^ 64)
    (same : ∀ y : Ptr, p.toNat ≤ y.toNat → y.toNat < p.toNat + 32 → t.mem y = s.mem y) :
    readPubkey t p = readPubkey s p :=
  readPubkey_eq_of_memEqRange fit fun y inside => same y inside.1 inside.2

/-- What a turn of a loop reads of an account's record: the mark of a full record, and the length of its data. -/
private theorem mark_read (p : Ptr) (err : UInt64) (s : SvmState) : AccountView.requireNonDup p err s =
    if s.mem p == ABI.nonDupMarker then .ok () s else .err err s := by
  change SolanaM.require (s.mem p == ABI.nonDupMarker) err s = _
  unfold SolanaM.require
  split
  · rfl
  · rfl

private theorem next_read (p : Ptr) (s : SvmState) : AccountView.nextCursor p s = .ok
    (if s.mem p == ABI.nonDupMarker then
      p + ((s.readU64 (p + ABI.accDataLenOffset) + ABI.accStrideRoundAdd) &&& ABI.align8Mask)
    else p + 8) s := by
  unfold AccountView.nextCursor
  change (if s.mem p == ABI.nonDupMarker then _ else _ : SolanaM Ptr) s = _
  split
  · rfl
  · rfl

theorem words_only (p : Ptr) : ∀ (ws : Contract.Words) (s : SvmState),
    Contract.writeWords p s ws = { s with mem := (Contract.writeWords p s ws).mem }
  | [], _ => rfl
  | f :: rest, s => words_only p rest (s.writeU64 (p + f.1) f.2)

/-- The frame is on the stack, with a place for the head and for every offer. -/
private theorem frame_fits {room : Nat} (fits : Fits h room) :
    384 + h.asks.headSize + 8 * h.asks.offerSize + lr ≤ stackSize h ∧ stackSize h ≤ 4096 := by
  have small := fits.stack
  have : stackSize h = (384 + h.asks.headSize + 8 * h.asks.offerSize + lr + 7) / 8 * 8 := rfl
  omega

/-- The state in which the call is made. -/
abbrev headed (run : Ptr) (slot : UInt64) (a : Ask α σ) (s : SvmState) : SvmState :=
  Contract.writeWords (run + 384) s (h.asks.head a.asked.read slot (UInt64.ofNat a.asked.offers.length)).words

omit [InMemory γ] in
theorem headed_only {C : Ctx n c ms sg ix pid} {room : Nat} {base s : SvmState} {a : Ask α σ}
    (asked : AskRep h C room base s a) (slot : UInt64) :
    headed h C.run slot a s = { base with mem := (headed h C.run slot a s).mem } := by
  refine (words_only _ _ _).trans ?_
  rw [asked.only.same]

private theorem headed_mem {C : Ctx n c ms sg ix pid} {room : Nat} (fits : Fits h room)
    {base s : SvmState} {a : Ask α σ} (asked : AskRep h C room base s a) (slot : UInt64) (y : Ptr)
    (out : y.toNat < C.run.toNat + 384 ∨ C.run.toNat + 384 + h.asks.headSize ≤ y.toNat) :
    (headed h C.run slot a s).mem y = s.mem y := by
  have sizes := frame_fits h fits
  have onStack := asked.fixed.onStack
  have top : STACK_MEM_HI.toNat < 2 ^ 63 := by decide
  have at_ : (C.run + 384).toNat = C.run.toNat + 384 := u64_add_toNat_noWrap (by
    change C.run.toNat + 384 < _
    omega)
  exact DslCreateRecord.writeWords_outside (n := h.asks.headSize) (by omega) (fun inside => by
    unfold inSpanNat at inside
    omega) _ s (fits.head _ _ _)

/-- The memory then holds the data of the call. -/
theorem headed_data {C : Ctx n c ms sg ix pid} {room : Nat} (fits : Fits h room)
    {base s : SvmState} {a : Ask α σ} (asked : AskRep h C room base s a) (asking : Asking h C s a) (slot : UInt64) :
    memReadBytes (headed h C.run slot a s).mem (C.run + 384)
      (h.asks.headSize + a.asked.offers.length * h.asks.offerSize) = (h.callData a.asked slot).data.toList := by
  have sizes := frame_fits h fits
  have onStack := asked.fixed.onStack
  have top : STACK_MEM_HI.toNat < 2 ^ 63 := by decide
  have few : a.asked.offers.length ≤ 8 := asked.few
  have most : a.asked.offers.length * h.asks.offerSize ≤ 8 * h.asks.offerSize := Nat.mul_le_mul_right _ few
  have at_ : (C.run + 384).toNat = C.run.toNat + 384 := u64_add_toNat_noWrap (by
    change C.run.toNat + 384 < _
    omega)
  have zerosSize := zeros_size h.asks.headSize
  have headHeld : readByteArray (headed h C.run slot a s) (C.run + 384) h.asks.headSize =
      put (zeros h.asks.headSize) 0 (h.asks.head a.asked.read slot (UInt64.ofNat a.asked.offers.length)) := by
    have := DslCreateRecord.writeWords_read (p := C.run + 384)
      (h.asks.head a.asked.read slot (UInt64.ofNat a.asked.offers.length)).words s (zeros h.asks.headSize)
      (by omega) (by
        rw [zerosSize]
        exact fits.head _ _ _) (by
        rw [zerosSize]
        exact asked.head)
    rw [zerosSize] at this
    refine this.trans ?_
    unfold put
    congr 1
    refine (List.map_id _).symm.trans (List.map_congr_left fun p _ => ?_)
    exact Prod.ext (UInt64.add_zero _).symm rfl
  have held := h.data_held a.asked slot (s := headed h C.run slot a s) (p := C.run + 384) (by omega)
    (fits.head _ _ _) asking.placed headHeld fun j w at_j => by
      have lt : j < a.asked.offers.length := (List.getElem?_eq_some_iff.mp at_j).1
      have end_ : (j + 1) * h.asks.offerSize ≤ 8 * h.asks.offerSize := Nat.mul_le_mul_right _ (by omega)
      rw [Nat.succ_mul] at end_
      have place : C.run + 384 + UInt64.ofNat (h.asks.headSize + j * h.asks.offerSize) =
          C.run + UInt64.ofNat (384 + h.asks.headSize + j * h.asks.offerSize) := by
        rw [Nat.add_assoc, UInt64.ofNat_add 384, UInt64.add_assoc]
        rfl
      have placeAt_ := u64_add_ofNat_toNat_noWrap (a := C.run)
        (k := 384 + h.asks.headSize + j * h.asks.offerSize) (by omega)
      rw [place]
      refine (bytes_same (by omega) fun y lo hi => headed_mem h fits asked slot y (Or.inr (by omega))).trans ?_
      have := asked.offers j (by
        change j < 8
        omega)
      rw [at_j] at this
      exact this
  rw [h.callData_size] at held
  rw [← held]
  exact (Handler.bytes_ofFn ..).trans Array.toList_ofFn.symm

theorem offers_len {room : Nat} (fits : Fits h room) {m : Nat} (few : m ≤ 8) :
    (UInt64.ofNat h.asks.headSize + UInt64.ofNat m * UInt64.ofNat h.asks.offerSize).toNat =
      h.asks.headSize + m * h.asks.offerSize := by
  have sizes := frame_fits h fits
  have most : m * h.asks.offerSize ≤ 8 * h.asks.offerSize := Nat.mul_le_mul_right _ few
  rw [← UInt64.ofNat_mul, ← UInt64.ofNat_add, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]

omit [InMemory γ] in
/-- The first pass has written nothing but the stack. -/
private theorem unwritten {bounds : AgaveTxBounds c ms sg ix} {count : n ≤ ms.length} {run : Ptr} {reserve : UInt64}
    {room : Nat} {base s : SvmState} {a : Ask α σ} (start : Start bounds pid reserve run base)
    (asked : AskRep h (ctx bounds pid count run) room base s a) (asking : Asking h (ctx bounds pid count run) s a)
    (y : Ptr) (high : STACK_MEM_HI.toNat ≤ y.toNat) :
    s.mem y = (canonical (ix := ix) (sg := sg) bounds pid).sPre.mem y := by
  let b : TxSlotBundle c ms sg ix pid ms.length := canonical bounds pid
  let C : Ctx n c ms sg ix pid := ctx bounds pid count run
  let written (j : Fin ms.length) : Prop :=
    j = C.decl h.reads.taker.acc ∨ j = C.decl h.reads.maker.acc ∨ n ≤ j.val
  by_cases some_ : ∃ j, written j ∧ (b.dataPtr j).toNat ≤ y.toNat ∧
      y.toNat < (b.dataPtr j).toNat + (b.acct j).data.size
  · obtain ⟨j, is, lo, hi⟩ := some_
    have holds : Holds C s j (b.acct j).data := by
      rcases is with rfl | rfl | late
      · exact asked.taker
      · exact asked.maker
      · have enough : n + C.x.rest.length = ms.length := C.enough
        have small := j.isLt
        have lt : j.val - n < C.x.rest.length := by omega
        have notDup := asking.fresh _ (List.getElem_mem lt)
        have same : C.passed (j.val - n) lt = j := Fin.ext (by
          change n + (j.val - n) = j.val
          omega)
        have acct := ((asked.fixed.passed _ lt).2 notDup).2
        have := asked.markets _ lt notDup
        rw [acct, same] at this
        exact this
    have first := (PassedWalk.Mem.start (b := b) (s := b.sPre) (fun _ _ => rfl)).window holds.1
    have bound := first.fit
    have index : b.dataPtr j + UInt64.ofNat (y.toNat - (b.dataPtr j).toNat) = y := UInt64.toNat_inj.mp (by
      rw [u64_add_ofNat_toNat_noWrap (by omega)]
      omega)
    have left := byteArrayRead_readByteArray s (b.dataPtr j) (b.acct j).data.size (y.toNat - (b.dataPtr j).toNat)
      (by omega)
    have right := byteArrayRead_readByteArray b.sPre (b.dataPtr j) (b.acct j).data.size
      (y.toNat - (b.dataPtr j).toNat) (by omega)
    rw [index] at left right
    have one : readByteArray s (b.dataPtr j) (b.acct j).data.size = (b.acct j).data := holds.2.held
    have two : readByteArray b.sPre (b.dataPtr j) (b.acct j).data.size = (b.acct j).data := first.held
    exact left.symm.trans ((congrArg (byteArrayRead · _) (one.trans two.symm)).trans right)
  · refine (asked.only.mem y high fun j is => ?_).trans (start.inputs y high)
    by_cases lo : (b.dataPtr j).toNat ≤ y.toNat
    · exact Or.inr (Nat.le_of_not_lt fun hi => some_ ⟨j, is, lo, hi⟩)
    · exact Or.inl (Nat.lt_of_not_le lo)

/-- The call can be made: the state is `Ready` and holds its data. -/
theorem ready {bounds : AgaveTxBounds c ms sg ix} {count : n ≤ ms.length} {run : Ptr} {reserve : UInt64}
    {room : Nat} (fits : Fits h room) {base s : SvmState} {a : Ask α σ} (start : Start bounds pid reserve run base)
    (asked : AskRep h (ctx bounds pid count run) room base s a) (asking : Asking h (ctx bounds pid count run) s a)
    (slot : UInt64) :
    Ready bounds pid reserve (run + 384)
      (UInt64.ofNat h.asks.headSize + UInt64.ofNat a.asked.offers.length * UInt64.ofNat h.asks.offerSize)
      (headed h run slot a s) := by
  have sizes := frame_fits h fits
  have onStack : run.toNat + stackSize h + room ≤ STACK_MEM_HI.toNat := asked.fixed.onStack
  have top : STACK_MEM_HI.toNat < 2 ^ 63 := by decide
  have few : a.asked.offers.length ≤ 8 := asked.few
  have most : a.asked.offers.length * h.asks.offerSize ≤ 8 * h.asks.offerSize := Nat.mul_le_mul_right _ few
  have at_ : (run + 384).toNat = run.toNat + 384 := u64_add_toNat_noWrap (by
    change run.toNat + 384 < _
    omega)
  have size := offers_len h fits few
  have same := headed_only h asked slot
  have low := start.room
  have below := start.below
  have sp : (headed h run slot a s).stackSp = base.stackSp := by rw [same]
  refine ⟨fun y high => ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine (headed_mem h fits asked slot y (Or.inr ?_)).trans (unwritten h start asked asking y high)
    change run.toNat + 384 + h.asks.headSize ≤ y.toNat
    omega
  · rw [same]
    exact start.rights
  · rw [same]
    exact start.lens
  · rw [sp]
    exact low
  · rw [sp]
    omega
  · omega

/-! ## After the call -/

/-- Main's state when the pass over the answers starts: the answer's header is kept, and no answer is used. -/
abbrev kept (run : Ptr) (g : γ) (after : SvmState) : SvmState :=
  (InMemory.write after (run + 288) g).writeU64 (run + 32) 0

private theorem kept_mem {run : Ptr} (g : γ) (after : SvmState) (small : InMemory.bytes γ ≤ 96)
    (fit : run.toNat + 384 < 2 ^ 64) (y : Ptr) (word : y.toNat < run.toNat + 32 ∨ run.toNat + 40 ≤ y.toNat)
    (answer : y.toNat < run.toNat + 288 ∨ run.toNat + 384 ≤ y.toNat) : (kept run g after).mem y = after.mem y := by
  have at32 : (run + 32).toNat = run.toNat + 32 := u64_add_toNat_noWrap (by
    change run.toNat + 32 < _
    omega)
  have at288 : (run + 288).toNat = run.toNat + 288 := u64_add_toNat_noWrap (by
    change run.toNat + 288 < _
    omega)
  exact (MemBytes.writeU64_mem_outside _ _ y _ (by omega) (by omega)).trans
    (InMemory.outside after (run + 288) g y (by omega) (by omega))

/-- What the program writes after the call, up to the pass over the answers, is on the stack. -/
theorem kept_high {room : Nat} (fits : Fits h room) {run : Ptr}
    (onStack : run.toNat + stackSize h + room ≤ STACK_MEM_HI.toNat) (g : γ) (after : SvmState) (y : Ptr)
    (high : STACK_MEM_HI.toNat ≤ y.toNat) : (kept run g after).mem y = after.mem y := by
  have sizes := frame_fits h fits
  have top : STACK_MEM_HI.toNat < 2 ^ 63 := by decide
  exact kept_mem g after fits.answer (by omega) y (by omega) (by omega)

/-- After the call the memory holds the state in which the pass over the answers starts. -/
theorem rep_after {bounds : AgaveTxBounds c ms sg ix} {count : n ≤ ms.length}
    (unique : ((ms.take n).map TxAccMeta.key).Nodup) (long : len.toNat ≤ ix.size)
    {run : Ptr} {reserve : UInt64} (aligned : ((reserve + 7) &&& 0xfffffffffffffff8) = reserve)
    (sized : 40 + 72 * h.asks.accounts.length ≤ reserve.toNat) {room : Nat} (fits : Fits h room)
    {base s after : SvmState} {a : Ask α σ} (start : Start bounds pid reserve run base)
    (asked : AskRep h (ctx bounds pid count run) room base s a) (asking : Asking h (ctx bounds pid count run) s a)
    (slot : UInt64)
    (called : frameCall reserve h.asks.program h.asks.accounts
      (trailingCursor (canonical (ix := ix) (sg := sg) bounds pid) (prefixIndex n count) n) (run + 384)
      (UInt64.ofNat h.asks.headSize + UInt64.ofNat a.asked.offers.length * UInt64.ofNat h.asks.offerSize)
      (headed h run slot a s) = .ok () after) (g : γ) :
    let x := trailingInputs c ms sg ix pid (prefixIndex n count) n
    Rep h (ctx bounds pid count run) room
      (trailingInputs (commitIx c ms sg after) ms sg ix pid (prefixIndex n count) n) after (kept run g after)
      a.asked.read g
      ⟨(x.acct h.reads.taker.acc).data, (x.acct h.reads.maker.acc).data, [], 0, a.asked.state⟩ := by
  intro x
  let b : TxSlotBundle c ms sg ix pid ms.length := canonical bounds pid
  let C : Ctx n c ms sg ix pid := ctx bounds pid count run
  let y₂ := trailingInputs (commitIx c ms sg after) ms sg ix pid (prefixIndex n count) n
  have sizes := frame_fits h fits
  have onStack : run.toNat + stackSize h + room ≤ STACK_MEM_HI.toNat := asked.fixed.onStack
  have top : STACK_MEM_HI.toNat < 2 ^ 63 := by decide
  have above : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  have isReady := ready h fits start asked asking slot
  have sp : (headed h run slot a s).stackSp.toNat ≤ run.toNat := by
    rw [headed_only h asked slot]
    exact start.below
  obtain ⟨-, -, -, -, readable, same, -⟩ := FrameCall.ran bounds count unique aligned sized isReady called
  have full : ∀ j : Fin n, b.nonDup (prefixIndex n count j) = true := fun j =>
    (⟨bounds, unique⟩ : StrictInput.Prefix n c ms sg ix pid).full _ j.isLt
  have decodes := decode_after_call bounds readable (prefixIndex n count) full long count
  -- the frame, except the head, the header of the answer and the count of used answers, is as the first pass left it
  have frame : ∀ y : Ptr, run.toNat ≤ y.toNat → y.toNat < STACK_MEM_HI.toNat →
      (y.toNat < run.toNat + 32 ∨ run.toNat + 40 ≤ y.toNat) →
      (y.toNat < run.toNat + 288 ∨ run.toNat + 384 + h.asks.headSize ≤ y.toNat) →
      (kept run g after).mem y = s.mem y := fun y lo hi word answer => by
    refine (kept_mem g after fits.answer (by omega) y word (by omega)).trans ((same y (by omega) fun i _ _ => ?_).trans
      (headed_mem h fits asked slot y (by
        change y.toNat < run.toNat + 384 ∨ run.toNat + 384 + h.asks.headSize ≤ y.toNat
        omega)))
    have := (b.slot_info (full i.1)).1
    exact Or.inl (by
      change y.toNat < (b.slotPtr (prefixIndex n count i.1).val).toNat + 40
      omega)
  -- the accounts are as the call left them
  have high : ∀ y : Ptr, STACK_MEM_HI.toNat ≤ y.toNat → (kept run g after).mem y = after.mem y := fun y le =>
    kept_mem g after fits.answer (by omega) y (by omega) (by omega)
  -- and those that the quoter could not write, as they were
  have record : ∀ i : Fin ms.length, b.nonDup i = true →
      (∀ e ∈ h.asks.accounts, e.2 = true → prefixIndex n count e.1 ≠ i) → ∀ y : Ptr,
      (b.slotPtr i.val).toNat ≤ y.toNat → y.toNat < (b.slotPtr i.val).toNat + 88 + (b.acct i).data.size + 10240 →
      (kept run g after).mem y = s.mem y := fun i nd other y lo hi => by
    have := (b.slot_info nd).1
    exact (high y (by omega)).trans ((FrameCall.record_kept bounds count unique isReady same nd other y lo hi).trans
      (headed_mem h fits asked slot y (Or.inr (by
        change run.toNat + 384 + h.asks.headSize ≤ y.toNat
        omega))))
  have holds : ∀ (i : Fin ms.length) (d : ByteArray), d.size = (b.acct i).data.size →
      (∀ e ∈ h.asks.accounts, e.2 = true → prefixIndex n count e.1 ≠ i) → Holds C s i d →
      Holds C (kept run g after) i d := fun i d size other held => by
    have nd : b.nonDup i = true := held.1
    have at_ := (PassedWalk.data_bounds nd).1
    have info := (b.slot_info nd).2.1
    have dataAt : (b.dataPtr i).toNat = (b.slotPtr i.val).toNat + 88 := dataPtr_toNat_of_lt (by omega)
    refine ⟨nd, window_same held.2 fun y lo hi => record i nd other y ?_ ?_⟩
    · change (b.dataPtr i).toNat ≤ y.toNat at lo
      omega
    · change y.toNat < (b.dataPtr i).toNat + d.size at hi
      omega
  have late : ∀ p (lt : p < C.x.rest.length), ∀ e ∈ h.asks.accounts, e.2 = true →
      prefixIndex n count e.1 ≠ C.passed p lt := fun p lt e _ _ eq => by
    have := congrArg Fin.val eq
    have small := e.1.isLt
    change e.1.val = n + p at this
    omega
  have at_ : ∀ k : Nat, k ≤ 4096 → (run + UInt64.ofNat k).toNat = run.toNat + k := fun k lt =>
    u64_add_ofNat_toNat_noWrap (by omega)
  have word : ∀ k : Nat, k + 8 ≤ stackSize h → (k + 8 ≤ 32 ∨ 40 ≤ k) → k + 8 ≤ 288 →
      (kept run g after).readU64 (run + UInt64.ofNat k) = s.readU64 (run + UInt64.ofNat k) := fun k fit free low => by
    have := at_ k (by omega)
    exact word_same (by omega) fun y lo hi => frame y (by omega) (by omega) (by omega) (by omega)
  have keyAfter : ∀ (p : Ptr), STACK_MEM_HI.toNat ≤ p.toNat → p.toNat + 32 ≤ 2 ^ 64 →
      readPubkey (kept run g after) p = readPubkey after p := fun p le fit =>
    key_same fit fun y lo _ => high y (by omega)
  have was := asked.fixed
  have length : (y₂.acct h.asks.answers).data.size ≤ (b.acct (prefixIndex n count h.asks.answers)).data.size + 10240 := by
    have nd := full h.asks.answers
    have short : (y₂.acct h.asks.answers).data.size < 2 ^ 64 := AskHandler.size_after bounds after nd
    have length := FrameCall.grown bounds count unique aligned sized isReady called nd asking.owned
    have sizeIs : after.readU64 (b.slotPtr (prefixIndex n count h.asks.answers).val + ABI.accDataLenOffset) =
        UInt64.ofNat (y₂.acct h.asks.answers).data.size := by
      injection decodes.size h.asks.answers
    change (after.readU64 (b.slotPtr (prefixIndex n count h.asks.answers).val + ABI.accDataLenOffset)).toNat ≤
      (b.acct (prefixIndex n count h.asks.answers)).data.size + 10240 at length
    rwa [sizeIs, UInt64.toNat_ofNat', Nat.mod_eq_of_lt short] at length
  constructor
  case full => exact fun p lt => asking.fresh _ (List.getElem_mem lt)
  case nodup => exact asking.nodup
  case sized => exact asking.sized
  case answerGrown => exact length
  case fixed =>
    have slotOf : ∀ p (lt : p < C.x.rest.length), ∀ y : Ptr, (b.slotPtr (n + p)).toNat ≤ y.toNat →
        y.toNat < (b.slotPtr (n + p)).toNat + 88 → (kept run g after).mem y = s.mem y := fun p lt y lo hi => by
      refine record _ ((was.passed p lt).2 (asking.fresh _ (List.getElem_mem lt))).1 (late p lt) y lo ?_
      change y.toNat < (b.slotPtr (n + p)).toNat + 88 + _ + 10240
      omega
    have far : ∀ p (lt : p < C.x.rest.length), (b.slotPtr (n + p)).toNat + 88 < 2 ^ 64 := fun p lt => by
      have := (b.slot_info ((was.passed p lt).2 (asking.fresh _ (List.getElem_mem lt))).1).2.1
      change (b.slotPtr (n + p)).toNat + 88 + _ + _ < 2 ^ 64 at this
      omega
    refine ⟨was.onStack, was.passed, fun p lt once => ?_, fun p lt err => ?_, fun p lt => ?_,
      (word 0 (by omega) (by omega) (by omega)).trans was.pidWord,
      (word 8 (by omega) (by omega) (by omega)).trans was.answers,
      (word 16 (by omega) (by omega) (by omega)).trans was.count,
      (word 40 (by omega) (by omega) (by omega)).trans was.ixWord, fun j lt => ?_, ?_, fun j lt => ?_, was.static, ?_, ?_, was.ixRoom⟩
    · have nd : b.nonDup (C.passed p lt) = true := ((was.passed p lt).2 (asking.fresh _ (List.getElem_mem lt))).1
      have info := b.slot_info nd
      have := info.1
      have := info.2.1
      have keyAt : (AccountView.keyPtr (b.slotPtr (n + p))).toNat = (b.slotPtr (n + p)).toNat + 8 :=
        keyPtr_toNat_of_lt (by
          change (b.slotPtr (C.passed p lt).val).toNat + 8 < 2 ^ 64
          omega)
      refine (key_same (by
        change (AccountView.keyPtr (b.slotPtr (C.passed p lt).val)).toNat + 32 ≤ 2 ^ 64
        change (AccountView.keyPtr (b.slotPtr (C.passed p lt).val)).toNat =
          (b.slotPtr (C.passed p lt).val).toNat + 8 at keyAt
        omega) fun y lo hi => ?_).trans (was.keys p lt once)
      change (AccountView.keyPtr (b.slotPtr (n + p))).toNat ≤ y.toNat at lo
      change y.toNat < (AccountView.keyPtr (b.slotPtr (n + p))).toNat + 32 at hi
      exact record _ nd (late p lt) y (by
        change (b.slotPtr (n + p)).toNat ≤ y.toNat
        omega) (by
        change y.toNat < (b.slotPtr (n + p)).toNat + 88 + _ + 10240
        omega)
    · have old := was.mark p lt err
      rw [asking.fresh _ (List.getElem_mem lt)] at old ⊢
      change AccountView.requireNonDup (b.slotPtr (n + p)) err s = .ok () s at old
      change AccountView.requireNonDup (b.slotPtr (n + p)) err (kept run g after) = .ok () (kept run g after)
      rw [mark_read] at old ⊢
      rw [slotOf p lt _ (Nat.le_refl _) (by omega)]
      split at old
      · next yes => rw [ite_eq_left yes]
      · cases old
    · have old := was.next p lt
      change AccountView.nextCursor (b.slotPtr (n + p)) s = .ok (b.slotPtr (n + p + 1)) s at old
      change AccountView.nextCursor (b.slotPtr (n + p)) (kept run g after) =
        .ok (b.slotPtr (n + p + 1)) (kept run g after)
      have := far p lt
      have lenAt : (b.slotPtr (n + p) + ABI.accDataLenOffset).toNat = (b.slotPtr (n + p)).toNat + 80 :=
        u64_add_toNat_noWrap (by
          change (b.slotPtr (n + p)).toNat + 80 < _
          omega)
      rw [next_read] at old ⊢
      rw [slotOf p lt _ (Nat.le_refl _) (by omega),
        word_same (by omega) fun y lo hi => slotOf p lt y (by omega) (by omega)]
      injection old with to_
      rw [to_]
    · have few := fits.backRefs
      have pointer := was.refPtrs j lt
      have moved := word (64 + 8 * j) (by omega) (by omega) (by omega)
      let i := h.reads.backRefs[j].2
      have info := b.slot_info (full i)
      have := info.1
      have := info.2.1
      have keyAt : (AccountView.keyPtr (b.slotPtr (prefixIndex n count i).val)).toNat =
          (b.slotPtr (prefixIndex n count i).val).toNat + 8 := keyPtr_toNat_of_lt (by omega)
      change readPubkey _ ((kept run g after).readU64 (run + UInt64.ofNat (64 + 8 * j))) = x.key i
      rw [moved]
      change s.readU64 (run + UInt64.ofNat (64 + 8 * j)) =
        AccountView.keyPtr (b.slotPtr (prefixIndex n count i).val) at pointer
      rw [pointer]
      exact (keyAfter _ (by omega) (by omega)).trans (decodes.key (.account i) trivial)
    · have zeroIs : zeroAt h = 384 + h.asks.headSize + 8 * h.asks.offerSize := rfl
      have := at_ (zeroAt h) (by omega)
      refine (bytes_same (by
        change (run + UInt64.ofNat (zeroAt h)).toNat + lr < _
        omega) fun y lo hi => ?_).trans was.zero
      change (run + UInt64.ofNat (zeroAt h)).toNat ≤ y.toNat at lo
      change y.toNat < (run + UInt64.ofNat (zeroAt h)).toNat + lr at hi
      exact frame y (by omega) (by omega) (by omega) (by omega)
    · have few := fits.backRefs
      exact (word (64 + 8 * j) (by omega) (by omega) (by omega)).trans (was.refPtrs j lt)
    · have span := b.ixSpanValid
      have start_ : STACK_MEM_HI.toNat ≤ b.ixSlice.ptr.toNat := span.1
      refine ⟨was.ix.fit, byteArray_ext_of_read_eq (readByteArray_size ..) fun i lt => ?_⟩
      have fit : b.ixSlice.ptr.toNat + ix.size < 2 ^ 64 := was.ix.fit
      change i < (readByteArray _ _ ix.size).size at lt
      rw [readByteArray_size] at lt
      have small : (UInt64.ofNat i).toNat = i := by
        rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
      have read := decodes.argByteAt (UInt64.ofNat i) (by
        rw [small]
        exact lt)
      rw [small] at read
      have byte : after.mem (b.ixSlice.ptr + UInt64.ofNat i) = byteArrayRead ix i := by
        injection read
      refine (byteArrayRead_readByteArray _ _ _ _ lt).trans ((high _ ?_).trans byte)
      change STACK_MEM_HI.toNat ≤ (b.ixSlice.ptr + UInt64.ofNat i).toNat
      rw [u64_add_ofNat_toNat_noWrap (by omega)]
      omega
    · have pidAt : (b.progIdPtr).toNat = b.ixSlice.ptr.toNat + ix.size :=
        u64_add_ofNat_toNat_noWrap (a := b.ixSlice.ptr) (k := ix.size) was.ix.fit
      have span := b.ixSpanValid.1
      have end_ : b.ixSlice.ptr.toNat + ix.size + 32 ≤ 2 ^ 64 := by
        have limit := b.hB.2.2
        change ACC_MEM_LO.toNat + 8 + totalAccsBytes b.specs + 8 + ix.size + 32 < 2 ^ 64 at limit
        have after_ : (afterAccsPtr ACC_MEM_LO b.specs).toNat = ACC_MEM_LO.toNat + 8 + totalAccsBytes b.specs :=
          b.validInput.accPtr_toNat (Nat.le_refl _)
        have h8 : (8 : UInt64).toNat = 8 := rfl
        have : b.ixSlice.ptr.toNat = (afterAccsPtr ACC_MEM_LO b.specs).toNat + 8 :=
          (u64_add_toNat_noWrap (by omega)).trans (by rw [h8])
        omega
      exact (keyAfter b.progIdPtr (by omega) (by omega)).trans (decodes.key .program trivial)
  case used => exact MemBytes.readU64_writeU64_self ..
  case few => exact Nat.zero_le _
  case read =>
    have small := fits.read
    have := at_ 96 (by omega)
    refine (InMemory.read_local _ _ _ (by
      change (run + UInt64.ofNat 96).toNat + _ < _
      omega) fun y lo hi => ?_).trans asked.read
    change (run + UInt64.ofNat 96).toNat ≤ y.toNat at lo
    change y.toNat < (run + UInt64.ofNat 96).toNat + _ at hi
    exact frame y (by omega) (by omega) (by omega) (by omega)
  case state =>
    have small := fits.state
    have := at_ 192 (by omega)
    refine (InMemory.read_local _ _ _ (by
      change (run + UInt64.ofNat 192).toNat + _ < _
      omega) fun y lo hi => ?_).trans asked.state
    change (run + UInt64.ofNat 192).toNat ≤ y.toNat at lo
    change y.toNat < (run + UInt64.ofNat 192).toNat + _ at hi
    exact frame y (by omega) (by omega) (by omega) (by omega)
  case answer =>
    have small := fits.answer
    have at288 : (run + 288).toNat = run.toNat + 288 := at_ 288 (by omega)
    have at32 : (run + 32).toNat = run.toNat + 32 := at_ 32 (by omega)
    refine (InMemory.read_local _ (InMemory.write after (run + 288) g) _ (by
      change (run + 288).toNat + _ < _
      omega) fun y lo hi => ?_).trans (InMemory.read_write _ _ _ (by omega))
    change (run + 288).toNat ≤ y.toNat at lo
    exact MemBytes.writeU64_mem_outside _ _ y _ (by omega) (by omega)
  case taker =>
    exact holds _ _ rfl (fun e member yes eq => (fits.notPassed e member yes).1
      (DslPdaExt.prefixIndex_injective (hLen := count) eq)) asked.taker
  case maker =>
    exact holds _ _ rfl (fun e member yes eq => (fits.notPassed e member yes).2
      (DslPdaExt.prefixIndex_injective (hLen := count) eq)) asked.maker
  case sizes => exact ⟨rfl, rfl⟩
  case kept => exact fun _ _ => ⟨rfl, rfl⟩
  case markets =>
    intro p lt notDup
    have acct := ((was.passed p lt).2 notDup).2
    refine holds _ _ ?_ (late p lt) (asked.markets p lt notDup)
    exact congrArg (fun e : ChainAcct => e.data.size) acct
  case records =>
    let i := h.asks.answers
    let j := prefixIndex n count i
    have nd : b.nonDup j = true := full i
    have info := b.slot_info nd
    have := info.1
    have limit := info.2.1
    have dataAt : (b.dataPtr j).toNat = (b.slotPtr j.val).toNat + 88 := dataPtr_toNat_of_lt (by omega)
    have short : (y₂.acct i).data.size < 2 ^ 64 := AskHandler.size_after bounds after nd
    have length : (y₂.acct i).data.size ≤ (b.acct j).data.size + 10240 := length
    have grow : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
    have fit : (b.dataPtr j).toNat + (y₂.acct i).data.size < 2 ^ 64 := by omega
    refine ⟨fit, byteArray_ext_of_read_eq (readByteArray_size ..) fun k lt => ?_⟩
    rw [readByteArray_size] at lt
    change k < (y₂.acct i).data.size at lt
    have small : (UInt64.ofNat k).toNat = k := by
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    have read := decodes.byte i (UInt64.ofNat k) ((Query.Fits.iff_le_size short).mpr (by
      rw [small]
      exact lt))
    rw [small] at read
    have byte : after.mem (b.dataPtr j + UInt64.ofNat k) = byteArrayRead (y₂.acct i).data k := by
      injection read
    refine (byteArrayRead_readByteArray _ _ _ _ lt).trans ((high _ ?_).trans byte)
    change STACK_MEM_HI.toNat ≤ (b.dataPtr j + UInt64.ofNat k).toNat
    rw [u64_add_ofNat_toNat_noWrap (by omega)]
    omega
  case only =>
    refine ⟨?_, fun y le _ => high y le⟩
    have stored := InMemory.frame after (run + 288) g
    change { InMemory.write after (run + 288) g with mem := (kept run g after).mem } = _
    rw [stored]

end
end LeanSVM.Verify.OfferCall.Send

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.OfferCall.Send."
