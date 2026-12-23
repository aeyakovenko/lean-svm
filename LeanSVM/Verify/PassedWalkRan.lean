import LeanSVM.Verify.PassedWalkLoop
import LeanSVM.Verify.TransactionHandler

/-!
# What a successful call of a `Walk` did (lean-svm#188)

`Walk.ran`: the accounts met the specs, the passed accounts are distinct and none is a declared one, `Walk.eval`
accepted them, and the chain holds exactly the words it returned.
-/
set_option autoImplicit false
namespace LeanSVM.Verify.PassedWalk
open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.HandlerContract
  ConstructiveChainAuto LeanSVM.Verify.DslLifecycle LeanSVM.Verify.DslMultiWrite

variable {n : Nat} {len : UInt64} {la lr : Nat} {α γ δ ρ : Type} {w : Walk n len la lr α γ δ ρ}
  {c c' : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}

/-! ### The keys of `backRefs` onto the stack -/

theorem saveKeys_ok {run : Ptr} (on : OnStack run) (slot : Fin n → AccountView) :
    ∀ (refs : List (UInt64 × Fin n)) (at_ : Nat) (s post : SvmState), at_ + 8 * refs.length ≤ 120 → 56 ≤ at_ →
      saveKeys slot refs (UInt64.ofNat at_) run s = .ok () post →
      (∀ (k : Nat) (lt : k < refs.length),
        post.readU64 (run + UInt64.ofNat (at_ + 8 * k)) = AccountView.keyPtr (slot refs[k].2)) ∧
      (∀ q, q + 8 ≤ at_ → post.readU64 (run + UInt64.ofNat q) = s.readU64 (run + UInt64.ofNat q)) ∧
      ∀ a : Ptr, STACK_MEM_HI.toNat ≤ a.toNat → post.mem a = s.mem a
  | [], _, _, _, _, _, ok => by
    cases ok
    exact ⟨fun _ lt => absurd lt (Nat.not_lt_zero _), fun _ _ => rfl, fun _ _ => rfl⟩
  | (off, i) :: rest, at_, s, post, room, low, ok => by
    rw [saveKeys] at ok
    obtain ⟨_, s1, store, tail1⟩ := (LeanSVM.Verify.bind_ok_iff ..).mp ok
    have stored : storeU64 run (UInt64.ofNat at_) (AccountView.keyPtr (slot i)) s =
        .ok () (s.writeU64 (run + UInt64.ofNat at_) (AccountView.keyPtr (slot i))) := rfl
    rw [stored] at store
    cases store
    have here : at_ ≤ 112 := by
      simp only [List.length_cons] at room
      omega
    rw [show UInt64.ofNat at_ + 8 = UInt64.ofNat (at_ + 8) by rw [UInt64.ofNat_add]; rfl] at tail1
    obtain ⟨keys, others, above⟩ := saveKeys_ok on slot rest (at_ + 8) _ post
      (by simp only [List.length_cons] at room; omega) (by omega) tail1
    refine ⟨fun k lt => ?_, fun q le => ?_, fun a ha => (above a ha).trans (on.above _ _ here ha)⟩
    · cases k with
      | zero =>
        rw [Nat.mul_zero, Nat.add_zero, others at_ (Nat.le_refl _), readU64_writeU64_same']
        rfl
      | succ k =>
        rw [show at_ + 8 * (k + 1) = at_ + 8 + 8 * k by omega]
        exact keys k (by simpa using lt)
    · rw [others q (by omega), on.other _ _ here (by omega) (by omega)]

/-! ### The sums over the table -/

theorem sumAll_ok {s post : SvmState} {head : Ptr} {T : ByteArray} (held : Records w s head T) :
    ∀ (offs : List UInt64), (∀ off ∈ offs, off.toNat + 8 ≤ w.table.size.toNat) →
      ∀ (k : List UInt64 → SolanaM Unit), sumAll (head + w.table.first) w.table.size w.table.count offs k s = .ok () post →
      ∃ sums : List UInt64, offs.mapM (fun off =>
          let v := ((List.range w.table.count.toNat).map fun j =>
            (byteArrayReadU64 T (w.recAt j + off.toNat)).toNat).sum
          if v < 2 ^ 64 then (.ok (UInt64.ofNat v) : Except UInt64 UInt64) else .error Err.arithmeticOverflow) = .ok sums ∧
        k sums s = .ok () post
  | [], _, k, ok => ⟨[], rfl, ok⟩
  | off :: rest, fits, k, ok => by
    rw [sumAll] at ok
    obtain ⟨v, s1, summed, tail1⟩ := (LeanSVM.Verify.bind_ok_iff ..).mp ok
    have fit := fits off List.mem_cons_self
    have read : ∀ i : UInt64, i.toNat < w.table.count.toNat →
        loadU64 (head + w.table.first + off + i * w.table.size) 0 s =
          .ok (UInt64.ofNat (byteArrayReadU64 T (w.recAt i.toNat + off.toNat)).toNat) s ∧
          (byteArrayReadU64 T (w.recAt i.toNat + off.toNat)).toNat < 2 ^ 64 := by
      intro i lt
      refine ⟨?_, (byteArrayReadU64 T _).toNat_lt⟩
      obtain ⟨le, at_⟩ := held.field i off lt 8 fit
      rw [(TxForward.fwd_loadU64 _ _ s).run, UInt64.ofNat_toNat, UInt64.add_zero,
        show head + w.table.first + off + i * w.table.size = head + w.table.first + i * w.table.size + off by
          rw [UInt64.add_assoc, UInt64.add_comm off, ← UInt64.add_assoc],
        at_, held.window.word _ le]
    obtain ⟨same, total⟩ := sumWords_run (fun j => (byteArrayReadU64 T (w.recAt j + off.toNat)).toNat) read summed
    rw [same] at tail1
    obtain ⟨sums, mapped, done⟩ := sumAll_ok held rest (fun o m => fits o (List.mem_cons_of_mem _ m))
      (fun l => k (v :: l)) tail1
    refine ⟨v :: sums, ?_, done⟩
    have small : ((List.range w.table.count.toNat).map fun j =>
        (byteArrayReadU64 T (w.recAt j + off.toNat)).toNat).sum < 2 ^ 64 := total ▸ v.toNat_lt
    have value : UInt64.ofNat ((List.range w.table.count.toNat).map fun j =>
        (byteArrayReadU64 T (w.recAt j + off.toNat)).toNat).sum = v := by
      rw [← total, UInt64.ofNat_toNat]
    rw [List.mapM_cons]
    simp only [small, ↓reduceIte, value]
    rw [mapped]
    rfl

/-! ### The words as one write per account -/

theorem Mem.writeN {b : TxSlotBundle c ms sg ix pid ms.length} :
    ∀ (k : Nat) (idx : Fin k → Fin ms.length) (fs : Fin k → Contract.Words) (D : Fin ms.length → ByteArray)
      (s : SvmState), Mem b D s → (∀ i, b.nonDup (idx i) = true) → (∀ i j, idx i = idx j → i = j) →
      (∀ i, Contract.Fits (D (idx i)).size (fs i)) →
      ∃ D' : Fin ms.length → ByteArray,
        Mem b D' (writeWordsN k (fun i => b.dataPtr (idx i)) fs s) ∧
        (∀ i, D' (idx i) = applyWordsBytes (D (idx i)) (fs i)) ∧
        (∀ j, (∀ i, j ≠ idx i) → D' j = D j) ∧
        ∀ a : Ptr, a.toNat < STACK_MEM_HI.toNat → (writeWordsN k (fun i => b.dataPtr (idx i)) fs s).mem a = s.mem a
  | 0, _, _, D, _, m, _, _, _ => ⟨D, m, fun i => i.elim0, fun _ _ => rfl, fun _ _ => rfl⟩
  | k + 1, idx, fs, D, s, m, full, inj, fits => by
    have first := m.write (full 0) (fits 0)
    have apart : ∀ i : Fin k, idx i.succ ≠ idx 0 := fun i eq => Fin.succ_ne_zero i (inj _ _ eq)
    obtain ⟨D', m', each, rest, low⟩ := Mem.writeN k (fun i => idx i.succ) (fun i => fs i.succ) _ _ first
      (fun i => full _) (fun i j eq => Fin.succ_inj.mp (inj _ _ eq))
      (fun i => by simp only [apart i, ↓reduceIte]; exact fits _)
    refine ⟨D', m', fun i => ?_, fun j away => ?_, fun a ha => ?_⟩
    · refine Fin.cases ?_ (fun i => ?_) i
      · rw [rest (idx 0) (fun i => (apart i).symm)]
        simp only [↓reduceIte]
      · rw [each i]
        simp only [apart i, ↓reduceIte]
    · rw [rest j (fun i => away i.succ)]
      simp only [away 0, ↓reduceIte]
    · exact (low a ha).trans (write_below (full 0) (by rw [← m.size]; exact fits 0) s a ha)

/-- Two states with the same account data, both as serialized elsewhere, agree above the stack. -/
theorem Mem.agree {b : TxSlotBundle c ms sg ix pid ms.length} {D : Fin ms.length → ByteArray} {s t : SvmState}
    (hs : Mem b D s) (ht : Mem b D t) (a : Ptr) (above : STACK_MEM_HI.toNat ≤ a.toNat) : s.mem a = t.mem a := by
  by_cases inside : DataRegion b a
  · obtain ⟨j, full, lo, hi⟩ := inside
    have bytes : readByteArray s (b.dataPtr j) (b.acct j).data.size =
        readByteArray t (b.dataPtr j) (b.acct j).data.size := (hs.data j full).trans (ht.data j full).symm
    have at_ : b.dataPtr j + UInt64.ofNat (a.toNat - (b.dataPtr j).toNat) = a := by
      apply UInt64.toNat_inj.mp
      have := a.toNat_lt
      rw [u64_add_ofNat_toNat_noWrap (by omega)]
      omega
    have off : a.toNat - (b.dataPtr j).toNat < (b.acct j).data.size := by omega
    have eq := congrArg (fun d => byteArrayRead d (a.toNat - (b.dataPtr j).toNat)) bytes
    simp only [byteArrayRead_readByteArray _ _ _ _ off, at_] at eq
    exact eq
  · have out : ¬ stackOrRegion (DataRegion b) a := fun h => h.elim (fun below => Nat.not_le.mpr below above) inside
    exact (hs.rest a out).trans (ht.rest a out).symm

/-! ### The whole call -/

namespace Walk

theorem ran (wf : w.WellFormed) (bounds : AgaveTxBounds c ms sg ix)
    (success : Ran (w.entry getClockSlot) c ms sg ix pid c') (fits : n < 2 ^ 64 := by decide) :
    ∃ count : n ≤ ms.length,
      let x := trailingInputs c ms sg ix pid (prefixIndex n count) n
      ∃ out : List (Pubkey × Contract.Words), Saw x c ms sg ix pid ∧ (∀ p ∈ w.specs, p.2.Sat x p.1) ∧
        (∀ e ∈ x.rest, e.key ∈ (ms.drop n).map TxAccMeta.key ∧ e.acct = c.acctOrEmpty e.key) ∧
        (x.rest.map (·.key)).Nodup ∧ (∀ e ∈ x.rest, ∀ i, e.key ≠ x.key i) ∧
        w.eval x c.slot = .ok out ∧ Wrote c c' pid out ∧
        (∀ k, k ∉ out.map Prod.fst → c'.acctOrEmpty k = c.acctOrEmpty k) := by
  obtain ⟨st, post, same, stack, now, run, rfl⟩ := success
  unfold Walk.entry PassedWalk.main at run
  obtain ⟨count, distinct⟩ := VerifiedHandler2.prefixTrailing_of_ok w.errDup bounds same fits run
  have valid : ValidSerializedInput st ACC_MEM_LO distinct.slots.specs (UInt64.ofNat ix.size) := by
    have v := validSerializedInput_of_mem_eq same (serializeTx_valid_input_of_bounds c ms sg ix pid bounds)
    rwa [TxSlotBundle.specs]
  let b := HandlerContract.canonical (ix := ix) bounds pid
  have prefixFull : ∀ j : Fin n, b.nonDup (prefixIndex n count j) = true := fun j => by
    have nd := distinct.slots.hNonDup _ (distinct.full (prefixIndex n count j) j.isLt)
    simp only [b, HandlerContract.canonical, nd, Bool.not_false]
  rw [withPrefixTrailing_run n w.errDup _ b (validSerializedInput_of_mem_eq same
    (serializeTx_valid_input_of_bounds c ms sg ix pid bounds)) count prefixFull] at run
  obtain ⟨slotValue, w0, clock, slotIs⟩ := fwd_getClockSlot_at_entry st stack
  have shape := getClockSlot_frame clock.run
  rw [now] at slotIs
  let cur : Query.Cursor (Fin n) := trailingCursor b (prefixIndex n count) n
  let x := trailingInputs c ms sg ix pid (prefixIndex n count) n
  let es := trailingEntries c ms sg n
  have saw : Saw x c ms sg ix pid := by
    have s := Saw.of_inputs (c := c) (sg := sg) (ix := ix) (pid := pid) count
    exact ⟨s.keys, s.acct, s.writable, s.signer, s.data, s.program⟩
  obtain ⟨_, s1, clocked, tail1⟩ := (LeanSVM.Verify.bind_ok_iff ..).mp run
  rw [clock.run] at clocked
  cases clocked
  obtain ⟨_, s2, enough, tail2⟩ := (LeanSVM.Verify.bind_ok_iff ..).mp tail1
  obtain ⟨check, same2⟩ := (require_ok_iff ..).mp enough
  rw [same2] at tail2
  have long : len.toNat ≤ ix.size := by
    have le := of_decide_eq_true check
    rw [ge_iff_le, UInt64.le_iff_toNat_le] at le
    exact b.ixSlice_len_toNat ▸ le
  have frame : MemStackOr b.sPre w0 (fun _ => False) := fun a ha => (clock.mem a ha).trans (congrFun same a)
  have decodes := decodeTrailing (l := len.toNat) b (prefixIndex n count) prefixFull (t := w0) frame long n count
  obtain ⟨a, s3, readRun, tail3⟩ := (LeanSVM.Verify.bind_ok_iff ..).mp tail2
  rw [(guardedRead w.specs Err.invalidAccountData w.distinct w.read).valid decodes (wf.bounded x long)] at readRun
  change Query.result w0 ((guardedRead w.specs Err.invalidAccountData w.distinct w.read).eval x) = .ok a s3 at readRun
  cases read : (guardedRead w.specs Err.invalidAccountData w.distinct w.read).eval x with
  | error e =>
    rw [read] at readRun
    cases readRun
  | ok value =>
    rw [read] at readRun
    cases readRun
    obtain ⟨sat, -, -⟩ := (guardedRead_eval_ok_iff _ _ _ _ x a).mp read
    obtain ⟨_, s4, bounded, tail4⟩ := (LeanSVM.Verify.bind_ok_iff ..).mp tail3
    obtain ⟨atMost, same4⟩ := (require_ok_iff ..).mp bounded
    rw [same4] at tail4
    have countIs : cur.rest.count.toNat = es.length := decodes.restCount
    have notMany : ¬ w.max.toNat < es.length := by
      have le := UInt64.le_iff_toNat_le.mp (of_decide_eq_true atMost)
      change cur.rest.count.toNat ≤ w.max.toNat at le
      omega
    -- the table
    obtain ⟨spec, listed, writableSpec, program, room, finishFits⟩ := wf.table
    let h : Fin ms.length := prefixIndex n count w.table.acc
    have hFull : b.nonDup h = true := prefixFull _
    have tableData : (x.acct w.table.acc).data = (b.acct h).data := rfl
    have minLe : spec.minSize.toNat ≤ (b.acct h).data.size := (sat _ listed).minSize_le
    have inside : w.table.first.toNat + w.table.count.toNat * w.table.size.toNat ≤ (b.acct h).data.size :=
      Nat.le_trans room minLe
    have mem0 : Mem b (fun j => (b.acct j).data) w0 := Mem.start frame
    have records0 : Records w w0 (b.dataPtr h) (b.acct h).data := ⟨mem0.window hFull, inside⟩
    have counted := countUsed_run wf.sizes records0
    obtain ⟨used, s5, countRun, tail5⟩ := (LeanSVM.Verify.bind_ok_iff ..).mp tail4
    rw [show AccountView.dataPtr (cur.slot w.table.acc) = b.dataPtr h from rfl] at countRun tail5
    rw [counted] at countRun
    cases countRun
    obtain ⟨_, s6, equal, tail6⟩ := (LeanSVM.Verify.bind_ok_iff ..).mp tail5
    obtain ⟨isCount, same6⟩ := (require_ok_iff ..).mp equal
    rw [same6] at tail6
    have usedIs : es.length = (List.range w.table.count.toNat).countP (w.inUse (b.acct h).data) := by
      have eq := congrArg UInt64.toNat (beq_iff_eq.mp isCount)
      have le : (List.range w.table.count.toNat).countP (w.inUse (b.acct h).data) ≤ w.table.count.toNat :=
        Nat.le_trans List.countP_le_length (by simp)
      rw [UInt64.toNat_ofNat_of_lt' (Nat.lt_of_le_of_lt le w.table.count.toNat_lt)] at eq
      exact (eq.trans countIs).symm
    -- the block on the stack
    obtain ⟨runPtr, s7, alloc, tail7⟩ := (LeanSVM.Verify.bind_ok_iff ..).mp tail6
    obtain ⟨runIs, s7Is⟩ := (stackAlloc_ok_iff ..).mp alloc
    have sp : w0.stackSp = STACK_MEM_HI - 40 := by rw [shape, stack]
    have runAt : runPtr = STACK_MEM_HI - 40 - 120 := by
      rw [runIs, sp]
      decide
    have on : OnStack runPtr := by
      unfold OnStack
      rw [runAt]
      decide
    have mem7 : s7.mem = w0.mem := by rw [s7Is]
    obtain ⟨_, s8, started, tail8⟩ := (LeanSVM.Verify.bind_ok_iff ..).mp tail7
    rw [saveState_run] at started
    cases started
    obtain ⟨_, s9, store32, tail9⟩ := (LeanSVM.Verify.bind_ok_iff ..).mp tail8
    obtain ⟨_, s10, store48, tail10⟩ := (LeanSVM.Verify.bind_ok_iff ..).mp tail9
    have stored32 : ∀ u : SvmState, storeU64 runPtr 32 0 u = .ok () (u.writeU64 (runPtr + UInt64.ofNat 32) 0) :=
      fun _ => rfl
    have stored48 : ∀ u : SvmState, storeU64 runPtr 48 cur.pid u =
        .ok () (u.writeU64 (runPtr + UInt64.ofNat 48) cur.pid) := fun _ => rfl
    rw [stored32] at store32
    cases store32
    rw [stored48] at store48
    cases store48
    obtain ⟨_, s11, savedKeys, tail11⟩ := (LeanSVM.Verify.bind_ok_iff ..).mp tail10
    have few := wf.passed.2.2.2.2.2
    obtain ⟨keyWords, keptWords, keyAbove⟩ := saveKeys_ok on cur.slot w.backRefs 56 _ _ (by omega)
      (Nat.le_refl _) savedKeys
    let keys := w.backRefs.map fun r => AccountView.keyPtr (cur.slot r.2)
    have keysFew : keys.length ≤ 8 := by simpa [keys] using few
    have blk0 : Block s11 runPtr (w.start a c.slot) 0 cur.pid keys := by
      have before (q : Nat) (le : q + 8 ≤ 32) :
          s11.readU64 (runPtr + UInt64.ofNat q) = (Contract.writeWords runPtr s7
            (stateWords (w.start a slotValue))).readU64 (runPtr + UInt64.ofNat q) := by
        rw [keptWords q (by omega), on.other _ _ (by omega) (by omega) (by omega),
          on.other _ _ (by omega) (by omega) (by omega)]
      have words (q : Nat) (v : UInt64) (le : q + 8 ≤ 32)
          (held : (Contract.writeWords runPtr s7 (stateWords (w.start a slotValue))).readU64
            (runPtr + UInt64.ofNat q) = v) : s11.readU64 (runPtr + UInt64.ofNat q) = v := (before q le).trans held
      have z : (0 : UInt64) = UInt64.ofNat 0 := rfl
      have e8 : (8 : UInt64) = UInt64.ofNat 8 := rfl
      have e16 : (16 : UInt64) = UInt64.ofNat 16 := rfl
      have e24 : (24 : UInt64) = UInt64.ofNat 24 := rfl
      have state : (w.start a slotValue) = w.start a c.slot := by rw [slotIs]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, fun k lt => ?_⟩
      · rw [z]
        refine words 0 _ (by omega) ?_
        simp only [stateWords, Contract.writeWords, z, e8, e16, e24]
        rw [on.other _ _ (by omega) (by omega) (by omega), on.other _ _ (by omega) (by omega) (by omega),
          on.other _ _ (by omega) (by omega) (by omega), readU64_writeU64_same', state]
      · rw [e8]
        refine words 8 _ (by omega) ?_
        simp only [stateWords, Contract.writeWords, z, e8, e16, e24]
        rw [on.other _ _ (by omega) (by omega) (by omega), on.other _ _ (by omega) (by omega) (by omega),
          readU64_writeU64_same', state]
      · rw [e16]
        refine words 16 _ (by omega) ?_
        simp only [stateWords, Contract.writeWords, z, e8, e16, e24]
        rw [on.other _ _ (by omega) (by omega) (by omega), readU64_writeU64_same', state]
      · rw [e24]
        refine words 24 _ (by omega) ?_
        simp only [stateWords, Contract.writeWords, z, e8, e16, e24]
        rw [readU64_writeU64_same', state]
      · rw [show (32 : UInt64) = UInt64.ofNat 32 from rfl, keptWords 32 (by omega),
          on.other _ _ (by omega) (by omega) (by omega), readU64_writeU64_same']
      · rw [show (48 : UInt64) = UInt64.ofNat 48 from rfl, keptWords 48 (by omega), readU64_writeU64_same']
      · have : k < w.backRefs.length := by simpa [keys] using lt
        rw [keyWords k this]
        simp only [keys, List.getElem_map]
    have above11 : ∀ u : Ptr, STACK_MEM_HI.toNat ≤ u.toNat → s11.mem u = w0.mem u := by
      intro u hu
      rw [keyAbove u hu, on.above _ _ (by omega) hu, on.above _ _ (by omega) hu]
      simp only [stateWords, Contract.writeWords]
      rw [show (0 : UInt64) = UInt64.ofNat 0 from rfl, show (8 : UInt64) = UInt64.ofNat 8 from rfl,
        show (16 : UInt64) = UInt64.ofNat 16 from rfl, show (24 : UInt64) = UInt64.ofNat 24 from rfl,
        on.above _ _ (by omega) hu, on.above _ _ (by omega) hu, on.above _ _ (by omega) hu,
        on.above _ _ (by omega) hu, mem7]
    -- the passed accounts, as the loops see them
    have nLe : ∀ k, k < es.length → n + k < ms.length := fun k lt => by
      simp only [es, trailingEntries, List.length_map, List.length_drop, List.length_finRange] at lt
      omega
    have esAt : ∀ (k : Nat) (lt : k < es.length), es[k] = trailingEntry c ms sg ⟨n + k, nLe k lt⟩ := by
      intro k lt
      simp only [es, trailingEntries, List.getElem_map, List.getElem_drop, List.getElem_finRange]
      rfl
    have esLength : es.length = ms.length - n := by simp [es, trailingEntries]
    have small : ∀ e ∈ es, e.acct.data.size < 2 ^ 64 := by
      intro e me
      obtain ⟨k, lt, rfl⟩ := List.mem_iff_getElem.mp me
      rw [esAt k lt]
      have big := b.hB.2.1 (b.accMeta ⟨n + k, nLe k lt⟩) (List.getElem_mem (nLe k lt))
      change (b.acct ⟨n + k, nLe k lt⟩).data.size < 2 ^ 64
      exact Nat.lt_of_le_of_lt (Nat.le_add_right _ _) big
    have facts : ∀ (k : Nat) (lt : k < es.length) (u : SvmState),
        (∀ p : Ptr, STACK_MEM_HI.toNat ≤ p.toNat → u.mem p = s11.mem p) →
        Entry w x es[k] u (b.slotPtr (n + k)) (b.dataPtr h) cur.pid (b.acct h).data cur.slot ∧
          AccountView.nextCursor (b.slotPtr (n + k)) u = .ok (b.slotPtr (n + (k + 1))) u := by
      intro k lt u keep
      have inMs := nLe k lt
      have uFrame : MemStackOr b.sPre u (fun _ => False) := by
        intro p hp
        have above : STACK_MEM_HI.toNat ≤ p.toNat := Nat.le_of_not_lt fun below => hp (.inl below)
        exact ((keep p above).trans (above11 p above)).trans (frame p hp)
      have dec := decodeTrailing (l := len.toNat) b (prefixIndex n count) prefixFull (t := u) uFrame long n count
      have walks := (decodeTrailing (l := len.toNat) b (prefixIndex n count) prefixFull (t := u) uFrame long (n + k)
        (by omega)).restWalk
      have split : (trailingInputs c ms sg ix pid (prefixIndex n count) (n + k)).rest =
          es[k] :: trailingEntries c ms sg (n + k + 1) := by
        change trailingEntries c ms sg (n + k) = _
        rw [esAt k lt]
        unfold trailingEntries
        rw [List.drop_eq_getElem_cons (by simpa using inMs), List.map_cons, List.getElem_finRange]
        rfl
      rw [split] at walks
      obtain ⟨marker, reads, _⟩ := walks
      have uMem : Mem b (fun j => (b.acct j).data) u := Mem.start uFrame
      have dupIs : es[k].dup = false → b.nonDup ⟨n + k, inMs⟩ = true := by
        intro nd
        have len_ : n + k < (txAccSpecs c ms sg).length := by rw [txAccSpecs_length]; exact inMs
        have spec_ := isDup_eq (c := c) (sg := sg) ⟨n + k, inMs⟩ len_
        rw [← esAt k lt, nd] at spec_
        simp only [b, HandlerContract.canonical, spec_, Bool.not_false]
      refine ⟨⟨marker, reads, fun nd => ?_, ⟨uMem.window hFull, inside⟩, ?_, fun r mr => ?_⟩, ?_⟩
      · have full := dupIs nd
        have win := uMem.window full
        rw [esAt k lt]
        exact win
      · exact dec.key .program trivial
      · exact dec.key (.account r.2) trivial
      · exact nextCursor_slot b uFrame inMs
    obtain ⟨_, s12, looped, tail12⟩ := (LeanSVM.Verify.bind_ok_iff ..).mp tail11
    obtain ⟨admits, rises, S1, last1, looked, blk1, above12⟩ := lookLoop_ok wf (x := x) (es := es) (t0 := s11)
      (ptr := fun k => b.slotPtr (n + k)) on countIs small facts es.length 0 0 0 (w.start a c.slot) s11 s12
      (by omega) rfl (Nat.zero_le _) blk0 (fun _ _ => rfl) looped
    simp only [List.drop_zero] at admits rises looked
    obtain ⟨loaded, s13, load, tail13⟩ := (LeanSVM.Verify.bind_ok_iff ..).mp tail12
    rw [loadState_block blk1] at load
    cases load
    obtain ⟨S2, s14, decided, tail14⟩ := (LeanSVM.Verify.bind_ok_iff ..).mp tail13
    rw [Scalar.valid] at decided
    cases made : (w.decide a S1).eval with
    | error e =>
      rw [made] at decided
      cases decided
    | ok S3 =>
      rw [made] at decided
      cases decided
      obtain ⟨_, s15, resaved, tail15⟩ := (LeanSVM.Verify.bind_ok_iff ..).mp tail14
      rw [saveState_run] at resaved
      cases resaved
      obtain ⟨blk2, above15⟩ := blk1.save on keysFew S2
      have frame15 : MemStackOr b.sPre (Contract.writeWords runPtr s12 (stateWords S2)) (fun _ => False) := by
        intro p hp
        have above : STACK_MEM_HI.toNat ≤ p.toNat := Nat.le_of_not_lt fun below => hp (.inl below)
        exact ((above15 p above).trans ((above12 p above).trans (above11 p above))).trans (frame p hp)
      have mem15 : Mem b (fun j => (b.acct j).data) (Contract.writeWords runPtr s12 (stateWords S2)) :=
        Mem.start frame15
      -- pass 2
      have passedFull : ∀ (p : Nat) (lt : p < es.length), es[p].dup = false := by
        intro p lt
        have ad := admits _ (List.getElem_mem lt)
        cases dup : es[p].dup with
        | false => rfl
        | true =>
          unfold Walk.admit at ad
          rw [dup] at ad
          cases ad
      let index : Nat → Fin ms.length := fun p => if lt : n + p < ms.length then ⟨n + p, lt⟩ else h
      have indexAt : ∀ p, p < es.length → (index p).val = n + p := fun p lt => by
        simp only [index, nLe p lt, ↓reduceDIte]
      have indexFull : ∀ p, p < es.length → b.nonDup (index p) = true := by
        intro p lt
        have inMs := nLe p lt
        have len_ : n + p < (txAccSpecs c ms sg).length := by rw [txAccSpecs_length]; exact inMs
        have spec_ := isDup_eq (c := c) (sg := sg) ⟨n + p, inMs⟩ len_
        rw [← esAt p lt, passedFull p lt] at spec_
        simp only [index, inMs, ↓reduceDIte, b, HandlerContract.canonical, spec_, Bool.not_false]
      have indexApart : ∀ p, p < es.length → index p ≠ h := by
        intro p lt eq
        have val := congrArg Fin.val eq
        rw [indexAt p lt] at val
        have : h.val < n := w.table.acc.isLt
        omega
      have distinctIndex : ∀ p q, p < es.length → q < es.length → index p = index q → p = q := by
        intro p q hp hq eq
        have val := congrArg Fin.val eq
        rw [indexAt p hp, indexAt q hq] at val
        omega
      have keyIndex : ∀ (p : Nat) (lt : p < es.length), es[p].key = b.key (index p) := by
        intro p lt
        have inMs := nLe p lt
        rw [esAt p lt]
        simp only [index, inMs, ↓reduceDIte]
        rfl
      have dataIndex : ∀ (p : Nat) (lt : p < es.length), es[p].acct.data = (b.acct (index p)).data := by
        intro p lt
        have inMs := nLe p lt
        rw [esAt p lt]
        simp only [index, inMs, ↓reduceDIte]
        rfl
      have largeEnough : ∀ e ∈ es, la ≤ e.acct.data.size := by
        intro e me
        have ad := admits e me
        unfold Walk.admit at ad
        cases dup : e.dup with
        | true =>
          rw [dup] at ad
          cases ad
        | false =>
          rw [dup] at ad
          simp only [Bool.false_eq_true, ↓reduceIte] at ad
          cases check : (w.passed.check (l := len.toNat) none).eval (x.extend e) with
          | error err =>
            rw [check] at ad
            cases ad
          | ok u =>
            have sat_ := (AccountSpec.check_eval_ok_iff (l := len.toNat) none w.passed (x.extend e)).mp check
            have le : w.passed.minSize.toNat ≤ e.acct.data.size := sat_.minSize_le
            rwa [wf.passed.2.2.1] at le
      obtain ⟨_, s16, looped2, tail16⟩ := (LeanSVM.Verify.bind_ok_iff ..).mp tail15
      obtain ⟨g, D, avs, rvs, folded, written, mem16, blk3⟩ := writeLoop_ok (b := b) wf (es := es) (index := index)
        (h := h) (run := runPtr) (pidPtr := cur.pid) (keys := keys) (count := cur.rest.count) on keysFew countIs hFull
        inside indexFull indexApart distinctIndex
        (fun p lt => by
          by_cases next : p + 1 < es.length
          · exact .inl (by rw [indexAt p lt, indexAt _ next]; omega)
          · exact .inr (by omega))
        keyIndex largeEnough es.length 0 0 last1 ⟨S2, (b.acct h).data, [], []⟩ (fun j => (b.acct j).data) _ s16
        (by omega) rfl (Nat.zero_le _) blk2 mem15 rfl
        (fun p _ lt => (dataIndex p lt).symm) cur.rest.start
        (fun lt => by
          change b.slotPtr n = b.slotPtr (index 0).val
          rw [indexAt 0 lt]
          rfl)
        looped2
      simp only [List.drop_zero] at folded
      -- the table account
      have headTable : g.table = applyWordsBytes (b.acct h).data g.head := by
        rw [written.table, written.head]
        rfl
      have records16 : Records w s16 (b.dataPtr h) g.table := by
        refine ⟨written.table_ ▸ mem16.window hFull, ?_⟩
        rw [headTable, applyWordsBytes_size]
        exact inside
      obtain ⟨sums, mapped, finished⟩ := sumAll_ok records16 w.sums wf.sums _ tail16
      obtain ⟨final, s17, load2, tail17⟩ := (LeanSVM.Verify.bind_ok_iff ..).mp finished
      rw [loadState_block blk3] at load2
      cases load2
      let last := (w.finish a g.state sums).words
      rw [emit_run] at tail17
      cases tail17
      have headSize : (D h).size = (b.acct h).data.size := by
        rw [written.table_, headTable, applyWordsBytes_size]
      have lastFits : Contract.Fits (D h).size last := fun f m => by
        rw [headSize]
        exact Nat.le_trans (finishFits _ _ _ f m) minLe
      have memPost := mem16.write hFull lastFits
      let out := g.passed ++ [(x.key w.table.acc, g.head ++ last)]
      have countAvs : avs.length = es.length := written.count
      have passedIs : g.passed = (es.map (·.key)).zip avs := by
        rw [written.passed, List.drop_zero]
        rfl
      have evaluated : w.eval x c.slot = .ok out := by
        have short : ¬ x.ix.size < len.toNat := Nat.not_lt.mpr long
        have restIs : x.rest = es := rfl
        have countOk : ¬ es.length ≠ (List.range w.table.count.toNat).countP (w.inUse (b.acct h).data) :=
          fun ne => ne usedIs
        have allAdmitted : es.forM (w.admit x) = .ok () := by
          have loop : ∀ l : List TrailEntry, (∀ e ∈ l, w.admit x e = .ok ()) → l.forM (w.admit x) = .ok () := by
            intro l
            induction l with
            | nil => exact fun _ => rfl
            | cons e l ih =>
              intro each
              change (w.admit x e >>= fun _ => l.forM (w.admit x)) = .ok ()
              rw [each e List.mem_cons_self]
              exact ih fun e m => each e (List.mem_cons_of_mem _ m)
          exact loop es admits
        have rising := rises.rising
        unfold Walk.eval
        simp only [short, ↓reduceIte, read, restIs, tableData, notMany, countOk, allAdmitted, rising, looked, made,
          Bind.bind, Except.bind, Pure.pure, Except.pure, Bool.not_true, Bool.false_eq_true]
        change (es.foldlM w.writeStep ⟨S2, (b.acct h).data, [], []⟩ >>= _) = _
        rw [folded]
        simp only [Bind.bind, Except.bind]
        erw [mapped]
      -- one write per account
      have outLength : out.length = es.length + 1 := by
        simp only [out, passedIs, List.length_append, List.length_zip, List.length_map, countAvs, Nat.min_self,
          List.length_cons, List.length_nil]
      let idx : Fin out.length → Fin ms.length := fun i => if i.val < es.length then index i.val else h
      have passedAt : ∀ (i : Fin out.length) (lt : i.val < es.length),
          out[i.val]'i.isLt = (es[i.val].key, avs[i.val]'(by omega)) := by
        intro i lt
        have inPassed : i.val < g.passed.length := by
          rw [passedIs, List.length_zip, List.length_map, countAvs, Nat.min_self]
          exact lt
        simp only [out, List.getElem_append_left inPassed]
        simp only [passedIs, List.getElem_zip, List.getElem_map]
      have headAt : ∀ (i : Fin out.length), ¬ i.val < es.length →
          out[i.val]'i.isLt = (x.key w.table.acc, g.head ++ last) := by
        intro i ge
        have len_ : g.passed.length = es.length := by
          rw [passedIs, List.length_zip, List.length_map, countAvs, Nat.min_self]
        simp only [out]
        rw [List.getElem_append_right (by omega)]
        simp
      have idxFull : ∀ i, b.nonDup (idx i) = true := fun i => by
        simp only [idx]
        split
        · next lt => exact indexFull _ lt
        · exact hFull
      have idxInj : ∀ i j, idx i = idx j → i = j := by
        intro i j eq
        have hi := i.isLt
        have hj := j.isLt
        simp only [idx] at eq
        apply Fin.ext
        split at eq <;> split at eq
        · next a b => exact distinctIndex _ _ a b eq
        · next a _ => exact absurd eq (indexApart _ a)
        · next _ b => exact absurd eq.symm (indexApart _ b)
        · omega
      have keyOf : ∀ i : Fin out.length, b.key (idx i) = (out[i.val]'i.isLt).1 := by
        intro i
        simp only [idx]
        split
        · next lt => rw [passedAt i lt, keyIndex _ lt]
        · next ge => rw [headAt i ge]; rfl
      have headFits : Contract.Fits (b.acct h).data.size (g.head ++ last) := by
        intro f m
        rcases List.mem_append.mp m with m | m
        · have : g.head = rvs := by rw [written.head]; rfl
          exact written.headFits f (this ▸ m)
        · exact headSize ▸ lastFits f m
      have passedFits : ∀ (p : Nat) (lt : p < es.length),
          D (index p) = applyWordsBytes es[p].acct.data (avs[p]'(by omega)) ∧
            Contract.Fits es[p].acct.data.size (avs[p]'(by omega)) := by
        intro p lt
        have := written.account p (Nat.zero_le _) lt (by omega)
        simpa using this
      have fitsOf : ∀ i : Fin out.length, Contract.Fits (b.acct (idx i)).data.size (out[i.val]'i.isLt).2 := by
        intro i
        simp only [idx]
        split
        · next lt =>
          rw [passedAt i lt, ← dataIndex _ lt]
          exact (passedFits _ lt).2
        · next ge =>
          rw [headAt i ge]
          exact headFits
      let fs : Fin out.length → Contract.Words := fun i => (out[i.val]'i.isLt).2
      let outside : SvmState := { s16 with mem := fun p =>
        if p.toNat < STACK_MEM_HI.toNat then (Contract.writeWords (b.dataPtr h) s16 last).mem p else b.sPre.mem p }
      have frameOut : MemStackOr b.sPre outside (fun _ => False) := by
        intro p hp
        have above : ¬ p.toNat < STACK_MEM_HI.toNat := fun below => hp (.inl below)
        simp only [outside, above, ↓reduceIte]
      obtain ⟨D', memN, eachN, restN, lowN⟩ := Mem.writeN out.length idx fs _ outside (Mem.start frameOut) idxFull
        idxInj fitsOf
      have sameData : ∀ j, b.nonDup j = true → D' j = (if j = h then applyWordsBytes (D h) last else D j) := by
        intro j _
        by_cases jh : j = h
        · let i : Fin out.length := ⟨es.length, by omega⟩
          have ij : idx i = j := by simp [idx, i, jh]
          have value := eachN i
          rw [ij] at value
          rw [value]
          simp only [jh, ↓reduceIte, fs, headAt i (Nat.lt_irrefl _)]
          rw [written.table_, headTable, ← applyWordsBytes_append]
        · simp only [jh, ↓reduceIte]
          by_cases found : ∃ p, p < es.length ∧ j = index p
          · obtain ⟨p, lt, jp⟩ := found
            let i : Fin out.length := ⟨p, by omega⟩
            have ij : idx i = j := by simp only [idx, i, lt, ↓reduceIte, jp]
            have value := eachN i
            rw [ij] at value
            rw [value, jp, (passedFits p lt).1, ← dataIndex p lt]
            simp only [fs, passedAt i lt, i]
          · rw [restN j fun i eq => ?_, written.others j jh fun p _ lt eq => found ⟨p, lt, eq⟩]
            simp only [idx] at eq
            split at eq
            · next lt => exact found ⟨_, lt, eq⟩
            · exact jh eq
      have postMem : (Contract.writeWords (b.dataPtr h) s16 last).mem =
          (writeWordsN out.length (fun i => b.dataPtr (idx i)) fs outside).mem := by
        funext p
        by_cases below : p.toNat < STACK_MEM_HI.toNat
        · rw [lowN p below]
          simp only [outside, below, ↓reduceIte]
        · have other : Mem b D' (Contract.writeWords (b.dataPtr h) s16 last) := by
            refine ⟨memN.size, fun j full => ?_, memPost.rest⟩
            rw [sameData j full]
            exact memPost.data j full
          exact other.agree memN p (Nat.le_of_not_lt below)
      have keysApart : ∀ i j : Fin out.length, i ≠ j → b.key (idx i) ≠ b.key (idx j) := by
        intro i j ne
        exact b.key_ne (fun eq => ne (idxInj _ _ eq)) (idxFull i) (idxFull j)
      have bytes := encode_wordsN (c := c) (s := ⟨pid, ms, sg⟩) (ix := ix) (b := b) (w := outside)
        (post := Contract.writeWords (b.dataPtr h) s16 last) idxFull keysApart fitsOf frameOut postMem
      have accts := fun q => commitIx_of_encodes bytes q
      have outIs : (List.ofFn fun i : Fin out.length => (b.key (idx i), fs i)) = out := by
        refine List.ext_getElem (by simp) fun i _ lt => ?_
        rw [List.getElem_ofFn]
        exact Prod.ext (keyOf ⟨i, lt⟩) rfl
      have writableOf : ∀ i : Fin out.length, metaIsWritable ms (b.key (idx i)) = true ∧
          (c.acctOrEmpty (b.key (idx i))).owner = pid := by
        intro i
        simp only [idx]
        split
        · next lt =>
          have ad := admits _ (List.getElem_mem lt)
          unfold Walk.admit at ad
          rw [passedFull _ lt] at ad
          simp only [Bool.false_eq_true, ↓reduceIte] at ad
          cases check : (w.passed.check (l := len.toNat) none).eval (x.extend es[i.val]) with
          | error err =>
            rw [check] at ad
            cases ad
          | ok u =>
            have sat_ := (AccountSpec.check_eval_ok_iff (l := len.toNat) none w.passed (x.extend es[i.val])).mp check
            have writable := sat_.writable wf.passed.1
            have owner := sat_.owner
            rw [wf.passed.2.1] at owner
            have inMs := nLe _ lt
            rw [← keyIndex _ lt, esAt _ lt]
            rw [esAt _ lt] at writable owner
            exact ⟨writable, owner⟩
        · have writable := (sat _ listed).writable writableSpec
          have owner := (sat _ listed).owner
          rw [program] at owner
          exact ⟨writable, owner⟩
      have wrote : Wrote c (commitIx c ms sg (Contract.writeWords (b.dataPtr h) s16 last)) pid out :=
        outIs ▸ Wrote.of_many keysApart (fun i => (writableOf i).1) (fun i => (writableOf i).2) accts rfl
      refine ⟨count, out, saw, sat, fun e me => ?_, ?_, fun e me i eq => ?_, evaluated, wrote, wrote.others⟩
      · obtain ⟨k, lt, rfl⟩ := List.mem_iff_getElem.mp (show e ∈ es from me)
        have inMs := nLe k lt
        rw [esAt k lt]
        refine ⟨List.mem_map.mpr ⟨ms[n + k], ?_, rfl⟩, rfl⟩
        exact List.mem_iff_getElem.mpr ⟨k, by simpa [es, trailingEntries] using lt, by simp⟩
      · change (es.map (·.key)).Nodup
        refine List.pairwise_iff_getElem.mpr fun p q hp hq less eq => ?_
        rw [List.length_map] at hp hq
        rw [List.getElem_map, List.getElem_map, keyIndex p hp, keyIndex q hq] at eq
        exact b.key_ne (fun same => Nat.ne_of_lt less (distinctIndex p q hp hq same)) (indexFull p hp)
          (indexFull q hq) eq
      · obtain ⟨k, lt, rfl⟩ := List.mem_iff_getElem.mp (show e ∈ es from me)
        rw [keyIndex k lt] at eq
        refine b.key_ne (j := prefixIndex n count i) (fun same => ?_) (indexFull k lt) (prefixFull i) eq
        have val := congrArg Fin.val same
        rw [indexAt k lt] at val
        change n + k = i.val at val
        have := i.isLt
        omega

end Walk
end LeanSVM.Verify.PassedWalk
