import LeanSVM.Verify.PassedWalkSetup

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
  obtain ⟨count, distinct⟩ := StrictInput.Prefix.of_ok w.errDup bounds same fits run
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
    let keys := w.backRefs.map fun r => AccountView.keyPtr (cur.slot r.2)
    have keysFew : keys.length ≤ 8 := by simpa [keys] using few
    obtain ⟨blk0, above0⟩ := block_start on cur.slot w.backRefs few (w.start a slotValue) s7 s11 savedKeys
    rw [show w.start a slotValue = w.start a c.slot by rw [slotIs]] at blk0
    have above11 : ∀ u : Ptr, STACK_MEM_HI.toNat ≤ u.toNat → s11.mem u = w0.mem u :=
      fun u hu => (above0 u hu).trans (by rw [mem7])
    -- the passed accounts, as the loops see them
    have nLe : ∀ k, k < es.length → n + k < ms.length := fun k lt => passed_lt lt
    have esAt : ∀ (k : Nat) (lt : k < es.length), es[k] = trailingEntry c ms sg ⟨n + k, nLe k lt⟩ :=
      fun k lt => passed_get lt
    have esLength : es.length = ms.length - n := by simp [es, trailingEntries]
    have small : ∀ e ∈ es, e.acct.data.size < 2 ^ 64 := passed_small bounds
    have facts : ∀ (k : Nat) (lt : k < es.length) (u : SvmState),
        (∀ p : Ptr, STACK_MEM_HI.toNat ≤ p.toNat → u.mem p = s11.mem p) →
        Entry w x es[k] u (b.slotPtr (n + k)) (b.dataPtr h) cur.pid (b.acct h).data cur.slot ∧
          (es[k].dup = false → AccountView.nextPassed (b.slotPtr (n + k)) u = .ok (b.slotPtr (n + (k + 1))) u) := by
      intro k lt u keep
      refine passed_facts bounds count prefixFull long hFull inside lt fun p hp => ?_
      have above : STACK_MEM_HI.toNat ≤ p.toNat := Nat.le_of_not_lt fun below => hp (.inl below)
      exact ((keep p above).trans (above11 p above)).trans (frame p hp)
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
        have full := passed_full (pid := pid) bounds lt (passedFull p lt)
        simpa only [index, nLe p lt, ↓reduceDIte] using full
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
        outIs ▸ Wrote.of_many keysApart (fun i => (writableOf i).1) (fun i => (writableOf i).2) accts rfl rfl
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
