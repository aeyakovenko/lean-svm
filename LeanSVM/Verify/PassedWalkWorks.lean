import LeanSVM.Verify.EndAcceptedHandler
import LeanSVM.Verify.PassedWalkRan
import LeanSVM.Verify.PassedWalkRuns
import LeanSVM.Verify.TransactionHandlerWorks

/-!
# A passed walk works (lean-svm#188)

The converse of `Walk.ran`: when `Walk.eval` succeeds on the accounts of an instruction, the transaction
instruction succeeds and writes what `eval` says.
-/
set_option autoImplicit false
namespace LeanSVM.Verify.PassedWalk
open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.HandlerContract
  ConstructiveChainAuto LeanSVM.Verify.DslLifecycle LeanSVM.Verify.DslMultiWrite LeanSVM.Verify.CheckedDispatch
  LeanSVM.Verify.VerifiedCpiHandler LeanSVM.Verify.CallRecord TxForward

variable {n : Nat} {len : UInt64} {la lr : Nat} {α γ δ ρ : Type} {w : Walk n len la lr α γ δ ρ}
  {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}

private theorem writeU64_calls (s : SvmState) (p : Ptr) (v : UInt64) : (s.writeU64 p v).cpiCalls = s.cpiCalls := rfl

theorem saveKeys_runs {run : Ptr} (slot : Fin n → AccountView) :
    ∀ (refs : List (UInt64 × Fin n)) (at_ : UInt64) (s : SvmState),
      ∃ post, saveKeys slot refs at_ run s = .ok () post ∧ post.cpiCalls = s.cpiCalls
  | [], _, s => ⟨s, rfl, rfl⟩
  | (_, i) :: rest, at_, s => by
    obtain ⟨post, done, calls⟩ := saveKeys_runs (run := run) slot rest (at_ + 8)
      (s.writeU64 (run + at_) (AccountView.keyPtr (slot i)))
    exact ⟨post, by rw [saveKeys]; exact then_runs (a := ()) rfl done, calls⟩

theorem sumWords_runs {s : SvmState} {word size count : UInt64} (value : Nat → Nat)
    (read : ∀ i : UInt64, i.toNat < count.toNat → loadU64 (word + i * size) 0 s =
      .ok (UInt64.ofNat (value i.toNat)) s ∧ value i.toNat < 2 ^ 64)
    (total : ((List.range count.toNat).map value).sum < 2 ^ 64) :
    ∃ out, sumWords word size count 0 0 s = .ok out s := by
  have all : ∀ (k : Nat) (i acc : UInt64), count.toNat - i.toNat = k →
      acc.toNat + (((List.range count.toNat).drop i.toNat).map value).sum < 2 ^ 64 →
      ∃ out, sumWords word size count i acc s = .ok out s := by
    intro k
    induction k with
    | zero =>
      intro i acc hk _
      have done : i ≥ count := UInt64.le_iff_toNat_le.mpr (by omega)
      exact ⟨acc, by rw [sumWords, dite_eq_left done]; rfl⟩
    | succ k ih =>
      intro i acc hk room
      have more : ¬ i ≥ count := fun h => by have := UInt64.le_iff_toNat_le.mp h; omega
      have lt : i.toNat < count.toNat := by omega
      have step : (i + 1).toNat = i.toNat + 1 := by
        have := count.toNat_lt
        rw [UInt64.toNat_add, show (1 : UInt64).toNat = 1 from rfl, Nat.mod_eq_of_lt (by omega)]
      obtain ⟨load, small⟩ := read i lt
      rw [List.drop_eq_getElem_cons (by simpa using lt), List.map_cons, List.sum_cons, List.getElem_range] at room
      have val : (UInt64.ofNat (value i.toNat)).toNat = value i.toNat := UInt64.toNat_ofNat_of_lt' small
      have sum : (acc + UInt64.ofNat (value i.toNat)).toNat = acc.toNat + value i.toNat := by
        rw [UInt64.toNat_add, val, Nat.mod_eq_of_lt (by omega)]
      obtain ⟨out, rest⟩ := ih (i + 1) (acc + UInt64.ofNat (value i.toNat)) (by omega)
        (by rw [sum, step]; omega)
      refine ⟨out, ?_⟩
      rw [sumWords, dite_eq_right more]
      refine then_runs load (then_runs (s' := s) (a := acc + UInt64.ofNat (value i.toNat)) ?_ rest)
      unfold checkedAdd64
      exact require_runs (decide_eq_true (UInt64.le_iff_toNat_le.mpr (by omega))) rfl
  exact all _ 0 0 rfl (by simpa using total)

theorem sumAll_runs {s : SvmState} {head : Ptr} {T : ByteArray} (held : Records w s head T) :
    ∀ (offs sums : List UInt64), (∀ off ∈ offs, off.toNat + 8 ≤ w.table.size.toNat) →
      offs.mapM (fun off =>
        let v := ((List.range w.table.count.toNat).map fun j =>
          (byteArrayReadU64 T (w.recAt j + off.toNat)).toNat).sum
        if v < 2 ^ 64 then (.ok (UInt64.ofNat v) : Except UInt64 UInt64) else .error Err.arithmeticOverflow)
          = .ok sums →
      ∀ (k : List UInt64 → SolanaM Unit) (post : SvmState), k sums s = .ok () post →
        sumAll (head + w.table.first) w.table.size w.table.count offs k s = .ok () post
  | [], sums, _, mapped, k, post, done => by
    cases mapped
    exact done
  | off :: rest, sums, fits, mapped, k, post, done => by
    rw [List.mapM_cons] at mapped
    by_cases small : ((List.range w.table.count.toNat).map fun j =>
        (byteArrayReadU64 T (w.recAt j + off.toNat)).toNat).sum < 2 ^ 64
    case neg =>
      simp only [small, ↓reduceIte] at mapped
      cases mapped
    simp only [small, ↓reduceIte] at mapped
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
    obtain ⟨v, summed⟩ := sumWords_runs (fun j => (byteArrayReadU64 T (w.recAt j + off.toNat)).toNat) read small
    obtain ⟨-, total⟩ := sumWords_run (fun j => (byteArrayReadU64 T (w.recAt j + off.toNat)).toNat) read summed
    have value : UInt64.ofNat ((List.range w.table.count.toNat).map fun j =>
        (byteArrayReadU64 T (w.recAt j + off.toNat)).toNat).sum = v := by
      rw [← total, UInt64.ofNat_toNat]
    rw [value] at mapped
    cases others : rest.mapM (fun off =>
        let v := ((List.range w.table.count.toNat).map fun j =>
          (byteArrayReadU64 T (w.recAt j + off.toNat)).toNat).sum
        if v < 2 ^ 64 then (.ok (UInt64.ofNat v) : Except UInt64 UInt64) else .error Err.arithmeticOverflow) with
    | error e =>
      rw [others] at mapped
      cases mapped
    | ok more =>
      rw [others] at mapped
      cases mapped
      rw [sumAll]
      exact then_runs summed (sumAll_runs held rest more (fun o m => fits o (List.mem_cons_of_mem _ m)) others
        (fun l => k (v :: l)) post done)

private theorem ok_bind {α' β : Type} {a : Except UInt64 α'} {f : α' → Except UInt64 β} {b : β}
    (h : (a >>= f) = .ok b) : ∃ v, a = .ok v ∧ f v = .ok b := by
  cases a with
  | error e => cases h
  | ok v => exact ⟨v, rfl, h⟩

private theorem ok_forM {α' : Type} {f : α' → Except UInt64 Unit} :
    ∀ {l : List α'}, l.forM f = .ok () → ∀ a ∈ l, f a = .ok ()
  | [], _, _, h => nomatch h
  | b :: l, h, a, member => by
    change (f b >>= fun _ => l.forM f) = .ok () at h
    obtain ⟨_, first, rest⟩ := ok_bind h
    rcases List.mem_cons.mp member with rfl | later
    · exact first
    · exact ok_forM rest a later

/-- The steps of a successful `eval`. -/
structure Steps (w : Walk n len la lr α γ δ ρ) (x : Query.Inputs (Fin n)) (slot : UInt64) : Prop where
  run : ∃ (a : α) (s1 s2 : State) (g : Walk.Done) (sums : List UInt64),
    len.toNat ≤ x.ix.size ∧ (guardedRead w.specs Err.invalidAccountData w.distinct w.read).eval x = .ok a ∧
    x.rest.length ≤ w.max.toNat ∧
    x.rest.length = (List.range w.table.count.toNat).countP (w.inUse (x.acct w.table.acc).data) ∧
    (∀ e ∈ x.rest, w.admit x e = .ok ()) ∧ w.rising x.rest = true ∧
    x.rest.foldlM (w.lookOne (x.acct w.table.acc).data) (w.start a slot) = .ok s1 ∧ (w.decide a s1).eval = .ok s2 ∧
    x.rest.foldlM w.writeStep ⟨s2, (x.acct w.table.acc).data, [], []⟩ = .ok g ∧
    w.sums.mapM (fun off =>
      let v := ((List.range w.table.count.toNat).map fun j =>
        (byteArrayReadU64 g.table (w.recAt j + off.toNat)).toNat).sum
      if v < 2 ^ 64 then (.ok (UInt64.ofNat v) : Except UInt64 UInt64) else .error Err.arithmeticOverflow) = .ok sums

theorem eval_steps {x : Query.Inputs (Fin n)} {slot : UInt64} {out : List (Pubkey × Contract.Words)}
    (h : w.eval x slot = .ok out) : Steps w x slot := by
  unfold Walk.eval at h
  dsimp only at h
  split at h
  · cases h
  next long =>
  obtain ⟨a, read, h⟩ := ok_bind h
  split at h
  · cases h
  next notMany =>
  split at h
  · cases h
  next count =>
  obtain ⟨_, admits, h⟩ := ok_bind h
  split at h
  · cases h
  next rising =>
  obtain ⟨s1, looked, h⟩ := ok_bind h
  obtain ⟨s2, decided, h⟩ := ok_bind h
  obtain ⟨g, written, h⟩ := ok_bind h
  obtain ⟨sums, mapped, -⟩ := ok_bind h
  exact ⟨a, s1, s2, g, sums, Nat.le_of_not_lt long, read, Nat.le_of_not_lt notMany, Decidable.not_not.mp count,
    ok_forM admits, by simpa using rising, looked, decided, written, mapped⟩

/-- The program succeeds from every state that holds the serialized instruction, makes no call, and writes only to
the stack and to account data. -/
theorem entry_runs (wf : w.WellFormed) (bounds : AgaveTxBounds c ms sg ix) (count : n ≤ ms.length)
    (unique : ((ms.take n).map TxAccMeta.key).Nodup) {st : SvmState} (same : st.mem = (serializeTx c ms sg ix pid).mem)
    (stack : st.stackSp = STACK_MEM_HI) (now : st.slot = c.slot) {out : List (Pubkey × Contract.Words)}
    (evaluated : w.eval (trailingInputs c ms sg ix pid (prefixIndex n count) n) c.slot = .ok out) :
    ∃ post, w.entry getClockSlot ACC_MEM_LO st = .ok () post ∧ post.cpiCalls = st.cpiCalls ∧
      MemStackOr (HandlerContract.canonical (ix := ix) (sg := sg) bounds pid).sPre post
        (DataRegion (HandlerContract.canonical (ix := ix) (sg := sg) bounds pid)) := by
  obtain ⟨a, S1, S2, g, sums, long, read, notMany, used, admits, rising, looked, decided, written_, mapped⟩ :=
    (eval_steps evaluated).run
  let b := HandlerContract.canonical (ix := ix) bounds pid
  let x := trailingInputs c ms sg ix pid (prefixIndex n count) n
  let es := trailingEntries c ms sg n
  let cur : Query.Cursor (Fin n) := trailingCursor b (prefixIndex n count) n
  have S : StrictInput.Prefix n c ms sg ix pid := ⟨bounds, unique⟩
  have prefixFull : ∀ j : Fin n, b.nonDup (prefixIndex n count j) = true := fun j => S.full _ j.isLt
  change x.rest.length = _ at used
  have restIs : x.rest = es := rfl
  rw [restIs] at notMany used admits rising looked written_
  unfold Walk.entry PassedWalk.main
  rw [withPrefixTrailing_run n w.errDup _ b (validSerializedInput_of_mem_eq same
    (serializeTx_valid_input_of_bounds c ms sg ix pid bounds)) count prefixFull]
  obtain ⟨slotValue, w0, clock, slotIs⟩ := fwd_getClockSlot_at_entry st stack
  have shape := getClockSlot_frame clock.run
  rw [now] at slotIs
  have frame : MemStackOr b.sPre w0 (fun _ => False) := fun p hp => (clock.mem p hp).trans (congrFun same p)
  have decodes := decodeTrailing (l := len.toNat) b (prefixIndex n count) prefixFull (t := w0) frame long n count
  have countIs : cur.rest.count.toNat = es.length := decodes.restCount
  -- the table
  obtain ⟨spec, listed, -, -, room, finishFits⟩ := wf.table
  let h : Fin ms.length := prefixIndex n count w.table.acc
  have hFull : b.nonDup h = true := prefixFull _
  obtain ⟨sat, -, -⟩ := (guardedRead_eval_ok_iff _ _ _ _ x a).mp read
  have minLe : spec.minSize.toNat ≤ (b.acct h).data.size := (sat _ listed).minSize_le
  have inside : w.table.first.toNat + w.table.count.toNat * w.table.size.toNat ≤ (b.acct h).data.size :=
    Nat.le_trans room minLe
  have records0 : Records w w0 (b.dataPtr h) (b.acct h).data := ⟨(Mem.start frame).window hFull, inside⟩
  -- the block on the stack
  let runPtr : Ptr := STACK_MEM_HI - 40 - 120
  have on : OnStack runPtr := by
    unfold OnStack
    decide
  have sp : w0.stackSp = STACK_MEM_HI - 40 := by rw [shape, stack]
  let s7 : SvmState := { w0 with stackSp := runPtr }
  have alloc : stackAlloc 120 w0 = .ok runPtr s7 := by
    refine (stackAlloc_ok_iff ..).mpr ⟨?_, rfl⟩
    rw [sp]
    rfl
  let s10 : SvmState := ((Contract.writeWords runPtr s7 (stateWords (w.start a slotValue))).writeU64
    (runPtr + UInt64.ofNat 32) 0).writeU64 (runPtr + UInt64.ofNat 48) cur.pid
  obtain ⟨s11, saved, calls11⟩ := saveKeys_runs (run := runPtr) cur.slot w.backRefs 56 s10
  have few := wf.passed.2.2.2.2.2
  let keys := w.backRefs.map fun r => AccountView.keyPtr (cur.slot r.2)
  have keysFew : keys.length ≤ 8 := by simpa [keys] using few
  obtain ⟨blk0, above0⟩ := block_start on cur.slot w.backRefs few (w.start a slotValue) s7 s11 saved
  rw [show w.start a slotValue = w.start a c.slot by rw [slotIs]] at blk0
  have facts : ∀ (k : Nat) (lt : k < es.length) (u : SvmState),
      (∀ p : Ptr, STACK_MEM_HI.toNat ≤ p.toNat → u.mem p = s11.mem p) →
      Entry w x es[k] u (b.slotPtr (n + k)) (b.dataPtr h) cur.pid (b.acct h).data cur.slot ∧
        (es[k].dup = false → AccountView.nextPassed (b.slotPtr (n + k)) u = .ok (b.slotPtr (n + (k + 1))) u) := by
    intro k lt u keep
    refine passed_facts bounds count prefixFull long hFull inside lt fun p hp => ?_
    have above : STACK_MEM_HI.toNat ≤ p.toNat := Nat.le_of_not_lt fun below => hp (.inl below)
    exact ((keep p above).trans (above0 p above)).trans (frame p hp)
  -- pass 1
  have small : ∀ e ∈ es, e.acct.data.size < 2 ^ 64 := passed_small bounds
  have rises : Rise w 0 es := by
    unfold Walk.rising at rising
    rw [Bool.and_eq_true] at rising
    refine ⟨fun e me => ?_, of_decide_eq_true rising.2⟩
    have nonzero := List.all_eq_true.mp rising.1 _ (List.mem_map.mpr ⟨e, me, rfl⟩)
    have ne : w.idOf e ≠ 0 := bne_iff_ne.mp nonzero
    have : (w.idOf e).toNat ≠ 0 := fun zero => ne (UInt64.toNat_inj.mp zero)
    exact Nat.pos_of_ne_zero this
  obtain ⟨s12, run1, calls12⟩ := lookLoop_runs wf (x := x) (es := es) (t0 := s11)
    (ptr := fun k => b.slotPtr (n + k)) on countIs small facts es.length 0 0 0 (w.start a c.slot) S1 s11
    (by omega) rfl (Nat.zero_le _) blk0 (fun _ _ => rfl) admits rises looked
  obtain ⟨-, -, S1', last1, looked', blk1, above12⟩ := lookLoop_ok wf (x := x) (es := es) (t0 := s11)
    (ptr := fun k => b.slotPtr (n + k)) on countIs small facts es.length 0 0 0 (w.start a c.slot) s11 s12
    (by omega) rfl (Nat.zero_le _) blk0 (fun _ _ => rfl) run1
  rw [List.drop_zero] at looked'
  have same1 : (Except.ok S1 : Except UInt64 State) = .ok S1' := looked.symm.trans looked'
  cases same1
  obtain ⟨blk2, above15⟩ := blk1.save on keysFew S2
  let s15 : SvmState := Contract.writeWords runPtr s12 (stateWords S2)
  have frame15 : MemStackOr b.sPre s15 (fun _ => False) := by
    intro p hp
    have above : STACK_MEM_HI.toNat ≤ p.toNat := Nat.le_of_not_lt fun below => hp (.inl below)
    exact ((above15 p above).trans ((above12 p above).trans (above0 p above))).trans (frame p hp)
  have mem15 : Mem b (fun j => (b.acct j).data) s15 := Mem.start frame15
  -- pass 2
  have passedFull : ∀ (p : Nat) (lt : p < es.length), es[p].dup = false := fun p lt =>
    (admit_facts (admits _ (List.getElem_mem lt))).1
  have nLe : ∀ k, k < es.length → n + k < ms.length := fun k lt => passed_lt lt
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
    rw [show es[p] = trailingEntry c ms sg ⟨n + p, nLe p lt⟩ from passed_get lt]
    simp only [index, nLe p lt, ↓reduceDIte]
    rfl
  have dataIndex : ∀ (p : Nat) (lt : p < es.length), es[p].acct.data = (b.acct (index p)).data := by
    intro p lt
    rw [show es[p] = trailingEntry c ms sg ⟨n + p, nLe p lt⟩ from passed_get lt]
    simp only [index, nLe p lt, ↓reduceDIte]
    rfl
  have largeEnough : ∀ e ∈ es, la ≤ e.acct.data.size := fun e me => (admitted wf (admits e me)).size
  have step_ : ∀ p, p < es.length → (index (p + 1)).val = (index p).val + 1 ∨ p + 1 = es.length := by
    intro p lt
    by_cases next : p + 1 < es.length
    · exact .inl (by rw [indexAt p lt, indexAt _ next]; omega)
    · exact .inr (by omega)
  have start_ : 0 < es.length → cur.rest.start = b.slotPtr (index 0).val := by
    intro lt
    change b.slotPtr n = b.slotPtr (index 0).val
    rw [indexAt 0 lt]
    rfl
  let g0 : Walk.Done := ⟨S2, (b.acct h).data, [], []⟩
  obtain ⟨s16, run2, calls16⟩ := writeLoop_runs (b := b) wf (es := es) (index := index) (h := h) (run := runPtr)
    (pidPtr := cur.pid) (keys := keys) (count := cur.rest.count) on keysFew countIs hFull inside indexFull
    indexApart distinctIndex step_ keyIndex largeEnough es.length 0 0 last1 g0 g (fun j => (b.acct j).data) s15
    (by omega) rfl (Nat.zero_le _) blk2 mem15 rfl (fun p _ lt => (dataIndex p lt).symm) cur.rest.start start_
    written_
  obtain ⟨g', D, avs, rvs, folded, written, mem16, blk3⟩ := writeLoop_ok (b := b) wf (es := es) (index := index)
    (h := h) (run := runPtr) (pidPtr := cur.pid) (keys := keys) (count := cur.rest.count) on keysFew countIs hFull
    inside indexFull indexApart distinctIndex step_ keyIndex largeEnough es.length 0 0 last1 g0
    (fun j => (b.acct j).data) s15 s16 (by omega) rfl (Nat.zero_le _) blk2 mem15 rfl
    (fun p _ lt => (dataIndex p lt).symm) cur.rest.start start_ run2
  have written0 : es.foldlM w.writeStep g0 = .ok g := written_
  rw [List.drop_zero, written0] at folded
  cases folded
  have headTable : g.table = applyWordsBytes (b.acct h).data g.head := by
    rw [written.table, written.head]
    rfl
  have records16 : Records w s16 (b.dataPtr h) g.table := by
    refine ⟨written.table_ ▸ mem16.window hFull, ?_⟩
    rw [headTable, applyWordsBytes_size]
    exact inside
  let s18 : SvmState := Contract.writeWords (b.dataPtr h) s16 (w.finish a g.state sums).words
  have last : (loadState runPtr >>= fun S => (w.finish a S sums).emit (b.dataPtr h) (pure ())) s16 = .ok () s18 :=
    then_runs (loadState_block blk3) (emit_run ..)
  have finished := sumAll_runs records16 w.sums sums wf.sums mapped
    (fun sums => loadState runPtr >>= fun S => (w.finish a S sums).emit (b.dataPtr h) (pure ())) s18 last
  have mem18 := mem16.write hFull (show Contract.Fits _ (w.finish a g.state sums).words by
    rw [written.table_, headTable, applyWordsBytes_size]
    exact fun f member => Nat.le_trans (finishFits a g.state sums f member) minLe)
  refine ⟨s18, ?_, ?_, mem18.rest⟩
  rotate_left
  · have c0 : w0.cpiCalls = st.cpiCalls := by rw [shape]
    have c10 : s10.cpiCalls = w0.cpiCalls :=
      (writeU64_calls ..).trans ((writeU64_calls ..).trans
        (writeWords_calls runPtr (stateWords (w.start a slotValue)) s7))
    have c15 : s15.cpiCalls = s12.cpiCalls := writeWords_calls runPtr (stateWords S2) s12
    have c18 : s18.cpiCalls = s16.cpiCalls := writeWords_calls (b.dataPtr h) (w.finish a g.state sums).words s16
    exact c18.trans (calls16.trans (c15.trans (calls12.trans (calls11.trans (c10.trans c0)))))
  refine then_runs clock.run ?_
  refine require_runs (decide_eq_true (by
    rw [ge_iff_le, UInt64.le_iff_toNat_le]
    exact b.ixSlice_len_toNat ▸ long)) ?_
  refine then_runs (s' := w0) (a := a) (by
    rw [(guardedRead w.specs Err.invalidAccountData w.distinct w.read).valid decodes (wf.bounded x long)]
    change Query.result w0 ((guardedRead w.specs Err.invalidAccountData w.distinct w.read).eval x) = .ok a w0
    rw [read]
    rfl) ?_
  refine require_runs (decide_eq_true (by
    rw [UInt64.le_iff_toNat_le]
    change cur.rest.count.toNat ≤ w.max.toNat
    omega)) ?_
  refine then_runs (countUsed_run wf.sizes records0) ?_
  refine require_runs (beq_iff_eq.mpr (by
    apply UInt64.toNat_inj.mp
    have le : (List.range w.table.count.toNat).countP (w.inUse (b.acct h).data) ≤ w.table.count.toNat :=
      Nat.le_trans List.countP_le_length (by simp)
    rw [UInt64.toNat_ofNat_of_lt' (Nat.lt_of_le_of_lt le w.table.count.toNat_lt), countIs]
    exact used.symm)) ?_
  refine then_runs alloc ?_
  refine then_runs (saveState_run ..) ?_
  refine then_runs (s' := (Contract.writeWords runPtr s7 (stateWords (w.start a slotValue))).writeU64
    (runPtr + UInt64.ofNat 32) 0) (a := ()) rfl ?_
  refine then_runs (s' := s10) (a := ()) rfl ?_
  refine then_runs saved ?_
  refine then_runs run1 ?_
  refine then_runs (loadState_block blk1) ?_
  refine then_runs (s' := s12) (a := S2) (by rw [Scalar.valid, decided]; rfl) ?_
  refine then_runs (saveState_run ..) ?_
  refine then_runs run2 ?_
  exact finished

/-- **A passed walk works.** The accounts are given as the transaction model gives them. If `eval` succeeds on them,
the instruction succeeds: it is a step of the model with no call, and it wrote exactly what `eval` returned.
`eval` is the only hypothesis about the calculation; the others say how the instruction is run (any behaviour of
called programs, a deployment whose entry point is this walk on this input) and that the declared accounts are
different. Compute units and transaction size are not modelled. -/
theorem Walk.works (wf : w.WellFormed) (d : Deployment) {cpi : VerifyCpiHandler} {linked : List (List UInt8)}
    {returns : Handler.ReturnData} (policy : CpiPolicyNested d.progId cpi) (unlinked : PinnedUnlinked linked)
    (entryIs : d.entrypoint ACC_MEM_LO (Handler.start c ms sg ix d.progId cpi linked returns) =
      w.entry getClockSlot ACC_MEM_LO (Handler.start c ms sg ix d.progId cpi linked returns))
    (signed : ExtendedSignerOk d.isOffCurve d.userSigns d.pdaSigns sg) (bounds : AgaveTxBounds c ms sg ix)
    (count : n ≤ ms.length) (unique : ((ms.take n).map TxAccMeta.key).Nodup)
    {out : List (Pubkey × Contract.Words)}
    (evaluated : w.eval (trailingInputs c ms sg ix d.progId (prefixIndex n count) n) c.slot = .ok out) :
    ∃ c', EntryStep d c (.ours ms sg ix []) c' ∧ Ran (w.entry getClockSlot) c ms sg ix d.progId c' ∧
      Wrote c c' d.progId out := by
  obtain ⟨post, succeeds, calls, frame⟩ := entry_runs wf bounds count unique
    (st := Handler.start c ms sg ix d.progId cpi linked returns) rfl rfl rfl evaluated
  have synced : Synced c ms sg post := Synced.of_data_region frame (fun J nd => by
    have whole := (PassedCall.every (HandlerContract.canonical bounds d.progId)).hNonDup J nd
    simp [HandlerContract.canonical, whole]) (calls.trans rfl)
  have step : EntryStep d c (.ours ms sg ix []) (commitIx c ms sg post) :=
    .ours policy signed bounds unlinked (entryIs.trans succeeds) (calls.trans rfl) synced.endAccepted
  have ran_ : Ran (w.entry getClockSlot) c ms sg ix d.progId (commitIx c ms sg post) :=
    ⟨Handler.start c ms sg ix d.progId cpi linked returns, post, rfl, rfl, rfl, succeeds, rfl⟩
  have small : n < 2 ^ 64 := by
    have len_ := (serializeTx_valid_input_of_bounds c ms sg ix d.progId bounds).lenLt64
    rw [txAccSpecs_length] at len_
    omega
  obtain ⟨_, out', -, -, -, -, -, evaluated', wrote, -⟩ := ran wf bounds ran_ small
  cases Except.ok.inj (evaluated'.symm.trans evaluated)
  exact ⟨_, step, ran_, wrote⟩

/-- `Walk.works` for a compiled form of the walk: what `svm_passed_walk` states as `name.works`. -/
theorem Walk.worksFor (entry : Ptr → SolanaM Unit) (same : entry = w.entry getClockSlot) (wf : w.WellFormed) :
    ∀ ⦃c : Chain⦄ ⦃ms : List TxAccMeta⦄ ⦃sg : List Pubkey⦄ ⦃ix : ByteArray⦄ (d : Deployment)
      {cpi : VerifyCpiHandler} {linked : List (List UInt8)} {returns : Handler.ReturnData}
      (_ : CpiPolicyNested d.progId cpi) (_ : PinnedUnlinked linked)
      (_ : d.entrypoint ACC_MEM_LO (Handler.start c ms sg ix d.progId cpi linked returns) =
        entry ACC_MEM_LO (Handler.start c ms sg ix d.progId cpi linked returns))
      (_ : ExtendedSignerOk d.isOffCurve d.userSigns d.pdaSigns sg) (_ : AgaveTxBounds c ms sg ix)
      (count : n ≤ ms.length) (_ : ((ms.take n).map TxAccMeta.key).Nodup)
      {out : List (Pubkey × Contract.Words)}
      (_ : w.eval (trailingInputs c ms sg ix d.progId (prefixIndex n count) n) c.slot = .ok out),
      ∃ c', EntryStep d c (.ours ms sg ix []) c' ∧ Ran entry c ms sg ix d.progId c' ∧ Wrote c c' d.progId out := by
  subst same
  intro c ms sg ix d cpi linked returns policy unlinked entryIs signed bounds count unique out evaluated
  exact w.works wf d policy unlinked entryIs signed bounds count unique evaluated

end LeanSVM.Verify.PassedWalk
