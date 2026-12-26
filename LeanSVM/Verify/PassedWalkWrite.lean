import LeanSVM.Verify.PassedWalkPass

/-! A successful turn of pass 2: the account and its record get the words of `Walk.writeStep`. -/
set_option autoImplicit false
namespace LeanSVM.Verify.PassedWalk
open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.HandlerContract
  ConstructiveChainAuto LeanSVM.Verify.DslLifecycle

variable {n : Nat} {len : UInt64} {la lr : Nat} {α γ δ ρ : Type} {w : Walk n len la lr α γ δ ρ}
  {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}
  {b : TxSlotBundle c ms sg ix pid ms.length} {D : Fin ms.length → ByteArray} {s : SvmState}

/-- Words written into account data leave the stack. -/
theorem write_below {j : Fin ms.length} (full : b.nonDup j = true) {fs : Contract.Words}
    (fits : Contract.Fits (b.acct j).data.size fs) (t : SvmState) (a : Ptr) (low : a.toNat < STACK_MEM_HI.toNat) :
    (Contract.writeWords (b.dataPtr j) t fs).mem a = t.mem a := by
  have bounds := data_bounds full
  refine DslCreateRecord.writeWords_outside bounds.2 (fun h => ?_) fs t fits
  unfold inSpanNat at h
  omega

theorem fits_shift {size at_ total : Nat} {fs : Contract.Words} (fit : Contract.Fits size fs)
    (inside : at_ + size ≤ total) (small : total < 2 ^ 64) : Contract.Fits total (Walk.shift at_ fs) := by
  intro f mem
  obtain ⟨g, gm, rfl⟩ := List.mem_map.mp mem
  have := fit g gm
  have val : (UInt64.ofNat at_).toNat = at_ := UInt64.toNat_ofNat_of_lt' (by change at_ < 2 ^ 64; omega)
  change (g.1 + UInt64.ofNat at_).toNat + 8 ≤ total
  have sum : g.1.toNat + at_ < 2 ^ 64 := by omega
  rw [UInt64.toNat_add, val, Nat.mod_eq_of_lt sum]
  omega

private theorem writeWords_both (p : Ptr) : ∀ (fs gs : Contract.Words) (t : SvmState),
    Contract.writeWords p t (fs ++ gs) = Contract.writeWords p (Contract.writeWords p t fs) gs
  | [], _, _ => rfl
  | _ :: rest, gs, _ => writeWords_both p rest gs _

theorem writeBody_ok (wf : w.WellFormed) {e : TrailEntry} {g : Walk.Done} {post : SvmState} {j h : Fin ms.length}
    {run pidPtr : Ptr} {last : UInt64} {keys : List Ptr} (on : OnStack run) (few : keys.length ≤ 8)
    (blk : Block s run g.state last pidPtr keys) (mem : Mem b D s) (full : b.nonDup j = true)
    (tableFull : b.nonDup h = true) (other : j ≠ h) (key : e.key = b.key j)
    (data : D j = e.acct.data) (size : la ≤ e.acct.data.size) (table : D h = g.table)
    (inside : w.table.first.toNat + w.table.count.toNat * w.table.size.toNat ≤ (D h).size)
    (ok : writeBody w (b.slotPtr j) (b.dataPtr h + w.table.first) run s = .ok () post) :
    ∃ (g' : Walk.Done) (av rv : Contract.Words), w.writeStep g e = .ok g' ∧
      g'.passed = g.passed ++ [(e.key, av)] ∧ g'.head = g.head ++ rv ∧ g'.table = applyWordsBytes g.table rv ∧
      Contract.Fits e.acct.data.size av ∧ Contract.Fits (b.acct h).data.size rv ∧
      Mem b (fun i => if i = h then g'.table else if i = j then applyWordsBytes e.acct.data av else D i) post ∧
      Block post run g'.state last pidPtr keys := by
  have window := mem.window full
  have records : Records w s (b.dataPtr h) (D h) := ⟨mem.window tableFull, inside⟩
  have boundsJ := data_bounds full
  have sizeJ : (b.acct j).data.size = e.acct.data.size := by rw [← mem.size j, data]
  have small : e.acct.data.size < 2 ^ 64 := by omega
  obtain ⟨-, -, -, accIdFits, -, -⟩ := wf.passed
  have keyAt : readPubkey s (AccountView.keyPtr (b.slotPtr j)) = e.key := by
    have info := (b.slot_info full).2.2.2.1
    have hdr := header_span (b := b) full
    have apart := header_apart (b := b) full
    have room : (b.slotPtr j + 8).toNat = (b.slotPtr j).toNat + 8 := by
      have lim := (b.slot_info full).2.1
      refine u64_add_toNat_noWrap ?_
      change (b.slotPtr j.val).toNat + 8 < 2 ^ 64
      omega
    rw [show AccountView.keyPtr (b.slotPtr j) = b.slotPtr j + 8 from rfl] at info ⊢
    rw [mem.rest.readPubkey_outside hdr (off := 8) (by decide) fun x hx => ?_, info, key]
    unfold inSpan at hx
    rw [room, show (32 : UInt64).toNat = 32 from rfl] at hx
    exact apart x (by omega) (by omega)
  unfold writeBody at ok
  obtain ⟨q0, s0, checked0, ok⟩ := (LeanSVM.Verify.bind_ok_iff ..).mp ok
  obtain ⟨e0, e1⟩ := inputAddr_inv checked0
  rw [e0, e1] at ok
  obtain ⟨_, s1, nondup, tail1⟩ := (LeanSVM.Verify.bind_ok_iff ..).mp ok
  have pureState : s1 = s := by
    unfold AccountView.requireNonDup at nondup
    obtain ⟨d, s', load, req⟩ := (LeanSVM.Verify.bind_ok_iff ..).mp nondup
    cases load
    exact ((require_ok_iff ..).mp req).2
  rw [pureState] at tail1
  obtain ⟨q5, s5', checked5, tail1⟩ := (LeanSVM.Verify.bind_ok_iff ..).mp tail1
  obtain ⟨e2, e3⟩ := inputAddr_inv checked5
  rw [e2, e3] at tail1
  have idLoad : loadU64 (AccountView.dataPtr (b.slotPtr j)) w.table.accId s = .ok (w.idOf e) s := by
    have le : w.table.accId.toNat + 8 ≤ (D j).size := by rw [data]; omega
    have word := window.word w.table.accId.toNat le
    rw [UInt64.ofNat_toNat, data] at word
    rw [(TxForward.fwd_loadU64 _ _ s).run]
    exact congrArg (fun v => SvmStep.ok v s) word
  obtain ⟨id, s2, loadId, tail2⟩ := (LeanSVM.Verify.bind_ok_iff ..).mp tail1
  rw [idLoad] at loadId
  cases loadId
  obtain ⟨rec_, s3, found, tail3⟩ := (LeanSVM.Verify.bind_ok_iff ..).mp tail2
  obtain ⟨same3, k, lt, placed, at_⟩ := findRecord_ok wf.sizes records wf.record.2.2.2.2.2 keyAt found
  rw [same3, at_] at tail3
  have recSize := records.record_size lt
  have row := View.run_window w.step.row (records.record lt) (by rw [recSize]; exact Nat.le_of_eq wf.record.1)
  obtain ⟨r, s4, rowRun, tail4⟩ := (LeanSVM.Verify.bind_ok_iff ..).mp tail3
  rw [row] at rowRun
  cases rowRun
  have view := View.run_window (w.step.acc (w.step.row.eval (w.record (D h) k))) window (by rw [data]; exact size)
  rw [data] at view
  obtain ⟨a, s5, viewRun, tail5⟩ := (LeanSVM.Verify.bind_ok_iff ..).mp tail4
  rw [show AccountView.dataPtr (b.slotPtr j) = b.dataPtr j from rfl] at viewRun
  rw [view] at viewRun
  cases viewRun
  obtain ⟨old, s6, load, tail6⟩ := (LeanSVM.Verify.bind_ok_iff ..).mp tail5
  rw [loadState_block blk] at load
  cases load
  obtain ⟨v, s7, computed, tail7⟩ := (LeanSVM.Verify.bind_ok_iff ..).mp tail6
  rw [hide_eq, Scalar.valid] at computed
  cases made : (w.step.compute g.state ((w.step.acc (w.step.row.eval (w.record (D h) k))).eval e.acct.data)
      (w.step.row.eval (w.record (D h) k))).eval with
  | error err =>
    rw [made] at computed
    cases computed
  | ok out =>
    rw [made] at computed
    cases computed
    obtain ⟨fitA, fitR⟩ := wf.words v
    have fitAcc : Contract.Fits (D j).size (w.step.accWords v).words := fun f m => by
      rw [data]; exact Nat.le_trans (fitA f m) size
    have fitAcc' : Contract.Fits (b.acct j).data.size (w.step.accWords v).words := mem.size j ▸ fitAcc
    obtain ⟨_, s8, emit1, tail8⟩ := (LeanSVM.Verify.bind_ok_iff ..).mp tail7
    rw [show AccountView.dataPtr (b.slotPtr j) = b.dataPtr j from rfl, emit_run] at emit1
    cases emit1
    obtain ⟨_, s9, emit2, tail9⟩ := (LeanSVM.Verify.bind_ok_iff ..).mp tail8
    rw [emit_run] at emit2
    cases emit2
    have recInside := records.rec_le lt
    have headSmall : (D h).size < 2 ^ 64 := by
      have := (data_bounds tableFull).2
      rw [mem.size]
      omega
    have zeroes : (w.table.size >>> 3).toNat = w.table.size.toNat / 8 := by
      rw [UInt64.toNat_shiftRight, show (3 : UInt64).toNat % 64 = 3 from rfl, Nat.shiftRight_eq_div_pow]
    have zeroFit : Contract.Fits w.table.size.toNat
        ((List.range (w.table.size.toNat / 8)).map fun i => (UInt64.ofNat (8 * i), (0 : UInt64))) := by
      intro f m
      obtain ⟨i, mi, rfl⟩ := List.mem_map.mp m
      have lt_ := List.mem_range.mp mi
      have := wf.record.2.2.1
      change (UInt64.ofNat (8 * i)).toNat + 8 ≤ _
      rw [UInt64.toNat_ofNat_of_lt' (by change 8 * i < 2 ^ 64; omega)]
      omega
    let rv := writesOf w v (w.recAt k)
    have fitRv : Contract.Fits (D h).size rv := by
      refine fits_shift (size := w.table.size.toNat) (fun f m => ?_) recInside headSmall
      rcases List.mem_append.mp m with m | m
      · exact fitR f m
      · split at m
        · exact zeroFit f m
        · exact nomatch m
    have written := mem.write full fitAcc
    have written2 := written.write tableFull (fs := rv) (by
      simp only [other.symm, ↓reduceIte]
      exact fitRv)
    simp only [other.symm, ↓reduceIte] at written2
    -- the record words and, if the record is cleared, the zeros, as one list of words of the table account
    have rest : (if w.step.clear v = true then zeroWords (b.dataPtr h + UInt64.ofNat (w.recAt k)) 0
        (w.table.size >>> 3) >>=
          fun _ => saveState run (w.step.next v) else saveState run (w.step.next v))
        (Contract.writeWords (b.dataPtr h + UInt64.ofNat (w.recAt k))
          (Contract.writeWords (b.dataPtr j) s (w.step.accWords v).words) (w.step.recWords v).words) =
        saveState run (w.step.next v)
          (Contract.writeWords (b.dataPtr h) (Contract.writeWords (b.dataPtr j) s (w.step.accWords v).words) rv) := by
      change _ = saveState run (w.step.next v) (Contract.writeWords _ _ (Walk.shift (w.recAt k) _))
      rw [← writeWords_shift, writeWords_both]
      cases w.step.clear v
      · rfl
      · simp only [↓reduceIte]
        rw [CheckedDispatch.bind_ok (zeroWords_run ..), zeroes]
    have done := rest.symm.trans (by
      refine Eq.trans ?_ tail9
      split <;> rfl)
    rw [saveState_run] at done
    cases done
    have low : ∀ x : Ptr, x.toNat < STACK_MEM_HI.toNat →
        (Contract.writeWords (b.dataPtr h) (Contract.writeWords (b.dataPtr j) s (w.step.accWords v).words) rv).mem x =
          s.mem x := by
      intro x hx
      rw [write_below tableFull (by rw [← mem.size h]; exact fitRv) _ x hx, write_below full fitAcc' _ x hx]
    have kept := blk.keep on few low
    obtain ⟨saved, above⟩ := kept.save on few (w.step.next v)
    refine ⟨⟨w.step.next v, applyWordsBytes g.table rv, g.passed ++ [(e.key, (w.step.accWords v).words)],
      g.head ++ rv⟩, (w.step.accWords v).words, rv, ?_, rfl, rfl, rfl, fun f m => by rw [← data]; exact fitAcc f m,
      mem.size h ▸ fitRv, ?_, saved⟩
    · have written_ : w.writeOne g.state e.acct.data (w.record g.table k) =
          .ok (w.step.next v, (w.step.accWords v).words, (w.step.recWords v).words ++
            if w.step.clear v then (List.range (w.table.size.toNat / 8)).map fun i => (UInt64.ofNat (8 * i), 0)
            else []) := by
        unfold Walk.writeOne
        rw [← table]
        simp only [made]
        rfl
      unfold Walk.writeStep
      rw [← table, placed, ← table] at *
      change (w.writeOne g.state e.acct.data (w.record (D h) k) >>= _) = _
      rw [written_]
      rfl
    · have after := written2.stack above
      rw [data, table] at after
      exact after

end LeanSVM.Verify.PassedWalk
