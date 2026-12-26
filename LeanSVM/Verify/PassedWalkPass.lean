import LeanSVM.Verify.PassedWalkBody

/-! A successful turn of each loop, against the fold `Walk.eval` makes of it. -/
set_option autoImplicit false
namespace LeanSVM.Verify.PassedWalk
open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.HandlerContract
  ConstructiveChainAuto LeanSVM.Verify.DslLifecycle

variable {n : Nat} {len : UInt64} {la lr : Nat} {α γ δ ρ : Type} {w : Walk n len la lr α γ δ ρ}

theorem Walk.WellFormed.sizes (wf : w.WellFormed) : Sizes w :=
  ⟨wf.record.2.2.1, wf.record.2.2.2.1, wf.record.2.2.2.2.1⟩

private theorem refs_ok (x : Query.Inputs (Fin n)) (e : TrailEntry) : ∀ refs : List (UInt64 × Fin n),
    (∀ r ∈ refs, byteArrayReadPubkey e.acct.data r.1.toNat = x.key r.2) →
    (forIn (m := Except UInt64) refs PUnit.unit fun r _ =>
      if byteArrayReadPubkey e.acct.data r.1.toNat != x.key r.2 then
        (.error Err.invalidAccountData : Except UInt64 (ForInStep PUnit))
      else .ok (.yield PUnit.unit)) = .ok PUnit.unit
  | [], _ => rfl
  | r :: rest, all => by
    have here : (byteArrayReadPubkey e.acct.data r.1.toNat != x.key r.2) = false := by
      rw [bne, key_beq, all r List.mem_cons_self, decide_eq_true rfl]
      rfl
    rw [List.forIn_cons, here]
    exact refs_ok x e rest fun r h => all r (List.mem_cons_of_mem _ h)

/-- The facts a turn of pass 1 finds: they hold in every state that differs from the input on the stack only. -/
structure Entry (w : Walk n len la lr α γ δ ρ) (x : Query.Inputs (Fin n)) (e : TrailEntry) (s : SvmState)
    (acc head pidPtr : Ptr) (T : ByteArray) (slot : Fin n → Ptr) : Prop where
  marker : ∀ err, AccountView.requireNonDup acc err s = if e.dup then .err err s else .ok () s
  inside : e.dup = false → 0x400000000 ≤ acc.toNat ∧ acc.toNat + 88 + e.acct.data.size < 2 ^ 64
  reads : e.dup = false → ReadsAs s acc e
  data : e.dup = false → Window s (AccountView.dataPtr acc) e.acct.data
  records : Records w s head T
  pid : readPubkey s pidPtr = x.pid
  refs : ∀ r ∈ w.backRefs, readPubkey s (AccountView.keyPtr (slot r.2)) = x.key r.2
  pidIn : 0x400000000 ≤ pidPtr.toNat ∧ pidPtr.toNat + 32 < 2 ^ 64
  refsIn : ∀ r ∈ w.backRefs, 0x400000000 ≤ (AccountView.keyPtr (slot r.2)).toNat ∧
    (AccountView.keyPtr (slot r.2)).toNat + 32 < 2 ^ 64

/-- Storing the last id changes that word of the block only. -/
theorem Block.newLast {t : SvmState} {run : Ptr} {S : State} {last pidPtr : UInt64} {keys : List Ptr}
    (blk : Block t run S last pidPtr keys) (on : OnStack run) (id : UInt64) (few : keys.length ≤ 8) :
    Block (t.writeU64 (run + 32) id) run S id pidPtr keys := by
  have e32 : (32 : UInt64) = UInt64.ofNat 32 := rfl
  have z : (0 : UInt64) = UInt64.ofNat 0 := rfl
  have e8 : (8 : UInt64) = UInt64.ofNat 8 := rfl
  have e16 : (16 : UInt64) = UInt64.ofNat 16 := rfl
  have e24 : (24 : UInt64) = UInt64.ofNat 24 := rfl
  have e48 : (48 : UInt64) = UInt64.ofNat 48 := rfl
  have other (q : Nat) (lq : q ≤ 112) (apart : q + 8 ≤ 32 ∨ 40 ≤ q) :
      (t.writeU64 (run + 32) id).readU64 (run + UInt64.ofNat q) = t.readU64 (run + UInt64.ofNat q) := by
    rw [e32]
    exact on.other t _ (by omega) lq (by omega)
  refine ⟨?_, ?_, ?_, ?_, readU64_writeU64_same' .., ?_, fun k lt' => ?_⟩
  · rw [z, other 0 (by omega) (by omega), ← z, blk.a]
  · rw [e8, other 8 (by omega) (by omega), ← e8, blk.b]
  · rw [e16, other 16 (by omega) (by omega), ← e16, blk.c]
  · rw [e24, other 24 (by omega) (by omega), ← e24, blk.d]
  · rw [e48, other 48 (by omega) (by omega), ← e48, blk.pid]
  · rw [other (56 + 8 * k) (by omega) (by omega), blk.key k lt']

/-- The two address checks of a turn pass for an account that lies in the input. -/
theorem addr_checks {acc : Ptr} {size : Nat} {m : UInt64} (lo : 0x400000000 ≤ acc.toNat)
    (hi : acc.toNat + 88 + size < 2 ^ 64) (le : m.toNat ≤ size) (pos : 0 < m.toNat) (s : SvmState) :
    inputAddr acc (88 + m) s = .ok acc s ∧
      inputAddr (AccountView.dataPtr acc) m s = .ok (AccountView.dataPtr acc) s := by
  have room : (88 + m).toNat = 88 + m.toNat := by
    rw [UInt64.toNat_add]
    exact Nat.mod_eq_of_lt (show 88 + m.toNat < 2 ^ 64 by omega)
  have data : (AccountView.dataPtr acc).toNat = acc.toNat + 88 :=
    u64_add_toNat_noWrap (show acc.toNat + 88 < 2 ^ 64 by omega)
  have lo' : (0x400000000 : UInt64).toNat ≤ acc.toNat := lo
  exact ⟨inputAddr_ok lo' (by omega) (by omega) s,
    inputAddr_ok (by rw [data]; omega) pos (by rw [data]; omega) s⟩

theorem lookBody_ok (wf : w.WellFormed) {x : Query.Inputs (Fin n)} {e : TrailEntry} {t post : SvmState}
    {acc head run pidPtr : Ptr} {T : ByteArray} {slot : Fin n → Ptr} {S : State} {last : UInt64}
    (on : OnStack run) (blk : Block t run S last pidPtr (w.backRefs.map fun r => AccountView.keyPtr (slot r.2)))
    (facts : ∀ u : SvmState, (∀ a : Ptr, STACK_MEM_HI.toNat ≤ a.toNat → u.mem a = t.mem a) →
      Entry w x e u acc head pidPtr T slot)
    (small : e.acct.data.size < 2 ^ 64)
    (ok : lookBody w acc (head + w.table.first) run t = .ok () post) :
    w.admit x e = .ok () ∧ last.toNat < (w.idOf e).toNat ∧ ∃ S' : State, w.lookOne T S e = .ok S' ∧
      Block post run S' (w.idOf e) pidPtr (w.backRefs.map fun r => AccountView.keyPtr (slot r.2)) ∧
      ∀ a : Ptr, STACK_MEM_HI.toNat ≤ a.toNat → post.mem a = t.mem a := by
  obtain ⟨-, -, least, accIdFits, refFits, few⟩ := wf.passed
  obtain ⟨noSigner, noMagic, tagFits⟩ := wf.unchecked
  have keep := facts t fun _ _ => rfl
  unfold lookBody at ok
  obtain ⟨q0, s0, checked0, ok⟩ := (LeanSVM.Verify.bind_ok_iff ..).mp ok
  obtain ⟨e0, e1⟩ := inputAddr_inv checked0
  rw [e0, e1] at ok
  obtain ⟨_, s1, nondup, tail1⟩ := (LeanSVM.Verify.bind_ok_iff ..).mp ok
  rw [keep.marker] at nondup
  have full : e.dup = false := by
    cases h : e.dup with
    | false => rfl
    | true =>
      rw [h] at nondup
      cases nondup
  rw [full] at nondup
  cases nondup
  have reads := keep.reads full
  obtain ⟨p, s2, loadPid, tail2⟩ := (LeanSVM.Verify.bind_ok_iff ..).mp tail1
  have pidLoad : loadU64 run 48 t = .ok pidPtr t := by
    rw [(TxForward.fwd_loadU64 run 48 t).run, blk.pid]
  rw [pidLoad] at loadPid
  cases loadPid
  obtain ⟨q2, s0, insidePid, tail2⟩ := (LeanSVM.Verify.bind_ok_iff ..).mp tail2
  obtain ⟨e0, e1⟩ := inputAddr_inv insidePid
  rw [e0, e1] at tail2
  obtain ⟨_, s3, checked, tail3⟩ := (LeanSVM.Verify.bind_ok_iff ..).mp tail2
  obtain ⟨same, lamports, writable, owner, atLeast, exactSize, tag⟩ :=
    checkPassed_ok reads keep.pid w.passed small (fun off v h => by rw [least]; exact tagFits off v h) checked
  rw [same] at tail3
  have size : la ≤ e.acct.data.size := by
    have := UInt64.le_iff_toNat_le.mp atLeast
    rwa [UInt64.toNat_ofNat_of_lt' small, least] at this
  obtain ⟨q5, s5, checked5, tail3⟩ := (LeanSVM.Verify.bind_ok_iff ..).mp tail3
  obtain ⟨e0, e1⟩ := inputAddr_inv checked5
  rw [e0, e1] at tail3
  obtain ⟨_, s4, refs, tail4⟩ := (LeanSVM.Verify.bind_ok_iff ..).mp tail3
  have keys : ∀ (k : Nat) (lt : k < w.backRefs.length),
      t.readU64 (run + (56 + UInt64.ofNat (8 * k))) = AccountView.keyPtr (slot w.backRefs[k].2) := by
    intro k lt
    have here := blk.key k (by simpa using lt)
    rw [show UInt64.ofNat (56 + 8 * k) = 56 + UInt64.ofNat (8 * k) by rw [UInt64.ofNat_add]; rfl] at here
    rw [here, List.getElem_map]
  obtain ⟨same4, refEq⟩ := checkRefs_ok slot w.backRefs 56 keys refs
  rw [same4] at tail4
  have refKeys : ∀ r ∈ w.backRefs, byteArrayReadPubkey e.acct.data r.1.toNat = x.key r.2 := by
    intro r mem
    have fits := refFits r mem
    have field := reads.field r.1 (by
      rw [UInt64.toNat_ofNat_of_lt' small]
      change r.1.toNat + 32 ≤ e.acct.data.size
      omega)
    rw [← field, refEq r mem, keep.refs r mem]
  have idLoad : loadU64 (AccountView.dataPtr acc) w.table.accId t = .ok (w.idOf e) t :=
    reads.word w.table.accId (by
      rw [UInt64.toNat_ofNat_of_lt' small]
      change w.table.accId.toNat + 8 ≤ e.acct.data.size
      omega)
  obtain ⟨id, s5, loadId, tail5⟩ := (LeanSVM.Verify.bind_ok_iff ..).mp tail4
  rw [idLoad] at loadId
  cases loadId
  obtain ⟨previous, s6, loadLast, tail6⟩ := (LeanSVM.Verify.bind_ok_iff ..).mp tail5
  have lastLoad : loadU64 run 32 t = .ok last t := by
    rw [(TxForward.fwd_loadU64 run 32 t).run, blk.last]
  rw [lastLoad] at loadLast
  cases loadLast
  obtain ⟨_, s7, order, tail7⟩ := (LeanSVM.Verify.bind_ok_iff ..).mp tail6
  obtain ⟨rises, same7⟩ := (require_ok_iff ..).mp order
  rw [same7] at tail7
  have rising : last.toNat < (w.idOf e).toNat := UInt64.lt_iff_toNat_lt.mp (of_decide_eq_true rises)
  obtain ⟨_, s8, store, tail8⟩ := (LeanSVM.Verify.bind_ok_iff ..).mp tail7
  have stored : storeU64 run 32 (w.idOf e) t = .ok () (t.writeU64 (run + 32) (w.idOf e)) := rfl
  rw [stored] at store
  cases store
  have e32 : (32 : UInt64) = UInt64.ofNat 32 := rfl
  have above : ∀ a : Ptr, STACK_MEM_HI.toNat ≤ a.toNat → (t.writeU64 (run + 32) (w.idOf e)).mem a = t.mem a :=
    fun a ha => e32 ▸ on.above t _ (by omega) ha
  have now := facts _ above
  obtain ⟨rec_, s9, found, tail9⟩ := (LeanSVM.Verify.bind_ok_iff ..).mp tail8
  obtain ⟨same9, j, lt, placed, at_⟩ :=
    findRecord_ok wf.sizes now.records wf.record.2.2.2.2.2 (now.reads full).key found
  rw [same9, at_] at tail9
  have recSize := now.records.record_size lt
  have row := View.run_window w.look.row (now.records.record lt) (by rw [recSize]; exact Nat.le_of_eq wf.record.1)
  obtain ⟨r, s10, rowRun, tail10⟩ := (LeanSVM.Verify.bind_ok_iff ..).mp tail9
  rw [row] at rowRun
  cases rowRun
  have view := View.run_window (w.look.acc (w.look.row.eval (w.record T j))) (now.data full) size
  obtain ⟨g, s11, viewRun, tail11⟩ := (LeanSVM.Verify.bind_ok_iff ..).mp tail10
  rw [view] at viewRun
  cases viewRun
  have moved : Block (t.writeU64 (run + 32) (w.idOf e)) run S (w.idOf e) pidPtr
      (w.backRefs.map fun r => AccountView.keyPtr (slot r.2)) := blk.newLast on _ (by simpa using few)
  obtain ⟨old, s12, load, tail12⟩ := (LeanSVM.Verify.bind_ok_iff ..).mp tail11
  rw [loadState_block moved] at load
  cases load
  obtain ⟨new, s13, computed, tail13⟩ := (LeanSVM.Verify.bind_ok_iff ..).mp tail12
  rw [Scalar.valid] at computed
  cases made : (w.look.compute S ((w.look.acc (w.look.row.eval (w.record T j))).eval e.acct.data)
      (w.look.row.eval (w.record T j))).eval with
  | error err =>
    rw [made] at computed
    cases computed
  | ok nxt =>
    rw [made] at computed
    cases computed
    rw [saveState_run] at tail13
    cases tail13
    obtain ⟨saved, kept⟩ := moved.save on (by simpa using few) new
    refine ⟨?_, rising, new, ?_, saved, fun a ha => (kept a ha).trans (above a ha)⟩
    · have sat : w.passed.Sat (x.extend e) none := by
        refine ⟨fun _ => writable, fun h => ?_, ?_, fun _ => atLeast, fun off v h => ?_, tag, fun _ => lamports,
          exactSize⟩
        · rw [noSigner] at h
          cases h
        · rw [wf.passed.2.1]
          exact owner
        · rw [noMagic] at h
          cases h
      have check := (AccountSpec.check_eval_ok_iff (l := len.toNat) none w.passed (x.extend e)).mpr sat
      unfold Walk.admit
      rw [full]
      simp only [Bool.false_eq_true, ↓reduceIte, check]
      change ((forIn (m := Except UInt64) w.backRefs PUnit.unit _) >>= fun _ => Except.ok ()) = .ok ()
      have loop := refs_ok x e w.backRefs refKeys
      exact (congrArg (fun r => r >>= fun _ => (Except.ok () : Except UInt64 Unit)) loop).trans rfl
    · unfold Walk.lookOne
      rw [placed]
      exact made

/-! ### Pass 2 -/

def writesOf (w : Walk n len la lr α γ δ ρ) (v : ρ) (at_ : Nat) : Contract.Words :=
  Walk.shift at_ ((w.step.recWords v).words ++ if w.step.clear v
    then (List.range (w.table.size.toNat / 8)).map fun k => (UInt64.ofNat (8 * k), 0) else [])

theorem writeWords_shift (p : Ptr) (at_ : Nat) : ∀ (fs : Contract.Words) (s : SvmState),
    Contract.writeWords (p + UInt64.ofNat at_) s fs = Contract.writeWords p s (Walk.shift at_ fs)
  | [], _ => rfl
  | (off, v) :: rest, s => by
    rw [show Walk.shift at_ ((off, v) :: rest) = (off + UInt64.ofNat at_, v) :: Walk.shift at_ rest from rfl,
      Contract.writeWords, Contract.writeWords, writeWords_shift p at_ rest,
      UInt64.add_assoc, UInt64.add_comm (UInt64.ofNat at_)]

theorem emit_run (ws : LeanSVM.Writes) (p : Ptr) (s : SvmState) :
    ws.emit p (pure ()) s = .ok () (Contract.writeWords p s ws.words) := by
  rw [ws.valid]
  have all : ∀ (fs : Contract.Words) (s : SvmState),
      wordStores p fs (pure ()) s = .ok () (Contract.writeWords p s fs) := by
    intro fs
    induction fs with
    | nil => exact fun _ => rfl
    | cons f rest ih => exact fun s => ih (s.writeU64 (p + f.1) f.2)
  exact all _ _

theorem Block.keep {s t : SvmState} {run : Ptr} {st : State} {last pidPtr : UInt64} {keys : List Ptr}
    (h : Block s run st last pidPtr keys) (on : OnStack run) (few : keys.length ≤ 8)
    (same : ∀ a : Ptr, a.toNat < STACK_MEM_HI.toNat → t.mem a = s.mem a) : Block t run st last pidPtr keys := by
  have word (o : Nat) (le : o ≤ 112) : t.readU64 (run + UInt64.ofNat o) = s.readU64 (run + UInt64.ofNat o) := by
    have at_ := on.at_ o le
    have room : run.toNat + 120 ≤ STACK_MEM_HI.toNat := on
    have : STACK_MEM_HI.toNat < 2 ^ 63 := by decide
    have bytes : ∀ i : Nat, i < 8 → t.mem (run + UInt64.ofNat o + UInt64.ofNat i) =
        s.mem (run + UInt64.ofNat o + UInt64.ofNat i) := by
      intro i hi
      refine same _ ?_
      rw [u64_add_ofNat_toNat_noWrap (by omega), at_]
      omega
    have window : readByteArray t (run + UInt64.ofNat o) 8 = readByteArray s (run + UInt64.ofNat o) 8 := by
      refine byteArray_ext_of_read_eq (by simp only [readByteArray_size]) fun i lt => ?_
      rw [readByteArray_size] at lt
      rw [byteArrayRead_readByteArray _ _ _ _ lt, byteArrayRead_readByteArray _ _ _ _ lt, bytes i lt]
    have fit : (run + UInt64.ofNat o).toNat + 0 + 8 ≤ 2 ^ 64 := by omega
    have a := byteArrayReadU64_readByteArray t (run + UInt64.ofNat o) 8 0 (by omega) fit
    have b := byteArrayReadU64_readByteArray s (run + UInt64.ofNat o) 8 0 (by omega) fit
    rw [show UInt64.ofNat 0 = 0 from rfl, UInt64.add_zero] at a b
    rw [← a, ← b, window]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, fun k lt => ?_⟩
  · rw [show (0 : UInt64) = UInt64.ofNat 0 from rfl, word 0 (by omega)]; exact h.a
  · rw [show (8 : UInt64) = UInt64.ofNat 8 from rfl, word 8 (by omega)]; exact h.b
  · rw [show (16 : UInt64) = UInt64.ofNat 16 from rfl, word 16 (by omega)]; exact h.c
  · rw [show (24 : UInt64) = UInt64.ofNat 24 from rfl, word 24 (by omega)]; exact h.d
  · rw [show (32 : UInt64) = UInt64.ofNat 32 from rfl, word 32 (by omega)]; exact h.last
  · rw [show (48 : UInt64) = UInt64.ofNat 48 from rfl, word 48 (by omega)]; exact h.pid
  · rw [word _ (by omega)]; exact h.key k lt

end LeanSVM.Verify.PassedWalk
