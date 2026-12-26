import LeanSVM.Verify.PassedWalkLoop

/-!
# A turn of each loop of a passed walk succeeds when its fold step does

The other direction of `PassedWalkPass`, `PassedWalkWrite` and `PassedWalkLoop`. Only success is shown here: what the
state holds afterwards is what those modules say about a successful run.
-/
set_option autoImplicit false
namespace LeanSVM.Verify.PassedWalk
open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.HandlerContract
  ConstructiveChainAuto LeanSVM.Verify.DslLifecycle LeanSVM.Verify.CheckedDispatch

variable {n : Nat} {len : UInt64} {la lr : Nat} {α γ δ ρ : Type} {w : Walk n len la lr α γ δ ρ}

theorem writeWords_calls (p : Ptr) : ∀ (fs : Contract.Words) (s : SvmState),
    (Contract.writeWords p s fs).cpiCalls = s.cpiCalls
  | [], _ => rfl
  | f :: rest, s => (writeWords_calls p rest (s.writeU64 (p + f.1) f.2)).trans rfl

theorem then_runs {α β : Type} {m : SolanaM α} {f : α → SolanaM β} {s s' : SvmState} {a : α} {b : β} {t : SvmState}
    (h : m s = .ok a s') (rest : f a s' = .ok b t) : (m >>= f) s = .ok b t :=
  (bind_ok h).trans rest

theorem require_runs {cond : Bool} {code : UInt64} {β : Type} {f : Unit → SolanaM β} {s t : SvmState} {b : β}
    (h : cond = true) (rest : f () s = .ok b t) : (SolanaM.require cond code >>= f) s = .ok b t :=
  then_runs ((require_ok_iff ..).mpr ⟨h, rfl⟩) rest

theorem keys_run {p q : Ptr} {β : Type} {f : Bool → SolanaM β} {s t : SvmState} {b : β}
    (h : readPubkey s p = readPubkey s q) (rest : f true s = .ok b t) : (pubkeyEq p q >>= f) s = .ok b t :=
  then_runs ((pubkeyEq_ok_iff ..).mpr ⟨(decide_eq_true h).symm, rfl⟩) rest

theorem checkPassed_runs {acc pidPtr : Ptr} {s : SvmState} {e : TrailEntry} {program : Pubkey}
    (reads : ReadsAs s acc e) (pid : readPubkey s pidPtr = program) (spec : AccountSpec (Option (Fin n)))
    (lamports : e.acct.lamports ≠ 0) (writable : e.writable = true) (owner : e.acct.owner = program)
    (least : spec.minSize ≤ UInt64.ofNat e.acct.data.size)
    (exact_ : ∀ l, spec.exactSize = some l → UInt64.ofNat e.acct.data.size = l)
    (tag : ∀ off v, spec.tag = some (off, v) →
      byteArrayReadU32 e.acct.data off.toNat = v ∧
        AccountRegion.fits (UInt64.ofNat e.acct.data.size).toNat off.toNat 4) :
    checkPassed spec acc pidPtr s = .ok () s := by
  unfold checkPassed
  refine then_runs reads.lamports (require_runs (bne_iff_ne.mpr lamports) ?_)
  refine then_runs reads.writable (require_runs writable ?_)
  refine keys_run (by rw [reads.owner, pid, owner]) (require_runs rfl ?_)
  refine then_runs reads.size (require_runs (decide_eq_true least) ?_)
  cases h : spec.exactSize with
  | none =>
    cases g : spec.tag with
    | none => rfl
    | some q =>
      obtain ⟨is, fits⟩ := tag q.1 q.2 g
      exact then_runs (reads.tag q.1 fits) ((require_ok_iff ..).mpr ⟨beq_iff_eq.mpr is, rfl⟩)
  | some l =>
    cases g : spec.tag with
    | none => exact require_runs (beq_iff_eq.mpr (exact_ l h)) rfl
    | some q =>
      obtain ⟨is, fits⟩ := tag q.1 q.2 g
      exact require_runs (beq_iff_eq.mpr (exact_ l h))
        (then_runs (reads.tag q.1 fits) ((require_ok_iff ..).mpr ⟨beq_iff_eq.mpr is, rfl⟩))

theorem checkRefs_runs {data run : Ptr} {s : SvmState} (slot : Fin n → Ptr) :
    ∀ (refs : List (UInt64 × Fin n)) (at_ : UInt64),
      (∀ (k : Nat) (lt : k < refs.length), s.readU64 (run + (at_ + UInt64.ofNat (8 * k))) =
        AccountView.keyPtr (slot refs[k].2)) →
      (∀ r ∈ refs, readPubkey s (data + r.1) = readPubkey s (AccountView.keyPtr (slot r.2))) →
      (∀ r ∈ refs, 0x400000000 ≤ (AccountView.keyPtr (slot r.2)).toNat ∧
        (AccountView.keyPtr (slot r.2)).toNat + 32 < 2 ^ 64) →
      checkRefs refs at_ data run s = .ok () s
  | [], _, _, _, _ => rfl
  | (off, i) :: rest, at_, keys, same, inside => by
    rw [checkRefs]
    have first := keys 0 (by simp)
    rw [show UInt64.ofNat (8 * 0) = 0 from rfl, UInt64.add_zero] at first
    refine then_runs (TxForward.fwd_loadU64 run at_ s).run ?_
    rw [first]
    have here := inside (off, i) (List.mem_cons_self ..)
    refine then_runs (inputAddr_ok (p := AccountView.keyPtr (slot i)) (room := 32) here.1 (by decide) here.2 s) ?_
    change (pubkeyEq (data + off) (AccountView.keyPtr (slot i)) >>= fun b =>
      SolanaM.require b Err.invalidAccountData >>= fun _ => checkRefs rest (at_ + 8) data run) s = .ok () s
    refine keys_run (p := data + off) (q := AccountView.keyPtr (slot i)) (same (off, i) (List.mem_cons_self ..))
      (require_runs rfl ?_)
    refine checkRefs_runs slot rest (at_ + 8) (fun k lt => ?_) (fun r m => same r (List.mem_cons_of_mem _ m))
      (fun r m => inside r (List.mem_cons_of_mem _ m))
    have here := keys (k + 1) (by simpa using lt)
    have shift : at_ + UInt64.ofNat (8 * (k + 1)) = at_ + 8 + UInt64.ofNat (8 * k) := by
      rw [Nat.mul_add, Nat.add_comm, UInt64.ofNat_add, ← UInt64.add_assoc]
      rfl
    rw [shift] at here
    exact here

theorem findRecord_runs {s : SvmState} {head acc : Ptr} {T : ByteArray} (z : Sizes w) (held : Records w s head T)
    (keyLe : w.table.key.toNat + 32 ≤ w.table.size.toNat) {e : TrailEntry}
    (key : readPubkey s (AccountView.keyPtr acc) = e.key) {j : Nat} (placed : w.place T e = .ok j) :
    j < w.table.count.toNat ∧
      findRecord w acc (head + w.table.first) (w.idOf e) s = .ok (head + UInt64.ofNat (w.recAt j)) s := by
  unfold Walk.place at placed
  split at placed
  · cases placed
  next k found =>
  split at placed
  next same =>
    cases placed
    have lt : j < w.table.count.toNat := List.mem_range.mp (List.mem_of_find?_eq_some found)
    have small : j < 2 ^ 64 := Nat.lt_trans lt w.table.count.toNat_lt
    have val : (UInt64.ofNat j).toNat = j := UInt64.toNat_ofNat_of_lt' small
    refine ⟨lt, ?_⟩
    unfold findRecord
    rw [bind_ok (findId_run z held (w.idOf e)), found]
    have ptr := Records.ptr w head (UInt64.ofNat j)
    rw [val] at ptr
    have at_ : head + w.table.first + UInt64.ofNat j * w.table.size + w.table.key =
        head + UInt64.ofNat (w.recAt j + w.table.key.toNat) := by
      rw [ptr, UInt64.ofNat_add (w.recAt j), UInt64.ofNat_toNat, UInt64.add_assoc]
    have inside := held.rec_le lt
    refine require_runs (decide_eq_true (UInt64.lt_iff_toNat_lt.mpr (by rw [val]; exact lt))) ?_
    refine keys_run ?_ (require_runs rfl (by rw [← ptr]; rfl))
    rw [at_, held.window.pubkey _ (by omega), key]
    exact beq_iff_eq.mp same
  · cases placed

/-- `admit` in the words of the checks. -/
theorem admit_facts {x : Query.Inputs (Fin n)} {e : TrailEntry} (h : w.admit x e = .ok ()) :
    e.dup = false ∧ w.passed.Sat (x.extend e) none ∧
      ∀ r ∈ w.backRefs, byteArrayReadPubkey e.acct.data r.1.toNat = x.key r.2 := by
  unfold Walk.admit at h
  dsimp only at h
  split at h
  · cases h
  next dup =>
  cases check : (w.passed.check (l := len.toNat) none).eval (x.extend e) with
  | error err =>
    rw [check] at h
    cases h
  | ok u =>
    rw [check] at h
    refine ⟨by simpa using dup, (AccountSpec.check_eval_ok_iff (l := len.toNat) none _ _).mp check, ?_⟩
    change ((forIn (m := Except UInt64) w.backRefs PUnit.unit fun r _ =>
      if byteArrayReadPubkey e.acct.data r.1.toNat != x.key r.2 then
        (.error Err.invalidAccountData : Except UInt64 (ForInStep PUnit))
      else .ok (.yield PUnit.unit)) >>= fun _ => (Except.ok () : Except UInt64 Unit)) = .ok () at h
    have all : ∀ refs : List (UInt64 × Fin n),
        ((forIn (m := Except UInt64) refs PUnit.unit fun r _ =>
          if byteArrayReadPubkey e.acct.data r.1.toNat != x.key r.2 then
            (.error Err.invalidAccountData : Except UInt64 (ForInStep PUnit))
          else .ok (.yield PUnit.unit)) >>= fun _ => (Except.ok () : Except UInt64 Unit)) = .ok () →
        ∀ r ∈ refs, byteArrayReadPubkey e.acct.data r.1.toNat = x.key r.2 := by
      intro refs
      induction refs with
      | nil => exact fun _ _ m => nomatch m
      | cons r rest ih =>
        intro done q m
        rw [List.forIn_cons] at done
        split at done
        · cases done
        next differ =>
        rcases List.mem_cons.mp m with rfl | later
        · rw [bne, key_beq] at differ
          simpa using differ
        · exact ih done q later
    exact all _ h

/-- What `admit` asks of a passed account is what the checks of pass 1 ask. -/
structure Admitted (w : Walk n len la lr α γ δ ρ) (x : Query.Inputs (Fin n)) (e : TrailEntry) : Prop where
  full : e.dup = false
  writable : e.writable = true
  owner : e.acct.owner = x.pid
  lamports : e.acct.lamports ≠ 0
  least : w.passed.minSize ≤ UInt64.ofNat e.acct.data.size
  exact_ : ∀ l, w.passed.exactSize = some l → UInt64.ofNat e.acct.data.size = l
  tag : ∀ off v, w.passed.tag = some (off, v) → byteArrayReadU32 e.acct.data off.toNat = v
  size : la ≤ e.acct.data.size
  refs : ∀ r ∈ w.backRefs, byteArrayReadPubkey e.acct.data r.1.toNat = x.key r.2

theorem admitted (wf : w.WellFormed) {x : Query.Inputs (Fin n)} {e : TrailEntry} (h : w.admit x e = .ok ()) :
    Admitted w x e := by
  obtain ⟨full, sat, refs⟩ := admit_facts h
  obtain ⟨writable, owned, least, -⟩ := wf.passed
  have owner := sat.owner
  rw [owned] at owner
  refine ⟨full, sat.writable writable, owner, sat.lamports (by rw [owned]; rfl), ?_, sat.exactSize, sat.tag,
    least ▸ sat.minSize_le, refs⟩
  by_cases zero : w.passed.minSize > 0
  · exact sat.minSize zero
  · rw [UInt64.le_iff_toNat_le]
    have := mt UInt64.lt_iff_toNat_lt.mpr zero
    rw [UInt64.toNat_zero] at this
    omega

theorem lookBody_runs (wf : w.WellFormed) {x : Query.Inputs (Fin n)} {e : TrailEntry} {t : SvmState}
    {acc head run pidPtr : Ptr} {T : ByteArray} {slot : Fin n → Ptr} {S S' : State} {last : UInt64}
    (on : OnStack run) (blk : Block t run S last pidPtr (w.backRefs.map fun r => AccountView.keyPtr (slot r.2)))
    (facts : ∀ u : SvmState, (∀ a : Ptr, STACK_MEM_HI.toNat ≤ a.toNat → u.mem a = t.mem a) →
      Entry w x e u acc head pidPtr T slot)
    (small : e.acct.data.size < 2 ^ 64) (checked : w.admit x e = .ok ()) (rises : last.toNat < (w.idOf e).toNat)
    (looked : w.lookOne T S e = .ok S') :
    ∃ post, lookBody w acc (head + w.table.first) run t = .ok () post ∧ post.cpiCalls = t.cpiCalls := by
  obtain ⟨-, -, least, accIdFits, refFits, few⟩ := wf.passed
  obtain ⟨-, -, tagFits⟩ := wf.unchecked
  have keep := facts t fun _ _ => rfl
  have ok := admitted wf checked
  have reads := keep.reads ok.full
  have sizeNat : (UInt64.ofNat e.acct.data.size).toNat = e.acct.data.size := UInt64.toNat_ofNat_of_lt' small
  have size := ok.size
  unfold lookBody
  refine ⟨Contract.writeWords run (t.writeU64 (run + 32) (w.idOf e)) (stateWords S'), ?_,
    (writeWords_calls ..).trans rfl⟩
  have minNat : w.passed.minSize.toNat = la := by rw [least]
  have checks := addr_checks (m := w.passed.minSize) (keep.inside ok.full).1 (keep.inside ok.full).2
    (by omega) (by omega) t
  refine then_runs checks.1 ?_
  refine then_runs (s' := t) (a := ()) (by rw [keep.marker, ok.full]; rfl) ?_
  refine then_runs (s' := t) (a := pidPtr) (by rw [(TxForward.fwd_loadU64 run 48 t).run, blk.pid]) ?_
  refine then_runs (inputAddr_ok (p := pidPtr) (room := 32) keep.pidIn.1 (by decide) keep.pidIn.2 t) ?_
  refine then_runs (checkPassed_runs reads keep.pid w.passed ok.lamports ok.writable ok.owner ok.least ok.exact_
    fun off v h => ⟨ok.tag off v h, by
      have := tagFits off v h
      change off.toNat + 4 ≤ (UInt64.ofNat e.acct.data.size).toNat
      omega⟩) ?_
  have keys : ∀ (k : Nat) (lt : k < w.backRefs.length),
      t.readU64 (run + (56 + UInt64.ofNat (8 * k))) = AccountView.keyPtr (slot w.backRefs[k].2) := by
    intro k lt
    have here := blk.key k (by simpa using lt)
    rw [show UInt64.ofNat (56 + 8 * k) = 56 + UInt64.ofNat (8 * k) by rw [UInt64.ofNat_add]; rfl] at here
    rw [here, List.getElem_map]
  refine then_runs checks.2 ?_
  refine then_runs (checkRefs_runs slot w.backRefs 56 keys (fun r mem => ?_) keep.refsIn) ?_
  · have fits := refFits r mem
    rw [reads.field r.1 (by change r.1.toNat + 32 ≤ (UInt64.ofNat e.acct.data.size).toNat; omega), keep.refs r mem]
    exact ok.refs r mem
  refine then_runs (s' := t) (a := w.idOf e) (reads.word w.table.accId (by
    change w.table.accId.toNat + 8 ≤ (UInt64.ofNat e.acct.data.size).toNat
    omega)) ?_
  refine then_runs (s' := t) (a := last) (by rw [(TxForward.fwd_loadU64 run 32 t).run, blk.last]) ?_
  refine require_runs (decide_eq_true (UInt64.lt_iff_toNat_lt.mpr rises)) ?_
  refine then_runs (s' := t.writeU64 (run + 32) (w.idOf e)) (a := ()) rfl ?_
  have e32 : (32 : UInt64) = UInt64.ofNat 32 := rfl
  have above : ∀ a : Ptr, STACK_MEM_HI.toNat ≤ a.toNat → (t.writeU64 (run + 32) (w.idOf e)).mem a = t.mem a :=
    fun a ha => e32 ▸ on.above t _ (by omega) ha
  have now := facts _ above
  unfold Walk.lookOne at looked
  cases placed : w.place T e with
  | error err =>
    rw [placed] at looked
    cases looked
  | ok j =>
    rw [placed] at looked
    change (w.look.compute S ((w.look.acc (w.look.row.eval (w.record T j))).eval e.acct.data)
      (w.look.row.eval (w.record T j))).eval = .ok S' at looked
    obtain ⟨lt, found⟩ := findRecord_runs wf.sizes now.records wf.record.2.2.2.2.2 (now.reads ok.full).key placed
    refine then_runs found ?_
    have recSize := now.records.record_size lt
    refine then_runs (View.run_window w.look.row (now.records.record lt)
      (by rw [recSize]; exact Nat.le_of_eq wf.record.1)) ?_
    refine then_runs (View.run_window (w.look.acc (w.look.row.eval (w.record T j))) (now.data ok.full) size) ?_
    have moved : Block (t.writeU64 (run + 32) (w.idOf e)) run S (w.idOf e) pidPtr
        (w.backRefs.map fun r => AccountView.keyPtr (slot r.2)) := blk.newLast on _ (by simpa using few)
    refine then_runs (loadState_block moved) ?_
    refine then_runs (s' := t.writeU64 (run + 32) (w.idOf e)) (a := S') ?_ (saveState_run ..)
    rw [Scalar.valid, looked]
    rfl

/-! ### Pass 2 -/

theorem writeBody_runs (wf : w.WellFormed) {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
    {pid : Pubkey} {b : TxSlotBundle c ms sg ix pid ms.length} {D : Fin ms.length → ByteArray} {s : SvmState}
    {e : TrailEntry} {g g' : Walk.Done} {j h : Fin ms.length} {run pidPtr : Ptr} {last : UInt64}
    {keys : List Ptr} (blk : Block s run g.state last pidPtr keys) (mem : Mem b D s) (full : b.nonDup j = true)
    (tableFull : b.nonDup h = true) (key : e.key = b.key j)
    (data : D j = e.acct.data) (size : la ≤ e.acct.data.size) (table : D h = g.table)
    (inside : w.table.first.toNat + w.table.count.toNat * w.table.size.toNat ≤ (D h).size)
    (stepped : w.writeStep g e = .ok g') :
    ∃ post, writeBody w (b.slotPtr j) (b.dataPtr h + w.table.first) run s = .ok () post ∧
      post.cpiCalls = s.cpiCalls := by
  have window := mem.window full
  have records : Records w s (b.dataPtr h) (D h) := ⟨mem.window tableFull, inside⟩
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
    rw [show AccountView.keyPtr (b.slotPtr j) = b.slotPtr j + 8 from rfl]
    rw [mem.rest.readPubkey_outside hdr (off := 8) (by decide) fun x hx => ?_, key]
    · exact info
    unfold inSpan at hx
    rw [room, show (32 : UInt64).toNat = 32 from rfl] at hx
    exact apart x (by omega) (by omega)
  have marked : AccountView.requireNonDup (b.slotPtr j) w.errDup s = .ok () s := by
    have marker : s.readU8 (b.slotPtr j) = ABI.nonDupMarker := (mem.marker full).trans (b.slot_info full).2.2.1
    refine then_runs (s' := s) (a := ABI.nonDupMarker) (congrArg (fun v => SvmStep.ok v s) marker) ?_
    exact (require_ok_iff ..).mpr ⟨rfl, rfl⟩
  unfold Walk.writeStep at stepped
  cases placed : w.place g.table e with
  | error err =>
    rw [placed] at stepped
    cases stepped
  | ok k =>
  rw [placed] at stepped
  change (w.writeOne g.state e.acct.data (w.record g.table k) >>= _) = .ok g' at stepped
  unfold Walk.writeOne at stepped
  cases made : (w.step.compute g.state ((w.step.acc (w.step.row.eval (w.record g.table k))).eval e.acct.data)
      (w.step.row.eval (w.record g.table k))).eval with
  | error err =>
    dsimp only at stepped
    rw [made] at stepped
    cases stepped
  | ok v =>
  rw [← table] at placed made
  obtain ⟨lt, found⟩ := findRecord_runs wf.sizes records wf.record.2.2.2.2.2 keyAt placed
  have recSize := records.record_size lt
  have view := View.run_window (w.step.acc (w.step.row.eval (w.record (D h) k))) window (by rw [data]; exact size)
  rw [data] at view
  have written : ∃ post,
      (do
        (w.step.accWords v).emit (AccountView.dataPtr (b.slotPtr j)) (pure ())
        (w.step.recWords v).emit (b.dataPtr h + UInt64.ofNat (w.recAt k)) (pure ())
        if w.step.clear v then zeroWords (b.dataPtr h + UInt64.ofNat (w.recAt k)) 0 (w.table.size >>> 3)
        saveState run (w.step.next v)) s = .ok () post ∧ post.cpiCalls = s.cpiCalls := by
    have rest : ∀ u : SvmState, ∃ post,
        (if w.step.clear v = true then zeroWords (b.dataPtr h + UInt64.ofNat (w.recAt k)) 0 (w.table.size >>> 3) >>=
          fun _ => saveState run (w.step.next v) else saveState run (w.step.next v)) u = .ok () post ∧
        post.cpiCalls = u.cpiCalls := by
      intro u
      cases w.step.clear v
      · exact ⟨_, saveState_run .., writeWords_calls ..⟩
      · exact ⟨_, then_runs (zeroWords_run ..) (saveState_run ..),
          (writeWords_calls ..).trans (writeWords_calls ..)⟩
    obtain ⟨post, done, calls⟩ := rest (Contract.writeWords (b.dataPtr h + UInt64.ofNat (w.recAt k))
      (Contract.writeWords (AccountView.dataPtr (b.slotPtr j)) s (w.step.accWords v).words) (w.step.recWords v).words)
    refine ⟨post, then_runs (emit_run ..) (then_runs (emit_run ..) ?_),
      calls.trans ((writeWords_calls ..).trans (writeWords_calls ..))⟩
    refine Eq.trans ?_ done
    split <;> rfl
  obtain ⟨post, written, calls⟩ := written
  refine ⟨post, ?_, calls⟩
  unfold writeBody
  have minNat : w.passed.minSize.toNat = la := by
    obtain ⟨-, -, least, -⟩ := wf.passed
    rw [least]
  have info := b.slot_info full
  have room : (b.slotPtr j).toNat + 88 + e.acct.data.size < 2 ^ 64 := by
    rw [← data, mem.size]
    exact Nat.lt_of_le_of_lt (Nat.le_add_right _ _) info.2.1
  have checks := addr_checks (m := w.passed.minSize) info.1 room (by omega) (by omega) s
  refine then_runs checks.1 ?_
  refine then_runs marked ?_
  refine then_runs checks.2 ?_
  refine then_runs (s' := s) (a := w.idOf e) ?_ ?_
  · have le : w.table.accId.toNat + 8 ≤ (D j).size := by rw [data]; omega
    have word := window.word w.table.accId.toNat le
    rw [UInt64.ofNat_toNat, data] at word
    rw [(TxForward.fwd_loadU64 _ _ s).run]
    exact congrArg (fun v => SvmStep.ok v s) word
  refine then_runs found ?_
  refine then_runs (View.run_window w.step.row (records.record lt)
    (by rw [recSize]; exact Nat.le_of_eq wf.record.1)) ?_
  refine then_runs (s' := s) view ?_
  refine then_runs (loadState_block blk) ?_
  refine then_runs (s' := s) (a := v) (by rw [hide_eq, Scalar.valid, made]; rfl) ?_
  exact written

/-! ### The loops -/

theorem lookLoop_runs (wf : w.WellFormed) {x : Query.Inputs (Fin n)} {es : List TrailEntry} {t0 : SvmState}
    {ptr : Nat → Ptr} {head run pidPtr : Ptr} {T : ByteArray} {slot : Fin n → Ptr} {count : UInt64}
    (on : OnStack run) (all : count.toNat = es.length) (small : ∀ e ∈ es, e.acct.data.size < 2 ^ 64)
    (facts : ∀ (k : Nat) (lt : k < es.length) (u : SvmState),
      (∀ a : Ptr, STACK_MEM_HI.toNat ≤ a.toNat → u.mem a = t0.mem a) →
      Entry w x es[k] u (ptr k) head pidPtr T slot ∧ (es[k].dup = false → AccountView.nextPassed (ptr k) u = .ok (ptr (k + 1)) u)) :
    ∀ (m k : Nat) (i last : UInt64) (S S' : State) (t : SvmState), es.length - k = m → i.toNat = k → k ≤ es.length →
      Block t run S last pidPtr (w.backRefs.map fun r => AccountView.keyPtr (slot r.2)) →
      (∀ a : Ptr, STACK_MEM_HI.toNat ≤ a.toNat → t.mem a = t0.mem a) →
      (∀ e ∈ es.drop k, w.admit x e = .ok ()) → Rise w last (es.drop k) →
      (es.drop k).foldlM (w.lookOne T) S = .ok S' →
      ∃ post, lookLoop w (ptr k) (head + w.table.first) run count i t = .ok () post ∧
        post.cpiCalls = t.cpiCalls := by
  intro m
  induction m with
  | zero =>
    intro k i last S S' t hm hi hk _ _ _ _ _
    have done : i ≥ count := UInt64.le_iff_toNat_le.mpr (by omega)
    exact ⟨t, by rw [lookLoop, dite_eq_left done]; rfl, rfl⟩
  | succ m ih =>
    intro k i last S S' t hm hi hk blk same admits rise folded
    have lt : k < es.length := by omega
    have more : ¬ i ≥ count := fun h => by have := UInt64.le_iff_toNat_le.mp h; omega
    have step : (i + 1).toNat = k + 1 := by
      have := count.toNat_lt
      rw [UInt64.toNat_add, show (1 : UInt64).toNat = 1 from rfl, Nat.mod_eq_of_lt (by omega), hi]
    rw [List.drop_eq_getElem_cons lt] at admits rise folded
    rw [List.foldlM_cons] at folded
    cases looked : w.lookOne T S es[k] with
    | error err =>
      rw [looked] at folded
      cases folded
    | ok S1 =>
      rw [looked] at folded
      have facts_ : ∀ u : SvmState, (∀ a : Ptr, STACK_MEM_HI.toNat ≤ a.toNat → u.mem a = t.mem a) →
          Entry w x es[k] u (ptr k) head pidPtr T slot :=
        fun u keep => (facts k lt u fun a ha => (keep a ha).trans (same a ha)).1
      obtain ⟨t1, body, calls1⟩ := lookBody_runs wf on blk facts_ (small _ (List.getElem_mem lt))
        (admits _ (List.mem_cons_self ..)) (rise.1 _ (List.mem_cons_self ..)) looked
      obtain ⟨-, -, S1', looked', blk1, same1⟩ := lookBody_ok wf on blk facts_ (small _ (List.getElem_mem lt)) body
      rw [looked] at looked'
      cases looked'
      have same' : ∀ a : Ptr, STACK_MEM_HI.toNat ≤ a.toNat → t1.mem a = t0.mem a :=
        fun a ha => (same1 a ha).trans (same a ha)
      have pairs := rise.2
      rw [List.map_cons, List.pairwise_cons] at pairs
      obtain ⟨post, rest, calls⟩ := ih (k + 1) (i + 1) (w.idOf es[k]) S1 S' t1 (by omega) step (by omega) blk1 same'
        (fun e m => admits e (List.mem_cons_of_mem _ m))
        ⟨fun e m => pairs.1 _ (List.mem_map.mpr ⟨e, m, rfl⟩), pairs.2⟩ folded
      refine ⟨post, ?_, calls.trans calls1⟩
      rw [lookLoop, dite_eq_right more]
      exact then_runs body (then_runs ((facts k lt t1 same').2 (admit_facts (admits _ (List.mem_cons_self ..))).1) rest)

theorem writeLoop_runs {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}
    {b : TxSlotBundle c ms sg ix pid ms.length} (wf : w.WellFormed) {es : List TrailEntry}
    {index : Nat → Fin ms.length} {h : Fin ms.length} {run pidPtr : Ptr} {keys : List Ptr} {count : UInt64}
    (on : OnStack run) (few : keys.length ≤ 8) (all : count.toNat = es.length) (tableFull : b.nonDup h = true)
    (inside : w.table.first.toNat + w.table.count.toNat * w.table.size.toNat ≤ (b.acct h).data.size)
    (full : ∀ p, p < es.length → b.nonDup (index p) = true) (apart : ∀ p, p < es.length → index p ≠ h)
    (distinct : ∀ p q, p < es.length → q < es.length → index p = index q → p = q)
    (step_ : ∀ p, p < es.length → (index (p + 1)).val = (index p).val + 1 ∨ p + 1 = es.length)
    (key : ∀ (p : Nat) (lt : p < es.length), es[p].key = b.key (index p))
    (size : ∀ e ∈ es, la ≤ e.acct.data.size) :
    ∀ (m k : Nat) (i last : UInt64) (g g' : Walk.Done) (D : Fin ms.length → ByteArray) (s : SvmState),
      es.length - k = m → i.toNat = k → k ≤ es.length →
      Block s run g.state last pidPtr keys → Mem b D s → D h = g.table →
      (∀ (p : Nat), k ≤ p → ∀ lt : p < es.length, D (index p) = es[p].acct.data) →
      ∀ cur : Ptr, (k < es.length → cur = b.slotPtr (index k).val) →
      (es.drop k).foldlM w.writeStep g = .ok g' →
      ∃ post, writeLoop w cur (b.dataPtr h + w.table.first) run count i s = .ok () post ∧
        post.cpiCalls = s.cpiCalls := by
  intro m
  induction m with
  | zero =>
    intro k i last g g' D s hm hi hk _ _ _ _ cur _ _
    have done : i ≥ count := UInt64.le_iff_toNat_le.mpr (by omega)
    exact ⟨s, by rw [writeLoop, dite_eq_left done]; rfl, rfl⟩
  | succ m ih =>
    intro k i last g g' D s hm hi hk blk mem table unwritten cur at_ folded
    have lt : k < es.length := by omega
    have more : ¬ i ≥ count := fun h => by have := UInt64.le_iff_toNat_le.mp h; omega
    have next_i : (i + 1).toNat = k + 1 := by
      have := count.toNat_lt
      rw [UInt64.toNat_add, show (1 : UInt64).toNat = 1 from rfl, Nat.mod_eq_of_lt (by omega), hi]
    rw [List.drop_eq_getElem_cons lt, List.foldlM_cons] at folded
    cases stepped : w.writeStep g es[k] with
    | error err =>
      rw [stepped] at folded
      cases folded
    | ok g1 =>
      rw [stepped] at folded
      have sizeIn : w.table.first.toNat + w.table.count.toNat * w.table.size.toNat ≤ (D h).size := by
        rw [mem.size]
        exact inside
      obtain ⟨s1, body, calls1⟩ := writeBody_runs wf blk mem (full k lt) tableFull (key k lt)
        (unwritten k (Nat.le_refl _) lt) (size _ (List.getElem_mem lt)) table sizeIn stepped
      obtain ⟨g1', av, rv, stepped', -, -, -, -, -, mem1, blk1⟩ :=
        writeBody_ok wf on few blk mem (full k lt) tableFull (apart k lt) (key k lt)
          (unwritten k (Nat.le_refl _) lt) (size _ (List.getElem_mem lt)) table sizeIn body
      rw [stepped] at stepped'
      cases stepped'
      have later (p : Nat) (le : k + 1 ≤ p) (lp : p < es.length) : index p ≠ index k := fun eq => by
        have := distinct p k lp lt eq
        omega
      obtain ⟨post, rest, calls⟩ := ih (k + 1) (i + 1) last g1 g' _ s1 (by omega) next_i (by omega) blk1 mem1 (by simp)
        (fun p le lp => by
          simp only [apart p lp, later p le lp, ↓reduceIte]
          exact unwritten p (by omega) lp) _ (fun lk => by
          rcases step_ k lt with adj | last_
          · rw [adj]
          · omega) folded
      refine ⟨post, ?_, calls.trans calls1⟩
      rw [writeLoop, dite_eq_right more, at_ lt]
      exact then_runs body (then_runs (mem1.next (full k lt)) rest)

end LeanSVM.Verify.PassedWalk
