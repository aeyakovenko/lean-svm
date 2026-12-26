import LeanSVM.Verify.OfferCallKeep
import LeanSVM.Verify.PassedWalkBody
import LeanSVM.Verify.PassedWalkPass
import LeanSVM.Verify.PassedWalkRuns

/-!
# The top-ups of an `OfferCall`: the compiled loop is the model's fold

`topOne_run`: one position. It reads the record, computes, writes the record, clears it if it is empty now, and keeps
the state for the next position. `topBody_run`: both positions of one market. `topLoop_run`: all markets.
-/
set_option autoImplicit false
namespace LeanSVM.Verify.OfferCall
open LeanSVM LeanSVM.Verify LeanSVM.Verify.HandlerContract LeanSVM.Verify.DslLifecycle LeanSVM.Verify.Query
open LeanSVM.Verify.PassedWalk (Table Window emit_run zeroWords_run writeWords_calls View.run_window)
open LeanSVM.Verify.OfferCall.OfferCall (recAt record inUse put topOne topBoth Done)
open LeanSVM.Verify.OfferCall.Rep (Matches Matches.bind)
open LeanSVM.Verify.TypedRecord (store store_size read8_in read8_out applyWordsBytes_cons applyWordsBytes_nil)

/-! ## Clearing a record: zero words, or zero bytes -/

/-- `m` zero words. -/
def zeroWrites (m : Nat) : LeanSVM.Writes where
  words := (List.range m).map fun k => (UInt64.ofNat (8 * k), 0)
  emit p done := wordStores p ((List.range m).map fun k => (UInt64.ofNat (8 * k), 0)) done
  valid _ _ := rfl

theorem zeroWrites_fits {m size : Nat} (le : 8 * m ≤ size) (small : size < 2 ^ 64) :
    Contract.Fits size (zeroWrites m).words := by
  intro p mem
  obtain ⟨k, hk, rfl⟩ := List.mem_map.mp mem
  have := List.mem_range.mp hk
  show (UInt64.ofNat (8 * k)).toNat + 8 ≤ size
  rw [UInt64.toNat_ofNat_of_lt' (show 8 * k < 2 ^ 64 by omega)]
  omega

private theorem clear_bytes (d : ByteArray) (at_ : Nat) : ∀ m, at_ + m ≤ d.size →
    ((List.range m).foldl (fun d k => d.set! (at_ + k) 0) d).size = d.size ∧ ∀ i, i < d.size →
      byteArrayRead ((List.range m).foldl (fun d k => d.set! (at_ + k) 0) d) i =
        if at_ ≤ i ∧ i < at_ + m then 0 else byteArrayRead d i := by
  intro m
  induction m with
  | zero => exact fun _ => ⟨rfl, fun i _ => (ite_eq_right (by omega)).symm⟩
  | succ m ih =>
    intro le
    obtain ⟨size, read⟩ := ih (by omega)
    rw [List.range_succ, List.foldl_append]
    refine ⟨(size_set ..).trans size, fun i lt => ?_⟩
    refine (read_set _ _ _ _ (by
        rw [size]
        exact lt)).trans ?_
    rw [read i lt]
    by_cases here : at_ + m = i
    · rw [ite_eq_left here, ite_eq_left (by omega)]
    · rw [ite_eq_right here]
      by_cases before : at_ ≤ i ∧ i < at_ + m
      · rw [ite_eq_left before, ite_eq_left (by omega)]
      · rw [ite_eq_right before, ite_eq_right (by omega)]

private theorem clear_words (d : ByteArray) (at_ : Nat) (small : d.size < 2 ^ 64) : ∀ m, at_ + 8 * m ≤ d.size →
    ∀ i, i < d.size → byteArrayRead (put d at_ (zeroWrites m)) i =
      if at_ ≤ i ∧ i < at_ + 8 * m then 0 else byteArrayRead d i := by
  intro m
  induction m with
  | zero => exact fun _ i _ => (ite_eq_right (by omega)).symm
  | succ m ih =>
    intro le i lt
    have at_m : (UInt64.ofNat (8 * m) + UInt64.ofNat at_).toNat = at_ + 8 * m := by
      rw [UInt64.toNat_add, UInt64.toNat_ofNat_of_lt' (show 8 * m < 2 ^ 64 by omega),
        UInt64.toNat_ofNat_of_lt' (show at_ < 2 ^ 64 by omega), Nat.mod_eq_of_lt (by omega)]
      omega
    have split : put d at_ (zeroWrites (m + 1)) = store (put d at_ (zeroWrites m)) (at_ + 8 * m) 0 := by
      unfold put zeroWrites
      simp only [List.range_succ, List.map_append, applyWordsBytes_append, List.map_cons, List.map_nil,
        applyWordsBytes_cons, applyWordsBytes_nil, at_m]
    rw [split]
    by_cases here : at_ + 8 * m ≤ i ∧ i < at_ + 8 * m + 8
    · rw [read8_in _ _ _ _ ⟨here.1, here.2, by
          rw [put_size]
          omega⟩, ite_eq_left (by omega)]
      simp
    · rw [read8_out _ _ _ _ (by omega), ih (by omega) i lt]
      by_cases before : at_ ≤ i ∧ i < at_ + 8 * m
      · rw [ite_eq_left before, ite_eq_left (by omega)]
      · rw [ite_eq_right before, ite_eq_right (by omega)]

/-- The compiled code clears a record word by word, the model byte by byte. -/
theorem put_zero (d : ByteArray) (at_ size : Nat) (small : d.size < 2 ^ 64) (words : size % 8 = 0)
    (le : at_ + size ≤ d.size) :
    put d at_ (zeroWrites (size / 8)) = (List.range size).foldl (fun d k => d.set! (at_ + k) 0) d := by
  have whole : 8 * (size / 8) = size := by omega
  obtain ⟨len, read⟩ := clear_bytes d at_ size le
  refine ext_read ((put_size ..).trans len.symm) fun i lt => ?_
  rw [put_size] at lt
  rw [clear_words d at_ small _ (by omega) i lt, read i lt, whole]

/-! ## One position -/

variable {n : Nat} {len : UInt64} {la lr lm ll : Nat} {α M P L A γ σ o ρ τ φ π μ κ : Type}
  [InMemory α] [InMemory σ] [InMemory γ]
  (h : OfferCall n len la lr lm ll α M P L A γ σ o ρ τ φ π μ κ)

/-- `s'` differs from `s` in memory only, and there only in the bytes of the table's account and of the state. -/
structure TopOnly (σ : Type) [InMemory σ] (s s' : SvmState) (head run : Ptr) (size : Nat) : Prop where
  same : s' = { s with mem := s'.mem }
  mem : ∀ y : Ptr, ¬ inSpanNat head size y → ¬ inSpanNat (run + 192) (InMemory.bytes σ) y → s'.mem y = s.mem y

theorem TopOnly.refl (s : SvmState) (head run : Ptr) (size : Nat) : TopOnly σ s s head run size :=
  ⟨rfl, fun _ _ _ => rfl⟩

private theorem writeWords_same (p : Ptr) : ∀ (ws : Contract.Words) (s : SvmState),
    Contract.writeWords p s ws = { s with mem := (Contract.writeWords p s ws).mem }
  | [], _ => rfl
  | f :: rest, s => (writeWords_same p rest (s.writeU64 (p + f.1) f.2)).trans rfl

omit [InMemory α] [InMemory γ] in
theorem topOne_run (u : TopUp lr σ π τ) (maker : Bool) {t : Table n} {s : SvmState} {head run : Ptr} {d : ByteArray}
    {acc : AccountView} {key : Pubkey} (id : UInt64) (st : σ) (w : Window s head d) (inside : Inside t d)
    (shape : Shape t) (long : lr = t.size.toNat) (words : t.size.toNat % 8 = 0)
    (fits : ∀ v, Rep.Inside (u.words v) t.size.toNat)
    (room : (run + 192).toNat + InMemory.bytes σ < 2 ^ 64)
    (apart : (run + 192).toNat + InMemory.bytes σ ≤ head.toNat)
    (keyAt : readPubkey s (AccountView.keyPtr acc) = key) (state : InMemory.read s (run + 192) = st) :
    Matches (topOneRun u h maker t (head + t.first) id run acc s) (h.topOne u maker t d st id key) fun b _ s' =>
      Window s' head b.1 ∧ b.1.size = d.size ∧ InMemory.read s' (run + 192) = b.2 ∧
      TopOnly σ s s' head run d.size := by
  have found := findAt_run h w inside shape id (acc := acc) keyAt
  have fit := w.fit
  unfold topOneRun topOne
  cases which : h.find t d id key with
  | error e =>
    rw [which] at found
    exact ⟨e, s, by simp only [Bind.bind, SolanaM.bind, found]⟩
  | ok r =>
    cases r with
    | none =>
      rw [which] at found
      have no : ¬ t.count < t.count := UInt64.lt_irrefl _
      refine ⟨(), s, ?_, w, rfl, state, TopOnly.refl ..⟩
      simp only [Bind.bind, SolanaM.bind, found, no, ite_false]
      rfl
    | some j =>
      rw [which] at found
      have lt := find_lt h which
      have count := t.count.toNat_lt
      have jj : (UInt64.ofNat j).toNat = j := UInt64.toNat_ofNat_of_lt' (show j < 2 ^ 64 by omega)
      have yes : UInt64.ofNat j < t.count := UInt64.lt_iff_toNat_lt.mpr (by
          rw [jj]
          exact lt)
      have le := rec_le inside lt
      have ptr : head + t.first + UInt64.ofNat j * t.size = head + UInt64.ofNat (recAt t j) := by
        rw [record_ptr, jj]
      have start := w.toNat_at (recAt t j) (by omega)
      have row : Window s (head + UInt64.ofNat (recAt t j)) (record t d j) := w.sub (recAt t j) t.size.toNat le
      have rowSize : (record t d j).size = t.size.toNat := by
        unfold record
        rw [ByteArray.size_extract]
        omega
      have view := View.run_window u.view row (by
          rw [rowSize, long]
          exact Nat.le_refl _)
      have load : InMemory.load (run + 192) s = .ok st s := by rw [InMemory.load_eq, state]
      simp only [Bind.bind, SolanaM.bind, found, yes, ite_true, ptr, view, load, Scalar.valid, Except.bind]
      cases made : (u.compute maker st (u.view.eval (record t d j))).eval with
      | error e => exact ⟨e, s, rfl⟩
      | ok v =>
        obtain ⟨w1, out1⟩ := window_put w inside lt (u.words v) (fits v)
        have size1 := put_size d (recAt t j) (u.words v)
        have outer : ∀ y, ¬ inSpanNat head d.size y → ¬ inSpanNat (head + UInt64.ofNat (recAt t j)) t.size.toNat y := by
          intro y no yes
          unfold inSpanNat at no yes
          omega
        simp only [result, emit_run, InMemory.store_eq]
        -- `s2`: the record is written and the new state is stored
        generalize wrote : Contract.writeWords (head + UInt64.ofNat (recAt t j)) s (u.words v).words = s1 at w1 out1
        have same1 : s1 = { s with mem := s1.mem } := wrote ▸ writeWords_same ..
        generalize stored : InMemory.write s1 (run + 192) (u.next v) = s2
        have kept : ∀ y, ¬ inSpanNat (run + 192) (InMemory.bytes σ) y → s2.mem y = s1.mem y := by
          intro y no
          rw [← stored]
          exact InMemory.outside _ _ _ _ room (by
              unfold inSpanNat at no
              omega)
        have same2 : s2 = { s with mem := s2.mem } := by
          rw [← stored, InMemory.frame, same1]
        have next : InMemory.read s2 (run + 192) = u.next v := by
          rw [← stored]
          exact InMemory.read_write _ _ _ room
        have w2 : Window s2 head (put d (recAt t j) (u.words v)) := by
          refine ⟨w1.fit, Eq.trans (ext_read (by simp only [readByteArray_size]) fun i hi => ?_) w1.held⟩
          rw [readByteArray_size] at hi
          rw [byteArrayRead_readByteArray _ _ _ _ hi, byteArrayRead_readByteArray _ _ _ _ hi]
          refine kept _ fun yes => ?_
          have at_i := w1.toNat_at i (by omega)
          unfold inSpanNat at yes
          omega
        by_cases empty : u.empty v = true
        · obtain ⟨w3, out3⟩ := window_put w2 (by
              unfold Inside
              rw [size1]
              exact inside) lt
            (zeroWrites (t.size.toNat / 8)) (zeroWrites_fits (by omega) t.size.toNat_lt)
          have eighth : (t.size >>> 3).toNat = t.size.toNat / 8 := by
            rw [UInt64.toNat_shiftRight]
            exact Nat.shiftRight_eq_div_pow _ 3
          have model := put_zero (put d (recAt t j) (u.words v)) (recAt t j) t.size.toNat (by omega) words (by omega)
          have clear := zeroWords_run (head + UInt64.ofNat (recAt t j)) (t.size >>> 3) s2
          rw [eighth] at clear
          rw [model] at w3
          simp only [empty, ite_true, clear]
          refine ⟨(), _, rfl, w3, by rw [← model, put_size, size1], ?_, ?_, fun y table stack => ?_⟩
          · refine (InMemory.read_local _ _ _ room fun y _ hi => out3 y (outer y ?_)).trans next
            unfold inSpanNat
            omega
          · refine (writeWords_same ..).trans ?_
            rw [same2]
          · exact (out3 y (outer y table)).trans ((kept y stack).trans (out1 y (outer y table)))
        · simp only [empty, Bool.false_eq_true, ite_false]
          exact ⟨(), s2, rfl, w2, size1, next, same2, fun y table stack =>
            (kept y stack).trans (out1 y (outer y table))⟩

/-! ## One market -/

section
open LeanSVM.Verify.OfferCall.Rep

variable {h} {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}
  {C : Ctx n c ms sg ix pid} {room : Nat} {y : Query.Inputs (Fin n)} {base s : SvmState} {a : α} {g : γ} {d : Done σ}

theorem TopOnly.wrote {s' : SvmState} {j : Fin ms.length} {size : Nat}
    (only : TopOnly σ s s' (C.b.dataPtr j) C.run size) (is : size = (C.b.acct j).data.size) : Rep.Wrote σ C j s s' :=
  ⟨only.same, is ▸ only.mem⟩

omit [InMemory α] [InMemory σ] [InMemory γ] in
/-- The leg of market number `q`, as the loop reads it. -/
theorem legAt_run (X : Fixed h C room s) {q : Nat} (lt : q < C.x.rest.length) :
    legAt h C.run (UInt64.ofNat q) s = .ok (h.legOf C.x q) s := by
  have inside : h.reads.legFirst + q * ll + ll ≤ C.x.ix.size := by
    have := Nat.mul_le_mul_right ll (show q + 1 ≤ C.x.rest.length from lt)
    rw [Nat.add_one_mul] at this
    have := X.ixRoom
    omega
  have load : loadU64 C.run 40 s = .ok C.ixPtr s := congrArg (SvmStep.ok · s) X.ixWord
  have ptr : C.ixPtr + UInt64.ofNat h.reads.legFirst + UInt64.ofNat q * UInt64.ofNat ll =
      C.ixPtr + UInt64.ofNat (h.reads.legFirst + q * ll) := by
    rw [UInt64.ofNat_add, UInt64.ofNat_mul, UInt64.add_assoc]
  have size : (C.x.ix.extract (h.reads.legFirst + q * ll) (h.reads.legFirst + q * ll + ll)).size = ll := by
    rw [ByteArray.size_extract]
    omega
  have run := View.run_window h.reads.leg (X.ix.sub _ ll inside) (Nat.le_of_eq size.symm)
  unfold legAt
  simp only [Bind.bind, SolanaM.bind, load, ptr, ix_check h C X.static _ _ inside s]
  exact run

/-- The id that market number `q` holds. -/
theorem idAt_run (R : Rep h C room y base s a g d) (F : Fits h room) {q : Nat}
    (lt : q < C.x.rest.length) :
    loadU64 (AccountView.dataPtr (C.b.slotPtr (n + q))) h.reads.taker.accId s = .ok (h.idOf C.x.rest[q]) s := by
  have mem := List.getElem_mem lt
  have single := R.full q lt
  have kept := R.kept _ mem
  have word := (R.markets q lt single).2.word h.reads.taker.accId.toNat (by
    rw [kept.1]
    exact Nat.le_trans F.market.2.2.2 (R.sized _ mem))
  rw [UInt64.ofNat_toNat, kept.2] at word
  exact congrArg (SvmStep.ok · s) word

theorem topBody_run (u : TopUp lr σ π τ) (top : h.atEnd.topUp = some u) (F : Fits h room)
    (R : Rep h C room y base s a g d) {q : Nat} (lt : q < C.x.rest.length) :
    Matches (topBody u h (C.b.slotPtr (n + q)) (C.table h.reads.taker) (C.table h.reads.maker) C.run (UInt64.ofNat q) s)
      (h.topBoth u C.x d (C.x.rest[q], q)) fun d' _ s' => Rep h C room y base s' a g d' := by
  have single := R.full q lt
  have X := R.fixed
  have takerSize : (C.x.acct h.reads.taker.acc).data.size = (C.b.acct (C.decl h.reads.taker.acc)).data.size := by
    rw [X.static.declAcct]
  have makerSize : (C.x.acct h.reads.maker.acc).data.size = (C.b.acct (C.decl h.reads.maker.acc)).data.size := by
    rw [X.static.declAcct]
  have once : AccountView.requireNonDup (C.b.slotPtr (n + q)) h.reads.err s = .ok () s := by
    rw [X.mark q lt, single]
    rfl
  have state : (C.run + 192).toNat = C.run.toNat + 192 := X.at_ 192 (by omega)
  have stack := X.top
  have small := stack_small
  have few := F.state
  have aboveT := (PassedWalk.data_bounds (b := C.b) R.taker.1).1
  have aboveM := (PassedWalk.data_bounds (b := C.b) R.maker.1).1
  have held := (R.markets q lt single).1
  have least : h.reads.market.minSize.toNat ≤ (C.b.acct (C.passed q lt)).data.size := by
    rw [← ((X.passed q lt).2 single).2]
    exact R.sized _ (List.getElem_mem lt)
  have accChk : inputAddr (C.b.slotPtr (n + q)) (88 + h.reads.market.minSize) s = .ok (C.b.slotPtr (n + q)) s :=
    slot_check C held _ least s
  have dataChk : inputAddr (AccountView.dataPtr (C.b.slotPtr (n + q))) h.reads.market.minSize s =
      .ok (AccountView.dataPtr (C.b.slotPtr (n + q))) s :=
    data_check C held _ (by have := F.market.2.2.2; omega) least s
  unfold topBody topBoth
  simp only [Bind.bind, SolanaM.bind, accChk, once, legAt_run X lt]
  cases traded : h.traded C.x q with
  | false =>
    have no : (h.reads.size (h.legOf C.x q) != 0) = false := traded
    simp only [no, Bool.false_eq_true, Bool.not_false, ite_false, ite_true]
    exact ⟨(), s, rfl, R⟩
  | true =>
    have yes : (h.reads.size (h.legOf C.x q) != 0) = true := traded
    simp only [yes, Bool.not_true, Bool.false_eq_true, ite_false, ite_true]
    change Matches ((inputAddr (AccountView.dataPtr (C.b.slotPtr (n + q))) h.reads.market.minSize >>= _) s) _ _
    rw [CheckedDispatch.bind_ok dataChk]
    change Matches ((loadU64 (AccountView.dataPtr (C.b.slotPtr (n + q))) h.reads.taker.accId >>= _) s) _ _
    rw [CheckedDispatch.bind_ok (idAt_run R F lt)]
    have first := topOne_run h u false (t := h.reads.taker) (h.idOf C.x.rest[q]) d.state R.taker.2
      (by
          unfold OfferCall.Inside
          rw [R.sizes.1]
          exact X.static.takerRoom) F.taker.shape F.taker.size.1 F.taker.size.2
      (fun v => (F.topWords u top v).1) (by omega) (by omega) (X.keys q lt single) R.state
    refine Matches.bind first fun b _ s1 _ after => ?_
    obtain ⟨t1, st1⟩ := b
    obtain ⟨w1, size1, state1, only1⟩ := after
    have W1 := only1.wrote (R.sizes.1.trans takerSize)
    have maker1 := W1.other X few R.taker.1 (Ctx.decl_ne F.tables.1.symm) R.maker.1
      (by
          rw [R.sizes.2, makerSize]
          omega) R.maker.2
    have R1 := R.wrote (d' := { d with taker := t1, state := st1 }) F W1 (Or.inl rfl) rfl rfl state1
      ⟨R.taker.1, w1⟩ ⟨R.maker.1, maker1⟩ ⟨size1, rfl⟩
    have second := topOne_run h u true (t := h.reads.maker) (h.idOf C.x.rest[q]) st1 R1.maker.2
      (by
          unfold OfferCall.Inside
          rw [R1.sizes.2]
          exact X.static.makerRoom) F.maker.shape F.maker.size.1 F.maker.size.2
      (fun v => (F.topWords u top v).2) (by omega) (by omega) (R1.fixed.keys q lt single) R1.state
    have last : ∀ (b : ByteArray × σ) (s2 : SvmState), Window s2 (C.b.dataPtr (C.decl h.reads.maker.acc)) b.1 ∧
        b.1.size = d.maker.size ∧ InMemory.read s2 (C.run + 192) = b.2 ∧
        TopOnly σ s1 s2 (C.b.dataPtr (C.decl h.reads.maker.acc)) C.run d.maker.size →
        Rep h C room y base s2 a g { d with taker := t1, maker := b.1, state := b.2 } := by
      intro b s2 after
      obtain ⟨w2, size2, state2, only2⟩ := after
      have W2 := only2.wrote (R.sizes.2.trans makerSize)
      have taker2 := W2.other R1.fixed few R.maker.1 (Ctx.decl_ne F.tables.1) R.taker.1
        (by
            rw [size1, R.sizes.1, takerSize]
            omega) w1
      exact R1.wrote (d' := { d with taker := t1, maker := b.1, state := b.2 }) F W2 (Or.inr rfl) rfl rfl state2
        ⟨R.taker.1, taker2⟩ ⟨R.maker.1, w2⟩ ⟨rfl, size2⟩
    show Matches _ (h.topOne u true h.reads.maker d.maker st1 (h.idOf C.x.rest[q]) C.x.rest[q].key >>= _) _
    cases model : h.topOne u true h.reads.maker d.maker st1 (h.idOf C.x.rest[q]) C.x.rest[q].key with
    | error e =>
      rw [model] at second
      exact second
    | ok b =>
      rw [model] at second
      obtain ⟨r, s2, ran, after⟩ := second
      exact ⟨r, s2, ran, last b s2 after⟩

/-! ## All markets -/

theorem topLoop_run (u : TopUp lr σ π τ) (top : h.atEnd.topUp = some u) (F : Fits h room)
    (most : C.x.rest.length ≤ 16) {loop : UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → SolanaM Unit}
    (is : Loop (topBody u h) loop) :
    ∀ (m q : Nat) (s : SvmState) (d : Done σ), C.x.rest.length - q = m → q ≤ C.x.rest.length →
      Rep h C room y base s a g d →
      Matches (loop (C.b.slotPtr (n + q)) (C.table h.reads.taker) (C.table h.reads.maker) C.run (UInt64.ofNat q) s)
        (((C.x.rest.drop q).zipIdx q).foldlM (h.topBoth u C.x) d) fun d' _ s' =>
          Rep h C room y base s' a g d' := by
  intro m
  induction m with
  | zero =>
    intro q s d left le R
    have load : loadU64 C.run 16 s = .ok (UInt64.ofNat C.x.rest.length) s := congrArg (SvmStep.ok · s) R.fixed.count
    rw [is, List.drop_eq_nil_of_le (by omega)]
    refine ⟨(), s, ?_, R⟩
    by_cases full : UInt64.ofNat q ≥ 16
    · rw [ite_eq_left full]
      rfl
    · have done : UInt64.ofNat q ≥ UInt64.ofNat C.x.rest.length := by
        rw [show q = C.x.rest.length by omega]
        exact UInt64.le_refl _
      rw [ite_eq_right full]
      simp only [Bind.bind, SolanaM.bind, load, done, ite_true]
      rfl
  | succ m ih =>
    intro q s d left le R
    have lt : q < C.x.rest.length := by omega
    have at_q : (UInt64.ofNat q).toNat = q := UInt64.toNat_ofNat_of_lt' (show q < 2 ^ 64 by omega)
    have at_n : (UInt64.ofNat C.x.rest.length).toNat = C.x.rest.length :=
      UInt64.toNat_ofNat_of_lt' (show _ < 2 ^ 64 by omega)
    have load : loadU64 C.run 16 s = .ok (UInt64.ofNat C.x.rest.length) s := congrArg (SvmStep.ok · s) R.fixed.count
    have notFull : ¬ UInt64.ofNat q ≥ 16 := fun full => by
      have := UInt64.le_iff_toNat_le.mp full
      rw [at_q] at this
      change 16 ≤ q at this
      omega
    have more : ¬ UInt64.ofNat q ≥ UInt64.ofNat C.x.rest.length := fun done => by
      have := UInt64.le_iff_toNat_le.mp done
      omega
    have next : UInt64.ofNat q + 1 = UInt64.ofNat (q + 1) := UInt64.ofNat_add q 1 |>.symm
    rw [is, ite_eq_right notFull, List.drop_eq_getElem_cons lt, List.zipIdx_cons, List.foldlM_cons]
    simp only [Bind.bind, SolanaM.bind, load, more, ite_false]
    refine Matches.bind (topBody_run u top F R lt) fun d1 _ s1 _ after => ?_
    simp only [after.fixed.next q lt, next]
    exact ih (q + 1) s1 d1 (by omega) lt after

end
end LeanSVM.Verify.OfferCall
