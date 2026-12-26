import LeanSVM.Verify.OfferCallFrame
import LeanSVM.Verify.TransactionHandlerWorks

/-!
# One turn of the step loop of an `OfferCall` does what `stepOne` does (part D)
-/
set_option autoImplicit false
namespace LeanSVM.Verify.OfferCall.Rep
open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.HandlerContract LeanSVM.Verify.VerifiedHandler
open LeanSVM.Verify.DslLifecycle
open LeanSVM.Verify.PassedWalk (Window Table View)
open LeanSVM.Verify.OfferCall.OfferCall

/-! ## Memory that stays -/

/-- Bytes that no store touches are still what they were. -/
theorem window_same {s t : SvmState} {p : Ptr} {d : ByteArray} (w : Window s p d)
    (same : ∀ x, inSpanNat p d.size x → t.mem x = s.mem x) : Window t p d := by
  refine ⟨w.fit, byteArray_ext_of_read_eq (readByteArray_size ..) fun i lt => ?_⟩
  rw [readByteArray_size] at lt
  rw [byteArrayRead_readByteArray _ _ _ _ lt, ← w.byte i lt]
  have := w.toNat_at i (by omega)
  exact same _ ⟨by omega, by omega⟩

theorem window_self (s : SvmState) (p : Ptr) (n : Nat) (fit : p.toNat + n < 2 ^ 64) :
    Window s p (readByteArray s p n) :=
  ⟨by
      rw [readByteArray_size]
      exact fit, by rw [readByteArray_size]⟩

theorem word_same {s t : SvmState} {p : Ptr} (fit : p.toNat + 8 < 2 ^ 64)
    (same : ∀ x, inSpanNat p 8 x → t.mem x = s.mem x) : t.readU64 p = s.readU64 p := by
  have w := window_self s p 8 fit
  have w' := window_same (t := t) w (by
      rw [readByteArray_size]
      exact same)
  have a := w.word 0 (by
      rw [readByteArray_size]
      omega)
  have b := w'.word 0 (by
      rw [readByteArray_size]
      omega)
  rw [show p + UInt64.ofNat 0 = p from UInt64.add_zero _] at a b
  rw [a, b]

theorem pubkey_same {s t : SvmState} {p : Ptr} (fit : p.toNat + 32 < 2 ^ 64)
    (same : ∀ x, inSpanNat p 32 x → t.mem x = s.mem x) : readPubkey t p = readPubkey s p := by
  have w := window_self s p 32 fit
  have w' := window_same (t := t) w (by
      rw [readByteArray_size]
      exact same)
  have a := w.pubkey 0 (by
      rw [readByteArray_size]
      omega)
  have b := w'.pubkey 0 (by
      rw [readByteArray_size]
      omega)
  rw [show p + UInt64.ofNat 0 = p from UInt64.add_zero _] at a b
  rw [a, b]

/-- `t` is `s` but for memory, and that only at addresses in `R`. -/
structure Changes (s t : SvmState) (R : Ptr → Prop) : Prop where
  frame : t = { s with mem := t.mem }
  mem : ∀ x, ¬ R x → t.mem x = s.mem x

theorem Changes.trans {s t u : SvmState} {R : Ptr → Prop} (a : Changes s t R) (b : Changes t u R) : Changes s u R :=
  ⟨by rw [b.frame, a.frame], fun x out => (b.mem x out).trans (a.mem x out)⟩

theorem Changes.weaken {s t : SvmState} {R Q : Ptr → Prop} (a : Changes s t R) (le : ∀ x, R x → Q x) :
    Changes s t Q :=
  ⟨a.frame, fun x out => a.mem x fun r => out (le x r)⟩

theorem changes_writes (p : Ptr) (size : Nat) (small : p.toNat + size < 2 ^ 64) (fs : Contract.Words)
    (fits : Contract.Fits size fs) (s : SvmState) :
    Changes s (Contract.writeWords p s fs) (inSpanNat p size) := by
  refine ⟨?_, fun x out => DslCreateRecord.writeWords_outside small out fs s fits⟩
  clear fits
  induction fs generalizing s with
  | nil => rfl
  | cons f rest ih =>
    show Contract.writeWords p (s.writeU64 (p + f.1) f.2) rest = _
    rw [ih (s.writeU64 (p + f.1) f.2)]
    rfl

/-- Words that spare 8 bytes leave the word there. -/
theorem read_spared (fs : Contract.Words) (d : ByteArray) (at_ : Nat) (small : d.size < 2 ^ 64)
    (spared : ∀ p ∈ fs, p.1.toNat + 8 ≤ at_ ∨ at_ + 8 ≤ p.1.toNat) :
    byteArrayReadU64 (applyWordsBytes d fs) at_ = byteArrayReadU64 d at_ := by
  induction fs generalizing d with
  | nil => rfl
  | cons f rest ih =>
    rw [TypedRecord.applyWordsBytes_cons,
      ih _ (by
          rw [TypedRecord.store_size]
          exact small) (fun p m => spared p (List.mem_cons_of_mem _ m))]
    have := spared f List.mem_cons_self
    exact TypedRecord.read64_out _ _ _ _ (by omega)

theorem put_zero (d : ByteArray) (ws : LeanSVM.Writes) : put d 0 ws = applyWordsBytes d ws.words := by
  unfold put
  congr 1
  simp

variable {n : Nat} {len : UInt64} {la lr lm ll : Nat} {α M P L A γ σ o ρ τ φ π μ κ : Type}
  [InMemory α] [InMemory σ] [InMemory γ]
  (h : OfferCall n len la lr lm ll α M P L A γ σ o ρ τ φ π μ κ)
  {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}
  (C : Ctx n c ms sg ix pid)

theorem view_run {l : Nat} {α' : Type} (v : View l α') {s : SvmState} {p : Ptr} {d : ByteArray}
    (w : Window s p d) (le : l ≤ d.size) : v.run p s = .ok (v.eval d) s :=
  v.valid s p d le (Nat.le_of_lt w.fit) w.held.symm

/-! ## Where the accounts are -/

/-- The bytes of the data of the account at `j`. -/
def Data (j : Fin ms.length) (x : Ptr) : Prop := inSpanNat (C.b.dataPtr j) (C.b.acct j).data.size x

/-- Data are above the stack. -/
theorem data_high {j : Fin ms.length} (full : C.b.nonDup j = true) {x : Ptr} (at_ : Data C j x) :
    STACK_MEM_HI.toNat ≤ x.toNat :=
  Nat.le_trans (PassedWalk.data_bounds full).1 at_.1

/-- The data of two accounts do not meet, also if one of them grew. -/
theorem data_apart {j k : Fin ms.length} (ne : j ≠ k) (fj : C.b.nonDup j = true) (fk : C.b.nonDup k = true)
    {x : Ptr} (grown : inSpanNat (C.b.dataPtr j) ((C.b.acct j).data.size + ABI.maxPermittedDataIncrease.toNat) x) :
    ¬ Data C k x := by
  intro other
  have apart := C.b.disj_data ne fj fk
  have size (l : Fin ms.length) (nd : C.b.nonDup l = true) :
      (UInt64.ofNat (C.b.acct l).data.size + ABI.maxPermittedDataIncrease).toNat =
        (C.b.acct l).data.size + ABI.maxPermittedDataIncrease.toNat := by
    have lim := (C.b.slot_info nd).2.1
    rw [u64_add_toNat_noWrap, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    omega
  unfold spansDisjoint at apart
  rw [size j fj, size k fk] at apart
  unfold inSpanNat Data inSpanNat at *
  omega

/-- A write into the data of one account keeps a window on the data of another. -/
theorem window_other {s t : SvmState} {j k : Fin ms.length} (ne : j ≠ k) (fj : C.b.nonDup j = true)
    (fk : C.b.nonDup k = true) {d : ByteArray} (w : Window s (C.b.dataPtr k) d)
    (size : d.size ≤ (C.b.acct k).data.size + ABI.maxPermittedDataIncrease.toNat)
    (only : ∀ x, ¬ Data C j x → t.mem x = s.mem x) : Window t (C.b.dataPtr k) d :=
  window_same w fun x hx => only x (data_apart C ne.symm fk fj ⟨hx.1, by
      have := hx.2
      omega⟩)

/-- The record of an account before its data is in no account's data. -/
theorem header_clear {j : Fin ms.length} (full : C.b.nonDup j = true) {x : Ptr}
    (at_ : inSpanNat (C.b.slotPtr j) 88 x) :
    STACK_MEM_HI.toNat ≤ x.toNat ∧ ¬ PassedWalk.DataRegion C.b x := by
  refine ⟨?_, PassedWalk.header_apart full x at_.1 at_.2⟩
  have := (C.b.slot_info full).1
  have : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  have := at_.1
  omega

theorem key_span {j : Fin ms.length} (full : C.b.nonDup j = true) :
    (AccountView.keyPtr (C.b.slotPtr j)).toNat + 32 < 2 ^ 64 ∧
      ∀ x, inSpanNat (AccountView.keyPtr (C.b.slotPtr j)) 32 x → inSpanNat (C.b.slotPtr j) 88 x := by
  have lim := (C.b.slot_info full).2.1
  have at_ : (AccountView.keyPtr (C.b.slotPtr j)).toNat = (C.b.slotPtr j).toNat + 8 := by
    refine u64_add_toNat_noWrap ?_
    change (C.b.slotPtr j.val).toNat + 8 < 2 ^ 64
    omega
  change (C.b.slotPtr j.val).toNat + 88 + (C.b.acct j).data.size + ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 at lim
  refine ⟨by
      rw [at_]
      change (C.b.slotPtr j.val).toNat + 8 + 32 < 2 ^ 64
      omega, fun x hx => ?_⟩
  unfold inSpanNat at hx ⊢
  omega

/-! ## One turn -/

/-- D for one market. The hypotheses after `rep` are what `Fixed` and `Rep` still lack. -/
theorem stepBody_turn (room i : Nat) (work : Ptr → Ptr → Ptr → Ptr → Ptr → Ptr → Ptr → SolanaM Unit)
    (y : Query.Inputs (Fin n)) (base s : SvmState) (a : α) (g : γ) (d : Done σ) (lt : i < C.x.rest.length)
    (fits : Fits h room) (works : Works h room work)
    (answersSize : h.asks.answerFirst + maxOffers * la ≤ (y.acct h.asks.answers).data.size)
    (fresh : C.x.rest[i].key ∉ d.markets.map Prod.fst) (count : h.traded C.x i → d.used < maxOffers)
    (rep : Rep h C room y base s a g d) :
    Matches (stepBody h work (C.b.slotPtr (n + i)) (C.table h.reads.taker) (C.table h.reads.maker) C.run
        (UInt64.ofNat i) s) (h.stepOne C.x y g d (C.x.rest[i], i))
      fun d' _ s' => Rep h C room y base s' a g d' ∧ ∀ j, j < h.reads.backRefs.length →
        s'.readU64 (C.run + UInt64.ofNat (64 + 8 * j)) = s.readU64 (C.run + UInt64.ofNat (64 + 8 * j)) := by
  have fixed := rep.fixed
  have full := rep.full
  have nodup := rep.nodup
  obtain ⟨-, -, declFull, declAcct, takerRoom0, makerRoom0, ixClear, pidClear, pidFit, -, -, -⟩ := fixed.static
  have refIs : ∀ j (lt : j < h.reads.backRefs.length),
      (s.readU64 (C.run + UInt64.ofNat (64 + 8 * j))).toNat + 32 < 2 ^ 64 ∧
        ∀ x, inSpanNat (s.readU64 (C.run + UInt64.ofNat (64 + 8 * j))) 32 x →
          STACK_MEM_HI.toNat ≤ x.toNat ∧ ¬ PassedWalk.DataRegion C.b x := by
    intro j jlt
    rw [fixed.pointers j jlt]
    obtain ⟨fit, inside⟩ := key_span C (declFull h.reads.backRefs[j].2)
    exact ⟨fit, fun x hx => header_clear C (declFull _) (inside x hx)⟩
  have refFit := fun j jlt => (refIs j jlt).1
  have refClear := fun j jlt => (refIs j jlt).2
  have takerSize : (C.x.acct h.reads.taker.acc).data.size = (C.b.acct (C.decl h.reads.taker.acc)).data.size := by
    rw [declAcct]
  have makerSize : (C.x.acct h.reads.maker.acc).data.size = (C.b.acct (C.decl h.reads.maker.acc)).data.size := by
    rw [declAcct]
  have takerRoom : OfferCall.Inside h.reads.taker d.taker := by
    unfold OfferCall.Inside at takerRoom0 ⊢
    rw [rep.sizes.1]
    exact takerRoom0
  have makerRoom : OfferCall.Inside h.reads.maker d.maker := by
    unfold OfferCall.Inside at makerRoom0 ⊢
    rw [rep.sizes.2]
    exact makerRoom0
  have quoterFull := declFull h.asks.answers
  have quoterSize := rep.answerGrown
  have dup := full i lt
  -- the accounts of this turn
  obtain ⟨keyEq, more⟩ := fixed.passed i lt
  obtain ⟨mFull, mAcct⟩ := more dup
  have mData := rep.markets i lt dup
  have fresh' : marketNow d C.x.rest[i] = C.x.rest[i].acct.data := by
    unfold marketNow
    rw [List.lookup_eq_none_iff.mpr fun p hp => by
      simp only [bne_iff_ne, ne_eq]
      exact fun eq => fresh (List.mem_map.mpr ⟨p, hp, eq.symm⟩)]
    rfl
  rw [fresh'] at mData
  have marked : AccountView.requireNonDup (C.b.slotPtr (n + i)) h.reads.err s = .ok () s := by
    rw [fixed.mark i lt, dup]
    rfl
  have ixLoad : loadU64 C.run 40 s = .ok C.ixPtr s := by
    rw [(TxForward.fwd_loadU64 _ _ s).run]
    exact congrArg (fun v => SvmStep.ok v s) fixed.ixWord
  -- the leg
  have ixEnd : h.reads.legFirst + i * ll + ll ≤ C.x.ix.size := by
    have := fixed.ixRoom
    have := Nat.mul_le_mul_right ll (show i + 1 ≤ C.x.rest.length from lt)
    rw [Nat.add_one_mul] at this
    omega
  have legPtr : C.ixPtr + UInt64.ofNat h.reads.legFirst + UInt64.ofNat i * UInt64.ofNat ll =
      C.ixPtr + UInt64.ofNat (h.reads.legFirst + i * ll) := by
    rw [UInt64.ofNat_add h.reads.legFirst, UInt64.ofNat_mul, UInt64.add_assoc]
  have legRun : legAt h C.run (UInt64.ofNat i) s = .ok (h.legOf C.x i) s := by
    unfold legAt
    rw [CheckedDispatch.bind_ok ixLoad, legPtr, CheckedDispatch.bind_ok (ix_check h C fixed.static _ _ ixEnd s)]
    exact view_run h.reads.leg (fixed.ix.sub _ _ ixEnd) (Nat.le_of_eq (by
        rw [ByteArray.size_extract]
        omega))
  have held := (more dup).1
  have least : h.reads.market.minSize.toNat ≤ (C.b.acct (C.passed i lt)).data.size := by
    rw [← (more dup).2]
    exact rep.sized _ (List.getElem_mem lt)
  have accChk : inputAddr (C.b.slotPtr (n + i)) (88 + h.reads.market.minSize) s = .ok (C.b.slotPtr (n + i)) s :=
    slot_check C held _ least s
  have dataChk : inputAddr (AccountView.dataPtr (C.b.slotPtr (n + i))) h.reads.market.minSize s =
      .ok (AccountView.dataPtr (C.b.slotPtr (n + i))) s :=
    data_check C held _ (by have := fits.market.2.2.2; omega) least s
  unfold stepBody
  rw [CheckedDispatch.bind_ok accChk, CheckedDispatch.bind_ok marked, CheckedDispatch.bind_ok legRun]
  unfold OfferCall.stepOne
  by_cases traded : h.traded C.x i = true
  case neg =>
    have size : (h.reads.size (h.legOf C.x i) != 0) = false := by
      simpa [OfferCall.traded] using traded
    simp only [size, traded, Bool.not_false, Bool.false_eq_true, ↓reduceIte]
    exact ⟨(), s, rfl, rep, fun _ _ => rfl⟩
  have size : (h.reads.size (h.legOf C.x i) != 0) = true := traded
  have few := count traded
  simp only [size, traded, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  -- what was read so far
  have usedLoad : loadU64 C.run 32 s = .ok (UInt64.ofNat d.used) s := by
    rw [(TxForward.fwd_loadU64 _ _ s).run]
    exact congrArg (fun v => SvmStep.ok v s) rep.used
  have usedLess : decide (UInt64.ofNat d.used < UInt64.ofNat maxOffers) = true := by
    have eight : maxOffers = 8 := rfl
    refine decide_eq_true (UInt64.lt_iff_toNat_lt.mpr ?_)
    rw [UInt64.toNat_ofNat_of_lt' (show d.used < 2 ^ 64 by omega), eight]
    change d.used < 8
    omega
  have ansLoad : loadU64 C.run 8 s = .ok (C.b.dataPtr (C.decl h.asks.answers)) s := by
    rw [(TxForward.fwd_loadU64 _ _ s).run]
    exact congrArg (fun v => SvmStep.ok v s) fixed.answers
  have ansEnd : h.asks.answerFirst + d.used * la + la ≤ (y.acct h.asks.answers).data.size := by
    have eight : maxOffers = 8 := rfl
    have := Nat.mul_le_mul_right la (show d.used + 1 ≤ maxOffers by omega)
    rw [Nat.add_one_mul] at this
    omega
  have ansPtr : C.b.dataPtr (C.decl h.asks.answers) + UInt64.ofNat h.asks.answerFirst +
      UInt64.ofNat d.used * UInt64.ofNat la =
      C.b.dataPtr (C.decl h.asks.answers) + UInt64.ofNat (h.asks.answerFirst + d.used * la) := by
    rw [UInt64.ofNat_add h.asks.answerFirst, UInt64.ofNat_mul, UInt64.add_assoc]
  have marketSize := rep.sized _ (List.getElem_mem lt)
  obtain ⟨-, -, lmLe, idLe⟩ := fits.market
  have idLoad : loadU64 (AccountView.dataPtr (C.b.slotPtr (n + i))) h.reads.taker.accId s =
      .ok (h.idOf C.x.rest[i]) s := by
    have word := mData.2.word h.reads.taker.accId.toNat (by omega)
    rw [UInt64.ofNat_toNat] at word
    rw [(TxForward.fwd_loadU64 _ _ s).run]
    exact congrArg (fun v => SvmStep.ok v s) word
  -- the three accounts written
  have tFull := rep.taker.1
  have mkFull : C.b.nonDup (C.passed i lt) = true := mFull
  have mFull' := rep.maker.1
  have hTM : C.decl h.reads.taker.acc ≠ C.decl h.reads.maker.acc := fun eq =>
    fits.tables.1 (Fin.ext (by
        have := congrArg Fin.val eq
        exact this))
  have declNe : ∀ a : Fin n, C.decl a ≠ C.passed i lt := fun a eq => by
    have v : a.val = n + i := congrArg Fin.val eq
    have := a.isLt
    omega
  have dtSize : d.taker.size = (C.b.acct (C.decl h.reads.taker.acc)).data.size := rep.sizes.1.trans takerSize
  have dmSize : d.maker.size = (C.b.acct (C.decl h.reads.maker.acc)).data.size := rep.sizes.2.trans makerSize
  have mSize : C.x.rest[i].acct.data.size = (C.b.acct (C.passed i lt)).data.size := by rw [mAcct]
  obtain ⟨keyFit, keyIn⟩ := key_span C mkFull
  have keyAt : readPubkey s (AccountView.keyPtr (C.b.slotPtr (n + i))) = C.x.rest[i].key := fixed.keys i lt dup
  have keyApart : ∀ (j : Fin ms.length) (dd : ByteArray), C.b.nonDup j = true → dd.size = (C.b.acct j).data.size →
      ∀ x, inSpanNat (AccountView.keyPtr (C.b.slotPtr (n + i))) 32 x →
        ¬ inSpanNat (C.b.dataPtr j) dd.size x := fun j dd full size x hx inside => by
    rw [size] at inside
    exact (header_clear C mkFull (keyIn x hx)).2 ⟨j, full, inside⟩
  have ansChk : inputAddr (C.b.dataPtr (C.decl h.asks.answers) + UInt64.ofNat (h.asks.answerFirst + d.used * la))
      (UInt64.ofNat la + 1) s =
      .ok (C.b.dataPtr (C.decl h.asks.answers) + UInt64.ofNat (h.asks.answerFirst + d.used * la)) s :=
    part_check C quoterFull _ _ (by omega) s
  rw [CheckedDispatch.bind_ok dataChk, CheckedDispatch.bind_ok usedLoad,
    CheckedDispatch.bind_ok (TxForward.fwd_require _ _ s usedLess).run,
    CheckedDispatch.bind_ok ansLoad, ansPtr, CheckedDispatch.bind_ok ansChk, CheckedDispatch.bind_ok idLoad]
  -- the taker's record
  have placedT := placeAt_run h rep.taker.2 takerRoom fits.taker.shape (h.idOf C.x.rest[i]) keyAt keyFit
    (keyApart _ _ tFull dtSize)
  cases hT : h.place h.reads.taker d.taker (h.idOf C.x.rest[i]) C.x.rest[i].key with
  | error e =>
    rw [hT] at placedT
    refine ⟨e, s, ?_⟩
    simp only [Ctx.table, Bind.bind, SolanaM.bind, placedT]
  | ok placed =>
  obtain ⟨j, t1⟩ := placed
  rw [hT] at placedT
  obtain ⟨jLt, s1, run1, win1, frame1, out1⟩ := placedT
  have t1Size : t1.size = d.taker.size :=
    (place_ok h takerRoom fits.taker.shape (by
        have := rep.taker.2.fit
        omega) hT).2.1
  have c1 : Changes s s1 (Data C (C.decl h.reads.taker.acc)) := by
    refine ⟨frame1, fun x out => out1 x fun inside => out ?_⟩
    have le := rec_le takerRoom jLt
    have at_ := rep.taker.2.toNat_at (recAt h.reads.taker j) (by omega)
    unfold inSpanNat at inside
    exact ⟨by omega, by omega⟩
  -- the maker's record
  have maker1 : Window s1 (C.b.dataPtr (C.decl h.reads.maker.acc)) d.maker :=
    window_other C hTM tFull mFull' rep.maker.2 (by omega) c1.mem
  have headerStays : ∀ {t : SvmState}, (∀ x, STACK_MEM_HI.toNat ≤ x.toNat → ¬ PassedWalk.DataRegion C.b x →
      t.mem x = s.mem x) → ∀ p (lt : p < C.x.rest.length),
      readPubkey t (AccountView.keyPtr (C.b.slotPtr (n + p))) = C.x.rest[p].key := by
    intro t same p plt
    have pFull := ((fixed.passed p plt).2 (full p plt)).1
    obtain ⟨fit, inside⟩ := key_span C pFull
    refine (pubkey_same (s := s) (t := t) fit fun x hx => ?_).trans (fixed.keys p plt (full p plt))
    obtain ⟨high, outside⟩ := header_clear C pFull (inside x hx)
    exact same x high outside
  have inData : ∀ (j : Fin ms.length), C.b.nonDup j = true → ∀ x, Data C j x → PassedWalk.DataRegion C.b x :=
    fun j full x hx => ⟨j, full, hx⟩
  have keyAt1 : readPubkey s1 (AccountView.keyPtr (C.b.slotPtr (n + i))) = C.x.rest[i].key :=
    headerStays (t := s1) (fun x _ outside => c1.mem x fun hx => outside (inData _ tFull x hx)) i lt
  have placedM := placeAt_run h maker1 makerRoom fits.maker.shape (h.idOf C.x.rest[i]) keyAt1 keyFit
    (keyApart _ _ mFull' dmSize)
  cases hM : h.place h.reads.maker d.maker (h.idOf C.x.rest[i]) C.x.rest[i].key with
  | error e =>
    rw [hM] at placedM
    refine ⟨e, s1, ?_⟩
    rw [show C.table h.reads.taker = C.b.dataPtr (C.decl h.reads.taker.acc) + h.reads.taker.first from rfl,
      CheckedDispatch.bind_ok run1]
    simp only [Ctx.table, Bind.bind, SolanaM.bind, placedM]
  | ok placed =>
  obtain ⟨k, t2⟩ := placed
  rw [hM] at placedM
  obtain ⟨kLt, s2, run2, win2, frame2, out2⟩ := placedM
  have t2Size : t2.size = d.maker.size :=
    (place_ok h makerRoom fits.maker.shape (by
        have := rep.maker.2.fit
        omega) hM).2.1
  have c2 : Changes s1 s2 (Data C (C.decl h.reads.maker.acc)) := by
    refine ⟨frame2, fun x out => out2 x fun inside => out ?_⟩
    have le := rec_le makerRoom kLt
    have at_ := rep.maker.2.toNat_at (recAt h.reads.maker k) (by omega)
    unfold inSpanNat at inside
    exact ⟨by omega, by omega⟩
  rw [show C.table h.reads.taker = C.b.dataPtr (C.decl h.reads.taker.acc) + h.reads.taker.first from rfl,
    CheckedDispatch.bind_ok run1,
    show C.table h.reads.maker = C.b.dataPtr (C.decl h.reads.maker.acc) + h.reads.maker.first from rfl,
    CheckedDispatch.bind_ok run2]
  -- the views and what is carried
  have market2 : Window s2 (C.b.dataPtr (C.passed i lt)) C.x.rest[i].acct.data :=
    window_other C (declNe _) mFull' mkFull
      (window_other C (declNe _) tFull mkFull mData.2 (by omega) c1.mem) (by omega) c2.mem
  have winT2 : Window s2 (C.b.dataPtr (C.decl h.reads.taker.acc)) t1 :=
    window_other C hTM.symm mFull' tFull win1 (by omega) c2.mem
  have takerIn : OfferCall.Inside h.reads.taker t1 := by
      unfold OfferCall.Inside at takerRoom ⊢
      omega
  have makerIn : OfferCall.Inside h.reads.maker t2 := by
      unfold OfferCall.Inside at makerRoom ⊢
      omega
  have recT := rec_le takerIn jLt
  have recM := rec_le makerIn kLt
  have rowRun := view_run h.perAnswer.row market2 (by omega)
  have pRun : h.perAnswer.position.run (C.b.dataPtr (C.decl h.reads.taker.acc)
        + UInt64.ofNat (recAt h.reads.taker j)) s2 =
      .ok (h.perAnswer.position.eval (record h.reads.taker t1 j)) s2 :=
    view_run h.perAnswer.position (winT2.sub (recAt h.reads.taker j) h.reads.taker.size.toNat recT)
      (by
          unfold record
          rw [ByteArray.size_extract]
          have := fits.taker.size.1
          omega)
  have qRun : h.perAnswer.position.run (C.b.dataPtr (C.decl h.reads.maker.acc)
        + UInt64.ofNat (recAt h.reads.maker k)) s2 =
      .ok (h.perAnswer.position.eval (record h.reads.maker t2 k)) s2 :=
    view_run h.perAnswer.position (win2.sub (recAt h.reads.maker k) h.reads.maker.size.toNat recM)
      (by
          unfold record
          rw [ByteArray.size_extract]
          have := fits.maker.size.1
          omega)
  -- the stack
  have onStack := fixed.onStack
  have low : STACK_MEM_HI.toNat < 2 ^ 63 := by decide
  have roomy : zeroAt h + lr ≤ stackSize h := by
      unfold stackSize
      omega
  have deep : 384 ≤ zeroAt h := by
      unfold zeroAt
      omega
  have at_ : ∀ off : Nat, off ≤ stackSize h + room → (C.run + UInt64.ofNat off).toNat = C.run.toNat + off :=
    fun off le => u64_add_ofNat_toNat_noWrap (by omega)
  have o192 : (C.run + 192).toNat = C.run.toNat + 192 := at_ 192 (by omega)
  have o288 : (C.run + 288).toNat = C.run.toNat + 288 := at_ 288 (by omega)
  have o96 : (C.run + 96).toNat = C.run.toNat + 96 := at_ 96 (by omega)
  have stack2 : ∀ x : Ptr, x.toNat < STACK_MEM_HI.toNat → s2.mem x = s.mem x := fun x below =>
    (c2.mem x fun hx => by
        have := data_high C mFull' hx
        omega).trans
      (c1.mem x fun hx => by
          have := data_high C tFull hx
          omega)
  have gLoad : InMemory.load (α := γ) (C.run + 288) s2 = .ok g s2 := by
    rw [InMemory.load_eq, ← rep.answer]
    have := fits.answer
    refine congrArg (fun v => SvmStep.ok v s2) (InMemory.read_local _ _ _ (by omega) fun x lo hi => ?_)
    exact stack2 x (by omega)
  have stLoad : InMemory.load (α := σ) (C.run + 192) s2 = .ok d.state s2 := by
    rw [InMemory.load_eq, ← rep.state]
    have := fits.state
    refine congrArg (fun v => SvmStep.ok v s2) (InMemory.read_local _ _ _ (by omega) fun x lo hi => ?_)
    exact stack2 x (by omega)
  have ixLoad2 : loadU64 C.run 40 s2 = .ok C.ixPtr s2 := by
    rw [(TxForward.fwd_loadU64 _ _ s2).run]
    refine congrArg (fun v => SvmStep.ok v s2) ?_
    refine (word_same (s := s) (t := s2) (by
        rw [show (C.run + 40).toNat = C.run.toNat + 40 from at_ 40 (by omega)]
        omega) fun x hx => stack2 x ?_).trans fixed.ixWord
    unfold inSpanNat at hx
    rw [show (C.run + 40).toNat = C.run.toNat + 40 from at_ 40 (by omega)] at hx
    omega
  have ixAt : Window s2 C.ixPtr C.x.ix := window_same fixed.ix fun x hx =>
    (c2.mem x fun hw => (ixClear x hx).2 (inData _ mFull' x hw)).trans
      (c1.mem x fun hw => (ixClear x hx).2 (inData _ tFull x hw))
  have legRun2 : h.reads.leg.run (C.ixPtr + UInt64.ofNat (h.reads.legFirst + i * ll)) s2 =
      .ok (h.legOf C.x i) s2 :=
    view_run h.reads.leg (ixAt.sub _ _ ixEnd) (Nat.le_of_eq (by
        rw [ByteArray.size_extract]
        omega))
  have records2 : 0 < la → Window s2 (C.b.dataPtr (C.decl h.asks.answers)) (y.acct h.asks.answers).data := by
    intro some
    refine window_same (rep.records some) fun x hx => ?_
    have grown : inSpanNat (C.b.dataPtr (C.decl h.asks.answers))
        ((C.b.acct (C.decl h.asks.answers)).data.size + ABI.maxPermittedDataIncrease.toNat) x :=
      ⟨hx.1, by
          have := hx.2
          omega⟩
    have qT : C.decl h.asks.answers ≠ C.decl h.reads.taker.acc := fun eq =>
      (fits.tables.2 some).1 (Fin.ext (by
          have v := congrArg Fin.val eq
          exact v.symm))
    have qM : C.decl h.asks.answers ≠ C.decl h.reads.maker.acc := fun eq =>
      (fits.tables.2 some).2 (Fin.ext (by
          have v := congrArg Fin.val eq
          exact v.symm))
    exact (c2.mem x (data_apart C qM quoterFull mFull' grown)).trans
      (c1.mem x (data_apart C qT quoterFull tFull grown))
  have answerFit : (C.b.dataPtr (C.decl h.asks.answers)).toNat + (y.acct h.asks.answers).data.size < 2 ^ 64 := by
    have info := C.b.slot_info quoterFull
    have := info.1
    have limit := info.2.1
    have dataAt : (C.b.dataPtr (C.decl h.asks.answers)).toNat =
        (C.b.slotPtr (C.decl h.asks.answers).val).toNat + 88 := dataPtr_toNat_of_lt (by omega)
    have grow : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
    omega
  have record2 : Window s2 (C.b.dataPtr (C.decl h.asks.answers) + UInt64.ofNat (h.asks.answerFirst + d.used * la))
      ((y.acct h.asks.answers).data.extract (h.asks.answerFirst + d.used * la)
        (h.asks.answerFirst + d.used * la + la)) := by
    rcases Nat.eq_zero_or_pos la with rfl | some
    · rw [Nat.add_zero, ByteArray.extract_same]
      exact ⟨UInt64.toNat_lt _, rfl⟩
    · exact (records2 some).sub _ _ ansEnd
  have ansRun := view_run h.asks.record record2
    (Nat.le_of_eq (by
        rw [ByteArray.size_extract]
        omega))
  rw [show AccountView.dataPtr (C.b.slotPtr (n + i)) = C.b.dataPtr (C.passed i lt) from rfl,
    CheckedDispatch.bind_ok ixLoad2, legPtr, CheckedDispatch.bind_ok (ix_check h C fixed.static _ _ ixEnd s2)]
  have above : ∀ (j : Fin ms.length), C.b.nonDup j = true → ∀ (off l : Nat),
      off + l ≤ (C.b.acct j).data.size → (C.b.dataPtr j).toNat + (C.b.acct j).data.size < 2 ^ 64 →
      Above (C.b.dataPtr j + UInt64.ofNat off) l := by
    intro j full off l le fit
    have low := (PassedWalk.data_bounds (b := C.b) full).1
    have high : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
    have at' : (C.b.dataPtr j + UInt64.ofNat off).toNat = (C.b.dataPtr j).toNat + off :=
      u64_add_ofNat_toNat_noWrap (by omega)
    exact ⟨by omega, by omega⟩
  have aboveData : Above (C.b.dataPtr (C.passed i lt)) h.reads.market.minSize.toNat := by
    have zero : C.b.dataPtr (C.passed i lt) + UInt64.ofNat 0 = C.b.dataPtr (C.passed i lt) := UInt64.add_zero _
    rw [← zero]
    refine above _ mkFull 0 _ (by
        have := market2.fit
        omega) (by
        have := market2.fit
        omega)
  have aboveT : Above (C.b.dataPtr (C.decl h.reads.taker.acc) + UInt64.ofNat (recAt h.reads.taker j)) lr := by
    have := fits.taker.size.1
    have := winT2.fit
    exact above _ tFull _ _ (by omega) (by omega)
  have aboveM : Above (C.b.dataPtr (C.decl h.reads.maker.acc) + UInt64.ofNat (recAt h.reads.maker k)) lr := by
    have := fits.maker.size.1
    have := win2.fit
    exact above _ mFull' _ _ (by omega) (by omega)
  have aboveLeg : Above (C.ixPtr + UInt64.ofNat (h.reads.legFirst + i * ll)) ll := by
    have high := fixed.static.ixHigh
    have fit := fixed.static.ixFit
    have at' : (C.ixPtr + UInt64.ofNat (h.reads.legFirst + i * ll)).toNat =
        C.ixPtr.toNat + (h.reads.legFirst + i * ll) := u64_add_ofNat_toNat_noWrap (by omega)
    exact ⟨by omega, by omega⟩
  have aboveAnswer : Above (C.b.dataPtr (C.decl h.asks.answers) +
      UInt64.ofNat (h.asks.answerFirst + d.used * la)) la := by
    have low := (PassedWalk.data_bounds (b := C.b) quoterFull).1
    have high : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
    have at' : (C.b.dataPtr (C.decl h.asks.answers) + UInt64.ofNat (h.asks.answerFirst + d.used * la)).toNat =
        (C.b.dataPtr (C.decl h.asks.answers)).toNat + (h.asks.answerFirst + d.used * la) :=
      u64_add_ofNat_toNat_noWrap (by omega)
    exact ⟨by omega, by omega⟩
  have bufAt := at_ (stackSize h) (by omega)
  have worked := works C.run (C.ixPtr + UInt64.ofNat (h.reads.legFirst + i * ll))
    (C.b.dataPtr (C.decl h.asks.answers) + UInt64.ofNat (h.asks.answerFirst + d.used * la))
    (C.b.dataPtr (C.passed i lt))
    (C.b.dataPtr (C.decl h.reads.taker.acc) + UInt64.ofNat (recAt h.reads.taker j))
    (C.b.dataPtr (C.decl h.reads.maker.acc) + UInt64.ofNat (recAt h.reads.maker k))
    s2 d.state g (h.legOf C.x i)
    (h.asks.record.eval ((y.acct h.asks.answers).data.extract (h.asks.answerFirst + d.used * la)
      (h.asks.answerFirst + d.used * la + la)))
    (h.perAnswer.row.eval C.x.rest[i].acct.data)
    (h.perAnswer.position.eval (record h.reads.taker t1 j)) (h.perAnswer.position.eval (record h.reads.maker t2 k))
    (by omega) aboveLeg aboveAnswer aboveData aboveT aboveM legRun2 ansRun rowRun pRun qRun gLoad stLoad
  dsimp only at worked
  change Matches _ ((h.perAnswer.step d.state g (h.legOf C.x i)
    (h.asks.record.eval ((y.acct h.asks.answers).data.extract (h.asks.answerFirst + d.used * la)
      (h.asks.answerFirst + d.used * la + la)))
    (h.perAnswer.row.eval C.x.rest[i].acct.data)
    (h.perAnswer.position.eval (record h.reads.taker t1 j))
    (h.perAnswer.position.eval (record h.reads.maker t2 k))).eval >>= fun v => Except.ok
      ({ taker := put t1 (recAt h.reads.taker j) (h.perAnswer.takerWords v)
         maker := put t2 (recAt h.reads.maker k) (h.perAnswer.makerWords v)
         markets := d.markets ++ [(C.x.rest[i].key, put C.x.rest[i].acct.data 0 (h.perAnswer.marketWords v))]
         used := d.used + 1, state := h.perAnswer.next v } : Done σ)) _
  cases made : (h.perAnswer.step d.state g (h.legOf C.x i)
      (h.asks.record.eval ((y.acct h.asks.answers).data.extract (h.asks.answerFirst + d.used * la)
        (h.asks.answerFirst + d.used * la + la)))
      (h.perAnswer.row.eval C.x.rest[i].acct.data)
      (h.perAnswer.position.eval (record h.reads.taker t1 j))
      (h.perAnswer.position.eval (record h.reads.maker t2 k))).eval with
  | error e =>
    rw [made] at worked
    obtain ⟨code, s3, run3⟩ := worked
    exact ⟨code, s3, by simp only [Bind.bind, SolanaM.bind, run3]⟩
  | ok v =>
  rw [made] at worked
  obtain ⟨u, s', run3, s3, frame3, out3, after⟩ := worked
  rw [CheckedDispatch.bind_ok run3]
  have c3 : Changes s2 s3 (fun x => C.run.toNat + stackSize h ≤ x.toNat ∧ x.toNat < C.run.toNat + stackSize h + room) :=
    ⟨frame3, fun x out => out3 x (by omega)⟩
  -- the market
  have mFits : Contract.Fits C.x.rest[i].acct.data.size (h.perAnswer.marketWords v).words := fun f m => by
    have := (fits.marketWords v).1 f m
    omega
  have mBounds := PassedWalk.data_bounds (b := C.b) mkFull
  let s4 := Contract.writeWords (C.b.dataPtr (C.passed i lt)) s3 (h.perAnswer.marketWords v).words
  have c4 : Changes s3 s4 (Data C (C.passed i lt)) :=
    changes_writes _ _ mBounds.2 _ (mSize ▸ mFits) s3
  have market3 : Window s3 (C.b.dataPtr (C.passed i lt)) C.x.rest[i].acct.data :=
    window_same market2 fun x hx => c3.mem x fun hw => by
      have := mBounds.1
      have := hx.1
      omega
  have market4 : Window s4 (C.b.dataPtr (C.passed i lt))
      (put C.x.rest[i].acct.data 0 (h.perAnswer.marketWords v)) := by
    have fit := market3.fit
    refine ⟨by
        rw [put_size]
        exact fit, ?_⟩
    rw [put_size, put_zero]
    exact DslCreateRecord.writeWords_read _ s3 _ fit mFits market3.held
  -- the taker's record
  have winT4 : Window s4 (C.b.dataPtr (C.decl h.reads.taker.acc)) t1 := by
    refine window_other C (declNe _).symm mkFull tFull (window_same winT2 fun x hx => c3.mem x fun hw => ?_)
      (by omega) c4.mem
    have := (PassedWalk.data_bounds (b := C.b) tFull).1
    have := hx.1
    omega
  obtain ⟨winT5, outT⟩ := window_put winT4 takerIn jLt (h.perAnswer.takerWords v) (fits.takerWords v)
  let s5 := Contract.writeWords (C.b.dataPtr (C.decl h.reads.taker.acc) + UInt64.ofNat (recAt h.reads.taker j)) s4
    (h.perAnswer.takerWords v).words
  have c5 : Changes s4 s5 (Data C (C.decl h.reads.taker.acc)) := by
    have start := winT4.toNat_at (recAt h.reads.taker j) (by omega)
    have := winT4.fit
    refine (changes_writes _ _ (by omega) _ (fits.takerWords v) s4).weaken fun x hx => ?_
    unfold inSpanNat at hx
    exact ⟨by omega, by omega⟩
  -- the maker's record
  have winM5 : Window s5 (C.b.dataPtr (C.decl h.reads.maker.acc)) t2 := by
    refine window_other C hTM tFull mFull' (window_other C (declNe _).symm mkFull mFull'
      (window_same win2 fun x hx => c3.mem x fun hw => ?_) (by omega) c4.mem) (by omega) c5.mem
    have := (PassedWalk.data_bounds (b := C.b) mFull').1
    have := hx.1
    omega
  obtain ⟨winM6, outM⟩ := window_put winM5 makerIn kLt (h.perAnswer.makerWords v) (fits.makerWords v)
  let s6 := Contract.writeWords (C.b.dataPtr (C.decl h.reads.maker.acc) + UInt64.ofNat (recAt h.reads.maker k)) s5
    (h.perAnswer.makerWords v).words
  have c6 : Changes s5 s6 (Data C (C.decl h.reads.maker.acc)) := by
    have start := winM5.toNat_at (recAt h.reads.maker k) (by omega)
    have := winM5.fit
    refine (changes_writes _ _ (by omega) _ (fits.makerWords v) s5).weaken fun x hx => ?_
    unfold inSpanNat at hx
    exact ⟨by omega, by omega⟩
  -- the frame
  let s7 := InMemory.write s6 (C.run + 192) (h.perAnswer.next v)
  have stateBytes := fits.state
  have c7 : Changes s6 s7 (fun x => C.run.toNat + 192 ≤ x.toNat ∧ x.toNat < C.run.toNat + 288) :=
    ⟨InMemory.frame _ _ _, fun x out => InMemory.outside _ _ _ x (by omega) (by omega)⟩
  let s8 := s7.writeU64 (C.run + 32) (UInt64.ofNat d.used + 1)
  have o32 : (C.run + 32).toNat = C.run.toNat + 32 := at_ 32 (by omega)
  have c8 : Changes s7 s8 (fun x => C.run.toNat + 32 ≤ x.toNat ∧ x.toNat < C.run.toNat + 40) := by
    refine ⟨rfl, fun x out => ?_⟩
    have := word_outside s7 (C.run + 32) x 8 0 (by omega) (by omega) (UInt64.ofNat d.used + 1)
      (fun inside => out (by
          unfold inSpanNat at inside
          omega))
    rwa [show C.run + 32 + UInt64.ofNat 0 = C.run + 32 from UInt64.add_zero _] at this
  have s7Is : s' = s7 := by
    have chain : written h v (C.b.dataPtr (C.passed i lt))
        (C.b.dataPtr (C.decl h.reads.taker.acc) + UInt64.ofNat (recAt h.reads.taker j))
        (C.b.dataPtr (C.decl h.reads.maker.acc) + UInt64.ofNat (recAt h.reads.maker k)) C.run s3 = .ok () s7 := by
      unfold written
      rw [CheckedDispatch.bind_ok (emit_run _ _ _), CheckedDispatch.bind_ok (emit_run _ _ _),
        CheckedDispatch.bind_ok (emit_run _ _ _), InMemory.store_eq]
    exact (SvmStep.ok.inj (after.symm.trans chain)).2
  have run8 : storeU64 C.run 32 (UInt64.ofNat d.used + 1) s7 = .ok () s8 :=
    (TxForward.fwd_storeU64 _ _ _ s7 (by omega)).run
  -- what stays
  have c38 := ((((c3.weaken (Q := fun x => Data C (C.decl h.reads.taker.acc) x ∨ Data C (C.decl h.reads.maker.acc) x ∨
      Data C (C.passed i lt) x ∨ (C.run.toNat + 32 ≤ x.toNat ∧ x.toNat < C.run.toNat + 40) ∨
      (C.run.toNat + 192 ≤ x.toNat ∧ x.toNat < C.run.toNat + 288) ∨
      (C.run.toNat + stackSize h ≤ x.toNat ∧ x.toNat < C.run.toNat + stackSize h + room))
      fun x hx => Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hx))))).trans
      (c4.weaken fun x hx => Or.inr (Or.inr (Or.inl hx)))).trans
      (c5.weaken fun x hx => Or.inl hx)).trans
      (c6.weaken fun x hx => Or.inr (Or.inl hx))).trans
      (c7.weaken fun x hx => Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hx)))))
  have c38 := c38.trans (c8.weaken fun x hx => Or.inr (Or.inr (Or.inr (Or.inl hx))))
  have all := ((c1.weaken fun x hx => Or.inl hx).trans (c2.weaken fun x hx => Or.inr (Or.inl hx))).trans c38
  -- an address above the stack that is in none of the three accounts stays
  have clear : ∀ x : Ptr, STACK_MEM_HI.toNat ≤ x.toNat → ¬ Data C (C.decl h.reads.taker.acc) x →
      ¬ Data C (C.decl h.reads.maker.acc) x → ¬ Data C (C.passed i lt) x → s8.mem x = s.mem x :=
    fun x high a b c => all.mem x fun hx => by
      rcases hx with hx | hx | hx | hx | hx | hx
      · exact a hx
      · exact b hx
      · exact c hx
      all_goals omega
  have outside : ∀ x : Ptr, STACK_MEM_HI.toNat ≤ x.toNat → ¬ PassedWalk.DataRegion C.b x → s8.mem x = s.mem x :=
    fun x high no => clear x high (fun hx => no (inData _ tFull x hx)) (fun hx => no (inData _ mFull' x hx))
      (fun hx => no (inData _ mkFull x hx))
  -- the words of the frame that stay
  have stackKept : ∀ off width : Nat, (off + width ≤ 32 ∨ (40 ≤ off ∧ off + width ≤ 192) ∨
      (288 ≤ off ∧ off + width ≤ stackSize h)) → ∀ x, inSpanNat (C.run + UInt64.ofNat off) width x →
      s8.mem x = s.mem x := by
    intro off width where_ x hx
    have start := at_ off (by omega)
    unfold inSpanNat at hx
    rw [start] at hx
    refine all.mem x fun hit => ?_
    have low' : x.toNat < STACK_MEM_HI.toNat := by omega
    rcases hit with hit | hit | hit | hit | hit | hit
    · have := data_high C tFull hit
      omega
    · have := data_high C mFull' hit
      omega
    · have := data_high C mkFull hit
      omega
    all_goals omega
  have wordKept : ∀ off : Nat, (off + 8 ≤ 32 ∨ (40 ≤ off ∧ off + 8 ≤ 192)) →
      s8.readU64 (C.run + UInt64.ofNat off) = s.readU64 (C.run + UInt64.ofNat off) := fun off where_ =>
    word_same (by
        rw [at_ off (by omega)]
        omega) (stackKept off 8 (by omega))
  have valueKept : ∀ {τ : Type} [InMemory τ] (off : Nat), InMemory.bytes τ ≤ 96 →
      (off = 96 ∨ off = 288) → InMemory.read s8 (C.run + UInt64.ofNat off) =
        (InMemory.read s (C.run + UInt64.ofNat off) : τ) := by
    intro τ _ off small which
    have start := at_ off (by omega)
    refine InMemory.read_local _ _ _ (by omega) fun x lo hi => ?_
    refine stackKept off (InMemory.bytes τ) (by omega) x ⟨lo, hi⟩
  have keysKept := headerStays (t := s8) outside
  have markKept : ∀ p (lt : p < C.x.rest.length) err,
      AccountView.requireNonDup (C.b.slotPtr (n + p)) err s8 =
        if C.x.rest[p].dup then .err err s8 else .ok () s8 := by
    intro p plt err
    have pFull : C.b.nonDup (C.passed p plt) = true := ((fixed.passed p plt).2 (full p plt)).1
    have byte : s8.readU8 (C.b.slotPtr (n + p)) = s.readU8 (C.b.slotPtr (n + p)) := by
      have lim := (C.b.slot_info pFull).2.1
      change (C.b.slotPtr (n + p)).toNat + 88 + _ + _ < 2 ^ 64 at lim
      obtain ⟨high, no⟩ := header_clear C pFull (x := C.b.slotPtr (n + p))
        ⟨Nat.le_refl _, by
            change _ < (C.b.slotPtr (n + p)).toNat + 88
            omega⟩
      exact outside _ high no
    have was := fixed.mark p plt err
    rw [full p plt] at was ⊢
    simp only [Bool.false_eq_true, ↓reduceIte] at was ⊢
    unfold AccountView.requireNonDup at was ⊢
    rw [CheckedDispatch.bind_ok (show rawLoadU8 (C.b.slotPtr (n + p)) s = .ok (s.readU8 (C.b.slotPtr (n + p))) s from
      (rawLoadU8_ok_iff ..).mpr ⟨rfl, rfl⟩)] at was
    rw [CheckedDispatch.bind_ok (show rawLoadU8 (C.b.slotPtr (n + p)) s8 = .ok (s8.readU8 (C.b.slotPtr (n + p))) s8 from
      (rawLoadU8_ok_iff ..).mpr ⟨rfl, rfl⟩), byte]
    exact (require_ok_iff ..).mpr ⟨((require_ok_iff ..).mp was).1, rfl⟩
  have nextKept : ∀ p, p < C.x.rest.length →
      AccountView.nextCursor (C.b.slotPtr (n + p)) s8 = .ok (C.b.slotPtr (n + p + 1)) s8 := by
    intro p plt
    have pFull : C.b.nonDup (C.passed p plt) = true := ((fixed.passed p plt).2 (full p plt)).1
    have hdr := PassedWalk.header_span (b := C.b) pFull
    have lim : (C.b.slotPtr (n + p)).toNat + 88 < 2 ^ 64 := hdr.2
    have marker : s8.readU8 (C.b.slotPtr (n + p)) = s.readU8 (C.b.slotPtr (n + p)) := by
      obtain ⟨high, no⟩ := header_clear C pFull (x := C.b.slotPtr (n + p))
        ⟨Nat.le_refl _, by
            change _ < (C.b.slotPtr (n + p)).toNat + 88
            omega⟩
      exact outside _ high no
    have size : s8.readU64 (C.b.slotPtr (n + p) + ABI.accDataLenOffset) =
        s.readU64 (C.b.slotPtr (n + p) + ABI.accDataLenOffset) := by
      have room' : (C.b.slotPtr (n + p) + ABI.accDataLenOffset).toNat = (C.b.slotPtr (n + p)).toNat + 80 :=
        u64_add_toNat_noWrap (by
            change (C.b.slotPtr (n + p)).toNat + 80 < 2 ^ 64
            omega)
      refine word_same (by
          rw [room']
          omega) fun x hx => ?_
      unfold inSpanNat at hx
      rw [room'] at hx
      obtain ⟨high, no⟩ := header_clear C pFull (x := x)
        ⟨by
            change (C.b.slotPtr (n + p)).toNat ≤ _
            omega, by
                change _ < (C.b.slotPtr (n + p)).toNat + 88
                omega⟩
      exact outside x high no
    have pre := (nextCursor_ok_iff ..).mp (fixed.next p plt)
    exact (nextCursor_ok_iff ..).mpr ⟨rfl, by rw [pre.2, marker, size]⟩
  have zeroKept : readByteArray s8 (C.run + UInt64.ofNat (zeroAt h)) lr = zeros lr := by
    have fit : (C.run + UInt64.ofNat (zeroAt h)).toNat + lr < 2 ^ 64 := by
        rw [at_ _ (by omega)]
        omega
    have was := window_self s (C.run + UInt64.ofNat (zeroAt h)) lr fit
    rw [fixed.zero] at was
    have size : (zeros lr).size = lr := Array.size_replicate ..
    have now := window_same (t := s8) was (by
        rw [size]
        exact stackKept (zeroAt h) lr (by omega))
    have held := now.held
    rwa [size] at held
  have fixed8 : Fixed h C room s8 := by
    refine ⟨fixed.onStack, fixed.passed, fun p plt _ => keysKept p plt, markKept, nextKept, ?_, ?_, ?_, ?_,
        ?_, ?_, zeroKept,
      fixed.static, ?_, ?_, fixed.ixRoom⟩
    · exact (wordKept 0 (by omega)).trans fixed.pidWord
    · exact (wordKept 8 (by omega)).trans fixed.answers
    · exact (wordKept 16 (by omega)).trans fixed.count
    · exact (wordKept 40 (by omega)).trans fixed.ixWord
    · intro q qlt
      have few := fits.backRefs
      exact (wordKept (64 + 8 * q) (by omega)).trans (fixed.pointers q qlt)
    · intro q
      obtain ⟨fit, inside⟩ := key_span C (declFull q)
      refine (pubkey_same fit fun x hx => ?_).trans (fixed.declKeys q)
      obtain ⟨high, no⟩ := header_clear C (declFull q) (inside x hx)
      exact outside x high no
    · exact window_same fixed.ix fun x hx => outside x (ixClear x hx).1 (ixClear x hx).2
    · exact (pubkey_same pidFit fun x hx => outside x (pidClear x hx).1 (pidClear x hx).2).trans fixed.pid
  -- the three accounts written
  have mkT : C.passed i lt ≠ C.decl h.reads.taker.acc := (declNe _).symm
  have mkM : C.passed i lt ≠ C.decl h.reads.maker.acc := (declNe _).symm
  have after5 : Changes s5 s8 (fun x => Data C (C.decl h.reads.maker.acc) x ∨ x.toNat < STACK_MEM_HI.toNat) :=
    ((c6.weaken fun x hx => Or.inl hx).trans (c7.weaken fun x hx => Or.inr (by omega))).trans
      (c8.weaken fun x hx => Or.inr (by omega))
  have after6 : Changes s6 s8 (fun x => x.toNat < STACK_MEM_HI.toNat) :=
    (c7.weaken fun x hx => by omega).trans (c8.weaken fun x hx => by omega)
  have takerWin : Window s8 (C.b.dataPtr (C.decl h.reads.taker.acc))
      (put t1 (recAt h.reads.taker j) (h.perAnswer.takerWords v)) := by
    refine window_same winT5 fun x hx => after5.mem x fun hit => ?_
    rw [put_size, t1Size, dtSize] at hx
    rcases hit with hit | hit
    · exact data_apart C hTM tFull mFull' ⟨hx.1, by
        have := hx.2
        omega⟩ hit
    · have := data_high C tFull (x := x) hx
      omega
  have makerWin : Window s8 (C.b.dataPtr (C.decl h.reads.maker.acc))
      (put t2 (recAt h.reads.maker k) (h.perAnswer.makerWords v)) := by
    refine window_same winM6 fun x hx => after6.mem x fun hit => ?_
    rw [put_size, t2Size, dmSize] at hx
    have := data_high C mFull' (x := x) hx
    omega
  have newSize : (put C.x.rest[i].acct.data 0 (h.perAnswer.marketWords v)).size =
      C.x.rest[i].acct.data.size := put_size ..
  have marketWin : Window s8 (C.b.dataPtr (C.passed i lt))
      (put C.x.rest[i].acct.data 0 (h.perAnswer.marketWords v)) := by
    have after4 : Changes s4 s8 (fun x => Data C (C.decl h.reads.taker.acc) x ∨
        Data C (C.decl h.reads.maker.acc) x ∨ x.toNat < STACK_MEM_HI.toNat) :=
      (c5.weaken fun x hx => Or.inl hx).trans (after5.weaken fun x hx => Or.inr hx)
    refine window_same market4 fun x hx => after4.mem x fun hit => ?_
    rw [newSize, mSize] at hx
    rcases hit with hit | hit | hit
    · exact data_apart C mkT mkFull tFull ⟨hx.1, by
        have := hx.2
        omega⟩ hit
    · exact data_apart C mkM mkFull mFull' ⟨hx.1, by
        have := hx.2
        omega⟩ hit
    · have := data_high C mkFull (x := x) hx
      omega
  -- the markets, by key
  have sameKey : ∀ p (plt : p < C.x.rest.length), C.x.rest[p].key = C.x.rest[i].key → p = i := by
    intro p plt eq
    have a : p < (C.x.rest.map (·.key)).length := by rwa [List.length_map]
    have b : i < (C.x.rest.map (·.key)).length := by rwa [List.length_map]
    have differ := List.pairwise_iff_getElem.mp nodup
    rcases Nat.lt_trichotomy p i with less | same | more
    · exact absurd (by simpa using eq) (differ p i a b less)
    · exact same
    · exact absurd (by simpa using eq.symm) (differ i p b a more)
  let d' : Done σ :=
    { taker := put t1 (recAt h.reads.taker j) (h.perAnswer.takerWords v)
      maker := put t2 (recAt h.reads.maker k) (h.perAnswer.makerWords v)
      markets := d.markets ++ [(C.x.rest[i].key, put C.x.rest[i].acct.data 0 (h.perAnswer.marketWords v))]
      used := d.used + 1, state := h.perAnswer.next v }
  have now : ∀ e : TrailEntry, marketNow d' e = if e.key = C.x.rest[i].key then
      put C.x.rest[i].acct.data 0 (h.perAnswer.marketWords v) else marketNow d e := by
    intro e
    unfold marketNow
    change ((d.markets ++ [_]).lookup e.key).getD _ = _
    rw [List.lookup_append]
    by_cases eq : e.key = C.x.rest[i].key
    · have none' : d.markets.lookup e.key = none := List.lookup_eq_none_iff.mpr fun p hp => by
        simp only [bne_iff_ne, ne_eq]
        exact fun other => fresh (List.mem_map.mpr ⟨p, hp, by rw [← other, eq]⟩)
      rw [ite_eq_left eq, none', eq]
      simp
    · have other : (e.key == C.x.rest[i].key) = false := by simpa using eq
      rw [ite_eq_right eq]
      simp [List.lookup_cons, other]
  have rep' : Rep h C room y base s8 a g d' := by
    refine ⟨fixed8, rep.full, rep.nodup, rep.sized, rep.answerGrown, ?_, ?_, ?_, ?_, ?_, ⟨tFull, takerWin⟩,
        ⟨mFull', makerWin⟩, ?_, ?_, ?_, ?_, ?_⟩
    · show s8.readU64 (C.run + 32) = UInt64.ofNat (d.used + 1)
      rw [UInt64.ofNat_add]
      exact SvmState.readU64_writeU64_same ..
    · show d.used + 1 ≤ maxOffers
      omega
    · exact (valueKept 96 fits.read (Or.inl rfl)).trans rep.read
    · show InMemory.read s8 (C.run + 192) = h.perAnswer.next v
      refine (InMemory.read_local s8 s7 _ (by omega) fun x lo hi => c8.mem x fun hit => by omega).trans ?_
      exact InMemory.read_write _ _ _ (by omega)
    · exact (valueKept 288 fits.answer (Or.inr rfl)).trans rep.answer
    · show (put t1 _ _).size = _ ∧ (put t2 _ _).size = _
      rw [put_size, put_size, t1Size, t2Size]
      exact rep.sizes
    · intro p plt pdup
      have pFull : C.b.nonDup (C.passed p plt) = true := ((fixed.passed p plt).2 pdup).1
      rw [now]
      split
      · next eq =>
        obtain rfl := sameKey p plt eq
        exact ⟨mkFull, marketWin⟩
      · next ne =>
        refine ⟨pFull, ?_⟩
        have other : C.passed p plt ≠ C.passed i lt := fun eq => by
          have v : n + p = n + i := congrArg Fin.val eq
          have : p = i := by omega
          subst this
          exact ne rfl
        have was := (rep.markets p plt pdup).2
        have size : (marketNow d C.x.rest[p]).size = (C.b.acct (C.passed p plt)).data.size := by
          rw [(rep.kept _ (List.getElem_mem plt)).1, ((fixed.passed p plt).2 pdup).2]
        have pT : C.passed p plt ≠ C.decl h.reads.taker.acc := fun eq => by
          have v : n + p = h.reads.taker.acc.val := congrArg Fin.val eq
          have := h.reads.taker.acc.isLt
          omega
        have pM : C.passed p plt ≠ C.decl h.reads.maker.acc := fun eq => by
          have v : n + p = h.reads.maker.acc.val := congrArg Fin.val eq
          have := h.reads.maker.acc.isLt
          omega
        refine window_same was fun x hx => ?_
        rw [size] at hx
        have grown : inSpanNat (C.b.dataPtr (C.passed p plt))
            ((C.b.acct (C.passed p plt)).data.size + ABI.maxPermittedDataIncrease.toNat) x :=
          ⟨hx.1, by
              have := hx.2
              omega⟩
        exact clear x (data_high C pFull hx) (data_apart C pT pFull tFull grown)
          (data_apart C pM pFull mFull' grown) (data_apart C other pFull mkFull grown)
    · intro e he
      rw [now]
      split
      · next eq =>
        obtain ⟨p, plt, rfl⟩ := List.mem_iff_getElem.mp he
        obtain rfl := sameKey p plt eq
        refine ⟨newSize, ?_⟩
        have small : C.x.rest[p].acct.data.size < 2 ^ 64 := by
            have := mData.2.fit
            omega
        rw [put_zero, read_spared _ _ _ small (fits.marketWords v).2]
        rfl
      · exact rep.kept e he
    · intro some
      have qT : C.decl h.asks.answers ≠ C.decl h.reads.taker.acc := fun eq =>
        (fits.tables.2 some).1 (Fin.ext (by
            have v := congrArg Fin.val eq
            exact v.symm))
      have qM : C.decl h.asks.answers ≠ C.decl h.reads.maker.acc := fun eq =>
        (fits.tables.2 some).2 (Fin.ext (by
            have v := congrArg Fin.val eq
            exact v.symm))
      refine window_same (rep.records some) fun x hx => ?_
      have grown : inSpanNat (C.b.dataPtr (C.decl h.asks.answers))
          ((C.b.acct (C.decl h.asks.answers)).data.size + ABI.maxPermittedDataIncrease.toNat) x :=
        ⟨hx.1, by
            have := hx.2
            omega⟩
      have high : STACK_MEM_HI.toNat ≤ x.toNat :=
        Nat.le_trans (PassedWalk.data_bounds (b := C.b) quoterFull).1 hx.1
      exact clear x high (data_apart C qT quoterFull tFull grown) (data_apart C qM quoterFull mFull' grown)
        (data_apart C (declNe _) quoterFull mkFull grown)
    · refine ⟨?_, fun x high out => ?_⟩
      · rw [all.frame, rep.only.same]
      · have tOut := out (C.decl h.reads.taker.acc) (Or.inl rfl)
        have mOut := out (C.decl h.reads.maker.acc) (Or.inr (Or.inl rfl))
        have mkOut := out (C.passed i lt) (Or.inr (Or.inr (Nat.le_add_right _ _)))
        refine (clear x high ?_ ?_ ?_).trans (rep.only.mem x high out)
        all_goals
          unfold Data inSpanNat
          omega
  refine ⟨(), s8, ?_, rep', fun q qlt => by
      have := fits.backRefs
      exact wordKept (64 + 8 * q) (by omega)⟩
  rw [s7Is]
  exact run8

/-! ## The loop -/

omit [InMemory α] [InMemory σ] [InMemory γ] in
/-- What one `stepOne` does to the count and to the keys of the markets. -/
theorem stepOne_ok {x y : Query.Inputs (Fin n)} {g : γ} {d d' : Done σ} {e : TrailEntry} {i : Nat}
    (ran : h.stepOne x y g d (e, i) = .ok d') :
    d'.used = d.used + (if h.traded x i then 1 else 0) ∧
      ∀ key ∈ d'.markets.map Prod.fst, key ∈ d.markets.map Prod.fst ∨ key = e.key := by
  unfold OfferCall.stepOne at ran
  by_cases traded : h.traded x i = true
  case neg =>
    simp only [traded, Bool.not_false, Bool.false_eq_true, ↓reduceIte] at ran ⊢
    cases ran
    exact ⟨rfl, fun _ m => Or.inl m⟩
  simp only [traded, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bind.bind, Except.bind] at ran ⊢
  split at ran
  · cases ran
  split at ran
  · cases ran
  split at ran
  · cases ran
  cases ran
  refine ⟨rfl, fun key m => ?_⟩
  rw [List.map_append, List.mem_append] at m
  rcases m with m | m
  · exact Or.inl m
  · exact Or.inr (List.mem_singleton.mp m)

/-- D: the step loop from passed account `k` on. -/
theorem stepLoop (room k : Nat) (work : Ptr → Ptr → Ptr → Ptr → Ptr → Ptr → Ptr → SolanaM Unit)
    (step : UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → SolanaM Unit) (y : Query.Inputs (Fin n))
    (base s : SvmState) (a : α) (g : γ) (d : Done σ) (loop : Loop (stepBody h work) step)
    (fits : Fits h room) (works : Works h room work)
    (answersSize : h.asks.answerFirst + maxOffers * la ≤ (y.acct h.asks.answers).data.size)
    (kLe : k ≤ C.x.rest.length) (most : C.x.rest.length ≤ h.reads.max)
    (done : ∀ key ∈ d.markets.map Prod.fst, key ∈ (C.x.rest.take k).map (·.key))
    (count : d.used + ((C.x.rest.drop k).zipIdx k).countP (fun e => h.traded C.x e.2) ≤ maxOffers)
    (rep : Rep h C room y base s a g d) :
    Matches (step (C.b.slotPtr (n + k)) (C.table h.reads.taker) (C.table h.reads.maker) C.run (UInt64.ofNat k) s)
      (((C.x.rest.drop k).zipIdx k).foldlM (h.stepOne C.x y g) d)
      fun d' _ s' => Rep h C room y base s' a g d' := by
  have sixteen := fits.most
  generalize left : C.x.rest.length - k = rem
  induction rem generalizing k s d with
  | zero =>
    have all : k = C.x.rest.length := by omega
    rw [List.drop_eq_nil_of_le (by omega)]
    refine ⟨(), s, ?_, rep⟩
    rw [loop]
    split
    · rfl
    have load : loadU64 C.run 16 s = .ok (UInt64.ofNat C.x.rest.length) s := by
      rw [(TxForward.fwd_loadU64 _ _ s).run]
      exact congrArg (fun v => SvmStep.ok v s) rep.fixed.count
    have over : UInt64.ofNat k ≥ UInt64.ofNat C.x.rest.length := by
        rw [all]
        exact UInt64.le_refl _
    rw [CheckedDispatch.bind_ok load]
    simp only [over, ↓reduceIte]
    rfl
  | succ rem ih =>
    have lt : k < C.x.rest.length := by omega
    have kVal : (UInt64.ofNat k).toNat = k := UInt64.toNat_ofNat_of_lt' (show k < 2 ^ 64 by omega)
    have lenVal : (UInt64.ofNat C.x.rest.length).toNat = C.x.rest.length :=
      UInt64.toNat_ofNat_of_lt' (show C.x.rest.length < 2 ^ 64 by omega)
    have under : ¬ UInt64.ofNat k ≥ 16 := fun big => by
      have := UInt64.le_iff_toNat_le.mp big
      rw [kVal, show (16 : UInt64).toNat = 16 from rfl] at this
      omega
    have more : ¬ UInt64.ofNat k ≥ UInt64.ofNat C.x.rest.length := fun big => by
      have := UInt64.le_iff_toNat_le.mp big
      omega
    have load : loadU64 C.run 16 s = .ok (UInt64.ofNat C.x.rest.length) s := by
      rw [(TxForward.fwd_loadU64 _ _ s).run]
      exact congrArg (fun v => SvmStep.ok v s) rep.fixed.count
    have cons : (C.x.rest.drop k).zipIdx k = (C.x.rest[k], k) :: (C.x.rest.drop (k + 1)).zipIdx (k + 1) := by
      rw [List.drop_eq_getElem_cons lt, List.zipIdx_cons]
    rw [cons, List.countP_cons] at count
    rw [loop, ite_eq_right under, CheckedDispatch.bind_ok load]
    simp only [more, ↓reduceIte, cons, List.foldlM_cons]
    have fresh : C.x.rest[k].key ∉ d.markets.map Prod.fst := fun m => by
      obtain ⟨e, me, same⟩ := List.mem_map.mp (done _ m)
      obtain ⟨p, plt, rfl⟩ := List.mem_iff_getElem.mp me
      rw [List.length_take] at plt
      rw [List.getElem_take] at same
      have differ := List.pairwise_iff_getElem.mp rep.nodup p k (by
          rw [List.length_map]
          omega)
        (by
            rw [List.length_map]
            omega) (by omega)
      exact differ (by simpa using same)
    have turn := stepBody_turn h C room k work y base s a g d lt fits works answersSize fresh
      (fun traded => by
          simp only [traded, ↓reduceIte] at count
          omega) rep
    refine Matches.bind turn fun d' v s' ran ⟨rep', refs⟩ => ?_
    obtain ⟨used', keys'⟩ := stepOne_ok h ran
    rw [CheckedDispatch.bind_ok (rep'.fixed.next k lt), Nat.add_assoc,
      show UInt64.ofNat k + 1 = UInt64.ofNat (k + 1) by
          rw [UInt64.ofNat_add]
          rfl]
    refine ih (k + 1) s' d' (by omega) ?_ ?_ rep' (by omega)
    · intro key m
      rw [List.take_succ_eq_append_getElem lt, List.map_append, List.mem_append]
      rcases keys' key m with old | rfl
      · exact Or.inl (done key old)
      · exact Or.inr (by simp)
    · rw [used']
      dsimp only at count
      omega

end LeanSVM.Verify.OfferCall.Rep
