import LeanSVM.Verify.OfferCallMarket

/-!
# One turn of the ask loop of an `OfferCall` (`lean-svm#188`)

`askBody` succeeds exactly when `askStep` does, and then the stack holds what `askStep` gives. This holds for every
`work` with `AskWorks`, and `askInPlace` has it.
-/
set_option autoImplicit false
namespace LeanSVM.Verify.OfferCall.Ask
open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.HandlerContract LeanSVM.Verify.VerifiedHandler
  LeanSVM.Verify.DslLifecycle ConstructiveChainAuto
open LeanSVM.Verify.PassedWalk (Window Table checkPassed checkRefs)
open LeanSVM.Verify.OfferCall.OfferCall LeanSVM.Verify.OfferCall.Rep

section
variable {n : Nat} {len : UInt64} {la lr lm ll : Nat} {α M P L A γ σ o ρ τ φ π μ κ : Type}
  [InMemory α] [InMemory σ] [InMemory γ]
  (h : OfferCall n len la lr lm ll α M P L A γ σ o ρ τ φ π μ κ)
  {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}
  (C : Ctx n c ms sg ix pid)

/-! ## What `work` has to do -/

/-- The new state of one market and, if it is traded, the words of its offer. -/
def askResult (st : σ) (a : α) (leg : L) (row : M) (p q : P) : Except UInt64 (σ × Option LeanSVM.Writes) :=
  (h.asks.look st a leg row p q).eval >>= fun st' =>
    if h.reads.size leg != 0 then
      (h.asks.offer st' a leg row p q).eval >>= fun v => .ok (st', some (h.asks.offerWords v))
    else .ok (st', none)

/-- The frame offsets that `work` may write: the state, the offer place at `o` if the market is traded, and its
`room`. -/
def AskWrites (room o : Nat) (leg : L) (k : Nat) : Prop :=
  (192 ≤ k ∧ k < 192 + InMemory.bytes σ) ∨
    ((h.reads.size leg != 0) = true ∧ o ≤ k ∧ k < o + h.asks.offerSize) ∨
    (stackSize h ≤ k ∧ k < stackSize h + room)

/-- `work` of `askBody` succeeds exactly when `askResult` does. Then memory holds that state, and the offer if the
market is traded and its place held zeros. It writes nothing else. It can count on reading the same values after it
has written its `room`. The leg and the market's data lie above the stack, and each of the two records lies there too or
in the frame (the zero record), so a work may copy what it reads into its `room`. -/
def AskWorks (room : Nat) (work : Ptr → Ptr → Ptr → Ptr → Ptr → Ptr → Ptr → SolanaM Unit) : Prop :=
  ∀ (run legPtr data pt pm : Ptr) (o : Nat) (st : σ) (a : α) (leg : L) (row : M) (p q : P) (s : SvmState),
    run.toNat + stackSize h + room ≤ STACK_MEM_HI.toNat →
    384 + h.asks.headSize ≤ o → o ≤ zeroAt h →
    Above legPtr ll → Above data h.reads.market.minSize.toNat →
    Above pt lr ∨ (run.toNat ≤ pt.toNat ∧ pt.toNat + lr ≤ run.toNat + stackSize h) →
    Above pm lr ∨ (run.toNat ≤ pm.toNat ∧ pm.toNat + lr ≤ run.toNat + stackSize h) →
    (∀ t, Touch run (fun k => stackSize h ≤ k ∧ k < stackSize h + room) s t →
      h.reads.leg.run legPtr t = .ok leg t ∧ InMemory.read t (run + 96) = a ∧ InMemory.read t (run + 192) = st ∧
        h.reads.row.run data t = .ok row t ∧ h.reads.position.run pt t = .ok p t ∧
        h.reads.position.run pm t = .ok q t) →
    Matches (work (run + UInt64.ofNat (stackSize h)) run legPtr data pt pm (run + UInt64.ofNat o) s)
      (askResult h st a leg row p q)
      fun r _ s' => Touch run (AskWrites h room o leg) s s' ∧ InMemory.read s' (run + 192) = r.1 ∧
        ∀ w, r.2 = some w → readByteArray s (run + UInt64.ofNat o) h.asks.offerSize = zeros h.asks.offerSize →
          readByteArray s' (run + UInt64.ofNat o) h.asks.offerSize = put (zeros h.asks.offerSize) 0 w

omit [InMemory α] [InMemory σ] [InMemory γ] in
theorem put_zero (d : ByteArray) (w : LeanSVM.Writes) : applyWordsBytes d w.words = put d 0 w := by
  change _ = applyWordsBytes _ (w.words.map fun p => (p.1 + UInt64.ofNat 0, p.2))
  rw [List.map_congr_left (g := id) (fun p _ => by
    rw [show UInt64.ofNat 0 = 0 from rfl, UInt64.add_zero]
    rfl), List.map_id]

/-- `askInPlace` does what `AskWorks` asks. -/
theorem askInPlace_works (room : Nat) (fits : Fits h room) : AskWorks h room (askInPlace h) := by
  intro run legPtr data pt pm o st a leg row p q s on low high _ _ _ _ reads
  obtain ⟨legRun, readIs, stateIs, rowRun, pRun, qRun⟩ := reads s (Touch.refl s)
  have stateFits := fits.state
  have spare := fits.spare
  have size : zeroAt h + lr ≤ stackSize h := by
      unfold stackSize
      omega
  have z : 384 + h.asks.headSize ≤ zeroAt h := by
      unfold zeroAt
      omega
  have runSmall : ∀ x, x ≤ stackSize h + room → run.toNat + x ≤ STACK_MEM_HI.toNat := fun x le => by omega
  unfold askInPlace
  refine step_ok legRun ?_
  have readLoad : InMemory.load (α := α) (run + 96) s = .ok a s := by
    rw [InMemory.load_eq, readIs]
  refine step_ok readLoad (step_ok rowRun (step_ok pRun (step_ok qRun ?_)))
  have stateLoad : InMemory.load (α := σ) (run + 192) s = .ok st s := by
    rw [InMemory.load_eq, stateIs]
  refine step_ok stateLoad ?_
  unfold askResult
  cases looked : (h.asks.look st a leg row p q).eval with
  | error code =>
    refine step_err (code := code) (s' := s) ?_
    rw [Scalar.valid, looked]
    rfl
  | ok st' =>
  refine step_ok (v := st') (s' := s) (by
      rw [Scalar.valid, looked]
      rfl) ?_
  change Matches _ (if h.reads.size leg != 0 then
    (h.asks.offer st' a leg row p q).eval >>= fun v => .ok (st', some (h.asks.offerWords v))
    else .ok (st', none)) _
  obtain ⟨s1, hs1⟩ : ∃ t, t = InMemory.write s (run + UInt64.ofNat 192) st' := ⟨_, rfl⟩
  have store : InMemory.store (run + 192) st' s = .ok () s1 := by
      rw [InMemory.store_eq, hs1]
      rfl
  refine step_ok store ?_
  have t1 : Touch run (fun k => 192 ≤ k ∧ k < 192 + InMemory.bytes σ) s s1 :=
    hs1 ▸ touch_value s st' (runSmall _ (by omega))
  have stored : (InMemory.read s1 (run + 192) : σ) = st' := by
    rw [hs1]
    refine InMemory.read_write s _ st' ?_
    change (run + UInt64.ofNat 192).toNat + _ < _
    rw [at_run (runSmall _ (by omega))]
    have : STACK_MEM_HI.toNat < 2 ^ 63 := by decide
    have := runSmall (192 + InMemory.bytes σ) (by omega)
    omega
  cases traded : h.reads.size leg != 0 with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact ⟨(), s1, rfl, t1.mono fun k w => .inl w, stored, fun w no => nomatch no⟩
  | true =>
    simp only [↓reduceIte]
    cases offered : (h.asks.offer st' a leg row p q).eval with
    | error code =>
      refine step_err (code := code) (s' := s1) ?_
      rw [Scalar.valid, offered]
      rfl
    | ok v =>
    refine step_ok (v := v) (s' := s1) (by
        rw [Scalar.valid, offered]
        rfl) ?_
    obtain ⟨s2, hs2⟩ : ∃ t, t = Contract.writeWords (run + UInt64.ofNat o) s1 (h.asks.offerWords v).words := ⟨_, rfl⟩
    have emitted : (h.asks.offerWords v).emit (run + UInt64.ofNat o) (pure ()) s1 = .ok () s2 := by
      rw [hs2]
      exact PassedWalk.emit_run _ _ _
    have t2 : Touch run (fun k => o ≤ k ∧ k < o + h.asks.offerSize) s1 s2 :=
      hs2 ▸ touch_words s1 _ (fits.offer v) (runSmall _ (by omega))
    have writes : Touch run (AskWrites h room o leg) s s2 := (t1.trans t2).mono fun k w => by
      rcases w with w | w
      · exact .inl w
      · exact .inr (.inl ⟨traded, w⟩)
    refine ⟨(), s2, emitted, writes, ?_, fun w is empty => ?_⟩
    · exact (value_kept t2 (o := 192) (runSmall _ (by omega)) (fun k q => by omega)).trans stored
    · cases is
      have zs : (zeros h.asks.offerSize).size = h.asks.offerSize := Array.size_replicate ..
      have fit : (run + UInt64.ofNat o).toNat + (zeros h.asks.offerSize).size < 2 ^ 64 := by
        rw [zs, at_run (runSmall _ (by omega))]
        have : STACK_MEM_HI.toNat < 2 ^ 63 := by decide
        have := runSmall (o + h.asks.offerSize) (by omega)
        omega
      have written := DslCreateRecord.writeWords_read (p := run + UInt64.ofNat o)
        (h.asks.offerWords v).words s1 (zeros h.asks.offerSize) fit (by
            rw [zs]
            exact fits.offer v)
        (by
            rw [zs, bytes_kept t1 (o := o) (len := h.asks.offerSize) (runSmall _ (by omega))
              (fun k q => by omega)]
            exact empty)
      rw [zs, ← hs2] at written
      exact written.trans (put_zero _ _)

omit [InMemory α] [InMemory σ] [InMemory γ] in
theorem askResult_shape {st : σ} {a : α} {leg : L} {row : M} {p q : P} {r : σ × Option LeanSVM.Writes}
    (is : askResult h st a leg row p q = .ok r) :
    ((h.reads.size leg != 0) = false ∧ r.2 = none) ∨
      ((h.reads.size leg != 0) = true ∧ ∃ v, r.2 = some (h.asks.offerWords v)) := by
  unfold askResult at is
  cases looked : (h.asks.look st a leg row p q).eval with
  | error code =>
    rw [looked] at is
    cases is
  | ok st' =>
  rw [looked] at is
  change (if h.reads.size leg != 0 then
    (h.asks.offer st' a leg row p q).eval >>= fun v => .ok (st', some (h.asks.offerWords v))
    else .ok (st', none)) = .ok r at is
  cases traded : h.reads.size leg != 0 with
  | false =>
    rw [traded] at is
    cases is
    exact .inl ⟨rfl, rfl⟩
  | true =>
    rw [traded] at is
    cases offered : (h.asks.offer st' a leg row p q).eval with
    | error code =>
      rw [offered] at is
      cases is
    | ok v =>
      rw [offered] at is
      cases is
      exact .inr ⟨rfl, v, rfl⟩

omit [InMemory α] [InMemory σ] [InMemory γ] in
/-- The record of a position lies in its account, above the stack, or it is the zero record of the frame. -/
theorem position_above {s : SvmState} {t : Table n} {head none run : Ptr} {T : ByteArray} (w : Window s head T)
    (low : STACK_MEM_HI.toNat ≤ head.toNat) (holds : OfferCall.Inside t T) (hl : lr = t.size.toNat)
    (frame : run.toNat ≤ none.toNat ∧ none.toNat + lr ≤ run.toNat + stackSize h)
    {found : Option Nat} (lt : ∀ j, found = some j → j < t.count.toNat) :
    let p := if slotOr found t.count < t.count then head + t.first + slotOr found t.count * t.size else none
    Above p lr ∨ (run.toNat ≤ p.toNat ∧ p.toNat + lr ≤ run.toNat + stackSize h) := by
  intro p
  cases found with
  | none =>
    have no : ¬ t.count < t.count := fun x => by
      have := UInt64.lt_iff_toNat_lt.mp x
      omega
    have e : p = none := ite_eq_right no
    rw [e]
    exact .inr frame
  | some j =>
    have l := lt j rfl
    have val : (UInt64.ofNat j).toNat = j := UInt64.toNat_ofNat_of_lt' (Nat.lt_trans l t.count.toNat_lt)
    have less : UInt64.ofNat j < t.count := UInt64.lt_iff_toNat_lt.mpr (by omega)
    have e : p = head + UInt64.ofNat (recAt t j) := by
      change (if UInt64.ofNat j < t.count then head + t.first + UInt64.ofNat j * t.size else none) = _
      rw [ite_eq_left less, record_ptr, val]
    have inside := rec_le holds l
    have fit := w.fit
    have at' : (head + UInt64.ofNat (recAt t j)).toNat = head.toNat + recAt t j :=
      u64_add_ofNat_toNat_noWrap (by omega)
    rw [e]
    exact .inl ⟨by omega, by omega⟩

/-! ## One turn -/

theorem body (need : Needs h C) (room i : Nat) (base s : SvmState) (a : Ask α σ) (lt : i < C.x.rest.length)
    (work : Ptr → Ptr → Ptr → Ptr → Ptr → Ptr → Ptr → SolanaM Unit) (works : AskWorks h room work)
    (fits : Fits h room) (rep : AskRep h C room base s a) (cl : Clean h C s) :
    Matches (askBody h work (C.b.slotPtr (n + i)) (C.table h.reads.taker) (C.table h.reads.maker) C.run
        (UInt64.ofNat i) s) (askStep h C a (C.x.rest[i], i))
      fun a' _ s' => AskRep h C room base s' a' ∧ Clean h C s' := by
  generalize he : C.x.rest[i] = e
  have inMs : n + i < ms.length := by
      have := C.enough
      omega
  have here := passed_reads h C need cl lt
  rw [he] at here
  obtain ⟨marker, readsOf⟩ := here
  unfold askBody
  dsimp only
  cases full : e.dup with
  | true =>
    rw [askStep_dup h C a e i full]
    rcases inputAddr_cases (C.b.slotPtr (n + i)) (88 + h.reads.market.minSize) s with acc | ⟨code, acc⟩
    · refine step_ok acc (step_err (code := h.reads.err) (s' := s) ?_)
      rw [marker, full]
      rfl
    · exact step_err acc
  | false =>
  have reads := readsOf full
  have market := fits.market
  have inRun := (rep.markets i lt (by
      rw [he]
      exact full)).1
  have acctHere : C.b.acct (C.passed i lt) = e.acct := by
    have := (rep.fixed.passed i lt).2
    rw [he] at this
    exact (this full).2.symm
  rcases inputAddr_cases (C.b.slotPtr (n + i)) (88 + h.reads.market.minSize) s with accOk | ⟨code, accErr⟩
  case inr =>
    have small : ¬ h.reads.market.minSize.toNat ≤ e.acct.data.size := fun le => by
      have ok : inputAddr (C.b.slotPtr (n + i)) (88 + h.reads.market.minSize) s = .ok (C.b.slotPtr (n + i)) s :=
        slot_check C inRun _ (by rw [acctHere]; exact le) s
      rw [ok] at accErr
      cases accErr
    rw [askStep_eq h C a e i full]
    cases ev : (h.reads.market.check (l := len.toNat) none).eval (C.x.extend e) with
    | ok u =>
      cases u
      exact absurd ((AccountSpec.check_eval_ok_iff (l := len.toNat) none h.reads.market (C.x.extend e)).mp ev).minSize_le
        small
    | error c => exact step_err accErr
  case inl =>
  refine step_ok accOk ?_
  refine step_ok (v := ()) (s' := s) (by
      rw [marker, full]
      rfl) ?_
  have pidWord : loadU64 C.run 0 s = .ok C.pidPtr s := by
    rw [← rep.fixed.pidWord]
    rfl
  refine step_ok pidWord ?_
  refine step_ok (pid_check h C need.static s) ?_
  have passedAt := (rep.fixed.passed i lt).2
  rw [he] at passedAt
  obtain ⟨-, acctIs⟩ := passedAt full
  have marketHeld := rep.markets i lt (by
      rw [he]
      exact full)
  rw [he] at marketHeld
  obtain ⟨passedFull, dataW⟩ := marketHeld
  have small : e.acct.data.size < 2 ^ 64 := by
    have := dataW.fit
    omega
  rw [askStep_eq h C a e i full]
  refine Matches.bind (passed_matches h C need market.2.1 market.1 reads rep.fixed.pid small) ?_
  rintro _ _ t - ⟨same, least⟩
  rw [same]
  clear same t
  refine step_ok (data_check C passedFull _ (by have := market.2.2.2; omega) (by
      change _ ≤ (C.b.acct (C.passed i lt)).data.size
      rw [acctHere]
      exact least) s) ?_
  have few := fits.backRefs
  have refSlot : ∀ (k : Nat) (lt : k < h.reads.backRefs.length),
      s.readU64 (C.run + (64 + UInt64.ofNat (8 * k))) =
        AccountView.keyPtr (C.b.slotPtr (C.decl h.reads.backRefs[k].2)) := by
    intro k lt
    have := cl.refs k lt
    rwa [UInt64.ofNat_add, show UInt64.ofNat 64 = 64 from rfl] at this
  refine Matches.bind (refs_matches (fun j => C.b.slotPtr (C.decl j)) C.x (e := e) h.reads.backRefs refSlot
    (fun r mem => ?_) (fun r _ => key_in C (need.static.declFull r.2))) ?_
  · have off := need.backRefs r mem
    refine ⟨reads.field r.1 ?_, ?_⟩
    · change r.1.toNat + 32 ≤ _
      rw [UInt64.toNat_ofNat_of_lt' small]
      omega
    · obtain ⟨k, klt, rfl⟩ := List.getElem_of_mem mem
      have := Fixed.refs h C rep.fixed k klt
      rwa [cl.refs k klt] at this
  rintro _ _ t - same
  rw [same]
  clear same t
  have idFits : h.reads.taker.accId.toNat + 8 ≤ e.acct.data.size := by
    have := market.2.2.2
    omega
  have idLoad : loadU64 (AccountView.dataPtr (C.b.slotPtr (n + i))) h.reads.taker.accId s =
      .ok (h.idOf e) s := by
    refine reads.word _ ?_
    change _ + 8 ≤ _
    rw [UInt64.toNat_ofNat_of_lt' small]
    exact idFits
  refine step_ok idLoad ?_
  have lastLoad : loadU64 C.run 24 s = .ok a.lastId s := by
    rw [← rep.lastId]
    rfl
  refine step_ok lastLoad (step_require (fun more => ?_) (fun not => ?_))
  case refine_2 =>
    have : ¬ a.lastId.toNat < (h.idOf e).toNat := fun x =>
      of_decide_eq_false not (UInt64.lt_iff_toNat_lt.mpr x)
    rw [decide_eq_false this]
    exact ⟨_, rfl⟩
  have moreNat : a.lastId.toNat < (h.idOf e).toNat := UInt64.lt_iff_toNat_lt.mp (of_decide_eq_true more)
  simp only [decide_eq_true moreNat, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  have on := rep.fixed.onStack
  have z384 : 384 ≤ zeroAt h := by
      unfold zeroAt
      omega
  have size : zeroAt h + lr ≤ stackSize h := by
      unfold stackSize
      omega
  have stack := fits.stack
  have runSmall : ∀ o, o ≤ stackSize h → C.run.toNat + o ≤ STACK_MEM_HI.toNat := fun o le => by omega
  -- the id
  obtain ⟨s1, hs1⟩ : ∃ t, t = s.writeU64 (C.run + UInt64.ofNat 24) (h.idOf e) := ⟨_, rfl⟩
  have store1 : storeU64 C.run 24 (h.idOf e) s = .ok () s1 := by
      rw [hs1]
      rfl
  refine step_ok store1 ?_
  have t1 : Touch C.run (fun k => 24 ≤ k ∧ k < 32) s s1 := hs1 ▸ touch_word s _ (runSmall _ (by omega))
  have w1 : ∀ o, (fun k => 24 ≤ k ∧ k < 32) o → Writable h o := fun o q => .inl ⟨q.1, by omega⟩
  have at1 := carried h C need fits rep cl t1 (fun o q => .inl (w1 o q))
  -- the two records
  have keyHere := key_at C (n + i) (Nat.le_of_lt inMs)
  have find1 : ∀ (t : SvmState), Touch C.run (Writable h) s t →
      readPubkey t (AccountView.keyPtr (C.b.slotPtr (n + i))) = e.key := fun t touch => by
    rw [key_kept touch (fun o w => writable_within h w) (runSmall _ (Nat.le_refl _)) keyHere.1 keyHere.2]
    exact reads.key
  have touch1 := t1.mono w1
  have findT := findAt_run (h := h) (at1.2.2.2.2.1.2) need.takerHolds need.taker (h.idOf e)
    (acc := C.b.slotPtr (n + i)) (find1 s1 touch1)
  cases ft : h.find h.reads.taker (C.x.acct h.reads.taker.acc).data (h.idOf e) e.key with
  | error code =>
    rw [ft] at findT
    have no : h.askOne C.x a.asked (e, i) = .error code := by
      unfold OfferCall.askOne
      dsimp only
      rw [ft]
      rfl
    rw [no]
    exact step_err (code := code) (s' := s1) findT
  | ok jt =>
  rw [ft] at findT
  have jtLt : ∀ j, jt = some j → j < h.reads.taker.count.toNat := fun j q => find_lt h (q ▸ ft)
  have findT' : findAt h h.reads.taker (C.table h.reads.taker) (h.idOf e) (C.b.slotPtr (n + i)) s1 =
      .ok (slotOr jt h.reads.taker.count) s1 := by
    refine findT.trans ?_
    cases jt
    all_goals rfl
  refine step_ok findT' ?_
  have findM := findAt_run (h := h) (at1.2.2.2.2.2.2) need.makerHolds need.maker (h.idOf e)
    (acc := C.b.slotPtr (n + i)) (find1 s1 touch1)
  cases fm : h.find h.reads.maker (C.x.acct h.reads.maker.acc).data (h.idOf e) e.key with
  | error code =>
    rw [fm] at findM
    have no : h.askOne C.x a.asked (e, i) = .error code := by
      unfold OfferCall.askOne
      dsimp only
      rw [ft, fm]
      rfl
    rw [no]
    exact step_err (code := code) (s' := s1) findM
  | ok jm =>
  rw [fm] at findM
  have jmLt : ∀ j, jm = some j → j < h.reads.maker.count.toNat := fun j q => find_lt h (q ▸ fm)
  have findM' : findAt h h.reads.maker (C.table h.reads.maker) (h.idOf e) (C.b.slotPtr (n + i)) s1 =
      .ok (slotOr jm h.reads.maker.count) s1 := by
    refine findM.trans ?_
    cases jm
    all_goals rfl
  refine step_ok findM' ?_
  -- the two counts
  obtain ⟨cT, hcT⟩ : ∃ x, x = one jt := ⟨_, rfl⟩
  obtain ⟨cM, hcM⟩ : ∃ x, x = one jm := ⟨_, rfl⟩
  have pickT : pick (slotOr jt h.reads.taker.count) h.reads.taker.count 1 0 = UInt64.ofNat cT := hcT ▸ found_count jtLt
  have pickM : pick (slotOr jm h.reads.maker.count) h.reads.maker.count 1 0 = UInt64.ofNat cM := hcM ▸ found_count jmLt
  have foundTLoad : loadU64 C.run 48 s1 = .ok (UInt64.ofNat a.foundT) s1 := by
    rw [← rep.foundT, show s.readU64 (C.run + 48) = s1.readU64 (C.run + 48) from
      (word_kept t1 (o := 48) (runSmall _ (by omega)) (fun k q => by omega)).symm]
    rfl
  refine step_ok foundTLoad ?_
  obtain ⟨s2, hs2⟩ : ∃ t, t = s1.writeU64 (C.run + UInt64.ofNat 48) (UInt64.ofNat (a.foundT + cT)) := ⟨_, rfl⟩
  have store2 : storeU64 C.run 48
      (UInt64.ofNat a.foundT + pick (slotOr jt h.reads.taker.count) h.reads.taker.count 1 0) s1 =
      .ok () s2 := by
    rw [pickT, ← UInt64.ofNat_add, hs2]
    rfl
  refine step_ok store2 ?_
  have t2 : Touch C.run (fun k => 48 ≤ k ∧ k < 56) s1 s2 := hs2 ▸ touch_word s1 _ (runSmall _ (by omega))
  have foundMLoad : loadU64 C.run 56 s2 = .ok (UInt64.ofNat a.foundM) s2 := by
    rw [← rep.foundM, show s.readU64 (C.run + 56) = s2.readU64 (C.run + 56) from
      (word_kept (t1.trans t2) (o := 56) (runSmall _ (by omega)) (fun k q => by omega)).symm]
    rfl
  refine step_ok foundMLoad ?_
  obtain ⟨s3, hs3⟩ : ∃ t, t = s2.writeU64 (C.run + UInt64.ofNat 56) (UInt64.ofNat (a.foundM + cM)) := ⟨_, rfl⟩
  have store3 : storeU64 C.run 56
      (UInt64.ofNat a.foundM + pick (slotOr jm h.reads.maker.count) h.reads.maker.count 1 0) s2 =
      .ok () s3 := by
    rw [pickM, ← UInt64.ofNat_add, hs3]
    rfl
  refine step_ok store3 ?_
  have t3 : Touch C.run (fun k => 56 ≤ k ∧ k < 64) s2 s3 := hs3 ▸ touch_word s2 _ (runSmall _ (by omega))
  have t13 := (t1.trans t2).trans t3
  have w13 : ∀ o, ((24 ≤ o ∧ o < 32) ∨ (48 ≤ o ∧ o < 56)) ∨ (56 ≤ o ∧ o < 64) → Writable h o := by
    intro o q
    unfold Writable
    omega
  have at3 := carried h C need fits rep cl t13 (fun o q => .inl (w13 o q))
  have spare := fits.spare
  -- the offer place
  have usedLoad : loadU64 C.run 32 s3 = .ok (UInt64.ofNat a.asked.offers.length) s3 := by
    rw [← rep.used, show s.readU64 (C.run + 32) = s3.readU64 (C.run + 32) from
      (word_kept t13 (o := 32) (runSmall _ (by omega)) (fun k q => by omega)).symm]
    rfl
  refine step_ok usedLoad ?_
  have lenSmall : a.asked.offers.length < 2 ^ 64 := by
    have : maxOffers = 8 := rfl
    have := rep.few
    omega
  have maxSmall : maxOffers < 2 ^ 64 := by decide
  refine step_require (fun _ => ?_) (fun no => ?_)
  case refine_2 =>
    refine absurd ?_ (of_decide_eq_false no)
    refine UInt64.le_iff_toNat_le.mpr ?_
    rw [UInt64.toNat_ofNat_of_lt' lenSmall, UInt64.toNat_ofNat_of_lt' maxSmall]
    exact rep.few
  obtain ⟨k, hk⟩ : ∃ k, k = a.asked.offers.length := ⟨_, rfl⟩
  rw [← hk] at usedLoad ⊢
  have few : k ≤ maxOffers := hk ▸ rep.few
  have z : zeroAt h = 384 + h.asks.headSize + maxOffers * h.asks.offerSize := rfl
  have kIn := Nat.mul_le_mul_right h.asks.offerSize few
  obtain ⟨at_, hat⟩ : ∃ x, x = 384 + h.asks.headSize + k * h.asks.offerSize := ⟨_, rfl⟩
  have address : C.run + UInt64.ofNat (384 + h.asks.headSize) +
      UInt64.ofNat k * UInt64.ofNat h.asks.offerSize = C.run + UInt64.ofNat at_ := by
    rw [hat, UInt64.ofNat_add (384 + h.asks.headSize), UInt64.ofNat_mul, UInt64.add_assoc]
  rw [address]
  have ixLoad : ∀ t, Fixed h C room t → loadU64 C.run 40 t = .ok C.ixPtr t := fun t fixed => by
    rw [← fixed.ixWord]
    rfl
  refine step_ok (ixLoad s3 at3.1) ?_
  have legPtrIs : C.ixPtr + UInt64.ofNat h.reads.legFirst + UInt64.ofNat i * UInt64.ofNat ll =
      C.ixPtr + UInt64.ofNat (h.reads.legFirst + i * ll) := by
    rw [UInt64.ofNat_add, UInt64.ofNat_mul, UInt64.add_assoc]
  rw [legPtrIs]
  have legIn : h.reads.legFirst + i * ll + ll ≤ C.x.ix.size := by
    have := Nat.mul_le_mul_right ll (show i + 1 ≤ C.x.rest.length by omega)
    rw [Nat.add_one_mul] at this
    have := rep.fixed.ixRoom
    omega
  refine step_ok (ix_check h C need.static _ _ legIn s3) ?_
  have legRead : ∀ t, Window t C.ixPtr C.x.ix →
      h.reads.leg.run (C.ixPtr + UInt64.ofNat (h.reads.legFirst + i * ll)) t = .ok (h.legOf C.x i) t :=
    fun t ixW => by
      refine PassedWalk.View.run_window h.reads.leg (ixW.sub _ ll legIn) ?_
      rw [ByteArray.size_extract]
      omega
  -- what `work` reads
  have stable : ∀ t, Touch C.run (fun k => stackSize h ≤ k ∧ k < stackSize h + room) s3 t →
      h.reads.leg.run (C.ixPtr + UInt64.ofNat (h.reads.legFirst + i * ll)) t = .ok (h.legOf C.x i) t ∧
      InMemory.read t (C.run + 96) = a.asked.read ∧ InMemory.read t (C.run + 192) = a.asked.state ∧
      h.reads.row.run (AccountView.dataPtr (C.b.slotPtr (n + i))) t = .ok (h.reads.row.eval e.acct.data) t ∧
      h.reads.position.run (if slotOr jt h.reads.taker.count < h.reads.taker.count then
          C.table h.reads.taker + slotOr jt h.reads.taker.count * h.reads.taker.size
        else C.run + UInt64.ofNat (zeroAt h)) t =
        .ok (h.positionAt h.reads.taker (C.x.acct h.reads.taker.acc).data jt) t ∧
      h.reads.position.run (if slotOr jm h.reads.maker.count < h.reads.maker.count then
          C.table h.reads.maker + slotOr jm h.reads.maker.count * h.reads.maker.size
        else C.run + UInt64.ofNat (zeroAt h)) t =
        .ok (h.positionAt h.reads.maker (C.x.acct h.reads.maker.acc).data jm) t := by
    intro t tr
    have all := t13.trans tr
    have atT := carried h C need fits rep cl all (fun o q => by
      rcases q with q | q
      · exact .inl (w13 o q)
      · exact .inr q)
    have zeroKept := atT.1.zero
    have zeroFit : (C.run + UInt64.ofNat (zeroAt h)).toNat + lr < 2 ^ 64 := by
      rw [at_run (runSmall _ (by omega))]
      have : STACK_MEM_HI.toNat < 2 ^ 63 := by decide
      have := runSmall _ size
      omega
    have dataHere : Window t (AccountView.dataPtr (C.b.slotPtr (n + i))) e.acct.data := by
      have := (atT.2.2.2.1 i lt (by
          rw [he]
          exact full)).2
      rwa [he] at this
    refine ⟨legRead t atT.1.ix, ?_, ?_, ?_, ?_, ?_⟩
    · have := fits.read
      exact (value_kept all (o := 96) (runSmall _ (by omega)) (fun k q => by omega)).trans rep.read
    · have := fits.state
      exact (value_kept all (o := 192) (runSmall _ (by omega)) (fun k q => by omega)).trans rep.state
    · exact PassedWalk.View.run_window _ dataHere (by
          have := market.2.2.1
          omega)
    · exact position_window h atT.2.2.2.2.1.2 need.takerHolds fits.taker.size.1 zeroKept zeroFit jtLt
    · exact position_window h atT.2.2.2.2.2.2 need.makerHolds fits.maker.size.1 zeroKept zeroFit jmLt
  -- where `work` finds it
  have aboveLeg : Above (C.ixPtr + UInt64.ofNat (h.reads.legFirst + i * ll)) ll := by
    have high := at3.1.static.ixHigh
    have fit := at3.1.static.ixFit
    have at' : (C.ixPtr + UInt64.ofNat (h.reads.legFirst + i * ll)).toNat =
        C.ixPtr.toNat + (h.reads.legFirst + i * ll) := u64_add_ofNat_toNat_noWrap (by omega)
    exact ⟨by omega, by omega⟩
  have aboveData : Above (AccountView.dataPtr (C.b.slotPtr (n + i))) h.reads.market.minSize.toNat := by
    have here := at3.2.2.2.1 i lt (by
        rw [he]
        exact full)
    rw [he] at here
    have low' := (PassedWalk.data_bounds (b := C.b) here.1).1
    have fit : (AccountView.dataPtr (C.b.slotPtr (n + i))).toNat + e.acct.data.size < 2 ^ 64 := here.2.fit
    have := market.2.2.1
    exact ⟨low', by omega⟩
  have zeroIn : C.run.toNat ≤ (C.run + UInt64.ofNat (zeroAt h)).toNat ∧
      (C.run + UInt64.ofNat (zeroAt h)).toNat + lr ≤ C.run.toNat + stackSize h := by
    rw [at_run (runSmall _ (by omega))]
    omega
  have aboveT := position_above h at3.2.2.2.2.1.2 (PassedWalk.data_bounds (b := C.b) at3.2.2.2.2.1.1).1
    need.takerHolds fits.taker.size.1 zeroIn jtLt
  have aboveM := position_above h at3.2.2.2.2.2.2 (PassedWalk.data_bounds (b := C.b) at3.2.2.2.2.2.1).1
    need.makerHolds fits.maker.size.1 zeroIn jmLt
  have ran := works C.run (C.ixPtr + UInt64.ofNat (h.reads.legFirst + i * ll))
    (AccountView.dataPtr (C.b.slotPtr (n + i))) _ _ at_ a.asked.state a.asked.read (h.legOf C.x i)
    (h.reads.row.eval e.acct.data) _ _ s3 on (by omega) (by omega) aboveLeg aboveData aboveT aboveM stable
  have model : h.askOne C.x a.asked (e, i) =
      askResult h a.asked.state a.asked.read (h.legOf C.x i) (h.reads.row.eval e.acct.data)
        (h.positionAt h.reads.taker (C.x.acct h.reads.taker.acc).data jt)
        (h.positionAt h.reads.maker (C.x.acct h.reads.maker.acc).data jm) >>= fun r =>
      .ok { a.asked with offers := a.asked.offers ++ r.2.toList, state := r.1 } := by
    unfold OfferCall.askOne askResult
    dsimp only
    rw [ft, fm]
    have bindOk : ∀ {β δ : Type} (x : β) (f : β → Except UInt64 δ), (Except.ok x >>= f) = f x := fun _ _ => rfl
    have bindNo : ∀ {β δ : Type} (x : UInt64) (f : β → Except UInt64 δ), (Except.error x >>= f) = .error x :=
      fun _ _ => rfl
    simp only [bindOk]
    cases (h.asks.look a.asked.state a.asked.read (h.legOf C.x i) (h.reads.row.eval e.acct.data)
      (h.positionAt h.reads.taker (C.x.acct h.reads.taker.acc).data jt)
      (h.positionAt h.reads.maker (C.x.acct h.reads.maker.acc).data jm)).eval with
    | error code => rfl
    | ok st =>
      simp only [bindOk]
      rw [show (h.reads.size (h.legOf C.x i) != 0) = h.traded C.x i from rfl]
      cases h.traded C.x i with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, bindOk, Option.toList_none, List.append_nil]
        rfl
      | true =>
        simp only [↓reduceIte]
        cases (h.asks.offer st a.asked.read (h.legOf C.x i) (h.reads.row.eval e.acct.data)
          (h.positionAt h.reads.taker (C.x.acct h.reads.taker.acc).data jt)
          (h.positionAt h.reads.maker (C.x.acct h.reads.maker.acc).data jm)).eval with
        | error code => rfl
        | ok v => rfl
  have idWord : s1.readU64 (C.run + 24) = h.idOf e := by
    rw [hs1]
    exact SvmState.readU64_writeU64_same ..
  have foundTWord : s2.readU64 (C.run + 48) = UInt64.ofNat (a.foundT + cT) := by
    rw [hs2]
    exact SvmState.readU64_writeU64_same ..
  have foundMWord : s3.readU64 (C.run + 56) = UInt64.ofNat (a.foundM + cM) := by
    rw [hs3]
    exact SvmState.readU64_writeU64_same ..
  have foundTIs : a.foundT + (match (Except.ok jt : Except UInt64 (Option Nat)) with
      | .ok (some _) => 1 | _ => 0) = a.foundT + cT := by
    rw [hcT]
    cases jt
    all_goals rfl
  have foundMIs : a.foundM + (match (Except.ok jm : Except UInt64 (Option Nat)) with
      | .ok (some _) => 1 | _ => 0) = a.foundM + cM := by
    rw [hcM]
    cases jm
    all_goals rfl
  rw [model]
  cases res : askResult h a.asked.state a.asked.read (h.legOf C.x i) (h.reads.row.eval e.acct.data)
      (h.positionAt h.reads.taker (C.x.acct h.reads.taker.acc).data jt)
      (h.positionAt h.reads.maker (C.x.acct h.reads.maker.acc).data jm) with
  | error code =>
    rw [res] at ran
    obtain ⟨code', s', ran⟩ := ran
    exact step_err ran
  | ok r =>
  rw [res] at ran
  obtain ⟨⟨⟩, s4, ran, writes, stored, offerIs⟩ := ran
  refine step_ok ran ?_
  obtain ⟨st, ow⟩ := r
  change (InMemory.read s4 (C.run + 192) : σ) = st at stored
  have inside4 : ∀ o, (((24 ≤ o ∧ o < 32) ∨ (48 ≤ o ∧ o < 56)) ∨ (56 ≤ o ∧ o < 64)) ∨
      AskWrites h room at_ (h.legOf C.x i) o →
      (ow = none → (h.reads.size (h.legOf C.x i) != 0) = false) → (ow ≠ none → k < maxOffers) →
      (ow = none ∨ (h.reads.size (h.legOf C.x i) != 0) = true) →
      Writable h o ∨ (stackSize h ≤ o ∧ o < stackSize h + room) := by
    intro o q notTraded room8 cases_
    unfold AskWrites at q
    unfold Writable
    rcases q with q | q | ⟨traded, q⟩ | q
    · omega
    · have := fits.state
      omega
    · have some_ : ow ≠ none := fun no => by
        rw [notTraded no] at traded
        cases traded
      have := Nat.mul_le_mul_right h.asks.offerSize (show k + 1 ≤ maxOffers from room8 some_)
      rw [Nat.add_one_mul] at this
      omega
    · exact .inr q
  have all4 := t13.trans writes
  -- the frame after `work`, whether or not there is room for the offer
  have low4 : ∀ o, o + 8 ≤ stackSize h → (o = 32 ∨ o = 40) → s4.readU64 (C.run + UInt64.ofNat o) =
      s.readU64 (C.run + UInt64.ofNat o) := fun o le is => by
    refine word_kept all4 (runSmall _ le) (fun k' q => ?_)
    have := fits.state
    unfold AskWrites at q
    omega
  have ix4 : Window s4 C.ixPtr C.x.ix := by
    refine window_kept all4 (size := stackSize h + room) (fun o q => ?_) (by omega) rep.fixed.ix need.ixHigh
    have := fits.state
    unfold AskWrites at q
    omega
  have ixLoad4 : loadU64 C.run 40 s4 = .ok C.ixPtr s4 := by
    rw [← rep.fixed.ixWord, show s.readU64 (C.run + 40) = s4.readU64 (C.run + 40) from
      (low4 40 (by omega) (.inr rfl)).symm]
    rfl
  have legRun : legAt h C.run (UInt64.ofNat i) s4 = .ok (h.legOf C.x i) s4 := by
    unfold legAt
    rw [CheckedDispatch.bind_ok ixLoad4, legPtrIs, CheckedDispatch.bind_ok (ix_check h C need.static _ _ legIn s4)]
    exact legRead s4 ix4
  refine step_ok legRun ?_
  have headSize : 384 + h.asks.headSize ≤ zeroAt h := by omega
  rcases askResult_shape h res with ⟨traded, is⟩ | ⟨traded, v, is⟩
  · change ow = none at is
    subst is
    simp only [traded, Bool.false_eq_true, ↓reduceIte]
    simp only [Bind.bind, Except.bind, Option.toList, List.append_nil]
    change Matches (.ok () s4) (if maxOffers < a.asked.offers.length then .error h.reads.err else .ok _) _
    have few' : ¬ maxOffers < a.asked.offers.length := Nat.not_lt.mpr rep.few
    rw [ite_eq_right few']
    have inside := fun o q => inside4 o q (fun _ => traded) (fun no => absurd rfl no) (.inl rfl)
    have after := carried h C need fits rep cl all4 inside
    have apart : ∀ o, (((24 ≤ o ∧ o < 32) ∨ (48 ≤ o ∧ o < 56)) ∨ (56 ≤ o ∧ o < 64)) ∨
        AskWrites h room at_ (h.legOf C.x i) o →
        (24 ≤ o ∧ o < 32) ∨ (48 ≤ o ∧ o < 64) ∨ (192 ≤ o ∧ o < 192 + InMemory.bytes σ) ∨ stackSize h ≤ o := by
      intro o q
      unfold AskWrites at q
      rw [traded] at q
      simp only [Bool.false_eq_true, false_and, false_or] at q
      omega
    have stateFits := fits.state
    refine ⟨(), s4, rfl, ⟨after.1, ?_, ?_, rep.few, rep.placed, ?_, ?_, ?_, stored, ?_, ?_, after.2.2.2.1,
      fun p lt nd => (passed_reads h C need after.2.1 lt).2 nd,
      after.2.2.2.2.1, after.2.2.2.2.2, after.2.2.1⟩, after.2.1⟩
    · exact (word_kept (t2.trans (t3.trans writes)) (o := 24) (runSmall _ (by omega)) (fun k' q => by
        unfold AskWrites at q
        omega)).trans idWord
    · exact (low4 32 (by omega) (.inl rfl)).trans rep.used
    · refine Eq.trans ?_ (congrArg UInt64.ofNat foundTIs.symm)
      exact (word_kept (t3.trans writes) (o := 48) (runSmall _ (by omega)) (fun k' q => by
        unfold AskWrites at q
        omega)).trans foundTWord
    · refine Eq.trans ?_ (congrArg UInt64.ofNat foundMIs.symm)
      exact (word_kept writes (o := 56) (runSmall _ (by omega)) (fun k' q => by
        unfold AskWrites at q
        omega)).trans foundMWord
    · have := fits.read
      exact (value_kept all4 (o := 96) (runSmall _ (by omega)) (fun k' q => by
        have := apart k' q
        omega)).trans rep.read
    · intro j lt8
      have := Nat.mul_le_mul_right h.asks.offerSize (show j + 1 ≤ maxOffers from lt8)
      rw [Nat.add_one_mul] at this
      rw [bytes_kept all4 (o := 384 + h.asks.headSize + j * h.asks.offerSize) (len := h.asks.offerSize)
        (runSmall _ (by omega)) (fun k' q => by
          have := apart k' q
          omega)]
      exact rep.offers j lt8
    · exact (bytes_kept all4 (o := 384) (len := h.asks.headSize) (runSmall _ (by omega)) (fun k' q => by
        have := apart k' q
        omega)).trans rep.head
  · change ow = some (h.asks.offerWords v) at is
    subst is
    simp only [traded, ↓reduceIte]
    have usedLoad4 : loadU64 C.run 32 s4 = .ok (UInt64.ofNat k) s4 := by
      rw [hk, ← rep.used, show s.readU64 (C.run + 32) = s4.readU64 (C.run + 32) from
        (low4 32 (by omega) (.inl rfl)).symm]
      rfl
    change Matches _ (if maxOffers < (a.asked.offers ++ [h.asks.offerWords v]).length then .error h.reads.err
      else .ok _) _
    have lenNext : (a.asked.offers ++ [h.asks.offerWords v]).length = k + 1 := by
      rw [List.length_append, List.length_singleton, hk]
    refine step_ok usedLoad4 (step_require (fun room8 => ?_) (fun full8 => ?_))
    case refine_2 =>
      have : ¬ k < maxOffers := fun x => by
        refine of_decide_eq_false full8 (UInt64.lt_iff_toNat_lt.mpr ?_)
        rw [UInt64.toNat_ofNat_of_lt' (hk ▸ lenSmall), UInt64.toNat_ofNat_of_lt' maxSmall]
        exact x
      refine ⟨h.reads.err, ite_eq_left ?_⟩
      omega
    have lenLt : k < maxOffers := by
      have lt' := UInt64.lt_iff_toNat_lt.mp (of_decide_eq_true room8)
      rwa [UInt64.toNat_ofNat_of_lt' (hk ▸ lenSmall), UInt64.toNat_ofNat_of_lt' maxSmall] at lt'
    rw [ite_eq_right (show ¬ maxOffers < (a.asked.offers ++ [h.asks.offerWords v]).length by omega)]
    have kNext := Nat.mul_le_mul_right h.asks.offerSize (show k + 1 ≤ maxOffers from lenLt)
    rw [Nat.add_one_mul] at kNext
    have atIn : at_ + h.asks.offerSize ≤ zeroAt h := by omega
    obtain ⟨s6, hs6⟩ : ∃ t, t = s4.writeU64 (C.run + UInt64.ofNat 32) (UInt64.ofNat (k + 1)) := ⟨_, rfl⟩
    have store6 : storeU64 C.run 32 (UInt64.ofNat k + 1) s4 = .ok () s6 := by
      rw [hs6, UInt64.ofNat_add]
      rfl
    have t6 : Touch C.run (fun o => 32 ≤ o ∧ o < 40) s4 s6 := hs6 ▸ touch_word s4 _ (runSmall _ (by omega))
    have all := all4.trans t6
    have inside : ∀ o, ((((24 ≤ o ∧ o < 32) ∨ (48 ≤ o ∧ o < 56)) ∨ (56 ≤ o ∧ o < 64)) ∨
        AskWrites h room at_ (h.legOf C.x i) o) ∨ (32 ≤ o ∧ o < 40) →
        Writable h o ∨ (stackSize h ≤ o ∧ o < stackSize h + room) := by
      intro o q
      rcases q with q | q
      · exact inside4 o q (fun no => nomatch no) (fun _ => lenLt) (.inr traded)
      · unfold Writable
        omega
    have after := carried h C need fits rep cl all inside
    have placed : ∀ w ∈ a.asked.offers ++ [h.asks.offerWords v], Rep.Inside w h.asks.offerSize := fun w there => by
      rcases List.mem_append.mp there with there | there
      · exact rep.placed w there
      · rw [List.mem_singleton.mp there]
        exact fits.offer v
    have apart : ∀ o, ((((24 ≤ o ∧ o < 32) ∨ (48 ≤ o ∧ o < 56)) ∨ (56 ≤ o ∧ o < 64)) ∨
        AskWrites h room at_ (h.legOf C.x i) o) ∨ (32 ≤ o ∧ o < 40) →
        (24 ≤ o ∧ o < 40) ∨ (48 ≤ o ∧ o < 64) ∨ (192 ≤ o ∧ o < 192 + InMemory.bytes σ) ∨
          (at_ ≤ o ∧ o < at_ + h.asks.offerSize) ∨ stackSize h ≤ o := by
      intro o q
      unfold AskWrites at q
      omega
    have stateFits := fits.state
    refine ⟨(), s6, store6, ⟨after.1, ?_, ?_, ?_, placed, ?_, ?_, ?_, ?_, ?_, ?_, after.2.2.2.1,
      fun p lt nd => (passed_reads h C need after.2.1 lt).2 nd,
      after.2.2.2.2.1, after.2.2.2.2.2, after.2.2.1⟩, after.2.1⟩
    · exact (word_kept (t2.trans (t3.trans (writes.trans t6))) (o := 24) (runSmall _ (by omega)) (fun k' q => by
        unfold AskWrites at q
        omega)).trans idWord
    · change s6.readU64 (C.run + 32) = UInt64.ofNat (a.asked.offers ++ [h.asks.offerWords v]).length
      rw [lenNext, hs6]
      exact SvmState.readU64_writeU64_same ..
    · change (a.asked.offers ++ [h.asks.offerWords v]).length ≤ maxOffers
      omega
    · refine Eq.trans ?_ (congrArg UInt64.ofNat foundTIs.symm)
      exact (word_kept (t3.trans (writes.trans t6)) (o := 48) (runSmall _ (by omega)) (fun k' q => by
        unfold AskWrites at q
        omega)).trans foundTWord
    · refine Eq.trans ?_ (congrArg UInt64.ofNat foundMIs.symm)
      exact (word_kept (writes.trans t6) (o := 56) (runSmall _ (by omega)) (fun k' q => by
        unfold AskWrites at q
        omega)).trans foundMWord
    · have := fits.read
      exact (value_kept all (o := 96) (runSmall _ (by omega)) (fun k' q => by
        have := apart k' q
        omega)).trans rep.read
    · exact (value_kept t6 (o := 192) (runSmall _ (by omega)) (fun k' q => by omega)).trans stored
    · intro j lt8
      change readByteArray s6 _ _ = match (a.asked.offers ++ [h.asks.offerWords v])[j]? with
        | some w => put (zeros h.asks.offerSize) 0 w
        | none => zeros h.asks.offerSize
      have jIn := Nat.mul_le_mul_right h.asks.offerSize (show j + 1 ≤ maxOffers from lt8)
      rw [Nat.add_one_mul] at jIn
      by_cases here : j = k
      · subst here
        rw [← hat]
        have got : (a.asked.offers ++ [h.asks.offerWords v])[j]? = some (h.asks.offerWords v) := by
          rw [List.getElem?_append_right (by omega), ← hk, Nat.sub_self]
          rfl
        rw [got]
        have empty : readByteArray s3 (C.run + UInt64.ofNat at_) h.asks.offerSize = zeros h.asks.offerSize := by
          rw [bytes_kept t13 (o := at_) (len := h.asks.offerSize) (runSmall _ (by omega))
            (fun k' q => by omega), hat, rep.offers j lt8, List.getElem?_eq_none (by omega)]
        exact (bytes_kept t6 (o := at_) (len := h.asks.offerSize) (runSmall _ (by omega))
          (fun k' q => by omega)).trans (offerIs _ rfl empty)
      · have got : (a.asked.offers ++ [h.asks.offerWords v])[j]? = a.asked.offers[j]? := by
          rcases Nat.lt_or_ge j k with lo | hi
          · exact List.getElem?_append_left (by omega)
          · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]
        rw [got]
        have clear : j * h.asks.offerSize + h.asks.offerSize ≤ k * h.asks.offerSize ∨
            k * h.asks.offerSize + h.asks.offerSize ≤ j * h.asks.offerSize := by
          rcases Nat.lt_or_gt_of_ne here with lo | hi
          · have := Nat.mul_le_mul_right h.asks.offerSize (show j + 1 ≤ k from lo)
            rw [Nat.add_one_mul] at this
            exact .inl this
          · have := Nat.mul_le_mul_right h.asks.offerSize (show k + 1 ≤ j from hi)
            rw [Nat.add_one_mul] at this
            exact .inr this
        rw [bytes_kept all (o := 384 + h.asks.headSize + j * h.asks.offerSize) (len := h.asks.offerSize)
          (runSmall _ (by omega)) (fun k' q => by
            have := apart k' q
            omega)]
        exact rep.offers j lt8
    · exact (bytes_kept all (o := 384) (len := h.asks.headSize) (runSmall _ (by omega)) (fun k' q => by
        have := apart k' q
        omega)).trans rep.head

end
end LeanSVM.Verify.OfferCall.Ask
