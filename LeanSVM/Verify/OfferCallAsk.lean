import LeanSVM.Verify.OfferCallMarket

/-!
# One turn of the ask loop of an `OfferCall` (`lean-svm#188`)

`askBody` succeeds exactly when `askStep` does, and then the stack holds what `askStep` gives.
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

theorem body (need : Needs h C) (room i : Nat) (base s : SvmState) (a : Ask α σ) (lt : i < C.x.rest.length)
    (fits : Fits h room) (rep : AskRep h C room base s a) (cl : Clean h C s) :
    Matches (askBody h (C.b.slotPtr (n + i)) (C.table h.reads.taker) (C.table h.reads.maker) C.run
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
    refine step_err (code := h.reads.err) (s' := s) ?_
    rw [marker, full]
    rfl
  | false =>
  have reads := readsOf full
  refine step_ok (v := ()) (s' := s) (by
      rw [marker, full]
      rfl) ?_
  have pidWord : loadU64 C.run 0 s = .ok C.pidPtr s := by
    rw [← rep.fixed.pidWord]
    rfl
  refine step_ok pidWord ?_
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
  have market := fits.market
  rw [askStep_eq h C a e i full]
  refine Matches.bind (passed_matches h C need market.2.1 market.1 reads rep.fixed.pid small) ?_
  rintro _ _ t - ⟨same, least⟩
  rw [same]
  clear same t
  have few := fits.backRefs
  have refSlot : ∀ (k : Nat) (lt : k < h.reads.backRefs.length),
      s.readU64 (C.run + (64 + UInt64.ofNat (8 * k))) =
        AccountView.keyPtr (C.b.slotPtr (C.decl h.reads.backRefs[k].2)) := by
    intro k lt
    have := cl.refs k lt
    rwa [UInt64.ofNat_add, show UInt64.ofNat 64 = 64 from rfl] at this
  refine Matches.bind (refs_matches (fun j => C.b.slotPtr (C.decl j)) C.x (e := e) h.reads.backRefs refSlot
    (fun r mem => ?_)) ?_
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
  have at1 := carried h C need fits rep cl t1 w1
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
  have at3 := carried h C need fits rep cl t13 w13
  have touch3 := t13.mono w13
  have within3 : ∀ o, Writable h o → o < stackSize h := fun o w => writable_within h w
  have on' := runSmall _ (Nat.le_refl (stackSize h))
  -- the leg
  have ixLoad : loadU64 C.run 40 s3 = .ok C.ixPtr s3 := by
    rw [← rep.fixed.ixWord, show s.readU64 (C.run + 40) = s3.readU64 (C.run + 40) from
      (word_kept t13 (o := 40) (runSmall _ (by omega)) (fun k q => by omega)).symm]
    rfl
  have ixW : Window s3 C.ixPtr C.x.ix := window_kept touch3 within3 on' rep.fixed.ix need.ixHigh
  have legIn : h.reads.legFirst + i * ll + ll ≤ C.x.ix.size := by
    have := Nat.mul_le_mul_right ll (show i + 1 ≤ C.x.rest.length by omega)
    rw [Nat.add_one_mul] at this
    have := rep.fixed.ixRoom
    omega
  have legRun : legAt h C.run (UInt64.ofNat i) s3 = .ok (h.legOf C.x i) s3 := by
    unfold legAt
    rw [CheckedDispatch.bind_ok ixLoad]
    rw [show C.ixPtr + UInt64.ofNat h.reads.legFirst + UInt64.ofNat i * UInt64.ofNat ll =
      C.ixPtr + UInt64.ofNat (h.reads.legFirst + i * ll) by
        rw [UInt64.ofNat_add, UInt64.ofNat_mul, UInt64.add_assoc]]
    refine PassedWalk.View.run_window h.reads.leg (ixW.sub _ ll legIn) ?_
    rw [ByteArray.size_extract]
    omega
  refine step_ok legRun ?_
  have readLoad : InMemory.load (α := α) (C.run + 96) s3 = .ok a.asked.read s3 := by
    rw [InMemory.load_eq, ← rep.read]
    have := fits.read
    exact congrArg (SvmStep.ok · s3) (value_kept t13 (o := 96) (runSmall _ (by omega)) (fun k q => by omega))
  refine step_ok readLoad ?_
  have dataHere : Window s3 (AccountView.dataPtr (C.b.slotPtr (n + i))) e.acct.data := by
    have := (at3.2.2.2.1 i lt (by
        rw [he]
        exact full)).2
    rwa [he] at this
  have rowRun : h.reads.row.run (AccountView.dataPtr (C.b.slotPtr (n + i))) s3 =
      .ok (h.reads.row.eval e.acct.data) s3 :=
    PassedWalk.View.run_window _ dataHere (by
        have := market.2.2.1
        omega)
  refine step_ok rowRun ?_
  have zeroKept : readByteArray s3 (C.run + UInt64.ofNat (zeroAt h)) lr = zeros lr := by
    rw [bytes_kept t13 (o := zeroAt h) (len := lr) (runSmall _ size) (fun k q => by omega)]
    exact rep.fixed.zero
  have zeroFit : (C.run + UInt64.ofNat (zeroAt h)).toNat + lr < 2 ^ 64 := by
    rw [at_run (runSmall _ (by omega))]
    have : STACK_MEM_HI.toNat < 2 ^ 63 := by decide
    have := runSmall _ size
    omega
  have posT := position_window h at3.2.2.2.2.1.2 need.takerHolds fits.taker.size.1 zeroKept zeroFit jtLt
  have posM := position_window h at3.2.2.2.2.2.2 need.makerHolds fits.maker.size.1 zeroKept zeroFit jmLt
  refine step_ok posT ?_
  refine step_ok posM ?_
  have stateLoad : InMemory.load (α := σ) (C.run + 192) s3 = .ok a.asked.state s3 := by
    rw [InMemory.load_eq, ← rep.state]
    have := fits.state
    exact congrArg (SvmStep.ok · s3) (value_kept t13 (o := 192) (runSmall _ (by omega)) (fun k q => by omega))
  refine step_ok stateLoad ?_
  have model : h.askOne C.x a.asked (e, i) =
      (h.asks.look a.asked.state a.asked.read (h.legOf C.x i) (h.reads.row.eval e.acct.data)
        (h.positionAt h.reads.taker (C.x.acct h.reads.taker.acc).data jt)
        (h.positionAt h.reads.maker (C.x.acct h.reads.maker.acc).data jm)).eval >>= fun st =>
      if h.traded C.x i then
        (h.asks.offer st a.asked.read (h.legOf C.x i) (h.reads.row.eval e.acct.data)
          (h.positionAt h.reads.taker (C.x.acct h.reads.taker.acc).data jt)
          (h.positionAt h.reads.maker (C.x.acct h.reads.maker.acc).data jm)).eval >>= fun w =>
        .ok { a.asked with offers := a.asked.offers ++ [h.asks.offerWords w], state := st }
      else .ok { a.asked with state := st } := by
    unfold OfferCall.askOne
    dsimp only
    rw [ft, fm]
    rfl
  rw [model]
  cases looked : (h.asks.look a.asked.state a.asked.read (h.legOf C.x i) (h.reads.row.eval e.acct.data)
      (h.positionAt h.reads.taker (C.x.acct h.reads.taker.acc).data jt)
      (h.positionAt h.reads.maker (C.x.acct h.reads.maker.acc).data jm)).eval with
  | error code =>
    refine step_err (code := code) (s' := s3) ?_
    rw [Scalar.valid, looked]
    rfl
  | ok st =>
  refine step_ok (v := st) (s' := s3) (by
      rw [Scalar.valid, looked]
      rfl) ?_
  have bindOk : ∀ {β δ : Type} (x : β) (f : β → Except UInt64 δ), (Except.ok x >>= f) = f x := fun _ _ => rfl
  simp only [bindOk]
  have stateFits := fits.state
  obtain ⟨s4, hs4⟩ : ∃ t, t = InMemory.write s3 (C.run + UInt64.ofNat 192) st := ⟨_, rfl⟩
  have store4 : InMemory.store (C.run + 192) st s3 = .ok () s4 := by
    rw [InMemory.store_eq, hs4]
    rfl
  refine step_ok store4 ?_
  have t4 : Touch C.run (fun k => 192 ≤ k ∧ k < 192 + InMemory.bytes σ) s3 s4 :=
    hs4 ▸ touch_value s3 st (runSmall _ (by omega))
  have stored : (InMemory.read s4 (C.run + 192) : σ) = st := by
    rw [hs4]
    refine InMemory.read_write s3 _ st ?_
    change (C.run + UInt64.ofNat 192).toNat + _ < _
    rw [at_run (runSmall _ (by omega))]
    have : STACK_MEM_HI.toNat < 2 ^ 63 := by decide
    have := runSmall (192 + InMemory.bytes σ) (by omega)
    omega
  -- the words written so far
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
  have headSize : 384 + h.asks.headSize ≤ zeroAt h := by
      unfold zeroAt
      omega
  have same : (h.reads.size (h.legOf C.x i) != 0) = h.traded C.x i := rfl
  rw [same]
  cases traded : h.traded C.x i with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    have few' : ¬ maxOffers < a.asked.offers.length := Nat.not_lt.mpr rep.few
    change Matches (.ok () s4) (if maxOffers < a.asked.offers.length then .error h.reads.err else .ok _) _
    rw [ite_eq_right few']
    have all := t13.trans t4
    have inside : ∀ o, (((24 ≤ o ∧ o < 32) ∨ (48 ≤ o ∧ o < 56)) ∨ (56 ≤ o ∧ o < 64)) ∨
        (192 ≤ o ∧ o < 192 + InMemory.bytes σ) → Writable h o := by
      intro o q
      unfold Writable
      omega
    have after := carried h C need fits rep cl all inside
    refine ⟨(), s4, rfl, ⟨after.1, ?_, ?_, rep.few, rep.placed, ?_, ?_, ?_, stored, ?_, ?_, after.2.2.2.1,
      fun p lt nd => (passed_reads h C need after.2.1 lt).2 nd,
      after.2.2.2.2.1, after.2.2.2.2.2, after.2.2.1⟩, after.2.1⟩
    · exact (word_kept ((t2.trans t3).trans t4) (o := 24) (runSmall _ (by omega)) (fun k q => by omega)).trans
        idWord
    · exact (word_kept all (o := 32) (runSmall _ (by omega)) (fun k q => by omega)).trans rep.used
    · refine Eq.trans ?_ (congrArg UInt64.ofNat foundTIs.symm)
      exact (word_kept (t3.trans t4) (o := 48) (runSmall _ (by omega)) (fun k q => by omega)).trans foundTWord
    · refine Eq.trans ?_ (congrArg UInt64.ofNat foundMIs.symm)
      exact (word_kept t4 (o := 56) (runSmall _ (by omega)) (fun k q => by omega)).trans foundMWord
    · have := fits.read
      exact (value_kept all (o := 96) (runSmall _ (by omega)) (fun k q => by omega)).trans rep.read
    · intro j lt8
      have := Nat.mul_le_mul_right h.asks.offerSize (show j + 1 ≤ maxOffers from lt8)
      rw [Nat.add_one_mul] at this
      have z : zeroAt h = 384 + h.asks.headSize + maxOffers * h.asks.offerSize := rfl
      rw [bytes_kept all (o := 384 + h.asks.headSize + j * h.asks.offerSize) (len := h.asks.offerSize)
        (runSmall _ (by omega)) (fun k q => by omega)]
      exact rep.offers j lt8
    · exact (bytes_kept all (o := 384) (len := h.asks.headSize) (runSmall _ (by omega))
        (fun k q => by omega)).trans rep.head
  | true =>
    simp only [↓reduceIte]
    have usedLoad : loadU64 C.run 32 s4 = .ok (UInt64.ofNat a.asked.offers.length) s4 := by
      rw [← rep.used, show s.readU64 (C.run + 32) = s4.readU64 (C.run + 32) from
        (word_kept (t13.trans t4) (o := 32) (runSmall _ (by omega)) (fun k q => by omega)).symm]
      rfl
    refine step_ok usedLoad (step_require (fun room8 => ?_) (fun full8 => ?_))
    case refine_2 =>
      have : ¬ a.asked.offers.length < maxOffers := by
        intro x
        have := rep.few
        have : UInt64.ofNat a.asked.offers.length < UInt64.ofNat maxOffers := by
          refine UInt64.lt_iff_toNat_lt.mpr ?_
          have b1 : a.asked.offers.length < 2 ^ 64 := by
            have : maxOffers = 8 := rfl
            omega
          have b2 : maxOffers < 2 ^ 64 := by decide
          rw [UInt64.toNat_ofNat_of_lt' b1, UInt64.toNat_ofNat_of_lt' b2]
          exact x
        exact of_decide_eq_false full8 this
      cases offered : (h.asks.offer st a.asked.read (h.legOf C.x i) (h.reads.row.eval e.acct.data)
          (h.positionAt h.reads.taker (C.x.acct h.reads.taker.acc).data jt)
          (h.positionAt h.reads.maker (C.x.acct h.reads.maker.acc).data jm)).eval with
      | error code => exact ⟨code, rfl⟩
      | ok w =>
        refine ⟨h.reads.err, ?_⟩
        simp only [Bind.bind, Except.bind]
        rw [ite_eq_left (by
            rw [List.length_append, List.length_singleton]
            omega)]
    have lenLt : a.asked.offers.length < maxOffers := by
      have lt' := UInt64.lt_iff_toNat_lt.mp (of_decide_eq_true room8)
      have b1 : a.asked.offers.length < 2 ^ 64 := by
        have : maxOffers = 8 := rfl
        have := rep.few
        omega
      have b2 : maxOffers < 2 ^ 64 := by decide
      rwa [UInt64.toNat_ofNat_of_lt' b1, UInt64.toNat_ofNat_of_lt' b2] at lt'
    cases offered : (h.asks.offer st a.asked.read (h.legOf C.x i) (h.reads.row.eval e.acct.data)
        (h.positionAt h.reads.taker (C.x.acct h.reads.taker.acc).data jt)
        (h.positionAt h.reads.maker (C.x.acct h.reads.maker.acc).data jm)).eval with
    | error code =>
      refine step_err (code := code) (s' := s4) ?_
      rw [Scalar.valid, offered]
      rfl
    | ok w =>
    refine step_ok (v := w) (s' := s4) (by
        rw [Scalar.valid, offered]
        rfl) ?_
    have lenNext : ¬ maxOffers < (a.asked.offers ++ [h.asks.offerWords w]).length := by
      rw [List.length_append, List.length_singleton]
      omega
    simp only [Bind.bind, Except.bind]
    rw [ite_eq_right lenNext]
    generalize hlen : a.asked.offers.length = k at lenLt usedLoad ⊢
    have kIn := Nat.mul_le_mul_right h.asks.offerSize (show k + 1 ≤ maxOffers from lenLt)
    rw [Nat.add_one_mul] at kIn
    have z : zeroAt h = 384 + h.asks.headSize + maxOffers * h.asks.offerSize := rfl
    obtain ⟨at_, hat⟩ : ∃ x, x = 384 + h.asks.headSize + k * h.asks.offerSize := ⟨_, rfl⟩
    have atIn : at_ + h.asks.offerSize ≤ zeroAt h := by omega
    have address : C.run + UInt64.ofNat (384 + h.asks.headSize) +
        UInt64.ofNat k * UInt64.ofNat h.asks.offerSize = C.run + UInt64.ofNat at_ := by
      rw [hat, UInt64.ofNat_add (384 + h.asks.headSize), UInt64.ofNat_mul, UInt64.add_assoc]
    obtain ⟨s5, hs5⟩ : ∃ t, t = Contract.writeWords (C.run + UInt64.ofNat at_) s4 (h.asks.offerWords w).words :=
      ⟨_, rfl⟩
    have emitted : (h.asks.offerWords w).emit (C.run + UInt64.ofNat (384 + h.asks.headSize) +
        UInt64.ofNat k * UInt64.ofNat h.asks.offerSize) (pure ()) s4 = .ok () s5 := by
      rw [address, hs5]
      exact PassedWalk.emit_run _ _ _
    refine step_ok emitted ?_
    have t5 : Touch C.run (fun o => at_ ≤ o ∧ o < at_ + h.asks.offerSize) s4 s5 :=
      hs5 ▸ touch_words s4 _ (fits.offer w) (runSmall _ (by omega))
    obtain ⟨s6, hs6⟩ : ∃ t, t = s5.writeU64 (C.run + UInt64.ofNat 32) (UInt64.ofNat (k + 1)) := ⟨_, rfl⟩
    have store6 : storeU64 C.run 32 (UInt64.ofNat k + 1) s5 = .ok () s6 := by
      rw [hs6, UInt64.ofNat_add]
      rfl
    have t6 : Touch C.run (fun o => 32 ≤ o ∧ o < 40) s5 s6 := hs6 ▸ touch_word s5 _ (runSmall _ (by omega))
    have all := ((t13.trans t4).trans t5).trans t6
    have inside : ∀ o, (((((24 ≤ o ∧ o < 32) ∨ (48 ≤ o ∧ o < 56)) ∨ (56 ≤ o ∧ o < 64)) ∨
        (192 ≤ o ∧ o < 192 + InMemory.bytes σ)) ∨ (at_ ≤ o ∧ o < at_ + h.asks.offerSize)) ∨
        (32 ≤ o ∧ o < 40) → Writable h o := by
      intro o q
      unfold Writable
      omega
    have after := carried h C need fits rep cl all inside
    have placed : ∀ v ∈ a.asked.offers ++ [h.asks.offerWords w], Rep.Inside v h.asks.offerSize := fun v at_ => by
      rcases List.mem_append.mp at_ with at_ | at_
      · exact rep.placed v at_
      · rw [List.mem_singleton.mp at_]
        exact fits.offer w
    refine ⟨(), s6, store6, ⟨after.1, ?_, ?_, ?_, placed, ?_, ?_, ?_, ?_, ?_, ?_, after.2.2.2.1,
      fun p lt nd => (passed_reads h C need after.2.1 lt).2 nd,
      after.2.2.2.2.1, after.2.2.2.2.2, after.2.2.1⟩, after.2.1⟩
    · exact (word_kept ((((t2.trans t3).trans t4).trans t5).trans t6) (o := 24) (runSmall _ (by omega))
        (fun k q => by omega)).trans idWord
    · change s6.readU64 (C.run + 32) = UInt64.ofNat (a.asked.offers ++ [h.asks.offerWords w]).length
      rw [List.length_append, List.length_singleton, hlen, hs6]
      exact SvmState.readU64_writeU64_same ..
    · change (a.asked.offers ++ [h.asks.offerWords w]).length ≤ maxOffers
      exact Nat.le_of_not_lt lenNext
    · refine Eq.trans ?_ (congrArg UInt64.ofNat foundTIs.symm)
      exact (word_kept (((t3.trans t4).trans t5).trans t6) (o := 48) (runSmall _ (by omega))
        (fun k q => by omega)).trans foundTWord
    · refine Eq.trans ?_ (congrArg UInt64.ofNat foundMIs.symm)
      exact (word_kept ((t4.trans t5).trans t6) (o := 56) (runSmall _ (by omega))
        (fun k q => by omega)).trans foundMWord
    · have := fits.read
      exact (value_kept all (o := 96) (runSmall _ (by omega)) (fun k q => by omega)).trans rep.read
    · exact (value_kept (t5.trans t6) (o := 192) (runSmall _ (by omega)) (fun k q => by omega)).trans stored
    · intro j lt8
      change readByteArray s6 _ _ = match (a.asked.offers ++ [h.asks.offerWords w])[j]? with
        | some w => put (zeros h.asks.offerSize) 0 w
        | none => zeros h.asks.offerSize
      have jIn := Nat.mul_le_mul_right h.asks.offerSize (show j + 1 ≤ maxOffers from lt8)
      rw [Nat.add_one_mul] at jIn
      by_cases here : j = k
      · subst here
        rw [← hat]
        have got : (a.asked.offers ++ [h.asks.offerWords w])[j]? = some (h.asks.offerWords w) := by
          rw [List.getElem?_append_right (by omega), hlen, Nat.sub_self]
          rfl
        rw [got]
        have empty : readByteArray s4 (C.run + UInt64.ofNat at_) h.asks.offerSize = zeros h.asks.offerSize := by
          rw [bytes_kept (t13.trans t4) (o := at_) (len := h.asks.offerSize) (runSmall _ (by omega))
            (fun k q => by omega), hat, rep.offers j lt8, List.getElem?_eq_none (by omega)]
        have zs : (zeros h.asks.offerSize).size = h.asks.offerSize := Array.size_replicate ..
        have fit : (C.run + UInt64.ofNat at_).toNat + (zeros h.asks.offerSize).size < 2 ^ 64 := by
          rw [zs, at_run (runSmall _ (by omega))]
          have : STACK_MEM_HI.toNat < 2 ^ 63 := by decide
          have := runSmall (at_ + h.asks.offerSize) (by omega)
          omega
        have written := DslCreateRecord.writeWords_read (p := C.run + UInt64.ofNat at_)
          (h.asks.offerWords w).words s4 (zeros h.asks.offerSize) fit (by
              rw [zs]
              exact fits.offer w)
          (by
              rw [zs]
              exact empty)
        rw [zs, ← hs5] at written
        refine (bytes_kept t6 (o := at_) (len := h.asks.offerSize) (runSmall _ (by omega))
          (fun k q => by omega)).trans (written.trans ?_)
        change _ = applyWordsBytes _ ((h.asks.offerWords w).words.map fun p => (p.1 + UInt64.ofNat 0, p.2))
        rw [List.map_congr_left (g := id) (fun p _ => by
          rw [show UInt64.ofNat 0 = 0 from rfl, UInt64.add_zero]
          rfl), List.map_id]
      · have got : (a.asked.offers ++ [h.asks.offerWords w])[j]? = a.asked.offers[j]? := by
          rcases Nat.lt_or_ge j k with lo | hi
          · exact List.getElem?_append_left (by omega)
          · rw [List.getElem?_eq_none (by
              rw [List.length_append, List.length_singleton]
              omega),
              List.getElem?_eq_none (by omega)]
        rw [got]
        have apart : j * h.asks.offerSize + h.asks.offerSize ≤ k * h.asks.offerSize ∨
            k * h.asks.offerSize + h.asks.offerSize ≤ j * h.asks.offerSize := by
          rcases Nat.lt_or_gt_of_ne here with lo | hi
          · have := Nat.mul_le_mul_right h.asks.offerSize (show j + 1 ≤ k from lo)
            rw [Nat.add_one_mul] at this
            exact .inl this
          · have := Nat.mul_le_mul_right h.asks.offerSize (show k + 1 ≤ j from hi)
            rw [Nat.add_one_mul] at this
            exact .inr this
        rw [bytes_kept all (o := 384 + h.asks.headSize + j * h.asks.offerSize) (len := h.asks.offerSize)
          (runSmall _ (by omega)) (fun k q => by omega)]
        exact rep.offers j lt8
    · exact (bytes_kept all (o := 384) (len := h.asks.headSize) (runSmall _ (by omega))
        (fun k q => by omega)).trans rep.head

end
end LeanSVM.Verify.OfferCall.Ask
