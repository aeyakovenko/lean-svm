import LeanSVM.Verify.OfferCallTouch

/-!
# One passed market in the ask loop of an `OfferCall` (`lean-svm#188`)

`passed_matches`, `refs_matches`: the compiled checks on it succeed exactly when `admit` does. `carried`: a turn of the
loop that writes only its own words keeps `AskRep`. `Needs` lists what the set-up supplies besides `AskRep`.
-/
set_option autoImplicit false
namespace LeanSVM.Verify.OfferCall.Ask
open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.HandlerContract LeanSVM.Verify.VerifiedHandler
  LeanSVM.Verify.DslLifecycle ConstructiveChainAuto
open LeanSVM.Verify.PassedWalk (Window Table checkPassed checkRefs)
open LeanSVM.Verify.OfferCall.OfferCall LeanSVM.Verify.OfferCall.Rep

/-! ## What part A has to supply -/

structure Needs {n : Nat} {len : UInt64} {la lr lm ll : Nat} {α M P L A γ σ o ρ τ φ π μ κ : Type}
    [InMemory α] [InMemory σ] [InMemory γ] (h : OfferCall n len la lr lm ll α M P L A γ σ o ρ τ φ π μ κ)
    {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}
    (C : Ctx n c ms sg ix pid) : Prop where
  rest : C.x.rest = trailingEntries c ms sg n
  static : Static h C
  ixHigh : STACK_MEM_HI.toNat ≤ C.ixPtr.toNat
  pidHigh : STACK_MEM_HI.toNat ≤ C.pidPtr.toNat
  pidSmall : C.pidPtr.toNat + 32 ≤ 2 ^ 64
  signer : h.reads.market.signer = false
  magic : h.reads.market.magic = none
  tag : ∀ off v, h.reads.market.tag = some (off, v) → off.toNat + 4 ≤ h.reads.market.minSize.toNat
  backRefs : ∀ r ∈ h.reads.backRefs, r.1.toNat + 32 ≤ h.reads.market.minSize.toNat
  taker : Shape h.reads.taker
  maker : Shape h.reads.maker
  takerHolds : OfferCall.Inside h.reads.taker (C.x.acct h.reads.taker.acc).data
  makerHolds : OfferCall.Inside h.reads.maker (C.x.acct h.reads.maker.acc).data

/-- Nothing in the accounts has been written, and the frame holds the pointers to the `backRefs` keys. -/
structure Clean {n : Nat} {len : UInt64} {la lr lm ll : Nat} {α M P L A γ σ o ρ τ φ π μ κ : Type}
    (h : OfferCall n len la lr lm ll α M P L A γ σ o ρ τ φ π μ κ)
    {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}
    (C : Ctx n c ms sg ix pid) (s : SvmState) : Prop where
  clean : MemStackOr C.b.sPre s (fun _ => False)
  refs : ∀ j (lt : j < h.reads.backRefs.length),
    s.readU64 (C.run + UInt64.ofNat (64 + 8 * j)) =
      AccountView.keyPtr (C.b.slotPtr (C.decl h.reads.backRefs[j].2))

/-! ## The checks on one market -/

section
variable {n : Nat} {len : UInt64} {la lr lm ll : Nat} {α M P L A γ σ o ρ τ φ π μ κ : Type}
  [InMemory α] [InMemory σ] [InMemory γ]
  (h : OfferCall n len la lr lm ll α M P L A γ σ o ρ τ φ π μ κ)
  {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}
  (C : Ctx n c ms sg ix pid)

theorem refs_model (x : Query.Inputs (Fin n)) (e : TrailEntry) : ∀ refs : List (UInt64 × Fin n),
    (forIn refs PUnit.unit (fun r _ =>
      if (byteArrayReadPubkey e.acct.data r.1.toNat != x.key r.2) = true then
        (do
          let _ ← (.error Err.invalidAccountData : Except UInt64 PUnit)
          pure (ForInStep.yield PUnit.unit))
      else pure (ForInStep.yield PUnit.unit)) : Except UInt64 PUnit) =
      if ∀ r ∈ refs, byteArrayReadPubkey e.acct.data r.1.toNat = x.key r.2 then .ok PUnit.unit
      else .error Err.invalidAccountData
  | [] => by
      simp
      rfl
  | r :: rest => by
    rw [List.forIn_cons]
    by_cases here : byteArrayReadPubkey e.acct.data r.1.toNat = x.key r.2
    · have no : (byteArrayReadPubkey e.acct.data r.1.toNat != x.key r.2) = false := by
        rw [bne, PassedWalk.key_beq, decide_eq_true here]
        rfl
      rw [no]
      simp only [Bool.false_eq_true, ↓reduceIte, List.mem_cons, forall_eq_or_imp, here, true_and]
      exact refs_model x e rest
    · have yes : (byteArrayReadPubkey e.acct.data r.1.toNat != x.key r.2) = true := by
        rw [bne, PassedWalk.key_beq, decide_eq_false here]
        rfl
      rw [yes]
      simp only [↓reduceIte, List.mem_cons, forall_eq_or_imp, here, false_and]
      rfl

omit [InMemory α] [InMemory σ] [InMemory γ] in
theorem admit_eq (x : Query.Inputs (Fin n)) (e : TrailEntry) (full : e.dup = false) :
    h.admit x e = match (h.reads.market.check (l := len.toNat) none).eval (x.extend e) with
      | .error c => .error c
      | .ok () => if ∀ r ∈ h.reads.backRefs, byteArrayReadPubkey e.acct.data r.1.toNat = x.key r.2 then .ok ()
          else .error Err.invalidAccountData := by
  unfold OfferCall.admit
  rw [full]
  simp only [Bool.false_eq_true, ↓reduceIte]
  cases (h.reads.market.check (l := len.toNat) none).eval (x.extend e) with
  | error _ => rfl
  | ok u =>
    have m := refs_model x e h.reads.backRefs
    simp only [Bind.bind, Except.bind, Pure.pure, Except.pure] at m ⊢
    by_cases all : ∀ r ∈ h.reads.backRefs, byteArrayReadPubkey e.acct.data r.1.toNat = x.key r.2
    · simp only [ite_eq_left all] at m ⊢
      rw [m]
    · simp only [ite_eq_right all] at m ⊢
      rw [m]

theorem passed_matches (need : Needs h C) (owner : h.reads.market.owner = .program)
    (writable : h.reads.market.writable = true) {s : SvmState} {acc pidPtr : Ptr} {e : TrailEntry}
    (reads : ReadsAs s acc e) (pidIs : readPubkey s pidPtr = C.x.pid) (small : e.acct.data.size < 2 ^ 64) :
    Matches (checkPassed h.reads.market acc pidPtr s) ((h.reads.market.check (l := len.toNat) none).eval (C.x.extend e))
      (fun _ _ t => t = s ∧ h.reads.market.minSize.toNat ≤ e.acct.data.size) := by
  have tagFits : ∀ off v, h.reads.market.tag = some (off, v) → off.toNat + 4 ≤ h.reads.market.minSize.toNat := need.tag
  have back : ∀ post, checkPassed h.reads.market acc pidPtr s = .ok () post →
      post = s ∧ h.reads.market.Sat (C.x.extend e) none := by
    intro post run
    obtain ⟨same, lamports, w, own, least, exact_, tag⟩ :=
      PassedWalk.checkPassed_ok reads pidIs h.reads.market small tagFits run
    refine ⟨same, ?_⟩
    constructor
    · exact fun _ => w
    · intro f
      rw [need.signer] at f
      cases f
    · rw [owner]
      exact own
    · exact fun _ => least
    · intro off v f
      rw [need.magic] at f
      cases f
    · exact tag
    · exact fun _ => lamports
    · exact exact_
  cases ev : (h.reads.market.check (l := len.toNat) none).eval (C.x.extend e) with
  | ok u =>
    cases u
    have sat := (AccountSpec.check_eval_ok_iff none h.reads.market (C.x.extend e)).mp ev
    have least : h.reads.market.minSize ≤ UInt64.ofNat e.acct.data.size := by
      by_cases z : h.reads.market.minSize > 0
      · exact sat.minSize z
      · refine UInt64.le_iff_toNat_le.mpr (Nat.le_trans (Nat.le_of_not_lt ?_) (Nat.zero_le _))
        exact fun p => z (UInt64.lt_iff_toNat_lt.mpr p)
    have size : h.reads.market.minSize.toNat ≤ e.acct.data.size := sat.minSize_le
    refine ⟨(), s, PassedWalk.checkPassed_runs reads pidIs h.reads.market
      (sat.lamports (by
          rw [owner]
          rfl)) (sat.writable writable) ?_ least sat.exactSize (fun off v f => ?_), rfl, size⟩
    · have own := sat.owner
      rw [owner] at own
      exact own
    · refine ⟨sat.tag off v f, ?_⟩
      have := tagFits off v f
      change off.toNat + 4 ≤ _
      rw [UInt64.toNat_ofNat_of_lt' small]
      omega
  | error code =>
    cases run : checkPassed h.reads.market acc pidPtr s with
    | ok u post =>
      cases u
      have := (AccountSpec.check_eval_ok_iff (l := len.toNat) none h.reads.market (C.x.extend e)).mpr (back post run).2
      rw [ev] at this
      cases this
    | err code' s' => exact ⟨code', s', rfl⟩

theorem refs_matches (slot : Fin n → Ptr) (x : Query.Inputs (Fin n)) {s : SvmState} {data run : Ptr}
    {e : TrailEntry} (refs : List (UInt64 × Fin n))
    (keys : ∀ (k : Nat) (lt : k < refs.length), s.readU64 (run + (64 + UInt64.ofNat (8 * k))) =
      AccountView.keyPtr (slot refs[k].2))
    (same : ∀ r ∈ refs, readPubkey s (data + r.1) = byteArrayReadPubkey e.acct.data r.1.toNat ∧
      readPubkey s (AccountView.keyPtr (slot r.2)) = x.key r.2)
    (inside : ∀ r ∈ refs, 0x400000000 ≤ (AccountView.keyPtr (slot r.2)).toNat ∧
      (AccountView.keyPtr (slot r.2)).toNat + 32 < 2 ^ 64) :
    Matches (checkRefs refs 64 data run s)
      (if ∀ r ∈ refs, byteArrayReadPubkey e.acct.data r.1.toNat = x.key r.2 then .ok ()
        else .error Err.invalidAccountData : Except UInt64 Unit)
      (fun _ _ t => t = s) := by
  split
  · rename_i all
    refine ⟨(), s, PassedWalk.checkRefs_runs slot refs 64 keys (fun r m => ?_) inside, rfl⟩
    rw [(same r m).1, (same r m).2, all r m]
  · rename_i not
    cases done : checkRefs refs 64 data run s with
    | ok u post =>
      cases u
      obtain ⟨_, eq⟩ := PassedWalk.checkRefs_ok slot refs 64 keys done
      refine absurd (fun r m => ?_) not
      rw [← (same r m).1, ← (same r m).2]
      exact eq r m
    | err code s' => exact ⟨code, s', rfl⟩

/-! ## Where the passed account is -/

theorem slot_high (k : Nat) (le : k ≤ ms.length) :
    STACK_MEM_HI.toNat ≤ (C.b.slotPtr k).toNat ∧ (C.b.slotPtr k).toNat + 40 ≤ 2 ^ 64 := by
  have spec : k ≤ C.b.specs.length := by
      rw [TxSlotBundle.specs, txAccSpecs_length]
      exact le
  have at_ : (C.b.slotPtr k).toNat = ACC_MEM_LO.toNat + 8 + accOffsetNat C.b.specs k :=
    C.b.validInput.accPtr_toNat spec
  have total := accOffsetNat_le_total spec
  have bound := C.b.validInput.noWrap
  change ACC_MEM_LO.toNat + 8 + totalAccsBytes C.b.specs + 8 + (UInt64.ofNat ix.size).toNat + 32 < 2 ^ 64 at bound
  have stack : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  omega

theorem key_at (k : Nat) (le : k ≤ ms.length) :
    STACK_MEM_HI.toNat ≤ (AccountView.keyPtr (C.b.slotPtr k)).toNat ∧
      (AccountView.keyPtr (C.b.slotPtr k)).toNat + 32 ≤ 2 ^ 64 := by
  have h := slot_high C k le
  have e : (AccountView.keyPtr (C.b.slotPtr k)).toNat = (C.b.slotPtr k).toNat + 8 := by
    change (C.b.slotPtr k + 8).toNat = _
    exact u64_add_toNat_noWrap (by
        change _ + 8 < _
        omega)
  omega

/-- Passed account `p` as `x` says, in every state that has the accounts as they were. -/
theorem passed_reads (need : Needs h C) {t : SvmState} (cl : Clean h C t) {p : Nat} (lt : p < C.x.rest.length) :
    (∀ err, AccountView.requireNonDup (C.b.slotPtr (n + p)) err t =
      if C.x.rest[p].dup then .err err t else .ok () t) ∧
      (C.x.rest[p].dup = false → ReadsAs t (C.b.slotPtr (n + p)) C.x.rest[p]) := by
  have inMs : n + p < ms.length := by
      have := C.enough
      omega
  have entry : C.x.rest[p] = trailingEntry c ms sg ⟨n + p, inMs⟩ := by simp [need.rest, trailingEntries]
  have split : trailingEntries c ms sg (n + p) = C.x.rest[p] :: trailingEntries c ms sg (n + p + 1) := by
    rw [entry]
    unfold trailingEntries
    rw [List.drop_eq_getElem_cons (by simpa using inMs), List.map_cons, List.getElem_finRange]
    rfl
  have walk := (decodeTrailing (l := 0) C.b (fun z : Empty => z.elim) (fun z => z.elim) cl.clean (Nat.zero_le _)
    (n + p) (Nat.le_of_lt inMs)).restWalk
  change Walks t (C.b.slotPtr (n + p)) (trailingEntries c ms sg (n + p)) at walk
  rw [split] at walk
  exact ⟨walk.1, walk.2.1⟩

/-! ## What the ask loop writes -/

/-- The offsets of the frame that a turn of the ask loop may write. -/
def Writable (h : OfferCall n len la lr lm ll α M P L A γ σ o ρ τ φ π μ κ) (o : Nat) : Prop :=
  (24 ≤ o ∧ o < 40) ∨ (48 ≤ o ∧ o < 64) ∨ (192 ≤ o ∧ o < 288) ∨ (384 + h.asks.headSize ≤ o ∧ o < zeroAt h)

omit [InMemory α] [InMemory σ] [InMemory γ] in
theorem writable_within {o : Nat} (w : Writable h o) : o < stackSize h := by
  unfold Writable at w
  unfold stackSize zeroAt at *
  omega

/-- What writes to those offsets keep. -/
theorem carried {room : Nat} {base s t : SvmState} {a : Ask α σ} (need : Needs h C) (fits : Fits h room)
    (rep : AskRep h C room base s a) (cl : Clean h C s) {Q : Nat → Prop} (touch : Touch C.run Q s t)
    (inside : ∀ o, Q o → Writable h o ∨ (stackSize h ≤ o ∧ o < stackSize h + room)) :
    Fixed h C room t ∧ Clean h C t ∧ Only h C base t ∧
      (∀ p (lt : p < C.x.rest.length), C.x.rest[p].dup = false →
        Rep.Holds C t (C.passed p lt) C.x.rest[p].acct.data) ∧
      Rep.Holds C t (C.decl h.reads.taker.acc) (C.x.acct h.reads.taker.acc).data ∧
      Rep.Holds C t (C.decl h.reads.maker.acc) (C.x.acct h.reads.maker.acc).data := by
  have on := rep.fixed.onStack
  have within : ∀ o, Q o → o < stackSize h + room := fun o q => by
    rcases inside o q with w | w
    · have := writable_within h w
      omega
    · exact w.2
  have on' : C.run.toNat + (stackSize h + room) ≤ STACK_MEM_HI.toNat := by omega
  have size : zeroAt h + lr ≤ stackSize h := by
      unfold stackSize
      omega
  have z384 : 384 ≤ zeroAt h := by
      unfold zeroAt
      omega
  have above : ∀ x : Ptr, STACK_MEM_HI.toNat ≤ x.toNat → t.mem x = s.mem x :=
    touch.above within on'
  have few := fits.backRefs
  have word : ∀ o, o + 8 ≤ stackSize h → (∀ k, Writable h k → k < o ∨ o + 8 ≤ k) →
      t.readU64 (C.run + UInt64.ofNat o) = s.readU64 (C.run + UInt64.ofNat o) :=
    fun o le apart => word_kept touch (by omega) (fun k q => by
      rcases inside k q with w | w
      · exact apart k w
      · omega)
  have low : ∀ o, o + 8 ≤ 24 ∨ (40 ≤ o ∧ o + 8 ≤ 48) ∨ (64 ≤ o ∧ o + 8 ≤ 96) →
      t.readU64 (C.run + UInt64.ofNat o) = s.readU64 (C.run + UInt64.ofNat o) := by
    intro o ho
    refine word o (by omega) (fun k w => ?_)
    unfold Writable at w
    omega
  have held : ∀ (j : Fin ms.length) d, Rep.Holds C s j d → Rep.Holds C t j d := fun j d ⟨nd, w⟩ =>
    ⟨nd, window_kept touch within on' w (PassedWalk.data_bounds nd).1⟩
  have refWord : ∀ j (lt : j < h.reads.backRefs.length),
      t.readU64 (C.run + UInt64.ofNat (64 + 8 * j)) = s.readU64 (C.run + UInt64.ofNat (64 + 8 * j)) :=
    fun j lt => low _ (by omega)
  have declKey : ∀ i : Fin n, readPubkey t (AccountView.keyPtr (C.b.slotPtr (C.decl i))) =
      readPubkey s (AccountView.keyPtr (C.b.slotPtr (C.decl i))) := by
    intro i
    have k := key_at C (C.decl i).val (Nat.le_of_lt (C.decl i).isLt)
    exact key_kept touch within on' k.1 k.2
  have clean : Clean h C t := by
    refine ⟨fun x out => ?_, fun j lt => (refWord j lt).trans (cl.refs j lt)⟩
    rw [above x (Nat.le_of_not_lt fun below => out (.inl below))]
    exact cl.clean x out
  refine ⟨?_, clean, ?_, fun p lt nd => held _ _ (rep.markets p lt nd), held _ _ rep.taker, held _ _ rep.maker⟩
  · refine ⟨on, rep.fixed.passed, fun p lt nd => ?_, fun p lt => (passed_reads h C need clean lt).1,
      fun p lt => nextCursor_slot C.b clean.clean (by
          have := C.enough
          omega),
      (low 0 (by omega)).trans rep.fixed.pidWord,
      (low 8 (by omega)).trans rep.fixed.answers, (low 16 (by omega)).trans rep.fixed.count,
      (low 40 (by omega)).trans rep.fixed.ixWord, fun j lt => (refWord j lt).trans (cl.refs j lt),
      fun i => (declKey i).trans (rep.fixed.declKeys i), ?_, rep.fixed.static, ?_, ?_, rep.fixed.ixRoom⟩
    · have le : n + p ≤ ms.length := by
        have := C.enough
        omega
      have k := key_at C (n + p) le
      rw [key_kept touch within on' k.1 k.2]
      exact rep.fixed.keys p lt nd
    · rw [bytes_kept touch (o := zeroAt h) (len := lr) (by omega)]
      · exact rep.fixed.zero
      · intro k q
        rcases inside k q with w | w
        · unfold Writable at w
          omega
        · omega
    · exact window_kept touch within on' rep.fixed.ix need.ixHigh
    · rw [key_kept touch within on' need.pidHigh need.pidSmall]
      exact rep.fixed.pid
  · refine ⟨?_, fun y high apart => (above y high).trans (rep.only.mem y high apart)⟩
    rw [touch.same, rep.only.same]

/-! ## One turn of the loop -/

/-- What `findAt` returns for the model's `found`. -/
def slotOr (found : Option Nat) (count : UInt64) : UInt64 :=
  match found with
  | some j => UInt64.ofNat j
  | Option.none => count

/-- 1 if there is a record. -/
def one (found : Option Nat) : Nat :=
  match found with
  | some _ => 1
  | Option.none => 0

omit [InMemory α] [InMemory σ] [InMemory γ] in
/-- A position as it lies in memory: a record of the table, or the zero record of the frame. -/
theorem position_window {s : SvmState} {t : Table n} {head none : Ptr} {T : ByteArray} (w : Window s head T)
    (holds : OfferCall.Inside t T) (hl : lr = t.size.toNat) (zero : readByteArray s none lr = zeros lr)
    (fit : none.toNat + lr < 2 ^ 64) {found : Option Nat} (lt : ∀ j, found = some j → j < t.count.toNat) :
    h.reads.position.run (if slotOr found t.count < t.count then head + t.first + slotOr found t.count * t.size
      else none) s = .ok (h.positionAt t T found) s := by
  have size : (zeros lr).size = lr := Array.size_replicate ..
  cases found with
  | none =>
    have e : (if slotOr Option.none t.count < t.count then head + t.first + slotOr Option.none t.count * t.size
        else none) = none := by
      have no : ¬ t.count < t.count := fun x => by
          have := UInt64.lt_iff_toNat_lt.mp x
          omega
      exact ite_eq_right no
    rw [e]
    have window : Window s none (zeros t.size.toNat) := by
      rw [← hl]
      refine ⟨?_, ?_⟩
      · rw [size]
        exact fit
      · rw [size]
        exact zero
    exact PassedWalk.View.run_window h.reads.position window (by
        rw [← hl, size]
        exact Nat.le_refl _)
  | some j =>
    have l := lt j rfl
    have val : (UInt64.ofNat j).toNat = j := UInt64.toNat_ofNat_of_lt' (Nat.lt_trans l t.count.toNat_lt)
    have less : UInt64.ofNat j < t.count := UInt64.lt_iff_toNat_lt.mpr (by omega)
    have e : (if slotOr (some j) t.count < t.count then head + t.first + slotOr (some j) t.count * t.size
        else none) = head + UInt64.ofNat (recAt t j) := by
      change (if UInt64.ofNat j < t.count then head + t.first + UInt64.ofNat j * t.size else none) = _
      rw [ite_eq_left less, record_ptr, val]
    rw [e]
    have inside := rec_le holds l
    have window := w.sub (recAt t j) t.size.toNat inside
    refine PassedWalk.View.run_window h.reads.position window (Nat.le_of_eq ?_)
    change lr = (T.extract (recAt t j) (recAt t j + t.size.toNat)).size
    rw [ByteArray.size_extract]
    omega

theorem found_count {found : Option Nat} {count : UInt64} (lt : ∀ j, found = some j → j < count.toNat) :
    pick (slotOr found count) count 1 0 = UInt64.ofNat (one found) := by
  cases found with
  | none =>
    have no : ¬ count < count := fun x => by
        have := UInt64.lt_iff_toNat_lt.mp x
        omega
    change (if count < count then (1 : UInt64) else 0) = 0
    rw [ite_eq_right no]
  | some j =>
    have l := lt j rfl
    have val : (UInt64.ofNat j).toNat = j := UInt64.toNat_ofNat_of_lt' (Nat.lt_trans l count.toNat_lt)
    have less : UInt64.ofNat j < count := UInt64.lt_iff_toNat_lt.mpr (by omega)
    change (if UInt64.ofNat j < count then (1 : UInt64) else 0) = 1
    rw [ite_eq_left less]

omit [InMemory α] [InMemory σ] [InMemory γ] in
/-- `askStep` in the order of the compiled checks. -/
theorem askStep_eq (a : Ask α σ) (e : TrailEntry) (i : Nat) (full : e.dup = false) :
    askStep h C a (e, i) =
      (h.reads.market.check (l := len.toNat) none).eval (C.x.extend e) >>= fun _ =>
      (if ∀ r ∈ h.reads.backRefs, byteArrayReadPubkey e.acct.data r.1.toNat = C.x.key r.2 then .ok ()
        else .error Err.invalidAccountData) >>= fun _ =>
      if !(Decidable.decide (a.lastId.toNat < (h.idOf e).toNat)) then .error h.reads.err else
        h.askOne C.x a.asked (e, i) >>= fun asked =>
        if maxOffers < asked.offers.length then .error h.reads.err else
          .ok ⟨asked, h.idOf e,
            a.foundT + (match h.find h.reads.taker (C.x.acct h.reads.taker.acc).data (h.idOf e) e.key with
              | .ok (some _) => 1 | _ => 0),
            a.foundM + (match h.find h.reads.maker (C.x.acct h.reads.maker.acc).data (h.idOf e) e.key with
              | .ok (some _) => 1 | _ => 0)⟩ := by
  unfold askStep
  rw [admit_eq h C.x e full]
  cases (h.reads.market.check (l := len.toNat) none).eval (C.x.extend e) with
  | error _ => rfl
  | ok u =>
    by_cases all : ∀ r ∈ h.reads.backRefs, byteArrayReadPubkey e.acct.data r.1.toNat = C.x.key r.2
    · simp only [ite_eq_left all]
      cases Decidable.decide (a.lastId.toNat < (h.idOf e).toNat)
      all_goals rfl
    · simp only [ite_eq_right all]
      rfl

omit [InMemory α] [InMemory σ] [InMemory γ] in
theorem askStep_dup (a : Ask α σ) (e : TrailEntry) (i : Nat) (dup : e.dup = true) :
    askStep h C a (e, i) = .error h.reads.market.errWritable := by
  unfold askStep OfferCall.admit
  simp only [dup, ↓reduceIte]
  rfl

end
end LeanSVM.Verify.OfferCall.Ask
